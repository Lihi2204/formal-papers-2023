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

public import Papers.lipics_ccc_2023_26.Defs
public import Papers.lipics_ccc_2023_26.EntropyAndComets
public import Papers.lipics_ccc_2023_26.RankComet
public import Papers.lipics_ccc_2023_26.Separator

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling Lower Bound for Rank and Multi-Party Sampler Protocols

This module proves Theorem 4 (`theorem_4`, Section 7) and Corollary 12 (`corollary_12`, Section 8)
of Emanuele Viola's CCC 2023 paper "New Sampling Lower Bounds via the Separator", combining the
cell-probe separator (`theorem_14`), comet extraction (`lemma_21`), entropy chain rule
(`lemma_22`), rank comet lemma (`lemma_23`), and transcript partition lemma (`lemma_24`).
-/

public section

namespace Papers.lipics_ccc_2023_26

open scoped BigOperators Cslib.Probability.PMF
open PaperLib.CellProbe Cslib.Probability.PMF

/-! ### 1. Auxiliary Lemmas for Theorem 4 -/

private theorem rankMap_image_card (m : ℕ) :
    (Finset.univ.image (rankMap (m := m))).card = 2 ^ m := by
  rw [Finset.card_image_of_injective _ rankMap_injective, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

private theorem dtree_eq_leaf_of_depth_zero {A O : Type*} [Fintype A] (t : DTree ℕ A O)
    (ht : t.depth ≤ 0) : ∃ o : O, t = .leaf o := by
  cases t with
  | leaf o => exact ⟨o, rfl⟩
  | node i k =>
    simp only [DTree.depth_node] at ht
    omega

private theorem map_const_eq_pure {α β : Type*} (P : PMF α) (c : β) :
    P.map (fun _ => c) = PMF.pure c := by
  ext y
  rw [PMF.map_apply, PMF.pure_apply]
  by_cases h : y = c
  · subst h
    simp [P.tsum_coe]
  · simp [h]

private theorem theorem_4_depth_zero {m w C : ℕ} (hw : 2 ≤ w)
    (f : DepthQForest m w (Fin (m + 1)) 0) :
    1 - 2 * (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (0 + 1))) ≤
      dist f.outputPMF (rankUniformPMF m) := by
  have hleaf : ∀ i : Fin m, ∃ o : Fin (m + 1), f.trees i = .leaf o := fun i =>
    dtree_eq_leaf_of_depth_zero (f.trees i) (f.depth_le i)
  choose c₀ hc₀ using hleaf
  have hconst : ∀ x : ℕ → Word w, f.eval x = c₀ := fun x => by
    funext i
    rw [DepthQForest.eval_apply, hc₀ i, DTree.eval_leaf]
  have hout : f.outputPMF = PMF.pure c₀ := by
    rw [f.outputPMF_eq_map_uniform le_rfl]
    have hfun : (fun x : Fin f.supportBound → Word w => f.eval (extendFin (fun _ => false) x)) =
        fun _ => c₀ := funext fun x => hconst _
    rw [hfun, map_const_eq_pure]
  let S : Finset (Fin m → Fin (m + 1)) := Finset.univ.image (rankMap (m := m))
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  rw [hout, rankUniformPMF_eq_uniformOfFinset]
  have hdist := abs_sum_sub_sum_le_dist (PMF.pure c₀) (uniformOfFinset S hS) {c₀}
  have hpure_sum : ∑ y ∈ ({c₀} : Finset (Fin m → Fin (m + 1))), (PMF.pure c₀ y).toReal = 1 := by
    simp
  have hunif_le : ∑ y ∈ ({c₀} : Finset (Fin m → Fin (m + 1))),
      (uniformOfFinset S hS y).toReal ≤ ((2 : ℝ) ^ m)⁻¹ := by
    rw [Finset.sum_singleton, uniformOfFinset_apply]
    have hcard : (S.card : ℝ) = (2 : ℝ) ^ m := by exact_mod_cast rankMap_image_card m
    split_ifs
    · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
    · simp only [ENNReal.toReal_zero]
      positivity
  have hdist_lb : 1 - ((2 : ℝ) ^ m)⁻¹ ≤ dist (PMF.pure c₀) (uniformOfFinset S hS) := by
    have h1 := (abs_le.mp hdist).2
    linarith
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) ^ (C * (0 + 1)) := by
    have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
    exact one_le_pow₀ hw1
  have hexp_le : -(m : ℝ) ≤ -(m : ℝ) / (w : ℝ) ^ (C * (0 + 1)) := by
    have hdiv : (m : ℝ) / (w : ℝ) ^ (C * (0 + 1)) ≤ (m : ℝ) :=
      div_le_self (Nat.cast_nonneg m) hw_ge1
    have hrew : -(m : ℝ) / (w : ℝ) ^ (C * (0 + 1)) = -((m : ℝ) / (w : ℝ) ^ (C * (0 + 1))) := by
      ring
    linarith
  have hpow_le : ((2 : ℝ) ^ m)⁻¹ ≤ 2 * (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (0 + 1))) := by
    have h1 : ((2 : ℝ) ^ m)⁻¹ = (2 : ℝ) ^ (-(m : ℝ)) := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
    have h2 : (2 : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (0 + 1))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (0 + 1))) := by positivity
    linarith
  linarith

private theorem theorem_4_small_m {m w q C : ℕ} (hw : 2 ≤ w)
    (hm : (m : ℝ) < (w : ℝ) ^ (C * (q + 1)))
    (f : DepthQForest m w (Fin (m + 1)) q) :
    1 - 2 * (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (q + 1))) ≤
      dist f.outputPMF (rankUniformPMF m) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) ^ (C * (q + 1)) := by
    have : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    positivity
  have hdiv_le : (m : ℝ) / (w : ℝ) ^ (C * (q + 1)) ≤ 1 := (div_le_one hw_pos).mpr hm.le
  have hexp : -(1 : ℝ) ≤ -(m : ℝ) / (w : ℝ) ^ (C * (q + 1)) := by
    have hrew : -(m : ℝ) / (w : ℝ) ^ (C * (q + 1)) = -((m : ℝ) / (w : ℝ) ^ (C * (q + 1))) := by
      ring
    linarith
  have hpow : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (q + 1))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hhalf : (2 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ)) = 1 := by
    rw [Real.rpow_neg_one]
    norm_num
  have hnonneg : (0 : ℝ) ≤ dist f.outputPMF (rankUniformPMF m) := dist_nonneg
  linarith

private theorem sort_disjoint_comets {m n : ℕ} (cs : Fin n → ℕ × ℕ × ℕ)
    (hdisj : CometsDisjoint cs)
    (hvalid : ∀ u : Fin n, (cs u).1 < (cs u).2.1 ∧ (cs u).2.1 < (cs u).2.2 ∧ (cs u).2.2 < m) :
    ∃ σ : Fin n ≃ Fin n, ∀ a b : Fin n, a < b → (cs (σ a)).2.2 < (cs (σ b)).1 := by
  classical
  have hinj : Function.Injective (fun u : Fin n => (cs u).1) := by
    intro a b hab
    by_contra hne
    have hd := Finset.disjoint_left.mp (hdisj a b hne)
    have ha_mem : (cs a).1 ∈ Finset.Icc (cs a).1 (cs a).2.2 :=
      Finset.mem_Icc.mpr ⟨le_rfl, ((hvalid a).1.trans (hvalid a).2.1).le⟩
    have hb_mem : (cs a).1 ∈ Finset.Icc (cs b).1 (cs b).2.2 :=
      Finset.mem_Icc.mpr ⟨hab.ge, hab.le.trans ((hvalid b).1.trans (hvalid b).2.1).le⟩
    exact hd ha_mem hb_mem
  let S : Finset ℕ := Finset.univ.image (fun u : Fin n => (cs u).1)
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let e : Fin n ≃o S := S.orderIsoOfFin hScard
  let toS : Fin n ≃ S := Equiv.ofBijective
    (fun u => ⟨(cs u).1, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩)
    ⟨fun a b h => hinj (congrArg Subtype.val h), fun y => by
      rcases Finset.mem_image.mp y.2 with ⟨u, _, hu⟩
      exact ⟨u, Subtype.ext hu⟩⟩
  let σ : Fin n ≃ Fin n := e.toEquiv.trans toS.symm
  refine ⟨σ, fun a b hab => ?_⟩
  have h1 : (cs (σ a)).1 < (cs (σ b)).1 := by
    have hval : ∀ x : Fin n, (cs (σ x)).1 = (e x).1 := fun x => by
      have := toS.apply_symm_apply (e x)
      exact congrArg Subtype.val this
    rw [hval a, hval b]
    exact e.strictMono hab
  have hne : σ a ≠ σ b := fun h => (ne_of_lt hab) (σ.injective h)
  have hd := Finset.disjoint_left.mp (hdisj (σ a) (σ b) hne)
  by_contra hge
  push Not at hge
  have hmemA : (cs (σ b)).1 ∈ Finset.Icc (cs (σ a)).1 (cs (σ a)).2.2 :=
    Finset.mem_Icc.mpr ⟨h1.le, hge⟩
  have hmemB : (cs (σ b)).1 ∈ Finset.Icc (cs (σ b)).1 (cs (σ b)).2.2 :=
    Finset.mem_Icc.mpr ⟨le_rfl, ((hvalid (σ b)).1.trans (hvalid (σ b)).2.1).le⟩
  exact hd hmemA hmemB

private theorem map_uniformOfFinset_congr {α β : Type*}
    (D : Finset α) (hD : D.Nonempty) {f g : α → β} (hfg : ∀ x ∈ D, f x = g x) :
    (uniformOfFinset D hD).map f = (uniformOfFinset D hD).map g := by
  classical
  ext y
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ D
  · rw [hfg x hx]
  · simp [uniformOfFinset_apply, hx]

private theorem rankMap_pullback_pmf {m s w : ℕ}
    (D_k : Finset (Fin s → Word w)) (hD_k : D_k.Nonempty)
    (g : (Fin s → Word w) → (Fin m → Fin (m + 1)))
    (hg : ∀ z ∈ D_k, g z ∈ Finset.univ.image (rankMap (m := m))) :
    ∃ X : PMF (Fin m → Bool),
      X.map rankMap = (uniformOfFinset D_k hD_k).map g ∧
      minEntropy ((uniformOfFinset D_k hD_k).map g) ≤ entropy X := by
  classical
  let inv : (Fin m → Fin (m + 1)) → (Fin m → Bool) := fun y =>
    if h : ∃ x, rankMap x = y then Classical.choose h else fun _ => false
  have hinv : ∀ z ∈ D_k, rankMap (inv (g z)) = g z := by
    intro z hz
    rcases Finset.mem_image.mp (hg z hz) with ⟨x, _, hx⟩
    have hex : ∃ u, rankMap u = g z := ⟨x, hx⟩
    simp only [inv, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let Y := (uniformOfFinset D_k hD_k).map g
  let X := Y.map inv
  have hXmap : X.map rankMap = Y := by
    dsimp only [X, Y]
    rw [PMF.map_comp, PMF.map_comp]
    exact map_uniformOfFinset_congr D_k hD_k fun z hz => hinv z hz
  refine ⟨X, hXmap, ?_⟩
  have hH : entropy X = entropy Y := by
    rw [← hXmap, entropy_map_of_injective X rankMap_injective]
  rw [hH]
  exact minEntropy_le_entropy Y

private theorem conditionalEntropy_map_prod_injective {α β γ β' γ' : Type*}
    [Finite β] [Finite γ] [Finite β'] [Finite γ']
    (P : PMF α) (f₁ : α → β) (f₂ : α → γ) (g₁ : β → β') (g₂ : γ → γ')
    (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂) :
    conditionalEntropy (P.map fun a => (g₁ (f₁ a), g₂ (f₂ a))) =
      conditionalEntropy (P.map fun a => (f₁ a, f₂ a)) := by
  let J := P.map fun a => (f₁ a, f₂ a)
  have hJ' : (P.map fun a => (g₁ (f₁ a), g₂ (f₂ a))) = J.map (Prod.map g₁ g₂) := by
    dsimp only [J]
    rw [PMF.map_comp]
    rfl
  have hfst : (P.map fun a => (g₁ (f₁ a), g₂ (f₂ a))).map Prod.fst =
      (J.map Prod.fst).map g₁ := by
    dsimp only [J]
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
  change entropy (P.map fun a => (g₁ (f₁ a), g₂ (f₂ a))) -
      entropy ((P.map fun a => (g₁ (f₁ a), g₂ (f₂ a))).map Prod.fst) =
    entropy J - entropy (J.map Prod.fst)
  rw [hfst, hJ', entropy_map_of_injective J (hg₁.prodMap hg₂),
    entropy_map_of_injective (J.map Prod.fst) hg₁]

private theorem exists_good_comet_condEntropy {m n : ℕ} (hn : 1 ≤ n)
    (p i j : Fin n → ℕ)
    (hvalid : ∀ r : Fin n, p r < i r ∧ i r < j r ∧ j r < m)
    (hsep : ∀ r : Fin n, (hr : r.1 + 1 < n) → j r < p ⟨r.1 + 1, hr⟩)
    (X : PMF (Fin m → Bool)) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    (hH : (m : ℝ) - a ≤ entropy X) (hgood : 1 ≤ (n : ℝ) - a / ε) :
    ∃ r : Fin n,
      ((j r - p r : ℕ) : ℝ) - ε ≤
        conditionalEntropy (X.map fun x =>
          (fun k : Fin (p r + 1) => x ⟨k.1, by have := hvalid r; omega⟩,
           fun k : Fin (j r - p r) => x ⟨p r + 1 + k.1, by have := hvalid r; omega⟩)) := by
  classical
  let cut : ℕ → ℕ := fun k => if k = 0 then 0 else if hk : k < n then p ⟨k, hk⟩ else m
  have hcut0 : cut 0 = 0 := by simp [cut]
  have hcutn : cut n = m := by
    have hn0 : n ≠ 0 := by omega
    simp [cut, hn0]
  have hcut_le_p : ∀ r : Fin n, cut r.1 ≤ p r := fun r => by
    by_cases h0 : r.1 = 0
    · simp [cut, h0]
    · simp [cut, h0, r.2]
  have hj_lt_cut : ∀ r : Fin n, j r < cut (r.1 + 1) := fun r => by
    by_cases hlt : r.1 + 1 < n
    · simp only [cut, Nat.succ_ne_zero, ↓reduceIte, hlt, ↓reduceDIte]
      exact hsep r hlt
    · simp only [cut, Nat.succ_ne_zero, ↓reduceIte, hlt, ↓reduceDIte]
      exact (hvalid r).2.2
  have hcut_lt_succ : ∀ k : ℕ, (hk : k < n) → cut k < cut (k + 1) := fun k hk => by
    have h1 : cut k ≤ p ⟨k, hk⟩ := hcut_le_p ⟨k, hk⟩
    have h2 := hvalid ⟨k, hk⟩
    have h3 : j ⟨k, hk⟩ < cut (k + 1) := hj_lt_cut ⟨k, hk⟩
    omega
  have hcut_le_m : ∀ k : ℕ, k ≤ n → cut k ≤ m := fun k hk => by
    by_cases h0 : k = 0
    · simp [cut, h0]
    · by_cases hlt : k < n
      · simp only [cut, h0, ↓reduceIte, hlt, ↓reduceDIte]
        have := hvalid ⟨k, hlt⟩
        omega
      · simp [cut, h0, hlt]
  have hcut_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ n → cut a ≤ cut b := by
    intro a b hab hbn
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hak ih =>
      exact (ih (by omega)).trans (hcut_lt_succ k (by omega)).le
  have hexists_block : ∀ {k : ℕ} (hk : k ≤ n) {u : ℕ}, u < cut k →
      ∃ s : Fin k, cut s.1 ≤ u ∧ u < cut (s.1 + 1) := by
    intro k hk
    induction k with
    | zero =>
      intro u hu
      rw [hcut0] at hu
      omega
    | succ k ih =>
      intro u hu
      by_cases hlt : u < cut k
      · obtain ⟨s, hs1, hs2⟩ := ih (by omega) hlt
        exact ⟨⟨s.1, by omega⟩, hs1, hs2⟩
      · exact ⟨⟨k, Nat.lt_succ_self k⟩, Nat.not_lt.mp hlt, hu⟩
  let len : Fin n → ℕ := fun r => cut (r.1 + 1) - cut r.1
  let S : Fin n → Type := fun r => Fin (len r) → Bool
  have hcard_S : ∀ r : Fin n, Real.logb 2 (Fintype.card (S r) : ℝ) = (len r : ℝ) := fun r => by
    simp [S, Fintype.card_bool, Real.logb_pow]
  have hsum_len : ∑ r : Fin n, Real.logb 2 (Fintype.card (S r) : ℝ) = (m : ℝ) := by
    simp_rw [hcard_S]
    have hstep : ∀ r : Fin n, (len r : ℝ) = (cut (r.1 + 1) : ℝ) - (cut r.1 : ℝ) := fun r => by
      dsimp only [len]
      rw [Nat.cast_sub (hcut_lt_succ r.1 r.2).le]
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range (fun k => (cut (k + 1) : ℝ) - (cut k : ℝ)) n,
      Finset.sum_range_sub (fun k => (cut k : ℝ)) n, hcutn, hcut0, Nat.cast_zero, sub_zero]
  let toBlocks : (Fin m → Bool) → (∀ r : Fin n, S r) :=
    fun x r t => x ⟨cut r.1 + t.1, by
      have h1 : cut r.1 + t.1 < cut (r.1 + 1) := by have := t.2; dsimp only [len] at this; omega
      exact lt_of_lt_of_le h1 (hcut_le_m (r.1 + 1) r.2)⟩
  have htoBlocks_inj : Function.Injective toBlocks := by
    intro x y hxy
    funext u
    have hu : u.1 < cut n := by rw [hcutn]; exact u.2
    obtain ⟨r, hr1, hr2⟩ := hexists_block le_rfl hu
    have ht : u.1 - cut r.1 < len r := by dsimp only [len]; omega
    have h := congrFun (congrFun hxy r) ⟨u.1 - cut r.1, ht⟩
    have hidx : (⟨cut r.1 + (u.1 - cut r.1), by
        have h1 : cut r.1 + (u.1 - cut r.1) < cut (r.1 + 1) := by omega
        exact lt_of_lt_of_le h1 (hcut_le_m (r.1 + 1) r.2)⟩ : Fin m) = u :=
      Fin.ext (by dsimp only; omega)
    simpa only [toBlocks, hidx] using h
  let Z := X.map toBlocks
  have hHZ : (∑ r : Fin n, Real.logb 2 (Fintype.card (S r) : ℝ)) - a ≤ entropy Z := by
    rw [hsum_len, entropy_map_of_injective X htoBlocks_inj]
    exact hH
  obtain ⟨hG_card, _⟩ := lemma_22 Z ha hε hHZ
  let G : Finset (Fin n) := Finset.univ.filter fun r : Fin n =>
    Real.logb 2 (Fintype.card (S r) : ℝ) - ε ≤
      conditionalEntropy (Z.map fun z => ((fun s : Fin r => z ⟨s.1, by omega⟩), z r))
  have hG_ne : G.Nonempty := by
    refine Finset.card_pos.mp ?_
    have h1 : (1 : ℝ) ≤ (G.card : ℝ) := hgood.trans hG_card
    have h0 : (0 : ℝ) < (G.card : ℝ) := by linarith
    exact_mod_cast h0
  obtain ⟨r, hrG⟩ := hG_ne
  have hr_cond : (len r : ℝ) - ε ≤
      conditionalEntropy (Z.map fun z => ((fun s : Fin r => z ⟨s.1, by omega⟩), z r)) := by
    have hmem := (Finset.mem_filter.mp hrG).2
    rwa [hcard_S r] at hmem
  let a₁ : ℕ := cut r.1
  let b₁ : ℕ := cut (r.1 + 1) - 1
  have ha₁_le_p : a₁ ≤ p r := hcut_le_p r
  have hp_lt_j : p r < j r := (hvalid r).1.trans (hvalid r).2.1
  have hj_le_b₁ : j r ≤ b₁ := by
    have := hj_lt_cut r
    dsimp only [b₁]
    omega
  have hb₁_lt_m : b₁ < m := by
    have h1 := hcut_le_m (r.1 + 1) r.2
    have h2 := hj_lt_cut r
    dsimp only [b₁]
    omega
  have hlen_eq : b₁ - a₁ + 1 = len r := by
    have := hcut_lt_succ r.1 r.2
    dsimp only [a₁, b₁, len]
    omega
  let prefMap : (Fin a₁ → Bool) → (∀ s : Fin r, S ⟨s.1, by omega⟩) :=
    fun y s t => y ⟨cut s.1 + t.1, by
      have h1 : cut s.1 + t.1 < cut (s.1 + 1) := by have := t.2; dsimp only [len] at this; omega
      have h2 : cut (s.1 + 1) ≤ cut r.1 := hcut_mono s.2 (Nat.le_of_lt r.2)
      exact lt_of_lt_of_le h1 h2⟩
  have hpref_inj : Function.Injective prefMap := by
    intro y₁ y₂ hy
    funext u
    obtain ⟨s, hs1, hs2⟩ := hexists_block (Nat.le_of_lt r.2) u.2
    have ht : u.1 - cut s.1 < len ⟨s.1, by omega⟩ := by dsimp only [len]; omega
    have h := congrFun (congrFun hy s) ⟨u.1 - cut s.1, ht⟩
    have hidx : (⟨cut s.1 + (u.1 - cut s.1), by
        have h1 : cut s.1 + (u.1 - cut s.1) < cut (s.1 + 1) := by omega
        exact lt_of_lt_of_le h1 (hcut_mono s.2 (Nat.le_of_lt r.2))⟩ : Fin a₁) = u :=
      Fin.ext (by dsimp only; omega)
    simpa only [prefMap, hidx] using h
  let castBlk : (Fin (b₁ - a₁ + 1) → Bool) → S r :=
    fun v t => v ⟨t.1, by rw [hlen_eq]; exact t.2⟩
  have hcast_inj : Function.Injective castBlk := by
    intro v₁ v₂ hv
    funext t
    have h := congrFun hv ⟨t.1, by rw [← hlen_eq]; exact t.2⟩
    simpa only [castBlk] using h
  let fPref : (Fin m → Bool) → (Fin a₁ → Bool) := fun x k => x ⟨k.1, by omega⟩
  let fBlk : (Fin m → Bool) → (Fin (b₁ - a₁ + 1) → Bool) := fun x k => x ⟨a₁ + k.1, by omega⟩
  have hZ_eq : (Z.map fun z => ((fun s : Fin r => z ⟨s.1, by omega⟩), z r)) =
      X.map fun x => (prefMap (fPref x), castBlk (fBlk x)) := by
    dsimp only [Z]
    rw [PMF.map_comp]
    congr 1
  have hce := conditionalEntropy_map_prod_injective X fPref fBlk prefMap castBlk hpref_inj hcast_inj
  rw [hZ_eq, hce] at hr_cond
  refine ⟨r, condEntropy_subinterval_of_block a₁ (p r) (j r) b₁
    ha₁_le_p hp_lt_j hj_le_b₁ hb₁_lt_m X ?_⟩
  have hlen_r : ((b₁ - a₁ + 1 : ℕ) : ℝ) = (len r : ℝ) := by exact_mod_cast hlen_eq
  rw [hlen_r]
  exact hr_cond

private theorem sum_filter_map_toReal {α β : Type*} [Fintype α] [DecidableEq β]
    (P : PMF α) (f : α → β) (T : Finset β) :
    ∑ b ∈ T, ((P.map f) b).toReal =
      ∑ a ∈ Finset.univ.filter (fun a => f a ∈ T), (P a).toReal := by
  simp_rw [map_apply_toReal]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq']

private theorem prod_bind_apply_toReal {α β : Type*} [Finite α] [Finite β]
    (P : PMF α) (Q : PMF β) (p : α × β) :
    ((P.bind fun a => Q.map (a, ·)) p).toReal = (P p.1).toReal * (Q p.2).toReal := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [bind_apply_toReal]
  have hterm : ∀ a : α, (P a).toReal * ((Q.map (a, ·)) p).toReal =
      if p.1 = a then (P p.1).toReal * (Q p.2).toReal else 0 := by
    intro a
    rw [map_apply_toReal]
    by_cases ha : p.1 = a
    · subst ha
      simp only [↓reduceIte]
      have hinner : (∑ b : β, if p = (p.1, b) then (Q b).toReal else 0) = (Q p.2).toReal := by
        have heq : ∀ b : β, (if p = (p.1, b) then (Q b).toReal else 0) =
            if p.2 = b then (Q b).toReal else 0 := fun b => by
          simp only [Prod.ext_iff, true_and]
        simp_rw [heq]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hinner]
    · simp only [ha, ↓reduceIte]
      have hzero : (∑ b : β, if p = (a, b) then (Q b).toReal else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : p ≠ (a, b) := fun h => ha (congrArg Prod.fst h)
        simp only [hne, ↓reduceIte]
      rw [hzero, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]

private theorem not_isEpsIndep_of_rank_comet_events {m : ℕ} {i j : Fin m}
    (X : PMF (Fin m → Bool)) {L R : ℝ}
    (h1 : (1 / 10 : ℝ) ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool =>
      R ≤ ((rankMap x j).1 : ℝ)), (X x).toReal)
    (h2 : (1 / 10 : ℝ) ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool =>
      ((rankMap x i).1 : ℝ) < L), (X x).toReal)
    (h3 : ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool =>
      R ≤ ((rankMap x j).1 : ℝ) ∧ ((rankMap x i).1 : ℝ) < L), (X x).toReal ≤ 1 / 1000)
    {ε : ℝ} (hε : ε < 9 / 1000) :
    ¬ IsEpsIndep (X.map fun x => (rankMap x i, rankMap x j)) ε := by
  classical
  intro hindep
  let J := X.map fun x => (rankMap x i, rankMap x j)
  let P_prod := (J.map Prod.fst).bind fun a => (J.map Prod.snd).map (a, ·)
  let A : Finset (Fin (m + 1)) := Finset.univ.filter fun u => (u.1 : ℝ) < L
  let B : Finset (Fin (m + 1)) := Finset.univ.filter fun v => R ≤ (v.1 : ℝ)
  have hfst_eq : J.map Prod.fst = X.map fun x => rankMap x i := by
    dsimp only [J]
    rw [PMF.map_comp]
    rfl
  have hsnd_eq : J.map Prod.snd = X.map fun x => rankMap x j := by
    dsimp only [J]
    rw [PMF.map_comp]
    rfl
  have hA : (1 / 10 : ℝ) ≤ ∑ u ∈ A, ((J.map Prod.fst) u).toReal := by
    rw [hfst_eq, sum_filter_map_toReal]
    simpa [A] using h2
  have hB : (1 / 10 : ℝ) ≤ ∑ v ∈ B, ((J.map Prod.snd) v).toReal := by
    rw [hsnd_eq, sum_filter_map_toReal]
    simpa [B] using h1
  have hAB_J : ∑ p ∈ A ×ˢ B, (J p).toReal ≤ 1 / 1000 := by
    dsimp only [J]
    rw [sum_filter_map_toReal]
    have hfilt : (Finset.univ.filter fun x : Fin m → Bool =>
          (rankMap x i, rankMap x j) ∈ A ×ˢ B) =
        Finset.univ.filter fun x : Fin m → Bool =>
          R ≤ ((rankMap x j).1 : ℝ) ∧ ((rankMap x i).1 : ℝ) < L := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, A, B, and_comm]
    rw [hfilt]
    exact h3
  have hAB_prod : (1 / 100 : ℝ) ≤ ∑ p ∈ A ×ˢ B, (P_prod p).toReal := by
    have hprod_sum : ∑ p ∈ A ×ˢ B, (P_prod p).toReal =
        (∑ u ∈ A, ((J.map Prod.fst) u).toReal) * (∑ v ∈ B, ((J.map Prod.snd) v).toReal) := by
      rw [Finset.sum_product]
      dsimp only [P_prod]
      simp_rw [prod_bind_apply_toReal]
      rw [Finset.sum_mul_sum]
    rw [hprod_sum]
    nlinarith
  have hdist := abs_sum_sub_sum_le_dist J P_prod (A ×ˢ B)
  have hdist_le : dist J P_prod ≤ ε := hindep
  have hdiff := (abs_le.mp hdist).1
  linarith

/-! ### 2. Parameter Bounds and Theorem 4 (Section 7) -/

private theorem theorem_4_log_bounds {m w q C : ℕ} (hw : 2 ≤ w) (hq : 1 ≤ q) (hC : 2 ≤ C)
    (hlog : Real.logb 2 m ≤ (w : ℝ)) (hm_nat : w ^ (C * (q + 1)) ≤ m) :
    C * (q + 1) ≤ w ∧ C ≤ w ∧ q ≤ w ∧ Nat.clog 2 m ≤ w ∧ 16 ≤ m := by
  have hm_ge_two_pow : 2 ^ (C * (q + 1)) ≤ m := (Nat.pow_le_pow_left hw _).trans hm_nat
  have hm_pos : 0 < m := lt_of_lt_of_le (pow_pos (by norm_num) _) hm_ge_two_pow
  have hCq_le_w : C * (q + 1) ≤ w := by
    have hlog_lb : ((C * (q + 1) : ℕ) : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      have h1 : ((2 ^ (C * (q + 1)) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_two_pow
      have h2 : Real.logb 2 ((2 : ℝ) ^ (C * (q + 1))) ≤ Real.logb 2 (m : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h1)
      simpa [Real.logb_pow] using h2
    exact_mod_cast hlog_lb.trans hlog
  have hC_le_w : C ≤ w := le_trans (Nat.le_mul_of_pos_right C (by omega)) hCq_le_w
  have hq_le_w : q ≤ w := by nlinarith
  have hm_le_two_w : m ≤ 2 ^ w := by
    have hr : (m : ℝ) ≤ (2 : ℝ) ^ (w : ℝ) := by
      have h1 : (m : ℝ) = (2 : ℝ) ^ Real.logb 2 (m : ℝ) :=
        (Real.rpow_logb two_pos (by norm_num) (Nat.cast_pos.mpr hm_pos)).symm
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
    rw [Real.rpow_natCast] at hr
    exact_mod_cast hr
  have hclog_le_w : Nat.clog 2 m ≤ w := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hm_le_two_w
  have hm_ge16 : 16 ≤ m := by
    have h4 : 4 ≤ C * (q + 1) := by nlinarith
    exact le_trans (show 16 ≤ 2 ^ 4 by norm_num)
      ((Nat.pow_le_pow_right (by norm_num) h4).trans hm_ge_two_pow)
  exact ⟨hCq_le_w, hC_le_w, hq_le_w, hclog_le_w, hm_ge16⟩

private theorem theorem_4_sep_schedule {m w q C c_sep M_α : ℕ}
    (hw : 2 ≤ w) (hq : 1 ≤ q) (hm_nat : w ^ (C * (q + 1)) ≤ m) (hm_ge16 : 16 ≤ m)
    (hMα_pos : 0 < M_α) (hC_ge_K : 16 * (8 * M_α + 1) + 20 ≤ C)
    (hsep_le_w : c_sep * M_α ≤ w) (hq_le_w : q ≤ w) :
    let α : ℝ := 1 / (M_α : ℝ)
    let t : ℕ → ℝ := fun idx =>
      ((m : ℝ) / (w : ℝ) ^ (C * (q + 1))) * ((w : ℝ) ^ (16 : ℕ)) ^ idx
    1 ≤ t 0 ∧
    (∀ idx, t idx * ((c_sep : ℝ) * (q : ℝ) * (w : ℝ) / α) ≤ t (idx + 1)) ∧
    (∀ idx : ℕ, (idx : ℝ) ≤ 8 * (q : ℝ) / α + 1 → 16 * idx + 20 ≤ C * (q + 1)) ∧
    (∀ idx : ℕ, 16 * idx ≤ C * (q + 1) →
      t idx = (m : ℝ) / (w : ℝ) ^ (C * (q + 1) - 16 * idx)) ∧
    (∀ idx : ℕ, 1 ≤ idx → (idx : ℝ) ≤ 8 * (q : ℝ) / α + 1 → t idx ≤ (m : ℝ) / 2) ∧
    Real.sqrt (8 / ((2 : ℝ) ^ m)) ≤ (2 : ℝ) ^ (-t 0) := by
  intro α t
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hm_real : (w : ℝ) ^ (C * (q + 1)) ≤ (m : ℝ) := by exact_mod_cast hm_nat
  have hMα_r : (0 : ℝ) < (M_α : ℝ) := Nat.cast_pos.mpr hMα_pos
  have ht0 : 1 ≤ t 0 := by
    simp only [t, pow_zero, mul_one]
    exact (one_le_div (by positivity)).mpr hm_real
  have ht_grow : ∀ idx, t idx * ((c_sep : ℝ) * (q : ℝ) * (w : ℝ) / α) ≤ t (idx + 1) := by
    intro idx
    have hstep : t (idx + 1) = t idx * (w : ℝ) ^ (16 : ℕ) := by
      simp only [t, pow_succ]
      ring
    rw [hstep]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : (c_sep : ℝ) * (M_α : ℝ) ≤ (w : ℝ) := by exact_mod_cast hsep_le_w
    have h2 : (q : ℝ) ≤ (w : ℝ) := by exact_mod_cast hq_le_w
    have h3 : (w : ℝ) ^ (3 : ℕ) ≤ (w : ℝ) ^ (16 : ℕ) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ w)) (by omega)
    have hrew : (c_sep : ℝ) * (q : ℝ) * (w : ℝ) / α =
        ((c_sep : ℝ) * (M_α : ℝ)) * (q : ℝ) * (w : ℝ) := by
      dsimp only [α]
      field_simp [hMα_r.ne']
    rw [hrew]
    calc ((c_sep : ℝ) * (M_α : ℝ)) * (q : ℝ) * (w : ℝ)
        ≤ (w : ℝ) * (w : ℝ) * (w : ℝ) := by gcongr
      _ = (w : ℝ) ^ (3 : ℕ) := by ring
      _ ≤ (w : ℝ) ^ (16 : ℕ) := h3
  have hidx_bound : ∀ idx : ℕ, (idx : ℝ) ≤ 8 * (q : ℝ) / α + 1 →
      16 * idx + 20 ≤ C * (q + 1) := by
    intro idx hidx
    have hα_inv : 8 * (q : ℝ) / α + 1 = 8 * (M_α : ℝ) * (q : ℝ) + 1 := by
      dsimp only [α]
      field_simp [hMα_r.ne']
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have h1 : (idx : ℝ) ≤ (((8 * M_α + 1) * q : ℕ) : ℝ) := by
      push_cast
      linarith
    have hidx_nat : idx ≤ (8 * M_α + 1) * q := by exact_mod_cast h1
    have h2 : 16 * idx + 20 ≤ (16 * (8 * M_α + 1) + 20) * q := by
      calc 16 * idx + 20 ≤ 16 * ((8 * M_α + 1) * q) + 20 * q := by nlinarith
        _ = (16 * (8 * M_α + 1) + 20) * q := by ring
    exact h2.trans (Nat.mul_le_mul hC_ge_K (by omega))
  have ht_eq_div : ∀ idx : ℕ, 16 * idx ≤ C * (q + 1) →
      t idx = (m : ℝ) / (w : ℝ) ^ (C * (q + 1) - 16 * idx) := by
    intro idx hidx
    dsimp only [t]
    rw [← pow_mul]
    have hsplit : (w : ℝ) ^ (C * (q + 1)) =
        (w : ℝ) ^ (C * (q + 1) - 16 * idx) * (w : ℝ) ^ (16 * idx) := by
      rw [← pow_add, Nat.sub_add_cancel hidx]
    rw [hsplit]
    field_simp [hw_pos.ne']
  have ht_half : ∀ idx : ℕ, 1 ≤ idx → (idx : ℝ) ≤ 8 * (q : ℝ) / α + 1 →
      t idx ≤ (m : ℝ) / 2 := by
    intro idx _ hidx
    have hbd := hidx_bound idx hidx
    rw [ht_eq_div idx (by omega)]
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num) ?_
    have h1 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    have h2 : (w : ℝ) ≤ (w : ℝ) ^ (C * (q + 1) - 16 * idx) := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (w : ℝ))
        (by omega : 1 ≤ C * (q + 1) - 16 * idx)
    exact h1.trans h2
  have hε_lb : Real.sqrt (8 / ((2 : ℝ) ^ m)) ≤ (2 : ℝ) ^ (-t 0) := by
    have h8 : 8 / ((2 : ℝ) ^ m) = (2 : ℝ) ^ ((3 : ℝ) - (m : ℝ)) := by
      rw [Real.rpow_sub two_pos, Real.rpow_natCast]
      norm_num
    rw [h8, Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have ht0_le : t 0 ≤ (m : ℝ) / 4 := by
      rw [ht_eq_div 0 (by omega), Nat.mul_zero, Nat.sub_zero]
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num) ?_
      have hge2 : 2 ≤ C * (q + 1) := by nlinarith
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (C * (q + 1)) := pow_le_pow_right₀ (by norm_num) hge2
        _ ≤ (w : ℝ) ^ (C * (q + 1)) := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hw) _
    have hm16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge16
    linarith
  exact ⟨ht0, ht_grow, hidx_bound, ht_eq_div, ht_half, hε_lb⟩

private theorem theorem_4_comet_loss_bound {m w q C C₀ M_α k n : ℕ}
    (hw : 2 ≤ w) (hk1 : 1 ≤ k) (hC0_pos : 0 < C₀) (hMα_pos : 0 < M_α)
    (hm_nat : w ^ (C * (q + 1)) ≤ m) (hC0M_le_w : 8 * C₀ * M_α ^ 2 ≤ w) (hq_le_w : q ≤ w)
    (hk_bd : 16 * k + 20 ≤ C * (q + 1))
    (hn_lb : (m : ℝ) / (w : ℝ) ^ (C * (q + 1) - 16 * k + 1 + 8) ≤ (n : ℝ)) :
    let α : ℝ := 1 / (M_α : ℝ)
    let tk1 : ℝ := (m : ℝ) / (w : ℝ) ^ (C * (q + 1) - 16 * (k - 1))
    1 ≤ n ∧
    1 ≤ (n : ℝ) - (8 * tk1 * ((q : ℝ) * (w : ℝ) / α) ^ 2) / (1 / (C₀ : ℝ)) := by
  intro α tk1
  let b_k : ℕ := C * (q + 1) - 16 * k
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hC0_r : (0 : ℝ) < (C₀ : ℝ) := Nat.cast_pos.mpr hC0_pos
  have hMα_r : (0 : ℝ) < (M_α : ℝ) := Nat.cast_pos.mpr hMα_pos
  have hn_ge128 : (128 : ℝ) ≤ (n : ℝ) := by
    have hpow7 : (128 : ℝ) ≤ (w : ℝ) ^ (7 : ℕ) := by
      have h1 : (2 : ℝ) ^ (7 : ℕ) ≤ (w : ℝ) ^ (7 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hw) 7
      linarith [show (2 : ℝ) ^ (7 : ℕ) = 128 by norm_num]
    have hexp : b_k + 1 + 8 + 7 ≤ C * (q + 1) := by dsimp only [b_k]; omega
    have hwm : (w : ℝ) ^ (b_k + 1 + 8 + 7) ≤ (m : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by omega) hexp).trans hm_nat
    have hdiv : (w : ℝ) ^ (7 : ℕ) ≤ (m : ℝ) / (w : ℝ) ^ (b_k + 1 + 8) := by
      rw [le_div_iff₀ (by positivity), ← pow_add, add_comm]
      exact hwm
    exact hpow7.trans (hdiv.trans hn_lb)
  have hn_pos : 1 ≤ n := by
    have h0 : (0 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h0
  have hcoeff : 8 * (C₀ : ℝ) * ((q : ℝ) * (w : ℝ) / α) ^ 2 ≤ (w : ℝ) ^ (5 : ℕ) := by
    have hrew : 8 * (C₀ : ℝ) * ((q : ℝ) * (w : ℝ) / α) ^ 2 =
        (8 * (C₀ : ℝ) * (M_α : ℝ) ^ 2) * (q : ℝ) ^ 2 * (w : ℝ) ^ 2 := by
      dsimp only [α]
      field_simp [hMα_r.ne']
    rw [hrew]
    have h1 : 8 * (C₀ : ℝ) * (M_α : ℝ) ^ 2 ≤ (w : ℝ) := by exact_mod_cast hC0M_le_w
    have h2 : (q : ℝ) ≤ (w : ℝ) := by exact_mod_cast hq_le_w
    calc (8 * (C₀ : ℝ) * (M_α : ℝ) ^ 2) * (q : ℝ) ^ 2 * (w : ℝ) ^ 2
        ≤ (w : ℝ) * (w : ℝ) ^ 2 * (w : ℝ) ^ 2 := by gcongr
      _ = (w : ℝ) ^ (5 : ℕ) := by ring
  have htk1_eq : tk1 = (m : ℝ) / (w : ℝ) ^ (b_k + 16) := by
    dsimp only [tk1, b_k]
    congr 2
    have hmul : 16 * k = 16 * (k - 1) + 16 := by
      calc 16 * k = 16 * ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk1]
        _ = 16 * (k - 1) + 16 := by ring
    omega
  have haε : (8 * tk1 * ((q : ℝ) * (w : ℝ) / α) ^ 2) / (1 / (C₀ : ℝ)) =
      tk1 * (8 * (C₀ : ℝ) * ((q : ℝ) * (w : ℝ) / α) ^ 2) := by
    field_simp [hC0_r.ne']
  have h4 : (4 : ℝ) ≤ (w : ℝ) ^ (2 : ℕ) := by
    have : (2 : ℝ) ^ (2 : ℕ) ≤ (w : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hw) 2
    linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
  have hloss_le : (8 * tk1 * ((q : ℝ) * (w : ℝ) / α) ^ 2) / (1 / (C₀ : ℝ)) ≤ (n : ℝ) / 4 := by
    rw [haε, htk1_eq]
    calc ((m : ℝ) / (w : ℝ) ^ (b_k + 16)) * (8 * (C₀ : ℝ) * ((q : ℝ) * (w : ℝ) / α) ^ 2)
        ≤ ((m : ℝ) / (w : ℝ) ^ (b_k + 16)) * (w : ℝ) ^ (5 : ℕ) :=
            mul_le_mul_of_nonneg_left hcoeff (by positivity)
      _ = ((m : ℝ) / (w : ℝ) ^ (b_k + 1 + 8)) / (w : ℝ) ^ (2 : ℕ) := by
            have hpow : (w : ℝ) ^ (b_k + 16) =
                (w : ℝ) ^ (b_k + 1 + 8) * (w : ℝ) ^ (5 : ℕ) * (w : ℝ) ^ (2 : ℕ) := by
              rw [← pow_add, ← pow_add]
            rw [hpow]
            field_simp [hw_pos.ne']
      _ ≤ (n : ℝ) / (w : ℝ) ^ (2 : ℕ) := div_le_div_of_nonneg_right hn_lb (by positivity)
      _ ≤ (n : ℝ) / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h4
  exact ⟨hn_pos, by linarith⟩

/-- **Theorem 4** (Viola, CCC 2023): Any depth-`q` cell-probe forest with word size `w ≥ log₂ m`
has statistical distance at least `1 - 2 · 2^{-m / w^{C(q+1)}}` from `Rank(U_{{0,1}^m})`. -/
theorem theorem_4 :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {m w q : ℕ}, 2 ≤ w → Real.logb 2 m ≤ (w : ℝ) →
      ∀ (f : DepthQForest m w (Fin (m + 1)) q),
        1 - 2 * (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (q + 1))) ≤
          dist f.outputPMF (rankUniformPMF m) := by
  obtain ⟨c_sep, hc_sep, h_sep⟩ := theorem_14
  obtain ⟨C₀, hC₀_ge, h_lem23⟩ := lemma_23
  let M_α : ℕ := max 1000 c_sep
  let C : ℕ := max (max (16 * (8 * M_α + 1) + 20) (c_sep * M_α)) (max (8 * C₀ * M_α ^ 2) C₀)
  have hC_ge_K : 16 * (8 * M_α + 1) + 20 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC_ge_sep : c_sep * M_α ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC_ge_C0M : 8 * C₀ * M_α ^ 2 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_ge_C0 : C₀ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC_ge2 : 2 ≤ C := by omega
  refine ⟨C, by omega, ?_⟩
  intro m w q hw hlog f
  by_cases hq0 : q = 0
  · subst hq0
    exact theorem_4_depth_zero hw f
  have hq : 1 ≤ q := Nat.pos_of_ne_zero hq0
  by_cases hm_small : (m : ℝ) < (w : ℝ) ^ (C * (q + 1))
  · exact theorem_4_small_m hw hm_small f
  push Not at hm_small
  have hm_nat : w ^ (C * (q + 1)) ≤ m := by exact_mod_cast hm_small
  have hMα_ge1000 : 1000 ≤ M_α := le_max_left 1000 c_sep
  have hMα_ge_sep : c_sep ≤ M_α := le_max_right 1000 c_sep
  obtain ⟨hCq_le_w, hC_le_w, hq_le_w, hclog_le_w, hm_ge16⟩ :=
    theorem_4_log_bounds hw hq hC_ge2 hlog hm_nat
  by_contra hlt_dist
  push Not at hlt_dist
  let α : ℝ := 1 / (M_α : ℝ)
  have hα_pos : 0 < α := by
    have : (0 : ℝ) < (M_α : ℝ) := by exact_mod_cast (by omega : 0 < M_α)
    positivity
  have hα_le : α ≤ 1 / (c_sep : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hc_sep) (by exact_mod_cast hMα_ge_sep)
  let t : ℕ → ℝ := fun idx =>
    ((m : ℝ) / (w : ℝ) ^ (C * (q + 1))) * ((w : ℝ) ^ (16 : ℕ)) ^ idx
  obtain ⟨ht0, ht_grow, hidx_bound, ht_eq_div, ht_half, hε_lb0⟩ :=
    theorem_4_sep_schedule hw hq hm_nat hm_ge16 (by omega) hC_ge_K
      (hC_ge_sep.trans hC_le_w) hq_le_w
  let S : Finset (Fin m → Fin (m + 1)) := Finset.univ.image (rankMap (m := m))
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  have hScard : (S.card : ℝ) = (2 : ℝ) ^ m := by exact_mod_cast rankMap_image_card m
  have hε_lb : Real.sqrt (8 / (S.card : ℝ)) ≤ (2 : ℝ) ^ (-t 0) := by
    rw [hScard]
    exact hε_lb0
  have hdist_sep : dist f.outputPMF (uniformOfFinset S hS) ≤ 1 - (2 : ℝ) ^ (-t 0) := by
    rw [← rankUniformPMF_eq_uniformOfFinset]
    have ht0_eq : -t 0 = -(m : ℝ) / (w : ℝ) ^ (C * (q + 1)) := by
      simp only [t, pow_zero, mul_one]
      ring
    have hpos_rpow : (0 : ℝ) < (2 : ℝ) ^ (-t 0) := Real.rpow_pos_of_pos two_pos _
    rw [← ht0_eq] at hlt_dist
    linarith
  obtain ⟨k, D_k, hD_k, T, hk1, hk_le, hT_card, hminH, hDk_sub, hindep⟩ :=
    h_sep (by omega : 1 ≤ w) hq f hα_pos hα_le t ht0 ht_grow ht_half S hS hε_lb hdist_sep
  have hk_bd := hidx_bound k hk_le
  let b_k : ℕ := C * (q + 1) - 16 * k
  let A : Finset ℕ := T.image Fin.val
  have hA_lt : ∀ x ∈ A, x < m := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact u.2
  have hA_card : (m : ℝ) / (w : ℝ) ^ b_k ≤ (A.card : ℝ) := by
    rw [Finset.card_image_of_injective _ Fin.val_injective]
    dsimp only [b_k]
    rw [← ht_eq_div k (by omega)]
    exact hT_card
  have hbk_le_w : b_k ≤ w := (Nat.sub_le _ _).trans hCq_le_w
  have hbk_pow_le_m : w ^ (b_k + 1 + 8) ≤ m := by
    have hexp : b_k + 1 + 8 ≤ C * (q + 1) := by dsimp only [b_k]; omega
    exact (Nat.pow_le_pow_right (by omega) hexp).trans hm_nat
  obtain ⟨n, _, cs, _, hn_lb, hdisj, hcs_prop⟩ :=
    lemma_21 (c := 1) hw hclog_le_w hbk_le_w (by omega) hbk_pow_le_m hA_lt hA_card
  obtain ⟨σ, hσ_sep⟩ := sort_disjoint_comets cs hdisj fun u =>
    ⟨(hcs_prop u).1.1, (hcs_prop u).1.2.1, (hcs_prop u).2.1⟩
  let g_eval : (Fin (max 1 f.supportBound) → Word w) → (Fin m → Fin (m + 1)) :=
    fun z => f.eval (extendFin (fun _ => false) z)
  obtain ⟨X, hX_map, hX_ent⟩ := rankMap_pullback_pmf D_k hD_k g_eval hDk_sub
  let a_loss : ℝ := 8 * t (k - 1) * ((q : ℝ) * (w : ℝ) / α) ^ 2
  have ha_nonneg : 0 ≤ a_loss := by
    dsimp only [a_loss, t]
    positivity
  have hH_X : (m : ℝ) - a_loss ≤ entropy X := by
    have hlogS : Real.logb 2 (S.card : ℝ) = (m : ℝ) := by
      rw [hScard, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [hlogS] at hminH
    exact hminH.trans hX_ent
  have htk1_div : t (k - 1) = (m : ℝ) / (w : ℝ) ^ (C * (q + 1) - 16 * (k - 1)) :=
    ht_eq_div (k - 1) (by omega)
  obtain ⟨hn_pos, hgood_cnt⟩ := theorem_4_comet_loss_bound hw hk1 (by omega) (by omega)
    hm_nat (hC_ge_C0M.trans hC_le_w) hq_le_w hk_bd hn_lb
  have hgood_cnt' : 1 ≤ (n : ℝ) - a_loss / (1 / (C₀ : ℝ)) := by
    simpa only [a_loss, htk1_div, α] using hgood_cnt
  have hε₀_pos : (0 : ℝ) < 1 / (C₀ : ℝ) := by
    have : (0 : ℝ) < (C₀ : ℝ) := by exact_mod_cast (by omega : 0 < C₀)
    positivity
  obtain ⟨r, hr_ent⟩ := exists_good_comet_condEntropy hn_pos
    (fun u => (cs (σ u)).1) (fun u => (cs (σ u)).2.1) (fun u => (cs (σ u)).2.2)
    (fun u => ⟨(hcs_prop (σ u)).1.1, (hcs_prop (σ u)).1.2.1, (hcs_prop (σ u)).2.1⟩)
    (fun u hu => hσ_sep u ⟨u.1 + 1, hu⟩ (Nat.lt_succ_self u.1))
    X ha_nonneg hε₀_pos hH_X hgood_cnt'
  let p_fin : Fin m :=
    ⟨(cs (σ r)).1, (hcs_prop (σ r)).1.1.trans ((hcs_prop (σ r)).1.2.1.trans (hcs_prop (σ r)).2.1)⟩
  let i_fin : Fin m := ⟨(cs (σ r)).2.1, (hcs_prop (σ r)).1.2.1.trans (hcs_prop (σ r)).2.1⟩
  let j_fin : Fin m := ⟨(cs (σ r)).2.2, (hcs_prop (σ r)).2.1⟩
  have hcomet_C0 : IsComet C₀ p_fin.1 i_fin.1 j_fin.1 := by
    have hc_w := (hcs_prop (σ r)).1
    rw [pow_one] at hc_w
    refine ⟨hc_w.1, hc_w.2.1, ?_⟩
    exact (Nat.mul_le_mul_right _ (hC_ge_C0.trans hC_le_w)).trans hc_w.2.2
  obtain ⟨t_med, h1_med, h2_med, h3_med⟩ :=
    h_lem23 p_fin i_fin j_fin X le_rfl hcomet_C0 hr_ent
  have hi_memT : i_fin ∈ T := by
    rcases Finset.mem_image.mp (hcs_prop (σ r)).2.2.2.1 with ⟨u, huT, huval⟩
    have : u = i_fin := Fin.ext huval
    rwa [← this]
  have hj_memT : j_fin ∈ T := by
    rcases Finset.mem_image.mp (hcs_prop (σ r)).2.2.2.2.1 with ⟨u, huT, huval⟩
    have : u = j_fin := Fin.ext huval
    rwa [← this]
  have hij_ne : i_fin ≠ j_fin := Fin.ne_of_lt (hcs_prop (σ r)).1.2.1
  have hindep_ij := hindep i_fin hi_memT j_fin hj_memT hij_ne
  have hmap_ij : ((uniformOfFinset D_k hD_k).map fun z =>
      (f.eval (extendFin (fun _ => false) z) i_fin,
       f.eval (extendFin (fun _ => false) z) j_fin)) =
      X.map fun x => (rankMap x i_fin, rankMap x j_fin) := by
    have h1 : ((uniformOfFinset D_k hD_k).map g_eval).map (fun y => (y i_fin, y j_fin)) =
        (uniformOfFinset D_k hD_k).map fun z => (g_eval z i_fin, g_eval z j_fin) := by
      rw [PMF.map_comp]; rfl
    have h2 : (X.map rankMap).map (fun y => (y i_fin, y j_fin)) =
        X.map fun x => (rankMap x i_fin, rankMap x j_fin) := by
      rw [PMF.map_comp]; rfl
    rw [← h2, hX_map, h1]
  rw [hmap_ij] at hindep_ij
  have h5α_lt : 5 * α < 9 / 1000 := by
    have hM1000 : (1000 : ℝ) ≤ (M_α : ℝ) := by exact_mod_cast hMα_ge1000
    have hle : 5 * α ≤ 5 / 1000 := by
      dsimp only [α]
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM1000
    linarith
  exact not_isEpsIndep_of_rank_comet_events X h1_med h2_med h3_med h5α_lt hindep_ij

/-! ### 3. Corollary 12 (Section 8) -/

/-- **Corollary 12** (Viola, CCC 2023): Any `m`-party sampler protocol with word size `w ≥ log₂ m`,
at most `q` probes per party, and `c` bits of communication that samples within statistical distance
`δ < 1` of `Rank(U_{{0,1}^m})` requires `c ≥ m / w^{C₁(q+1)} + log₂(1 - δ) - C₂`. -/
theorem corollary_12 :
    ∃ C₁ C₂ : ℕ, 1 ≤ C₁ ∧ ∀ {m w q c : ℕ}
      (P : SamplerProtocol m w (Fin (m + 1)) q c) {δ : ℝ},
      2 ≤ w → Real.logb 2 m ≤ (w : ℝ) → δ < 1 →
      dist P.outputPMF (rankUniformPMF m) ≤ δ →
      (m : ℝ) / (w : ℝ) ^ (C₁ * (q + 1)) + Real.logb 2 (1 - δ) - (C₂ : ℝ) ≤ (c : ℝ) := by
  classical
  obtain ⟨C₁, hC₁, h_thm4⟩ := theorem_4
  refine ⟨C₁, 6, hC₁, ?_⟩
  intro m w q c P δ hw hlog hδ hdist
  let L : List (List Bool) := (allTranscripts c).filter fun τ => decide (τ.length ≤ c)
  have hL_nodup : L.Nodup := (allTranscripts_nodup c).filter _
  have hL_len_le : L.length ≤ 2 ^ (c + 1) :=
    (List.length_filter_le _ _).trans (allTranscripts_length_le c)
  have hL_mem_iff : ∀ τ : List Bool, τ ∈ L ↔ τ.length ≤ c := fun τ => by
    simp only [L, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact mem_allTranscripts
  have hL_pos : 0 < L.length := by
    have hnil : ([] : List Bool) ∈ L := (hL_mem_iff []).mpr (Nat.zero_le c)
    exact List.length_pos_of_mem hnil
  let s : ℕ := P.supportBound
  let U : PMF (Fin s → Word w) := uniformOfFintype (Fin s → Word w)
  let extW : (Fin s → Word w) → (ℕ → Word w) := extendFin (fun _ => false)
  let Q : Fin L.length → (Fin m → Fin (m + 1)) → ℝ := fun idx out =>
    ∑ x ∈ Finset.univ.filter (fun x : Fin s → Word w =>
      P.transcript (extW x) = L[idx.1]'idx.2 ∧ P.eval (extW x) = out), (U x).toReal
  let P_i : Fin L.length → PMF (Fin m → Fin (m + 1)) := fun idx =>
    (P.partyForest (L[idx.1]'idx.2)).outputPMF
  have hQ_nonneg : ∀ idx out, 0 ≤ Q idx out := fun _ _ =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hQ_sum : ∀ out, (P.outputPMF out).toReal = ∑ idx : Fin L.length, Q idx out := by
    intro out
    have hPout : P.outputPMF = U.map fun x => P.eval (extW x) := rfl
    rw [hPout, map_apply_toReal]
    simp only [Q, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have htr_mem : P.transcript (extW x) ∈ L :=
      (hL_mem_iff _).mpr (P.transcript_length_le (extW x))
    obtain ⟨idx₀, hidx₀_lt, hidx₀_eq⟩ := List.mem_iff_getElem.mp htr_mem
    let idx₀F : Fin L.length := ⟨idx₀, hidx₀_lt⟩
    have huniq : ∀ idx : Fin L.length,
        (P.transcript (extW x) = L[idx.1]'idx.2) ↔ idx = idx₀F := by
      intro idx
      constructor
      · intro heq
        have hget : L[idx.1]'idx.2 = L[idx₀F.1]'idx₀F.2 := heq.symm.trans hidx₀_eq.symm
        exact (List.nodup_iff_injective_getElem.mp hL_nodup) hget
      · rintro rfl
        exact hidx₀_eq.symm
    have hinner : (∑ idx : Fin L.length,
        if P.transcript (extW x) = L[idx.1]'idx.2 ∧ P.eval (extW x) = out
        then (U x).toReal else 0) =
        if P.eval (extW x) = out then (U x).toReal else 0 := by
      have hrw : ∀ idx : Fin L.length,
          (if P.transcript (extW x) = L[idx.1]'idx.2 ∧ P.eval (extW x) = out
           then (U x).toReal else 0) =
          if idx₀F = idx then
            (if P.eval (extW x) = out then (U x).toReal else 0) else 0 := by
        intro idx
        by_cases h1 : idx₀F = idx
        · have htr : P.transcript (extW x) = L[idx.1]'idx.2 := (huniq idx).mpr h1.symm
          simp only [h1, htr, true_and, ↓reduceIte]
        · have htr : P.transcript (extW x) ≠ L[idx.1]'idx.2 := fun h =>
            h1 ((huniq idx).mp h).symm
          simp only [h1, htr, false_and, ↓reduceIte]
      simp_rw [hrw]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hinner]
    by_cases h2 : P.eval (extW x) = out
    · simp [h2]
    · have h2' : out ≠ P.eval (extW x) := Ne.symm h2
      simp [h2, h2']
  have hQ_le : ∀ idx out, Q idx out ≤ (P_i idx out).toReal := by
    intro idx out
    have hτ_le : (L[idx.1]'idx.2).length ≤ c := (hL_mem_iff _).mp (List.getElem_mem idx.2)
    have hsb : (P.partyForest (L[idx.1]'idx.2)).supportBound ≤ s :=
      P.partyForest_supportBound_le hτ_le
    have hPi_eq : P_i idx = U.map fun x => (P.partyForest (L[idx.1]'idx.2)).eval (extW x) :=
      DepthQForest.outputPMF_eq_map_uniform _ hsb
    rw [hPi_eq, map_apply_toReal]
    simp only [Q, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      have hev := P.eval_eq_partyForest (extW x)
      rw [h1.1, h1.2] at hev
      exact h2 hev
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  let S : Finset (Fin m → Fin (m + 1)) := Finset.univ.image (rankMap (m := m))
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  have hdist_S : dist P.outputPMF (uniformOfFinset S hS) ≤ δ := by
    rwa [← rankUniformPMF_eq_uniformOfFinset]
  obtain ⟨idx, hidx_dist⟩ :=
    lemma_24 P.outputPMF S hS hL_pos Q P_i hQ_nonneg hQ_sum hQ_le hδ hdist_S
  rw [← rankUniformPMF_eq_uniformOfFinset] at hidx_dist
  have hlb := h_thm4 hw hlog (P.partyForest (L[idx.1]'idx.2))
  let E : ℝ := (m : ℝ) / (w : ℝ) ^ (C₁ * (q + 1))
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ
  have hL_pos_r : (0 : ℝ) < (L.length : ℝ) := Nat.cast_pos.mpr hL_pos
  have h10L_le : 10 * (L.length : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) + 5) := by
    have hL_r : (L.length : ℝ) ≤ (2 : ℝ) ^ (c + 1) := by exact_mod_cast hL_len_le
    calc 10 * (L.length : ℝ) ≤ 16 * (2 : ℝ) ^ (c + 1) := by linarith
      _ = (2 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ (c + 1) := by norm_num
      _ = (2 : ℝ) ^ (c + 5) := by rw [← pow_add]; congr 1; omega
      _ = (2 : ℝ) ^ ((c : ℝ) + 5) := by rw [← Real.rpow_natCast]; push_cast; rfl
  have hineq1 : (1 - δ) / (2 : ℝ) ^ ((c : ℝ) + 5) ≤ (2 : ℝ) ^ ((1 : ℝ) - E) := by
    have hstep1 : (1 - δ) / (10 * (L.length : ℝ)) ≤ 2 * (2 : ℝ) ^ (-E) := by
      have hneg : -(m : ℝ) / (w : ℝ) ^ (C₁ * (q + 1)) = -E := by dsimp only [E]; ring
      rw [hneg] at hlb
      linarith
    have hstep2 : (1 - δ) / (2 : ℝ) ^ ((c : ℝ) + 5) ≤ (1 - δ) / (10 * (L.length : ℝ)) :=
      div_le_div_of_nonneg_left h1δ_pos.le (by positivity) h10L_le
    have h2pow : 2 * (2 : ℝ) ^ (-E) = (2 : ℝ) ^ ((1 : ℝ) - E) := by
      rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_neg two_pos.le, div_eq_mul_inv]
    exact hstep2.trans (hstep1.trans_eq h2pow)
  have hineq2 : (1 - δ) * (2 : ℝ) ^ E ≤ (2 : ℝ) ^ ((c : ℝ) + 6) := by
    have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos two_pos _)).mp hineq1
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_pos_of_pos two_pos E).le
    have hrhs : (2 : ℝ) ^ ((1 : ℝ) - E) * (2 : ℝ) ^ ((c : ℝ) + 5) * (2 : ℝ) ^ E =
        (2 : ℝ) ^ ((c : ℝ) + 6) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1
      ring
    linarith
  have hlog_ineq : Real.logb 2 ((1 - δ) * (2 : ℝ) ^ E) ≤
      Real.logb 2 ((2 : ℝ) ^ ((c : ℝ) + 6)) :=
    Real.logb_le_logb_of_le (by norm_num)
      (mul_pos h1δ_pos (Real.rpow_pos_of_pos two_pos E)) hineq2
  rw [Real.logb_mul h1δ_pos.ne' (Real.rpow_pos_of_pos two_pos E).ne',
    Real.logb_rpow two_pos (by norm_num), Real.logb_rpow two_pos (by norm_num)] at hlog_ineq
  push_cast
  linarith

/-! ### 4. Unconditional Non-Vacuity Witnesses -/

/-- Non-degenerate witness inhabiting the hypotheses of `theorem_4` at `m = 4, w = 2, q = 1`. -/
private theorem theorem_4_nonvacuous :
    ∃ (f : DepthQForest 4 2 (Fin 5) 1),
      2 ≤ (2 : ℕ) ∧ Real.logb 2 (4 : ℕ) ≤ (2 : ℝ) ∧
        f.eval (fun _ _ => false) ≠ f.eval (fun _ _ => true) := by
  let t0 : DTree ℕ (Word 2) (Fin 5) :=
    .node 0 fun w => if w 0 then .leaf 1 else .leaf 0
  have ht0_depth : t0.depth ≤ 1 := by
    simp only [t0, DTree.depth_node]
    have hsup : Finset.univ.sup (fun a : Word 2 =>
        (if a 0 then (DTree.leaf (1 : Fin 5) : DTree ℕ (Word 2) (Fin 5))
          else .leaf 0).depth) = 0 := by
      refine le_antisymm (Finset.sup_le fun a _ => ?_) (Nat.zero_le _)
      split_ifs <;> simp
    rw [hsup]
  let f : DepthQForest 4 2 (Fin 5) 1 := ⟨fun _ => t0, fun _ => ht0_depth⟩
  refine ⟨f, le_rfl, ?_, ?_⟩
  · have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  · intro heq
    have h0 := congrFun heq 0
    simp [f, t0] at h0

/-- Non-degenerate witness inhabiting all hypotheses of `corollary_12` (including `2 ≤ m`, `δ < 1`,
and `dist P.outputPMF (rankUniformPMF m) ≤ δ`) at `m = 2, w = 2, q = 1, c = 2, δ = 1 / 2`. -/
private theorem corollary_12_nonvacuous :
    ∃ (P : SamplerProtocol 2 2 (Fin 3) 1 2) (δ : ℝ),
      2 ≤ (2 : ℕ) ∧ Real.logb 2 (2 : ℕ) ≤ (2 : ℝ) ∧ δ < 1 ∧
        dist P.outputPMF (rankUniformPMF 2) ≤ δ := by
  classical
  let P : SamplerProtocol 2 2 (Fin 3) 1 2 :=
    { defaultOut := 0
      nextParty := fun τ => if τ.length < 1 then some 0 else none
      turnTree := fun _ _ _ => .node 0 fun w => .leaf (some (w 0))
      finalTree := fun p τ _ =>
        if p = 0 then .leaf (if τ = [true] then 1 else 0)
        else .node 0 fun w =>
          .leaf ⟨(if τ = [true] then 1 else 0) + (if w 1 then 1 else 0), by
            split_ifs <;> omega⟩ }
  refine ⟨P, 1 / 2, le_rfl, ?_, by norm_num, ?_⟩
  · rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]; norm_num
  · let S : Finset (Fin 2 → Fin 3) := Finset.univ.image (rankMap (m := 2))
    have hS : S.Nonempty := Finset.univ_nonempty.image _
    have hScard : S.card = 4 := by simpa using rankMap_image_card 2
    rw [rankUniformPMF_eq_uniformOfFinset]
    have hmin : 1 - dist P.outputPMF (uniformOfFinset S hS) =
        ∑ y : Fin 2 → Fin 3, min (P.outputPMF y).toReal (if y ∈ S then (1 / 4 : ℝ) else 0) := by
      rw [← sum_min_toReal P.outputPMF (uniformOfFinset S hS)]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ S
      · simp [uniformOfFinset_apply, hy, hScard]
      · simp [uniformOfFinset_apply, hy]
    let x₀ : Fin P.supportBound → Word 2 := fun _ => fun _ => false
    let y₀ : Fin 2 → Fin 3 := fun _ => 0
    let y₁ : Fin 2 → Fin 3 := ![1, 2]
    have hy₀_mem : y₀ ∈ S := Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, by
      funext j; fin_cases j <;> decide⟩
    have hy₁_mem : y₁ ∈ S := Finset.mem_image.mpr ⟨fun _ => true, Finset.mem_univ _, by
      funext j; fin_cases j <;> decide⟩
    have hy01_ne : y₀ ≠ y₁ := fun h => by
      have := congrFun h 0
      simp [y₀, y₁] at this
    have hP_eval_eq : ∀ (x : ℕ → Word 2) (p : Fin 2),
        P.eval x p =
          if p = 0 then (if x 0 0 then 1 else 0)
          else ⟨(if x 0 0 then 1 else 0) + (if x 0 1 then 1 else 0), by
            split_ifs <;> omega⟩ := by
      intro x p
      rw [SamplerProtocol.eval_eq, SamplerProtocol.execAux_succ (k := 1)]
      simp only [List.length_nil, Nat.zero_lt_succ, ↓reduceIte, P]
      have htr1 : dtreeRunTrace
          ((DTree.node 0 fun w : Word 2 => DTree.leaf (some (w 0))).truncate 1 none) x =
          (some (x 0 0), [(0, x 0)]) := by
        rw [DTree.truncate_succ_node, dtreeRunTrace_node, DTree.truncate_leaf, dtreeRunTrace_leaf]
      rw [htr1]
      dsimp only
      rw [SamplerProtocol.execAux_succ (k := 0)]
      simp only [List.nil_append, List.length_singleton, Nat.lt_succ_self, Nat.lt_irrefl,
        ↓reduceIte]
      fin_cases p
      · simp [DTree.truncate_leaf]
      · simp only [Fin.isValue, Fin.reduceFinMk, ne_eq, one_ne_zero, not_false_eq_true,
          Function.update_of_ne, ↓reduceIte, DTree.truncate_succ_node, DTree.truncate_leaf,
          DTree.eval_node, DTree.eval_leaf]
        cases x 0 0 <;> simp
    have hP_pos : 1 ≤ P.supportBound := by
      by_contra hlt
      have hs0 : P.supportBound = 0 := by omega
      have h0 := P.eval_eq_of_lt (le_of_eq hs0) (x := extendFin (fun _ => false) x₀)
        (y := fun _ => fun _ => true) (fun _ hi => by omega)
      have h0p := congrFun h0 1
      have hex1 : P.eval (extendFin (fun _ => false) x₀) 1 = 0 := by
        have hx₀ : ∀ i, extendFin (fun _ => false) x₀ i = fun _ => false := fun i =>
          extendFin_ge _ _ (by omega)
        have hev : P.eval (extendFin (fun _ => false) x₀) =
            P.eval (fun _ => fun _ => false) :=
          P.eval_eq_of_lt le_rfl fun i _ => hx₀ i
        rw [hev, hP_eval_eq]
        simp
      have hex2 : P.eval (fun _ => fun _ => true) 1 = 2 := by
        rw [hP_eval_eq]
        simp
      rw [hex1, hex2] at h0p
      cases h0p
    have hprob_word : ∀ (w0 : Word 2) (y : Fin 2 → Fin 3),
        (∀ x : Fin P.supportBound → Word 2,
          x ⟨0, hP_pos⟩ = w0 → P.eval (extendFin (fun _ => false) x) = y) →
        (1 / 4 : ℝ) ≤ (P.outputPMF y).toReal := by
      intro w0 y heval_w0
      have hcard_fin : Fintype.card (Fin P.supportBound → Word 2) = 4 ^ P.supportBound := by
        rw [Fintype.card_fun, Fintype.card_fin, card_word]
        norm_num
      let good : Finset (Fin P.supportBound → Word 2) :=
        Finset.univ.filter fun x => x ⟨0, hP_pos⟩ = w0
      have hgood_card : 4 ^ (P.supportBound - 1) ≤ good.card := by
        let f : (Fin (P.supportBound - 1) → Word 2) → (Fin P.supportBound → Word 2) :=
          fun z i => if hi : i.1 = 0 then w0 else z ⟨i.1 - 1, by omega⟩
        have hf_inj : Function.Injective f := by
          intro z₁ z₂ heq
          funext k
          have h := congrFun heq ⟨k.1 + 1, by omega⟩
          simpa [f] using h
        have hsub : Finset.univ.image f ⊆ good := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
          simp [good, f]
        have hcard_img : (Finset.univ.image f).card = 4 ^ (P.supportBound - 1) := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, card_word]
          norm_num
        exact hcard_img ▸ Finset.card_le_card hsub
      rw [SamplerProtocol.outputPMF_eq, map_apply_toReal]
      have hsum_good : ∑ x ∈ good, (uniformOfFintype (Fin P.supportBound → Word 2) x).toReal ≤
          ∑ x : Fin P.supportBound → Word 2,
            if y = P.eval (extendFin (fun _ => false) x)
            then (uniformOfFintype (Fin P.supportBound → Word 2) x).toReal else 0 := by
        have hsub : good ⊆ Finset.univ.filter fun x =>
            y = P.eval (extendFin (fun _ => false) x) := fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (heval_w0 x (Finset.mem_filter.mp hx).2).symm⟩
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ENNReal.toReal_nonneg
      have hmass_good : (1 / 4 : ℝ) ≤
          ∑ x ∈ good, (uniformOfFintype (Fin P.supportBound → Word 2) x).toReal := by
        simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_fin,
          Finset.sum_const, nsmul_eq_mul]
        have hpow_split : (4 : ℝ) ^ P.supportBound = 4 * (4 : ℝ) ^ (P.supportBound - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hP_pos]
        have hpos1 : (0 : ℝ) < (4 : ℝ) ^ (P.supportBound - 1) := by positivity
        have hgoodR : (4 : ℝ) ^ (P.supportBound - 1) ≤ (good.card : ℝ) := by
          exact_mod_cast hgood_card
        have hcast_eq : ((4 ^ P.supportBound : ℕ) : ℝ) = 4 * (4 : ℝ) ^ (P.supportBound - 1) := by
          push_cast; exact hpow_split
        rw [hcast_eq]
        calc (1 / 4 : ℝ) =
          (4 : ℝ) ^ (P.supportBound - 1) * (4 * (4 : ℝ) ^ (P.supportBound - 1))⁻¹ := by
              field_simp [hpos1.ne']
          _ ≤ (good.card : ℝ) * (4 * (4 : ℝ) ^ (P.supportBound - 1))⁻¹ :=
              mul_le_mul_of_nonneg_right hgoodR (by positivity)
      exact hmass_good.trans hsum_good
    have hprob_y0 : (1 / 4 : ℝ) ≤ (P.outputPMF y₀).toReal := by
      refine hprob_word (fun _ => false) y₀ fun x hx => ?_
      have hx0 : extendFin (fun _ => false) x 0 = fun _ => false := by
        rw [extendFin_lt _ _ hP_pos]; exact hx
      funext p
      rw [hP_eval_eq, hx0]
      fin_cases p <;> decide
    have hprob_y1 : (1 / 4 : ℝ) ≤ (P.outputPMF y₁).toReal := by
      refine hprob_word (fun _ => true) y₁ fun x hx => ?_
      have hx0 : extendFin (fun _ => false) x 0 = fun _ => true := by
        rw [extendFin_lt _ _ hP_pos]; exact hx
      funext p
      rw [hP_eval_eq, hx0]
      fin_cases p <;> decide
    have hsum_ge : (1 / 2 : ℝ) ≤
        ∑ y : Fin 2 → Fin 3, min (P.outputPMF y).toReal (if y ∈ S then (1 / 4 : ℝ) else 0) := by
      let T : Finset (Fin 2 → Fin 3) := {y₀, y₁}
      have hpair : ∑ y ∈ T, min (P.outputPMF y).toReal (if y ∈ S then (1 / 4 : ℝ) else 0) ≤
          ∑ y : Fin 2 → Fin 3, min (P.outputPMF y).toReal (if y ∈ S then (1 / 4 : ℝ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ =>
          le_min ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
      have hT_eq : ∑ y ∈ T, min (P.outputPMF y).toReal (if y ∈ S then (1 / 4 : ℝ) else 0) =
          min (P.outputPMF y₀).toReal (1 / 4) + min (P.outputPMF y₁).toReal (1 / 4) := by
        simp [T, hy01_ne, hy₀_mem, hy₁_mem]
      have hm0 : (1 / 4 : ℝ) ≤ min (P.outputPMF y₀).toReal (1 / 4) := le_min hprob_y0 le_rfl
      have hm1 : (1 / 4 : ℝ) ≤ min (P.outputPMF y₁).toReal (1 / 4) := le_min hprob_y1 le_rfl
      linarith
    linarith

/-- Non-trivial `SamplerProtocol` witness at `m = 3, w = 2, q = 1, c = 2` satisfying the
parameter bounds of `corollary_12`. -/
private theorem samplerProtocol_witness_m3 :
    ∃ (P : SamplerProtocol 3 2 (Fin 4) 1 2),
      2 ≤ (2 : ℕ) ∧ Real.logb 2 (3 : ℕ) ≤ (2 : ℝ) ∧
        P.nextParty [] = some 0 ∧ P.nextParty [true] = some 1 := by
  let P : SamplerProtocol 3 2 (Fin 4) 1 2 :=
    { defaultOut := 0
      nextParty := fun τ => if h : τ.length < 2 then some ⟨τ.length, by omega⟩ else none
      turnTree := fun _ _ _ => .node 0 fun w => .leaf (some (w 0))
      finalTree := fun _ _ _ => .leaf 0 }
  refine ⟨P, le_rfl, ?_, rfl, rfl⟩
  have hle : Real.logb 2 (3 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  simpa [Real.logb_pow] using hle

end Papers.lipics_ccc_2023_26
