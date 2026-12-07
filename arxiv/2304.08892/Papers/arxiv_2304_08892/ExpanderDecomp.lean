module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, D Ellis Hershkowitz,
   Zihan Tan, "Parallel Greedy Spanners", arXiv:2304.08892v4, https://arxiv.org/abs/2304.08892.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08892.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Length-Constrained Expander Decompositions (`arXiv:2304.08892v4`, Section 4)

This module proves:
1. The untruncated vertex-based exponential-kernel overlap and sparsity bounds corresponding to
   Claims 1–2 (`main.tex:420-450`).
2. The repaired existence theorem for pure `ℓ`-linked `(h, s)`-length `φ`-expander decompositions
   (`exists_linked_expander_decomposition`, repairing the linkedness bound of
   Theorem 3, `main.tex:404-409`; the literal unrepaired linkedness
   `ℓ ≤ 1 / (100 * φ * log n)` is refuted in `Counterexample.lean`).

## Main results

* `Papers.arxiv_2304_08892.exists_linked_expander_decomposition`: repaired pure `ℓ`-linked
  expander decomposition with cut slack `32 * h * s * n ^ (32 / s) * log n`.
-/

public section

open scoped ENNReal Finset SimpleGraph

namespace Papers.arxiv_2304_08892

variable {V : Type*}

/-! ### 1. Exponential-Distance Kernel and Potential Analysis -/

/-- Untruncated exponential distance kernel `K(u, x) = n ^ (-wdist(u, x) / L)` (or `0` when
unreachable). -/
@[nolint defsWithUnderscore]
noncomputable def expKernel [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (L : ℝ) (u x : V) : ℝ :=
  if wdist G len u x < ⊤ then
    (Fintype.card V : ℝ) ^ (-(wdist G len u x).toReal / L)
  else 0

/-- Total kernel weight `W(u) = ∑_x K(u, x)`. -/
@[nolint defsWithUnderscore]
noncomputable def expWeight [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (L : ℝ) (u : V) : ℝ :=
  ∑ x : V, expKernel G len L u x

/-- Normalized vertex-based exponential distribution `p(u, x) = K(u, x) / W(u)`. -/
@[nolint defsWithUnderscore]
noncomputable def expProb [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (L : ℝ) (u x : V) : ℝ :=
  expKernel G len L u x / expWeight G len L u

private lemma expKernel_nonneg [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (L : ℝ) (u x : V) : 0 ≤ expKernel G len L u x := by
  unfold expKernel
  split_ifs
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · exact le_rfl

private lemma expKernel_self [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (L : ℝ) (u : V) : expKernel G len L u u = 1 := by
  unfold expKernel
  simp

private lemma expKernel_le_one [Fintype V] {G : SimpleGraph V} {len : Sym2 V → ℝ}
    {L : ℝ} (hL : 0 < L) (hn : 2 ≤ Fintype.card V) (u x : V) :
    expKernel G len L u x ≤ 1 := by
  unfold expKernel
  split_ifs
  · have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      linarith
    have hexp : -(wdist G len u x).toReal / L ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ENNReal.toReal_nonneg) hL.le
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 hexp
  · norm_num

private lemma one_le_expWeight [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (L : ℝ) (u : V) : 1 ≤ expWeight G len L u := by
  unfold expWeight
  have h1 : expKernel G len L u u ≤ ∑ x : V, expKernel G len L u x :=
    Finset.single_le_sum (fun x _ ↦ expKernel_nonneg G len L u x) (Finset.mem_univ u)
  rwa [expKernel_self] at h1

private lemma expWeight_le_card [Fintype V] {G : SimpleGraph V} {len : Sym2 V → ℝ}
    {L : ℝ} (hL : 0 < L) (hn : 2 ≤ Fintype.card V) (u : V) :
    expWeight G len L u ≤ (Fintype.card V : ℝ) := by
  unfold expWeight
  calc ∑ x : V, expKernel G len L u x
      ≤ ∑ _x : V, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ expKernel_le_one hL hn u x
    _ = (Fintype.card V : ℝ) := by simp

private lemma expProb_nonneg [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (L : ℝ) (u x : V) : 0 ≤ expProb G len L u x :=
  div_nonneg (expKernel_nonneg G len L u x) (by linarith [one_le_expWeight G len L u])

private lemma sum_expProb [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (L : ℝ) (u : V) : ∑ x : V, expProb G len L u x = 1 := by
  unfold expProb
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  have hpos : 0 < expWeight G len L u := by linarith [one_le_expWeight G len L u]
  exact div_self hpos.ne'

private lemma expKernel_ratio_of_wdist_le [Fintype V] {G : SimpleGraph V} {len : Sym2 V → ℝ}
    (hlen : ∀ e ∈ G.edgeSet, 0 ≤ len e) {L h : ℝ} (hL : 0 < L) (hh : 0 ≤ h)
    (hn : 2 ≤ Fintype.card V) {u v : V} (huv : wdist G len u v ≤ ENNReal.ofReal h) (x : V) :
    (Fintype.card V : ℝ) ^ (-h / L) * expKernel G len L u x ≤ expKernel G len L v x := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  unfold expKernel
  by_cases hux : wdist G len u x < ⊤
  · have hvu : wdist G len v u ≤ ENNReal.ofReal h := by rwa [wdist_comm]
    have hvx_le : wdist G len v x ≤ ENNReal.ofReal h + wdist G len u x :=
      (wdist_triangle hlen v u x).trans (add_le_add_left hvu _)
    have hvx_lt : wdist G len v x < ⊤ :=
      lt_of_le_of_lt hvx_le (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hux⟩)
    simp only [hux, hvx_lt, ↓reduceIte]
    rw [← Real.rpow_add hn_pos]
    refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
    have htoReal : (wdist G len v x).toReal ≤ h + (wdist G len u x).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hux.ne⟩)
        hvx_le
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hux.ne, ENNReal.toReal_ofReal hh] at h1
      exact h1
    have hdiv : -(h + (wdist G len u x).toReal) / L ≤ -(wdist G len v x).toReal / L :=
      div_le_div_of_nonneg_right (by linarith) hL.le
    have hsimp : -h / L + -(wdist G len u x).toReal / L =
        -(h + (wdist G len u x).toReal) / L := by ring
    linarith
  · simp only [hux, ↓reduceIte, mul_zero]
    split_ifs
    · exact Real.rpow_nonneg hn_pos.le _
    · exact le_rfl

private lemma expProb_ratio_of_wdist_le [Fintype V] {G : SimpleGraph V} {len : Sym2 V → ℝ}
    (hlen : ∀ e ∈ G.edgeSet, 0 ≤ len e) {L h : ℝ} (hL : 0 < L) (hh : 0 ≤ h)
    (hn : 2 ≤ Fintype.card V) {u v : V} (huv : wdist G len u v ≤ ENNReal.ofReal h) (x : V) :
    (Fintype.card V : ℝ) ^ (-(2 * h) / L) * expProb G len L u x ≤ expProb G len L v x := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hK : (Fintype.card V : ℝ) ^ (-h / L) * expKernel G len L u x ≤ expKernel G len L v x :=
    expKernel_ratio_of_wdist_le hlen hL hh hn huv x
  have hW_rev : (Fintype.card V : ℝ) ^ (-h / L) * expWeight G len L v ≤ expWeight G len L u := by
    unfold expWeight
    rw [Finset.mul_sum]
    have hvu : wdist G len v u ≤ ENNReal.ofReal h := by rwa [wdist_comm]
    exact Finset.sum_le_sum fun y _ ↦ expKernel_ratio_of_wdist_le hlen hL hh hn hvu y
  have hWu_pos : 0 < expWeight G len L u := by linarith [one_le_expWeight G len L u]
  have hWv_pos : 0 < expWeight G len L v := by linarith [one_le_expWeight G len L v]
  have hpow_pos : 0 < (Fintype.card V : ℝ) ^ (-h / L) := Real.rpow_pos_of_pos hn_pos _
  have hW_le : expWeight G len L v ≤ (Fintype.card V : ℝ) ^ (h / L) * expWeight G len L u := by
    have hmul := mul_le_mul_of_nonneg_left hW_rev (Real.rpow_pos_of_pos hn_pos (h / L)).le
    have hcancel : (Fintype.card V : ℝ) ^ (h / L) * ((Fintype.card V : ℝ) ^ (-h / L) *
        expWeight G len L v) = expWeight G len L v := by
      rw [← mul_assoc, ← Real.rpow_add hn_pos]
      have : h / L + -h / L = 0 := by ring
      rw [this, Real.rpow_zero, one_mul]
    linarith
  unfold expProb
  have h1 : (Fintype.card V : ℝ) ^ (-h / L) * expKernel G len L u x /
      ((Fintype.card V : ℝ) ^ (h / L) * expWeight G len L u) ≤
      expKernel G len L v x / expWeight G len L v := by
    calc (Fintype.card V : ℝ) ^ (-h / L) * expKernel G len L u x /
            ((Fintype.card V : ℝ) ^ (h / L) * expWeight G len L u)
        ≤ expKernel G len L v x / ((Fintype.card V : ℝ) ^ (h / L) * expWeight G len L u) :=
          div_le_div_of_nonneg_right hK (by positivity)
      _ ≤ expKernel G len L v x / expWeight G len L v :=
          div_le_div_of_nonneg_left (expKernel_nonneg G len L v x) hWv_pos hW_le
  have h2 : (Fintype.card V : ℝ) ^ (-(2 * h) / L) *
      (expKernel G len L u x / expWeight G len L u) =
      (Fintype.card V : ℝ) ^ (-h / L) * expKernel G len L u x /
        ((Fintype.card V : ℝ) ^ (h / L) * expWeight G len L u) := by
    have hrpow : (Fintype.card V : ℝ) ^ (-(2 * h) / L) =
        (Fintype.card V : ℝ) ^ (-h / L) / (Fintype.card V : ℝ) ^ (h / L) := by
      rw [← Real.rpow_sub hn_pos]
      congr 1; ring
    rw [hrpow]; ring
  linarith

/-- Untruncated vertex-based analogue of Claim 1 (`main.tex:420-422`): for `wdist u v ≤ h`,
`s ≥ 100`, `L = hs / 16`, `R = hs / 4`, the overlap of `expProb u` and `expProb v` inside
`B(u, R) ∩ B(v, R)` is at least `(3 / 4) * n ^ (-32 / s)`. -/
theorem claim1_expProb_overlap [Fintype V] {G : SimpleGraph V} {len : Sym2 V → ℝ}
    (hlen : ∀ e ∈ G.edgeSet, 0 ≤ len e) (hn : 2 ≤ Fintype.card V)
    {h s : ℕ} (hh : 1 ≤ h) (hs : 100 ≤ s) {u v : V}
    (huv : wdist G len u v ≤ ENNReal.ofReal (h : ℝ)) :
    let L : ℝ := ((h * s : ℕ) : ℝ) / 16
    let R : ℝ := ((h * s : ℕ) : ℝ) / 4
    (3 / 4 : ℝ) * (Fintype.card V : ℝ) ^ (-(32 : ℝ) / (s : ℝ)) ≤
      ∑ x : V, if wdist G len u x ≤ ENNReal.ofReal R ∧ wdist G len v x ≤ ENNReal.ofReal R then
        min (expProb G len L u x) (expProb G len L v x) else 0 := by
  classical
  intro L R
  have hn_real : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hs_ge : (100 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hhs_pos : (0 : ℝ) < ((h * s : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos (by omega) (by omega))
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hratio_exp : -(2 * (h : ℝ)) / L = -(32 : ℝ) / (s : ℝ) := by
    dsimp [L]
    push_cast
    field_simp [hh_pos.ne', (by linarith : (s : ℝ) ≠ 0)]
    ring
  -- Step 1: Bound mass outside B(u, R - h) by 1 / 4.
  have hout_le : (∑ x : V, if ENNReal.ofReal (R - (h : ℝ)) < wdist G len u x then
      expProb G len L u x else 0) ≤ 1 / 4 := by
    have hterm : ∀ x : V,
        (if ENNReal.ofReal (R - (h : ℝ)) < wdist G len u x then expProb G len L u x else 0) ≤
        1 / ((Fintype.card V : ℝ) ^ 3) := by
      intro x
      split_ifs with hfar
      · have hK_le : expKernel G len L u x ≤ 1 / ((Fintype.card V : ℝ) ^ 3) := by
          unfold expKernel
          split_ifs with hfin
          · have hgt : R - (h : ℝ) < (wdist G len u x).toReal := by
              have hRh_nn : 0 ≤ R - (h : ℝ) := by
                dsimp [R]; push_cast; nlinarith
              have := (ENNReal.ofReal_lt_iff_lt_toReal hRh_nn hfin.ne).mp hfar
              exact this
            have h3L : 3 * L ≤ R - (h : ℝ) := by
              dsimp [L, R]; push_cast; nlinarith
            have hexp : -(wdist G len u x).toReal / L ≤ -3 := by
              rw [div_le_iff₀ hL_pos]; linarith
            calc (Fintype.card V : ℝ) ^ (-(wdist G len u x).toReal / L)
                ≤ (Fintype.card V : ℝ) ^ (-3 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
              _ = 1 / ((Fintype.card V : ℝ) ^ 3) := by
                  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
                    Real.rpow_natCast, one_div]
          · positivity
        unfold expProb
        calc expKernel G len L u x / expWeight G len L u
            ≤ expKernel G len L u x / 1 :=
              div_le_div_of_nonneg_left (expKernel_nonneg G len L u x) zero_lt_one
                (one_le_expWeight G len L u)
          _ = expKernel G len L u x := div_one _
          _ ≤ 1 / ((Fintype.card V : ℝ) ^ 3) := hK_le
      · positivity
    calc ∑ x : V, (if ENNReal.ofReal (R - (h : ℝ)) < wdist G len u x then
            expProb G len L u x else 0)
        ≤ ∑ _x : V, (1 / ((Fintype.card V : ℝ) ^ 3)) := Finset.sum_le_sum fun x _ ↦ hterm x
      _ = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) ^ 3) := by
          simp [div_eq_mul_inv]
      _ = 1 / ((Fintype.card V : ℝ) ^ 2) := by
          field_simp [hn_pos.ne']
      _ ≤ 1 / 4 := by
          have : (4 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by nlinarith
          exact one_div_le_one_div_of_le (by norm_num) this
  -- Step 2: Mass inside B(u, R - h) is at least 3 / 4, and B(u, R - h) ⊆ B(u, R) ∩ B(v, R).
  have hin_ge : (3 / 4 : ℝ) ≤
      ∑ x : V, if wdist G len u x ≤ ENNReal.ofReal R ∧ wdist G len v x ≤ ENNReal.ofReal R then
        expProb G len L u x else 0 := by
    have hsplit : (∑ x : V, if wdist G len u x ≤ ENNReal.ofReal (R - (h : ℝ)) then
          expProb G len L u x else 0) +
        (∑ x : V, if ENNReal.ofReal (R - (h : ℝ)) < wdist G len u x then
          expProb G len L u x else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← sum_expProb G len L u]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h1 : wdist G len u x ≤ ENNReal.ofReal (R - (h : ℝ))
      · have h2 : ¬ ENNReal.ofReal (R - (h : ℝ)) < wdist G len u x := not_lt.mpr h1
        simp [h1, h2]
      · have h2 : ENNReal.ofReal (R - (h : ℝ)) < wdist G len u x := lt_of_not_ge h1
        simp [h1, h2]
    have hge1 : (3 / 4 : ℝ) ≤
        ∑ x : V, if wdist G len u x ≤ ENNReal.ofReal (R - (h : ℝ)) then
          expProb G len L u x else 0 := by linarith
    refine hge1.trans (Finset.sum_le_sum fun x _ ↦ ?_)
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      have hRh_nn : 0 ≤ R - (h : ℝ) := by dsimp [R]; push_cast; nlinarith
      have huxR : wdist G len u x ≤ ENNReal.ofReal R :=
        h1.trans (ENNReal.ofReal_le_ofReal (by linarith))
      have hvxR : wdist G len v x ≤ ENNReal.ofReal R := by
        have hvu : wdist G len v u ≤ ENNReal.ofReal (h : ℝ) := by rwa [wdist_comm]
        calc wdist G len v x ≤ wdist G len v u + wdist G len u x := wdist_triangle hlen v u x
          _ ≤ ENNReal.ofReal (h : ℝ) + ENNReal.ofReal (R - (h : ℝ)) := add_le_add hvu h1
          _ = ENNReal.ofReal ((h : ℝ) + (R - (h : ℝ))) := (ENNReal.ofReal_add hh_pos.le hRh_nn).symm
          _ = ENNReal.ofReal R := by ring_nf
      exact ⟨huxR, hvxR⟩
    · exact expProb_nonneg G len L u x
    · exact le_rfl
  -- Step 3: On every x, min(p(u, x), p(v, x)) ≥ n ^ (-32 / s) * p(u, x).
  have hmul_le : (Fintype.card V : ℝ) ^ (-(32 : ℝ) / (s : ℝ)) * (3 / 4 : ℝ) ≤
      (Fintype.card V : ℝ) ^ (-(32 : ℝ) / (s : ℝ)) *
        ∑ x : V, if wdist G len u x ≤ ENNReal.ofReal R ∧ wdist G len v x ≤ ENNReal.ofReal R then
          expProb G len L u x else 0 :=
    mul_le_mul_of_nonneg_left hin_ge (Real.rpow_nonneg hn_pos.le _)
  calc (3 / 4 : ℝ) * (Fintype.card V : ℝ) ^ (-(32 : ℝ) / (s : ℝ))
      = (Fintype.card V : ℝ) ^ (-(32 : ℝ) / (s : ℝ)) * (3 / 4 : ℝ) := by ring
    _ ≤ _ := hmul_le
    _ = ∑ x : V, (Fintype.card V : ℝ) ^ (-(32 : ℝ) / (s : ℝ)) *
          (if wdist G len u x ≤ ENNReal.ofReal R ∧ wdist G len v x ≤ ENNReal.ofReal R then
            expProb G len L u x else 0) := Finset.mul_sum _ _ _
    _ ≤ ∑ x : V, if wdist G len u x ≤ ENNReal.ofReal R ∧ wdist G len v x ≤ ENNReal.ofReal R then
          min (expProb G len L u x) (expProb G len L v x) else 0 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        split_ifs
        · refine le_min ?_ ?_
          · have hpow_le : (Fintype.card V : ℝ) ^ (-(32 : ℝ) / (s : ℝ)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
                (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
            exact mul_le_of_le_one_left (expProb_nonneg G len L u x) hpow_le
          · rw [← hratio_exp]
            exact expProb_ratio_of_wdist_le hlen hL_pos hh_pos.le hn huv x
        · simp

/-- Untruncated vertex-based analogue of Claim 2 (`main.tex:438-450`):
for any `cap`-bounded `h`-length demand `D` and `(h * s)`-length cut `C`,
`(3 / 8) * n ^ (-32 / s) * sepDemand` is bounded by the `cap`-weighted sum of `expProb` mass
inside `B_G(u, hs / 4)` that gets `(hs / 2)`-separated by `C`. -/
theorem claim2_sparse_wrt_exp [Fintype V] {G : SimpleGraph V} {len : Sym2 V → ℝ}
    (hlen : ∀ e ∈ G.edgeSet, 0 ≤ len e) (hn : 2 ≤ Fintype.card V)
    {cap : V → ℝ} {h s : ℕ} (hh : 1 ≤ h) (hs : 100 ≤ s)
    (C : MovingCut G (h * s)) {D : Demand V}
    (hcap : D.IsCapBounded cap) (hDlen : D.IsHLength G len (h : ℝ)) :
    let L : ℝ := ((h * s : ℕ) : ℝ) / 16
    let R : ℝ := ((h * s : ℕ) : ℝ) / 4
    let half : ℝ := ((h * s : ℕ) : ℝ) / 2
    (3 / 8 : ℝ) * (Fintype.card V : ℝ) ^ (-(32 : ℝ) / (s : ℝ)) *
        sepDemand G len (h * s) C D ≤
      ∑ u : V, cap u * ∑ x : V,
        if wdist G len u x ≤ ENNReal.ofReal R ∧
            ENNReal.ofReal half < cutDist G len (h * s) C u x then
          expProb G len L u x else 0 := by
  classical
  intro L R half
  have hhs_nn : (0 : ℝ) ≤ ((h * s : ℕ) : ℝ) := Nat.cast_nonneg _
  have hhalf_nn : 0 ≤ half := by dsimp [half]; linarith
  -- Step 1: For any separated pair (u, v) with D(u, v) > 0, every x in B(u, R) ∩ B(v, R)
  -- is half-separated from either u or v.
  have hpair : ∀ u v : V,
      (if ENNReal.ofReal ((h * s : ℕ) : ℝ) < cutDist G len (h * s) C u v then
        (3 / 4 : ℝ) * (Fintype.card V : ℝ) ^ (-(32 : ℝ) / (s : ℝ)) * D.val u v else 0) ≤
      D.val u v * (∑ x : V,
        if wdist G len u x ≤ ENNReal.ofReal R ∧
            ENNReal.ofReal half < cutDist G len (h * s) C u x then
          expProb G len L u x else 0) +
      D.val u v * (∑ x : V,
        if wdist G len v x ≤ ENNReal.ofReal R ∧
            ENNReal.ofReal half < cutDist G len (h * s) C v x then
          expProb G len L v x else 0) := by
    intro u v
    split_ifs with hsep
    · rcases lt_or_eq_of_le (D.nonneg u v) with hDpos | hD0
      · have huv : wdist G len u v ≤ ENNReal.ofReal (h : ℝ) :=
          (Demand.isHLength_iff.mp hDlen) u v hDpos
        have hov := claim1_expProb_overlap hlen hn hh hs huv
        have hstep : (∑ x : V, if wdist G len u x ≤ ENNReal.ofReal R ∧
              wdist G len v x ≤ ENNReal.ofReal R then
              min (expProb G len L u x) (expProb G len L v x) else 0) ≤
            (∑ x : V, if wdist G len u x ≤ ENNReal.ofReal R ∧
                ENNReal.ofReal half < cutDist G len (h * s) C u x then
              expProb G len L u x else 0) +
            (∑ x : V, if wdist G len v x ≤ ENNReal.ofReal R ∧
                ENNReal.ofReal half < cutDist G len (h * s) C v x then
              expProb G len L v x else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hB : wdist G len u x ≤ ENNReal.ofReal R ∧ wdist G len v x ≤ ENNReal.ofReal R
          · have hL_ite : (if wdist G len u x ≤ ENNReal.ofReal R ∧
                wdist G len v x ≤ ENNReal.ofReal R then
                min (expProb G len L u x) (expProb G len L v x) else 0) =
                min (expProb G len L u x) (expProb G len L v x) := by
              simp [hB.1, hB.2]
            rw [hL_ite]
            have hor : ENNReal.ofReal half < cutDist G len (h * s) C u x ∨
                ENNReal.ofReal half < cutDist G len (h * s) C v x := by
              by_contra hnot
              push Not at hnot
              have htri : cutDist G len (h * s) C u v ≤
                  cutDist G len (h * s) C u x + cutDist G len (h * s) C x v :=
                cutDist_triangle hlen C u x v
              rw [cutDist_comm len C x v] at htri
              have hle : cutDist G len (h * s) C u v ≤ ENNReal.ofReal ((h * s : ℕ) : ℝ) := by
                calc cutDist G len (h * s) C u v
                    ≤ ENNReal.ofReal half + ENNReal.ofReal half :=
                      htri.trans (add_le_add hnot.1 hnot.2)
                  _ = ENNReal.ofReal (half + half) := (ENNReal.ofReal_add hhalf_nn hhalf_nn).symm
                  _ = ENNReal.ofReal ((h * s : ℕ) : ℝ) := by dsimp [half]; ring_nf
              exact not_lt.mpr hle hsep
            rcases hor with hu | hv
            · have h1 : min (expProb G len L u x) (expProb G len L v x) ≤ expProb G len L u x :=
                min_le_left _ _
              have h2 : 0 ≤ if wdist G len v x ≤ ENNReal.ofReal R ∧
                  ENNReal.ofReal half < cutDist G len (h * s) C v x then
                expProb G len L v x else 0 := by
                split_ifs
                · exact expProb_nonneg G len L v x
                · exact le_rfl
              have hite : (if wdist G len u x ≤ ENNReal.ofReal R ∧
                  ENNReal.ofReal half < cutDist G len (h * s) C u x then
                expProb G len L u x else 0) = expProb G len L u x := by
                simp [hB.1, hu]
              linarith
            · have h1 : min (expProb G len L u x) (expProb G len L v x) ≤ expProb G len L v x :=
                min_le_right _ _
              have h2 : 0 ≤ if wdist G len u x ≤ ENNReal.ofReal R ∧
                  ENNReal.ofReal half < cutDist G len (h * s) C u x then
                expProb G len L u x else 0 := by
                split_ifs
                · exact expProb_nonneg G len L u x
                · exact le_rfl
              have hite : (if wdist G len v x ≤ ENNReal.ofReal R ∧
                  ENNReal.ofReal half < cutDist G len (h * s) C v x then
                expProb G len L v x else 0) = expProb G len L v x := by
                simp [hB.2, hv]
              linarith
          · have hL_ite : (if wdist G len u x ≤ ENNReal.ofReal R ∧
                wdist G len v x ≤ ENNReal.ofReal R then
                min (expProb G len L u x) (expProb G len L v x) else 0) = 0 := by
              simp [hB]
            rw [hL_ite]
            exact add_nonneg
              (by split_ifs <;> [exact expProb_nonneg G len L u x; exact le_rfl])
              (by split_ifs <;> [exact expProb_nonneg G len L v x; exact le_rfl])
        have hcomb := hov.trans hstep
        have hmul := mul_le_mul_of_nonneg_left hcomb hDpos.le
        linarith
      · rw [← hD0]; simp
    · exact add_nonneg
        (mul_nonneg (D.nonneg u v) (Finset.sum_nonneg fun x _ ↦
          by split_ifs <;> [exact expProb_nonneg G len L u x; exact le_rfl]))
        (mul_nonneg (D.nonneg u v) (Finset.sum_nonneg fun x _ ↦
          by split_ifs <;> [exact expProb_nonneg G len L v x; exact le_rfl]))
  -- Step 2: Sum over all (u, v) and apply D.IsCapBounded cap.
  let g : V → ℝ := fun u ↦ ∑ x : V,
    if wdist G len u x ≤ ENNReal.ofReal R ∧ ENNReal.ofReal half < cutDist G len (h * s) C u x then
      expProb G len L u x else 0
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦ Finset.sum_nonneg fun x _ ↦
    by split_ifs <;> [exact expProb_nonneg G len L u x; exact le_rfl]
  have hsum : (3 / 4 : ℝ) * (Fintype.card V : ℝ) ^ (-(32 : ℝ) / (s : ℝ)) *
      sepDemand G len (h * s) C D ≤
      (∑ u : V, D.outLoad u * g u) + (∑ v : V, D.inLoad v * g v) := by
    rw [sepDemand_eq_sum]
    have hL : (3 / 4 : ℝ) * (Fintype.card V : ℝ) ^ (-(32 : ℝ) / (s : ℝ)) *
        (∑ u : V, ∑ v : V,
          if ENNReal.ofReal ((h * s : ℕ) : ℝ) < cutDist G len (h * s) C u v then
            D.val u v else 0) =
        ∑ u : V, ∑ v : V,
          if ENNReal.ofReal ((h * s : ℕ) : ℝ) < cutDist G len (h * s) C u v then
            (3 / 4 : ℝ) * (Fintype.card V : ℝ) ^ (-(32 : ℝ) / (s : ℝ)) * D.val u v else 0 := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        split_ifs <;> ring
    rw [hL]
    calc ∑ u : V, ∑ v : V, _
        ≤ ∑ u : V, ∑ v : V, (D.val u v * g u + D.val u v * g v) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpair u v
      _ = (∑ u : V, ∑ v : V, D.val u v * g u) + (∑ u : V, ∑ v : V, D.val u v * g v) := by
          simp only [Finset.sum_add_distrib]
      _ = (∑ u : V, D.outLoad u * g u) + (∑ v : V, D.inLoad v * g v) := by
          congr 1
          · refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.sum_mul, Demand.outLoad_eq_sum]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← Finset.sum_mul, Demand.inLoad_eq_sum]
  have hcap_bound : (∑ u : V, D.outLoad u * g u) + (∑ v : V, D.inLoad v * g v) ≤
      2 * ∑ u : V, cap u * g u := by
    have h1 : ∑ u : V, D.outLoad u * g u ≤ ∑ u : V, cap u * g u :=
      Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_right (Demand.isCapBounded_iff.mp hcap u).2 (hg_nn u)
    have h2 : ∑ v : V, D.inLoad v * g v ≤ ∑ v : V, cap v * g v :=
      Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_right (Demand.isCapBounded_iff.mp hcap v).1 (hg_nn v)
    linarith
  linarith

/-! ### 2. Repaired Theorem 3 (`main.tex:404-409`): Linked Expander Decomposition -/

private lemma expKernel_anti_graph [Fintype V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {len : Sym2 V → ℝ} {L : ℝ} (hL : 0 < L) (hn : 2 ≤ Fintype.card V) (u x : V) :
    expKernel G₁ len L u x ≤ expKernel G₂ len L u x := by
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hd : wdist G₂ len u x ≤ wdist G₁ len u x := wdist_anti_graph hle len u x
  unfold expKernel
  split_ifs with h1 h2
  · refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
    have ht : (wdist G₂ len u x).toReal ≤ (wdist G₁ len u x).toReal :=
      ENNReal.toReal_mono h1.ne hd
    exact div_le_div_of_nonneg_right (by linarith) hL.le
  · exact absurd (lt_of_le_of_lt hd h1) h2
  · exact Real.rpow_nonneg (by linarith) _
  · exact le_rfl

/-- **Repaired Theorem 3 (`main.tex:404-409`)**:
for every finite graph `(G, len)` on `n ≥ 2` vertices with nonnegative edge lengths, `h ≥ 1`,
`s ≥ 100`, `φ > 0`, and `0 ≤ ℓ ≤ 1 / (64 * h * s * n ^ (32 / s) * φ * log n)`, there exists a
pure `ℓ`-linked `(h, s)`-length `φ`-expander decomposition with cut slack
`32 * h * s * n ^ (32 / s) * log n`. -/
theorem exists_linked_expander_decomposition [Fintype V]
    (G : SimpleGraph V) {len : Sym2 V → ℝ} (hlen : ∀ e ∈ G.edgeSet, 0 ≤ len e)
    (hn : 2 ≤ Fintype.card V) {h s : ℕ} (hh : 1 ≤ h) (hs : 100 ≤ s)
    {φ ℓ : ℝ} (hφ : 0 < φ) (hℓ_nn : 0 ≤ ℓ)
    (hℓ_le : ℓ ≤ 1 / (64 * ((h * s : ℕ) : ℝ) *
      (Fintype.card V : ℝ) ^ ((32 : ℝ) / (s : ℝ)) * φ * Real.log (Fintype.card V))) :
    ∃ C : MovingCut G (h * s),
      IsPureLinkedExpanderDecomp G len h s φ ℓ
        (32 * ((h * s : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ ((32 : ℝ) / (s : ℝ)) *
          Real.log (Fintype.card V)) C := by
  classical
  set n : ℕ := Fintype.card V
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hhs_nat : 1 ≤ h * s := Nat.mul_pos (by omega) (by omega)
  have hhs_pos : (0 : ℝ) < ((h * s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h * s)
  set L : ℝ := ((h * s : ℕ) : ℝ) / 16
  set R : ℝ := ((h * s : ℕ) : ℝ) / 4
  set half : ℝ := ((h * s : ℕ) : ℝ) / 2
  have hL_pos : 0 < L := by dsimp [L]; positivity
  set P : ℝ := (n : ℝ) ^ ((32 : ℝ) / (s : ℝ))
  have hP_pos : 0 < P := Real.rpow_pos_of_pos hn_pos _
  have hP_inv : (n : ℝ) ^ (-(32 : ℝ) / (s : ℝ)) = 1 / P := by
    dsimp [P]
    rw [show -(32 : ℝ) / (s : ℝ) = -((32 : ℝ) / (s : ℝ)) by ring, Real.rpow_neg hn_pos.le, one_div]
  -- Helper: sum of degrees of an edge subset S equals 2 * S.card.
  have hsum_deg_finset : ∀ S : Finset (Sym2 V), (S : Set (Sym2 V)) ⊆ G.edgeSet →
      (∑ u : V, ∑ e ∈ S, if u ∈ e then (1 : ℝ) else 0) = 2 * (S.card : ℝ) := by
    intro S hS
    rw [Finset.sum_comm]
    have h2 : ∀ e ∈ S, (∑ u : V, if u ∈ e then (1 : ℝ) else 0) = 2 := by
      intro e he
      have heG : e ∈ G.edgeSet := hS he
      induction e using Sym2.ind with
      | _ a b =>
        have hne : a ≠ b := G.ne_of_adj heG
        have hfilt : (Finset.univ.filter fun u : V ↦ u ∈ s(a, b)) = {a, b} := by
          ext u
          simp [Sym2.mem_iff]
        rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
        norm_num
    calc ∑ e ∈ S, ∑ u : V, (if u ∈ e then (1 : ℝ) else 0)
        = ∑ _e ∈ S, (2 : ℝ) := Finset.sum_congr rfl h2
      _ = 2 * (S.card : ℝ) := by simp [mul_comm]
  -- Potential function Ψ(S) for a deleted edge finset S ⊆ G.edgeFinset.
  let capOf : Finset (Sym2 V) → V → ℝ := fun S u ↦
    (((G.deleteEdges (S : Set (Sym2 V))).neighborSet u).ncard : ℝ) +
      ℓ * (∑ e ∈ S, if u ∈ e then (1 : ℝ) else 0)
  let Ψ : Finset (Sym2 V) → ℝ := fun S ↦
    (∑ u : V, capOf S u * Real.log (expWeight (G.deleteEdges (S : Set (Sym2 V))) len L u)) +
      (1 / (16 * ((h * s : ℕ) : ℝ) * P * φ)) * (S.card : ℝ)
  -- Strong induction on remaining edges k = G.edgeFinset.card - S.card.
  have hind : ∀ k : ℕ, ∀ S : Finset (Sym2 V), S ⊆ G.edgeFinset →
      G.edgeFinset.card - S.card ≤ k →
      ∃ S' : Finset (Sym2 V), S' ⊆ G.edgeFinset ∧ Ψ S' ≤ Ψ S ∧
        IsCapLengthExpander (G.deleteEdges (S' : Set (Sym2 V))) len (capOf S') h s φ := by
    intro k
    induction k with
    | zero =>
      intro S hS hk
      have hSeq : S = G.edgeFinset :=
        Finset.eq_of_subset_of_card_le hS (by omega)
      refine ⟨S, hS, le_rfl, ?_⟩
      rw [isCapLengthExpander_iff_mul]
      intro C D _ hDlen
      have hsep0 : sepDemand (G.deleteEdges (S : Set (Sym2 V))) len (h * s) C D = 0 := by
        rw [sepDemand_eq_sum]
        refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
        split_ifs with hsep
        · rcases lt_or_eq_of_le (D.nonneg u v) with hDpos | hD0
          · exfalso
            have hdist := (Demand.isHLength_iff.mp hDlen) u v hDpos
            have hreach : (G.deleteEdges (S : Set (Sym2 V))).Reachable u v :=
              (wdist_lt_top_iff_reachable len).mp (lt_of_le_of_lt hdist ENNReal.ofReal_lt_top)
            have huv_eq : u = v := by
              obtain ⟨p⟩ := hreach
              cases p with
              | nil => rfl
              | cons hadj _ =>
                have hm : s(u, _) ∈ (G.deleteEdges (S : Set (Sym2 V))).edgeSet := hadj
                rw [SimpleGraph.edgeSet_deleteEdges, hSeq] at hm
                exact absurd (G.mem_edgeFinset.mpr hm.1) hm.2
            subst huv_eq
            rw [cutDist_self] at hsep
            exact not_lt_of_ge bot_le hsep
          · exact hD0.symm
        · rfl
      rw [hsep0, mul_zero]
      exact C.size_nonneg
    | succ k ih =>
      intro S hS hk
      by_cases hexp :
          IsCapLengthExpander (G.deleteEdges (S : Set (Sym2 V))) len (capOf S) h s φ
      · exact ⟨S, hS, le_rfl, hexp⟩
      · -- Not an expander: extract sparse cut C and witnessing demand D.
        let GS := G.deleteEdges (S : Set (Sym2 V))
        have hlenS : ∀ e ∈ GS.edgeSet, 0 ≤ len e := fun e he ↦
          hlen e ((SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _)) he)
        rw [isCapLengthExpander_iff_mul] at hexp
        push Not at hexp
        obtain ⟨C, D, hcapD, hDlen, hlt⟩ := hexp
        have hsep_pos : 0 < sepDemand GS len (h * s) C D := by
          by_contra hle
          push Not at hle
          have h0 : sepDemand GS len (h * s) C D = 0 :=
            le_antisymm hle (sepDemand_nonneg _ _ _ _ _)
          rw [h0, mul_zero] at hlt
          linarith [C.size_nonneg]
        -- Newly cut edges ΔS = support(C) ⊆ GS.edgeFinset.
        let ΔS : Finset (Sym2 V) := GS.edgeFinset.filter fun e ↦ C.steps e ≠ 0
        have hΔS_sub_GS : ΔS ⊆ GS.edgeFinset := Finset.filter_subset _ _
        have hΔS_disj : Disjoint S ΔS := by
          rw [Finset.disjoint_left]
          intro e heS heΔ
          have heGS : e ∈ GS.edgeSet := GS.mem_edgeFinset.mp (hΔS_sub_GS heΔ)
          rw [SimpleGraph.edgeSet_deleteEdges] at heGS
          exact heGS.2 heS
        have hΔS_sub_G : ΔS ⊆ G.edgeFinset := fun e he ↦ by
          have heGS : e ∈ GS.edgeSet := GS.mem_edgeFinset.mp (hΔS_sub_GS he)
          exact G.mem_edgeFinset.mpr
            ((SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _)) heGS)
        have hΔS_ne : ΔS.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hsupp_empty : C.support = ∅ := by
            ext e
            simp only [MovingCut.mem_support_iff, Set.mem_empty_iff_false, iff_false, not_not]
            by_contra hne
            have heGS : e ∈ GS.edgeFinset := GS.mem_edgeFinset.mpr (C.support_subset e hne)
            have heΔ : e ∈ ΔS := Finset.mem_filter.mpr ⟨heGS, hne⟩
            rw [hemp] at heΔ
            exact Finset.notMem_empty _ heΔ
          have hpure0 : C.IsPure := by
            rw [MovingCut.isPure_iff]
            intro e
            left
            by_contra hne
            have : e ∈ C.support := MovingCut.mem_support_iff.mpr hne
            rw [hsupp_empty] at this
            exact this
          have hsep0 : sepDemand GS len (h * s) C D = 0 := by
            rw [sepDemand_eq_sum]
            refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
            split_ifs with hsep
            · rcases lt_or_eq_of_le (D.nonneg u v) with hDpos | hD0
              · exfalso
                rw [cutDist_of_isPure len hpure0, hsupp_empty,
                  SimpleGraph.deleteEdges_empty] at hsep
                have hdist := (Demand.isHLength_iff.mp hDlen) u v hDpos
                have hle : wdist GS len u v ≤ ENNReal.ofReal ((h * s : ℕ) : ℝ) :=
                  hdist.trans (ENNReal.ofReal_le_ofReal (by
                    exact_mod_cast Nat.le_mul_of_pos_right h (by omega : 0 < s)))
                exact not_lt.mpr hle hsep
              · exact hD0.symm
            · rfl
          linarith
        -- Cardinality bound: ΔS.card ≤ (h * s) * C.size.
        have hΔS_card : (ΔS.card : ℝ) ≤ ((h * s : ℕ) : ℝ) * C.size := by
          rw [MovingCut.size_eq_sum, Finset.mul_sum]
          calc (ΔS.card : ℝ) = ∑ _e ∈ ΔS, (1 : ℝ) := by simp
            _ ≤ ∑ e ∈ ΔS, ((h * s : ℕ) : ℝ) * C.val e := by
                refine Finset.sum_le_sum fun e he ↦ ?_
                have hne : C.steps e ≠ 0 := (Finset.mem_filter.mp he).2
                rw [MovingCut.val_eq, mul_div_cancel₀ _ hhs_pos.ne']
                exact_mod_cast (by omega : 1 ≤ C.steps e)
            _ ≤ ∑ e ∈ GS.edgeFinset, ((h * s : ℕ) : ℝ) * C.val e :=
                Finset.sum_le_sum_of_subset_of_nonneg hΔS_sub_GS fun e _ _ ↦
                  mul_nonneg hhs_pos.le (C.val_nonneg e)
        -- Next state S₁ = S ∪ ΔS with GS₁ = G.deleteEdges S₁ = GS.deleteEdges C.support.
        let S₁ : Finset (Sym2 V) := S ∪ ΔS
        have hS₁_sub : S₁ ⊆ G.edgeFinset := Finset.union_subset hS hΔS_sub_G
        have hS₁_card : S₁.card = S.card + ΔS.card := Finset.card_union_of_disjoint hΔS_disj
        have hGS₁_eq : G.deleteEdges (S₁ : Set (Sym2 V)) = GS.deleteEdges C.support := by
          ext u v
          simp only [GS, S₁, SimpleGraph.deleteEdges_adj, Finset.coe_union, Set.mem_union,
            Finset.mem_coe, not_or, MovingCut.mem_support_iff]
          constructor
          · rintro ⟨hadj, hnotS, hnotΔ⟩
            refine ⟨⟨hadj, hnotS⟩, ?_⟩
            intro hne
            have heGS : s(u, v) ∈ GS.edgeFinset :=
              GS.mem_edgeFinset.mpr (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnotS⟩)
            exact hnotΔ (Finset.mem_filter.mpr ⟨heGS, hne⟩)
          · rintro ⟨⟨hadj, hnotS⟩, hnotC⟩
            refine ⟨hadj, hnotS, fun hmem ↦ hnotC (Finset.mem_filter.mp hmem).2⟩
        -- Step A: Potential decrease from W → W'.
        have hW_drop : (3 / 16 : ℝ) * ((ΔS.card : ℝ) / (((h * s : ℕ) : ℝ) * P * φ)) ≤
            ∑ u : V, capOf S u *
              (Real.log (expWeight GS len L u) -
               Real.log (expWeight (G.deleteEdges (S₁ : Set (Sym2 V))) len L u)) := by
          have hclm2 := claim2_sparse_wrt_exp hlenS hn hh hs C hcapD hDlen
          have hsep_ge : (ΔS.card : ℝ) / (((h * s : ℕ) : ℝ) * φ) ≤
              sepDemand GS len (h * s) C D := by
            have h1 : (ΔS.card : ℝ) / ((h * s : ℕ) : ℝ) ≤ C.size :=
              (div_le_iff₀' hhs_pos).mpr hΔS_card
            have h2 : (ΔS.card : ℝ) / ((h * s : ℕ) : ℝ) ≤ φ * sepDemand GS len (h * s) C D :=
              h1.trans hlt.le
            have h3 := (div_le_iff₀' hφ).mpr h2
            have h4 : (ΔS.card : ℝ) / ((h * s : ℕ) : ℝ) / φ =
                (ΔS.card : ℝ) / (((h * s : ℕ) : ℝ) * φ) := by rw [div_div]
            linarith
          have hLHS_le : (3 / 8 : ℝ) * ((ΔS.card : ℝ) / (((h * s : ℕ) : ℝ) * P * φ)) ≤
              (3 / 8 : ℝ) * (n : ℝ) ^ (-(32 : ℝ) / (s : ℝ)) * sepDemand GS len (h * s) C D := by
            rw [hP_inv]
            have hmul := mul_le_mul_of_nonneg_left hsep_ge
              (by positivity : 0 ≤ (3 / 8 : ℝ) * (1 / P))
            have hEq : (3 / 8 : ℝ) * (1 / P) * ((ΔS.card : ℝ) / (((h * s : ℕ) : ℝ) * φ)) =
                (3 / 8 : ℝ) * ((ΔS.card : ℝ) / (((h * s : ℕ) : ℝ) * P * φ)) := by
              field_simp [hhs_pos.ne', hP_pos.ne', hφ.ne']
            linarith
          -- Pointwise drop per vertex u.
          have hvertex_drop : ∀ u : V,
              (1 / 2 : ℝ) * (∑ x : V, if wdist GS len u x ≤ ENNReal.ofReal R ∧
                  ENNReal.ofReal half < cutDist GS len (h * s) C u x then
                expProb GS len L u x else 0) ≤
              Real.log (expWeight GS len L u) -
                Real.log (expWeight (G.deleteEdges (S₁ : Set (Sym2 V))) len L u) := by
            intro u
            set W := expWeight GS len L u
            set W' := expWeight (G.deleteEdges (S₁ : Set (Sym2 V))) len L u
            have hW_pos : 0 < W := by linarith [one_le_expWeight GS len L u]
            have hW'_pos : 0 < W' := by
              linarith [one_le_expWeight (G.deleteEdges (S₁ : Set (Sym2 V))) len L u]
            have hlog_ineq : (W - W') / W ≤ Real.log W - Real.log W' := by
              have h1 : Real.log (W' / W) ≤ W' / W - 1 :=
                Real.log_le_sub_one_of_pos (div_pos hW'_pos hW_pos)
              rw [Real.log_div hW'_pos.ne' hW_pos.ne'] at h1
              have h2 : (W - W') / W = 1 - W' / W := by field_simp [hW_pos.ne']
              linarith
            refine le_trans ?_ hlog_ineq
            have hdiff_eq : (W - W') / W =
                ∑ x : V, (expKernel GS len L u x -
                  expKernel (G.deleteEdges (S₁ : Set (Sym2 V))) len L u x) / W := by
              simp_rw [div_eq_mul_inv]
              rw [← Finset.sum_mul, Finset.sum_sub_distrib]
              rfl
            rw [hdiff_eq, Finset.mul_sum]
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have hGS₁_le : G.deleteEdges (S₁ : Set (Sym2 V)) ≤ GS := by
              rw [hGS₁_eq]; exact SimpleGraph.deleteEdges_le C.support
            have hK_mono : expKernel (G.deleteEdges (S₁ : Set (Sym2 V))) len L u x ≤
                expKernel GS len L u x :=
              expKernel_anti_graph hGS₁_le hL_pos hn u x
            split_ifs with hgood
            · -- On good x: wdist_GS(u, x) ≤ R and wdist_{GS₁}(u, x) > half = R + 4L.
              have hK'_half : expKernel (G.deleteEdges (S₁ : Set (Sym2 V))) len L u x ≤
                  (1 / 2 : ℝ) * expKernel GS len L u x := by
                have hgt_S₁ : ENNReal.ofReal half <
                    wdist (G.deleteEdges (S₁ : Set (Sym2 V))) len u x := by
                  rw [hGS₁_eq]
                  exact lt_of_lt_of_le hgood.2 (cutDist_le_wdist_deleteEdges C u x)
                have hux_fin : wdist GS len u x < ⊤ :=
                  lt_of_le_of_lt hgood.1 ENNReal.ofReal_lt_top
                unfold expKernel
                simp only [hux_fin, ↓reduceIte]
                split_ifs with hfin'
                · have h1 : (wdist GS len u x).toReal ≤ R := by
                    have hR_nn : 0 ≤ R := by dsimp [R]; positivity
                    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgood.1
                    rwa [ENNReal.toReal_ofReal hR_nn] at this
                  have h2 : half < (wdist (G.deleteEdges (S₁ : Set (Sym2 V))) len u x).toReal := by
                    have hhalf_nn : 0 ≤ half := by dsimp [half]; positivity
                    exact (ENNReal.ofReal_lt_iff_lt_toReal hhalf_nn hfin'.ne).mp hgt_S₁
                  have h4L : 4 * L = half - R := by dsimp [L, R, half]; ring
                  have hgap : 4 * L ≤
                      (wdist (G.deleteEdges (S₁ : Set (Sym2 V))) len u x).toReal -
                        (wdist GS len u x).toReal := by linarith
                  have hexp : -(wdist (G.deleteEdges (S₁ : Set (Sym2 V))) len u x).toReal / L ≤
                      -4 + -(wdist GS len u x).toReal / L := by
                    have hdiv : -(wdist (G.deleteEdges (S₁ : Set (Sym2 V))) len u x).toReal / L -
                        (-(wdist GS len u x).toReal / L) ≤ -4 := by
                      rw [← sub_div, div_le_iff₀ hL_pos]; linarith
                    linarith
                  calc (n : ℝ) ^ (-(wdist (G.deleteEdges (S₁ : Set (Sym2 V))) len u x).toReal / L)
                      ≤ (n : ℝ) ^ (-4 + -(wdist GS len u x).toReal / L) :=
                        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
                    _ = (n : ℝ) ^ (-4 : ℝ) * (n : ℝ) ^ (-(wdist GS len u x).toReal / L) :=
                        Real.rpow_add hn_pos _ _
                    _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(wdist GS len u x).toReal / L) := by
                        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
                        have h4 : (n : ℝ) ^ (-4 : ℝ) = 1 / ((n : ℝ) ^ 4) := by
                          rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
                            Real.rpow_natCast, one_div]
                        rw [h4]
                        have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
                        have hpow4 : (2 : ℝ) ≤ (n : ℝ) ^ 4 := by
                          have : (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 := by ring
                          nlinarith
                        exact one_div_le_one_div_of_le (by norm_num) hpow4
                · positivity
              unfold expProb
              have hnum : (1 / 2 : ℝ) * expKernel GS len L u x ≤
                  expKernel GS len L u x -
                    expKernel (G.deleteEdges (S₁ : Set (Sym2 V))) len L u x := by linarith
              calc (1 / 2 : ℝ) * (expKernel GS len L u x / W)
                  = ((1 / 2 : ℝ) * expKernel GS len L u x) / W := by ring
                _ ≤ (expKernel GS len L u x -
                    expKernel (G.deleteEdges (S₁ : Set (Sym2 V))) len L u x) / W :=
                  div_le_div_of_nonneg_right hnum hW_pos.le
            · rw [mul_zero]
              exact div_nonneg (sub_nonneg.mpr hK_mono) hW_pos.le
          have hcap_nn : ∀ u, 0 ≤ capOf S u := fun u ↦
            add_nonneg (Nat.cast_nonneg _)
              (mul_nonneg hℓ_nn (Finset.sum_nonneg fun e _ ↦ by split_ifs <;> norm_num))
          have hsum_drop : (1 / 2 : ℝ) * (∑ u : V, capOf S u * ∑ x : V,
                if wdist GS len u x ≤ ENNReal.ofReal R ∧
                    ENNReal.ofReal half < cutDist GS len (h * s) C u x then
                  expProb GS len L u x else 0) ≤
              ∑ u : V, capOf S u * (Real.log (expWeight GS len L u) -
                Real.log (expWeight (G.deleteEdges (S₁ : Set (Sym2 V))) len L u)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun u _ ↦ ?_
            have h1 := mul_le_mul_of_nonneg_left (hvertex_drop u) (hcap_nn u)
            linarith
          have hcomb := hLHS_le.trans hclm2
          linarith
        -- Step B: Potential increase from added self-loops is ≤ (1 / 32) * ΔS.card / (hs * P * φ).
        have hloop_inc : (∑ u : V, (capOf S₁ u - capOf S u) *
              Real.log (expWeight (G.deleteEdges (S₁ : Set (Sym2 V))) len L u)) ≤
            (1 / 32 : ℝ) * ((ΔS.card : ℝ) / (((h * s : ℕ) : ℝ) * P * φ)) := by
          have hcap_diff : ∀ u : V, capOf S₁ u - capOf S u ≤
              ℓ * (∑ e ∈ ΔS, if u ∈ e then (1 : ℝ) else 0) := by
            intro u
            dsimp only [capOf]
            have hdeg_le : ((G.deleteEdges (S₁ : Set (Sym2 V))).neighborSet u).ncard ≤
                ((G.deleteEdges (S : Set (Sym2 V))).neighborSet u).ncard := by
              refine Set.ncard_le_ncard ?_ (Set.toFinite _)
              intro w hw
              simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj,
                Finset.mem_coe, S₁, Finset.mem_union, not_or] at hw ⊢
              exact ⟨hw.1, hw.2.1⟩
            have hsum_union : (∑ e ∈ S₁, if u ∈ e then (1 : ℝ) else 0) =
                (∑ e ∈ S, if u ∈ e then (1 : ℝ) else 0) +
                (∑ e ∈ ΔS, if u ∈ e then (1 : ℝ) else 0) :=
              Finset.sum_union hΔS_disj
            rw [hsum_union]
            have hdeg_r : (((G.deleteEdges (S₁ : Set (Sym2 V))).neighborSet u).ncard : ℝ) ≤
                (((G.deleteEdges (S : Set (Sym2 V))).neighborSet u).ncard : ℝ) := by
              exact_mod_cast hdeg_le
            linarith
          have hlog_nn : ∀ u : V,
              0 ≤ Real.log (expWeight (G.deleteEdges (S₁ : Set (Sym2 V))) len L u) := fun u ↦
            Real.log_nonneg (one_le_expWeight _ _ _ u)
          have hlog_le : ∀ u : V,
              Real.log (expWeight (G.deleteEdges (S₁ : Set (Sym2 V))) len L u) ≤
                Real.log (n : ℝ) := fun u ↦
            Real.log_le_log
              (by linarith [one_le_expWeight (G.deleteEdges (S₁ : Set (Sym2 V))) len L u])
              (expWeight_le_card hL_pos hn u)
          calc ∑ u : V, (capOf S₁ u - capOf S u) *
                  Real.log (expWeight (G.deleteEdges (S₁ : Set (Sym2 V))) len L u)
              ≤ ∑ u : V, (ℓ * ∑ e ∈ ΔS, if u ∈ e then (1 : ℝ) else 0) * Real.log (n : ℝ) := by
                refine Finset.sum_le_sum fun u _ ↦ ?_
                have hsum_nn : 0 ≤ ∑ e ∈ ΔS, if u ∈ e then (1 : ℝ) else 0 :=
                  Finset.sum_nonneg fun e _ ↦ by split_ifs <;> norm_num
                have h1 := mul_le_mul_of_nonneg_right (hcap_diff u) (hlog_nn u)
                have h2 := mul_le_mul_of_nonneg_left (hlog_le u) (mul_nonneg hℓ_nn hsum_nn)
                linarith
            _ = ℓ * Real.log (n : ℝ) * (∑ u : V, ∑ e ∈ ΔS, if u ∈ e then (1 : ℝ) else 0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ ↦ by ring
            _ = 2 * ℓ * Real.log (n : ℝ) * (ΔS.card : ℝ) := by
                rw [hsum_deg_finset ΔS (fun e he ↦ G.mem_edgeFinset.mp (hΔS_sub_G he))]; ring
            _ ≤ (1 / 32 : ℝ) * ((ΔS.card : ℝ) / (((h * s : ℕ) : ℝ) * P * φ)) := by
                have hden_pos : 0 < 64 * ((h * s : ℕ) : ℝ) * P * φ * Real.log (n : ℝ) := by
                  positivity
                have h2ℓ : 2 * ℓ * Real.log (n : ℝ) ≤
                    1 / (32 * ((h * s : ℕ) : ℝ) * P * φ) := by
                  have h1 := mul_le_mul_of_nonneg_right hℓ_le
                    (by positivity : 0 ≤ 2 * Real.log (n : ℝ))
                  have hEq : 1 / (64 * ((h * s : ℕ) : ℝ) * P * φ * Real.log (n : ℝ)) *
                      (2 * Real.log (n : ℝ)) = 1 / (32 * ((h * s : ℕ) : ℝ) * P * φ) := by
                    field_simp [hhs_pos.ne', hP_pos.ne', hφ.ne', hlogn_pos.ne']
                    ring
                  linarith
                have hmul := mul_le_mul_of_nonneg_right h2ℓ (Nat.cast_nonneg ΔS.card)
                have hEq2 : 1 / (32 * ((h * s : ℕ) : ℝ) * P * φ) * (ΔS.card : ℝ) =
                    (1 / 32 : ℝ) * ((ΔS.card : ℝ) / (((h * s : ℕ) : ℝ) * P * φ)) := by
                  field_simp [hhs_pos.ne', hP_pos.ne', hφ.ne']
                linarith
        -- Step C: Combine Steps A and B to prove Ψ S₁ ≤ Ψ S, then recurse!
        have hΨ_le : Ψ S₁ ≤ Ψ S := by
          dsimp only [Ψ]
          have hcard_diff : (S₁.card : ℝ) = (S.card : ℝ) + (ΔS.card : ℝ) := by
            exact_mod_cast hS₁_card
          have hsum_id :
              (∑ u : V, capOf S₁ u *
                  Real.log (expWeight (G.deleteEdges (S₁ : Set (Sym2 V))) len L u)) -
              (∑ u : V, capOf S u * Real.log (expWeight GS len L u)) =
              (∑ u : V, (capOf S₁ u - capOf S u) *
                  Real.log (expWeight (G.deleteEdges (S₁ : Set (Sym2 V))) len L u)) -
              (∑ u : V, capOf S u *
                  (Real.log (expWeight GS len L u) -
                   Real.log (expWeight (G.deleteEdges (S₁ : Set (Sym2 V))) len L u))) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
          have hcut_inc : (1 / (16 * ((h * s : ℕ) : ℝ) * P * φ)) * (ΔS.card : ℝ) =
              (1 / 16 : ℝ) * ((ΔS.card : ℝ) / (((h * s : ℕ) : ℝ) * P * φ)) := by
            field_simp [hhs_pos.ne', hP_pos.ne', hφ.ne']
          have hpos_term : 0 ≤ (ΔS.card : ℝ) / (((h * s : ℕ) : ℝ) * P * φ) := by positivity
          rw [hcard_diff, mul_add]
          linarith
        have hrem_lt : G.edgeFinset.card - S₁.card ≤ k := by
          have hposΔ : 1 ≤ ΔS.card := Finset.card_pos.mpr hΔS_ne
          omega
        obtain ⟨S', hS'sub, hΨ', hexp'⟩ := ih S₁ hS₁_sub hrem_lt
        exact ⟨S', hS'sub, hΨ'.trans hΨ_le, hexp'⟩
  -- Apply strong induction starting from S = ∅.
  obtain ⟨Sfinal, hSf_sub, hΨ_final, hexp_final⟩ :=
    hind G.edgeFinset.card ∅ (Finset.empty_subset _) (by omega)
  have hSf_sub_set : (Sfinal : Set (Sym2 V)) ⊆ G.edgeSet :=
    fun e he ↦ G.mem_edgeFinset.mp (hSf_sub he)
  let Cfinal : MovingCut G (h * s) :=
    MovingCut.ofPureSet G (h * s) (Sfinal : Set (Sym2 V)) hSf_sub_set
  have hC_pure : Cfinal.IsPure :=
    MovingCut.isPure_ofPureSet G (h * s) (Sfinal : Set (Sym2 V)) hSf_sub_set
  have hC_supp : Cfinal.support = (Sfinal : Set (Sym2 V)) :=
    MovingCut.support_ofPureSet hhs_nat (Sfinal : Set (Sym2 V)) hSf_sub_set
  have hC_size : Cfinal.size = (Sfinal.card : ℝ) :=
    MovingCut.size_ofPureSet hhs_nat Sfinal hSf_sub_set
  -- Bound Ψ(∅) ≤ 2 * |E(G)| * log n, and deduce Sfinal.card ≤ 32 * hs * P * log n * φ * |E(G)|.
  have hΨ_init : Ψ ∅ ≤ 2 * (G.edgeSet.ncard : ℝ) * Real.log (n : ℝ) := by
    dsimp only [Ψ, capOf]
    simp only [Finset.coe_empty, SimpleGraph.deleteEdges_empty, Finset.sum_empty, mul_zero,
      add_zero, Finset.card_empty, Nat.cast_zero]
    have hsum_deg : (∑ u : V, ((G.neighborSet u).ncard : ℝ)) = 2 * (G.edgeSet.ncard : ℝ) := by
      have h1 : ∀ u : V, ((G.neighborSet u).ncard : ℝ) = (G.degree u : ℝ) := fun u ↦ by
        exact_mod_cast ncard_neighborSet_eq_degree G u
      simp_rw [h1]
      have h2 := G.sum_degrees_eq_twice_card_edges
      have h3 : G.edgeSet.ncard = G.edgeFinset.card := by
        rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
      rw [h3]
      exact_mod_cast h2
    calc ∑ u : V, ((G.neighborSet u).ncard : ℝ) * Real.log (expWeight G len L u)
        ≤ ∑ u : V, ((G.neighborSet u).ncard : ℝ) * Real.log (n : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
            (Real.log_le_log (by linarith [one_le_expWeight G len L u])
              (expWeight_le_card hL_pos hn u))
            (Nat.cast_nonneg _)
      _ = (∑ u : V, ((G.neighborSet u).ncard : ℝ)) * Real.log (n : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = 2 * (G.edgeSet.ncard : ℝ) * Real.log (n : ℝ) := by rw [hsum_deg]
  have hfinal_sum_nn : 0 ≤ ∑ u : V, capOf Sfinal u *
      Real.log (expWeight (G.deleteEdges (Sfinal : Set (Sym2 V))) len L u) := by
    refine Finset.sum_nonneg fun u _ ↦ mul_nonneg ?_ (Real.log_nonneg (one_le_expWeight _ _ _ u))
    dsimp only [capOf]
    exact add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hℓ_nn (Finset.sum_nonneg fun e _ ↦ by split_ifs <;> norm_num))
  have hSfinal_le : (Sfinal.card : ℝ) ≤
      (32 * ((h * s : ℕ) : ℝ) * P * Real.log (n : ℝ)) * φ * (G.edgeSet.ncard : ℝ) := by
    have h1 : (1 / (16 * ((h * s : ℕ) : ℝ) * P * φ)) * (Sfinal.card : ℝ) ≤
        2 * (G.edgeSet.ncard : ℝ) * Real.log (n : ℝ) := by
      dsimp only [Ψ] at hΨ_final
      linarith
    have hpos_den : 0 < 16 * ((h * s : ℕ) : ℝ) * P * φ := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 hpos_den.le
    have hL_eq : 16 * ((h * s : ℕ) : ℝ) * P * φ *
        (1 / (16 * ((h * s : ℕ) : ℝ) * P * φ) * (Sfinal.card : ℝ)) = (Sfinal.card : ℝ) := by
      field_simp [hpos_den.ne']
    have hR_eq : 16 * ((h * s : ℕ) : ℝ) * P * φ *
        (2 * (G.edgeSet.ncard : ℝ) * Real.log (n : ℝ)) =
        (32 * ((h * s : ℕ) : ℝ) * P * Real.log (n : ℝ)) * φ * (G.edgeSet.ncard : ℝ) := by ring
    linarith
  -- Identify linkedDegree with capOf Sfinal.
  have hlink_eq : linkedDegree G (h * s) Cfinal ℓ = capOf Sfinal := by
    funext u
    rw [linkedDegree_eq, hC_supp, MovingCut.vertexLoad_eq_sum]
    dsimp only [capOf]
    congr 2
    have hval_ite : ∀ e ∈ G.edgeFinset,
        (if u ∈ e then Cfinal.val e else 0) =
          if e ∈ Sfinal then (if u ∈ e then (1 : ℝ) else 0) else 0 := by
      intro e _
      have hv := MovingCut.val_ofPureSet hhs_nat (Sfinal : Set (Sym2 V)) hSf_sub_set e
      change (if u ∈ e then
          (MovingCut.ofPureSet G (h * s) (Sfinal : Set (Sym2 V)) hSf_sub_set).val e
        else 0) = _
      rw [hv]
      simp only [Finset.mem_coe]
      split_ifs <;> rfl
    calc ∑ e ∈ G.edgeFinset, (if u ∈ e then Cfinal.val e else 0)
        = ∑ e ∈ G.edgeFinset, if e ∈ Sfinal then (if u ∈ e then (1 : ℝ) else 0) else 0 :=
          Finset.sum_congr rfl hval_ite
      _ = ∑ e ∈ Sfinal, if u ∈ e then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSf_sub]
  refine ⟨Cfinal, isPureLinkedExpanderDecomp_iff.mpr ⟨hC_pure, ?_, ?_⟩⟩
  · rw [hC_size]; exact hSfinal_le
  · rw [hC_supp, hlink_eq]; exact hexp_final


end Papers.arxiv_2304_08892
