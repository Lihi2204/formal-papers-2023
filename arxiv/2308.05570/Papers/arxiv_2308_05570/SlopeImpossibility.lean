module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Kant Bansal, Yue Chen, Pengcheng You,
   Enrique Mallada, "Intercept Function and Quantity Bidding in Two-stage Electricity Market
   with Market Power Mitigation", arXiv:2308.05570, https://arxiv.org/abs/2308.05570. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05570.SlopeMarket

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# Sequential Slope Bidding Impossibility Result (Section 6, Erratum 3)

This module proves the general sequential nonexistence theorem for
`Theorem \ref{strat_eqbm_wout_mpm_slope}` (`main.tex:719-725`, attributed to Proposition 4 of
`pyou_discovery`) in *Intercept Function and Quantity Bidding in Two-stage Electricity Market with
Market Power Mitigation* (`arXiv:2308.05570`):

1. `gen_stage2_param_curve`: explicit parameterization of the symmetric Stage-2 subgame
   equilibrium along a single generator's day-ahead deviation as a function of its real-time market
   share $s \in (0, 1/2)$ for $|\mathcal{G}| \ge 3$.
2. `slopeSequential_no_symmetric_interior_nash`: whenever $|\mathcal{G}| \ge 3$,
   $|\mathcal{L}| \ge 1$, $c > 0$, $d > 0$, $\hat{b}^d > 0$, and $0 < \sum_l d_l^d < d$, no
   symmetric interior sequential slope Nash equilibrium (`IsSlopeSequentialNash`) exists under
   any Stage-2 subgame solver `(rtSlope, rtPrice)`.
3. `slopeNash_claimed_not_sequential`: general refutation of the claimed profile
   `\eqref{strat_eqbm_wout_mpm_slope_eq}` under `IsSlopeSequentialNash`.

## Source correspondence

Anchored to `main.tex`:
- Section 6, lines 719–725.

## Formalization Notes

3. `Theorem \ref{strat_eqbm_wout_mpm_slope}` (`main.tex:719-725`): no symmetric interior
   sequential slope Nash equilibrium exists for $|\mathcal{G}| \ge 3$, $|\mathcal{L}| \ge 1$,
   $c > 0$, $d > 0$; in particular, the claimed profile `\eqref{strat_eqbm_wout_mpm_slope_eq}` is
   not a sequential slope Nash equilibrium.
-/

@[expose] public section

namespace Papers.arxiv_2308_05570

open GameTheory Finset Filter
open scoped BigOperators Topology

section SlopeImpossibility

variable {G L : Type*}

private noncomputable def slopeA (K s : ℝ) : ℝ :=
  (K - 1 + s) * (1 - 2 * s) / ((K - 2 + 2 * s) * K * (1 - s))

private noncomputable def slopeGd0 (K Dd Dr s : ℝ) : ℝ :=
  (slopeA K s * (Dd + (1 - s) * Dr) - s * Dr) / (1 + slopeA K s)

private noncomputable def slopeLamR (c K Dd Dr s : ℝ) : ℝ :=
  c * ((Dd - slopeGd0 K Dd Dr s + (1 - s) * Dr) * (K - 1 + s)) / (K * (K - 2 + 2 * s))

private noncomputable def slopeLamD (K Dd Dr bhat_d s : ℝ) : ℝ :=
  (Dd - slopeGd0 K Dd Dr s) / (K * bhat_d)

private noncomputable def slopePi (c K Dd Dr bhat_d s : ℝ) : ℝ :=
  slopeLamD K Dd Dr bhat_d s * slopeGd0 K Dd Dr s + slopeLamR c K Dd Dr s * (s * Dr) -
    (c / 2) * (slopeGd0 K Dd Dr s + s * Dr) ^ 2

private lemma gen_stage2_param_curve [DecidableEq G] [Fintype G] (hG : 2 < Fintype.card G)
    {c D_d d_r s : ℝ} (hc : 0 < c) (hDd : 0 < D_d) (hdr : 0 < d_r)
    (hs0 : 0 < s) (hs2 : s < 1 / 2)
    (hgd0_nn : 0 ≤ slopeGd0 ((Fintype.card G : ℝ) - 1) D_d d_r s)
    (hgd0_lt : slopeGd0 ((Fintype.card G : ℝ) - 1) D_d d_r s < D_d)
    (j₀ : G) (bhat_d : ℝ) (hbhat_d : 0 < bhat_d) :
    let K : ℝ := (Fintype.card G : ℝ) - 1
    let gd0 : ℝ := slopeGd0 K D_d d_r s
    let gd : G → ℝ := fun j ↦ if j = j₀ then gd0 else (D_d - gd0) / K
    let lam_r : ℝ := slopeLamR c K D_d d_r s
    let bhat_r : G → ℝ := fun j ↦
      if j = j₀ then s * d_r / lam_r else ((1 - s) / K) * d_r / lam_r
    let bdev : ℝ := bhat_d * (K * gd0) / (D_d - gd0)
    0 ≤ bdev ∧
      slopeClearingPrice D_d (Function.update (fun _ : G ↦ bhat_d) j₀ bdev) =
        (D_d - gd0) / (K * bhat_d) ∧
      (∀ j : G, slopeDispatch (Function.update (fun _ : G ↦ bhat_d) j₀ bdev j)
        (slopeClearingPrice D_d (Function.update (fun _ : G ↦ bhat_d) j₀ bdev)) = gd j) ∧
      (∀ j : G, 0 ≤ gd j) ∧
      IsSlopeRTSubgameNash (fun _ ↦ c) gd d_r bhat_r ∧
      slopeClearingPrice d_r bhat_r = lam_r ∧
      bhat_r j₀ * lam_r = s * d_r := by
  dsimp only
  set K : ℝ := (Fintype.card G : ℝ) - 1
  have hK : 2 ≤ K := by
    have : (3 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hG
    dsimp only [K]; linarith
  have hKpos : 0 < K := by linarith
  have hKne : K ≠ 0 := hKpos.ne'
  set num_A : ℝ := (K - 1 + s) * (1 - 2 * s)
  set den_A : ℝ := (K - 2 + 2 * s) * K * (1 - s)
  set A : ℝ := slopeA K s
  set gd0 : ℝ := slopeGd0 K D_d d_r s
  have hnum_A_pos : 0 < num_A := mul_pos (by linarith) (by linarith)
  have hden_A_pos : 0 < den_A := by
    have h1 : 0 < K - 2 + 2 * s := by linarith
    have h2 : 0 < 1 - s := by linarith
    positivity
  have hDd_sub_pos : 0 < D_d - gd0 := sub_pos.mpr hgd0_lt
  have hlamr_pos : 0 < slopeLamR c K D_d d_r s := by
    rw [slopeLamR]
    have h1 : 0 < D_d - gd0 + (1 - s) * d_r := add_pos hDd_sub_pos (mul_pos (by linarith) hdr)
    have h2 : 0 < K - 1 + s := by linarith
    have h3 : 0 < K - 2 + 2 * s := by linarith
    positivity
  set lam_r : ℝ := slopeLamR c K D_d d_r s
  let gd : G → ℝ := fun j ↦ if j = j₀ then gd0 else (D_d - gd0) / K
  let bhat_r : G → ℝ := fun j ↦
    if j = j₀ then s * d_r / lam_r else ((1 - s) / K) * d_r / lam_r
  let bdev : ℝ := bhat_d * (K * gd0) / (D_d - gd0)
  have hbdev_nn : 0 ≤ bdev :=
    div_nonneg (mul_nonneg hbhat_d.le (mul_nonneg hKpos.le hgd0_nn)) hDd_sub_pos.le
  have hcard_erase : ((Finset.univ : Finset G).erase j₀).card = Fintype.card G - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ]
  have hcard_erase_r : (((Finset.univ : Finset G).erase j₀).card : ℝ) = K := by
    rw [hcard_erase]
    have h1 : 1 ≤ Fintype.card G := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hsum_bd : ∑ k : G, Function.update (fun _ : G ↦ bhat_d) j₀ bdev k =
      K * D_d / (D_d - gd0) * bhat_d := by
    rw [← Finset.add_sum_erase Finset.univ (Function.update (fun _ : G ↦ bhat_d) j₀ bdev)
      (Finset.mem_univ j₀), Function.update_self]
    have hrest :
        ∑ k ∈ Finset.univ.erase j₀, Function.update (fun _ : G ↦ bhat_d) j₀ bdev k =
          K * bhat_d := by
      have hcon :
          ∑ k ∈ Finset.univ.erase j₀, Function.update (fun _ : G ↦ bhat_d) j₀ bdev k =
            ∑ _ ∈ Finset.univ.erase j₀, bhat_d :=
        Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
      rw [hcon, Finset.sum_const, nsmul_eq_mul, hcard_erase_r]
    rw [hrest]
    dsimp only [bdev]
    have hDne : D_d - gd0 ≠ 0 := hDd_sub_pos.ne'
    field_simp
    ring
  have hprice_d :
      slopeClearingPrice D_d (Function.update (fun _ : G ↦ bhat_d) j₀ bdev) =
        (D_d - gd0) / (K * bhat_d) := by
    rw [slopeClearingPrice_def, hsum_bd]
    have hDne : D_d - gd0 ≠ 0 := hDd_sub_pos.ne'
    have hD_pos_ne : D_d ≠ 0 := hDd.ne'
    have hb_ne : bhat_d ≠ 0 := hbhat_d.ne'
    field_simp
  have hdisp_d : ∀ j : G,
      slopeDispatch (Function.update (fun _ : G ↦ bhat_d) j₀ bdev j)
        (slopeClearingPrice D_d (Function.update (fun _ : G ↦ bhat_d) j₀ bdev)) = gd j := by
    intro j
    rw [hprice_d, slopeDispatch_def]
    have hDne : D_d - gd0 ≠ 0 := hDd_sub_pos.ne'
    have hb_ne : bhat_d ≠ 0 := hbhat_d.ne'
    by_cases hj : j = j₀
    · subst hj
      rw [Function.update_self]
      dsimp only [gd, bdev]
      simp only [↓reduceIte]
      field_simp
    · rw [Function.update_of_ne hj]
      dsimp only [gd]
      simp only [hj, ↓reduceIte]
      field_simp
  have hgd_nn : ∀ j : G, 0 ≤ gd j := fun j ↦ by
    by_cases hj : j = j₀
    · simp only [gd, hj, ↓reduceIte]; exact hgd0_nn
    · simp only [gd, hj, ↓reduceIte]; exact div_nonneg hDd_sub_pos.le hKpos.le
  have hsum_br : ∑ k : G, bhat_r k = d_r / lam_r := by
    rw [← Finset.add_sum_erase Finset.univ bhat_r (Finset.mem_univ j₀)]
    have h0 : bhat_r j₀ = s * d_r / lam_r := by simp only [bhat_r, ↓reduceIte]
    have hrest : ∑ k ∈ Finset.univ.erase j₀, bhat_r k = (1 - s) * d_r / lam_r := by
      have hcon : ∑ k ∈ Finset.univ.erase j₀, bhat_r k =
          ∑ _ ∈ Finset.univ.erase j₀, (((1 - s) / K) * d_r / lam_r) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hne := Finset.ne_of_mem_erase hk
          simp only [bhat_r, hne, ↓reduceIte]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, hcard_erase_r]
      field_simp
    rw [h0, hrest]
    ring
  have hBpos : 0 < ∑ k : G, bhat_r k := by rw [hsum_br]; exact div_pos hdr hlamr_pos
  have hprice_r : slopeClearingPrice d_r bhat_r = lam_r := by
    rw [slopeClearingPrice_def, hsum_br]
    have hlam_ne : lam_r ≠ 0 := hlamr_pos.ne'
    field_simp
  have hrt_nash : IsSlopeRTSubgameNash (fun _ ↦ c) gd d_r bhat_r := by
    rw [isSlopeRTSubgameNash_iff (fun _ ↦ hc) hdr]
    have hnn_r : ∀ j : G, 0 ≤ bhat_r j := fun j ↦ by
      by_cases hj : j = j₀
      · simp only [bhat_r, hj, ↓reduceIte]
        exact div_nonneg (mul_nonneg hs0.le hdr.le) hlamr_pos.le
      · simp only [bhat_r, hj, ↓reduceIte]
        have : 0 ≤ 1 - s := by linarith
        positivity
    have hlt_r : ∀ j : G, bhat_r j < ∑ k : G, bhat_r k := fun j ↦ by
      rw [hsum_br]
      by_cases hj : j = j₀
      · simp only [bhat_r, hj, ↓reduceIte]
        exact div_lt_div_of_pos_right (by nlinarith) hlamr_pos
      · simp only [bhat_r, hj, ↓reduceIte]
        have h1 : ((1 - s) / K) * d_r < d_r := by
          have hfrac : (1 - s) / K < 1 := (div_lt_one hKpos).mpr (by linarith)
          nlinarith
        exact div_lt_div_of_pos_right h1 hlamr_pos
    refine ⟨hnn_r, hBpos, hlt_r, fun j ↦ ⟨fun h0 ↦ absurd h0 ?_, fun _ ↦ ?_⟩⟩
    · by_cases hj : j = j₀
      · simp only [bhat_r, hj, ↓reduceIte]
        exact (div_pos (mul_pos hs0 hdr) hlamr_pos).ne'
      · simp only [bhat_r, hj, ↓reduceIte]
        have h1 : 0 < (1 - s) / K := div_pos (by linarith) hKpos
        exact (div_pos (mul_pos h1 hdr) hlamr_pos).ne'
    · rw [hprice_r, hsum_br]
      have hlam_ne : lam_r ≠ 0 := hlamr_pos.ne'
      by_cases hj : j = j₀
      · subst hj
        have hs_j : bhat_r j / (d_r / lam_r) = s := by
          simp only [bhat_r, ↓reduceIte]; field_simp
        change lam_r * ((1 - 2 * (bhat_r j / (d_r / lam_r))) /
            (1 - bhat_r j / (d_r / lam_r))) = c * (gd j + (bhat_r j / (d_r / lam_r)) * d_r)
        rw [hs_j]
        simp only [gd, ↓reduceIte]
        set D_A : ℝ := den_A + num_A
        have hD_A_pos : 0 < D_A := add_pos hden_A_pos hnum_A_pos
        have hD_A_ne : D_A ≠ 0 := hD_A_pos.ne'
        have hden_A_ne : den_A ≠ 0 := hden_A_pos.ne'
        set N_gd0 : ℝ := num_A * (D_d + (1 - s) * d_r) - s * d_r * den_A
        have hgd0_single : gd0 = N_gd0 / D_A := by
          dsimp only [gd0, slopeGd0, slopeA]
          change (num_A / den_A * (D_d + (1 - s) * d_r) - s * d_r) /
              (1 + num_A / den_A) = N_gd0 / D_A
          have h1A_ne : 1 + num_A / den_A ≠ 0 :=
            (add_pos one_pos (div_pos hnum_A_pos hden_A_pos)).ne'
          rw [div_eq_div_iff h1A_ne hD_A_ne]
          dsimp only [D_A, N_gd0]
          field_simp
        have hdiff_single : D_d - gd0 + (1 - s) * d_r =
            ((D_d + (1 - s) * d_r) * D_A - N_gd0) / D_A := by
          rw [hgd0_single]
          field_simp
          ring
        have hrhs_single : gd0 + s * d_r = (N_gd0 + s * d_r * D_A) / D_A := by
          rw [hgd0_single]
          field_simp
        have h1s : 1 - s ≠ 0 := by linarith
        have hK2s : K - 2 + 2 * s ≠ 0 := by linarith
        have hL_den : D_A * K * (K - 2 + 2 * s) * (1 - s) ≠ 0 := by positivity
        dsimp only [lam_r, slopeLamR]
        rw [hdiff_single, hrhs_single]
        have hlhs_rewrite :
            c * (((((D_d + (1 - s) * d_r) * D_A - N_gd0) / D_A)) * (K - 1 + s)) /
                (K * (K - 2 + 2 * s)) * ((1 - 2 * s) / (1 - s)) =
              (c * ((D_d + (1 - s) * d_r) * D_A - N_gd0) * (K - 1 + s) * (1 - 2 * s)) /
                (D_A * K * (K - 2 + 2 * s) * (1 - s)) := by
          field_simp
        rw [hlhs_rewrite, mul_div_assoc', div_eq_div_iff hL_den hD_A_ne]
        dsimp only [D_A, N_gd0, num_A, den_A]
        ring
      · have hs_j : bhat_r j / (d_r / lam_r) = (1 - s) / K := by
          simp only [bhat_r, hj, ↓reduceIte]; field_simp
        change lam_r * ((1 - 2 * (bhat_r j / (d_r / lam_r))) /
            (1 - bhat_r j / (d_r / lam_r))) = c * (gd j + (bhat_r j / (d_r / lam_r)) * d_r)
        rw [hs_j]
        simp only [gd, hj, ↓reduceIte]
        have h1 : 1 - (1 - s) / K = (K - 1 + s) / K := by field_simp; ring
        have h2 : 1 - 2 * ((1 - s) / K) = (K - 2 + 2 * s) / K := by field_simp; ring
        have hnum1 : K - 1 + s ≠ 0 := by linarith
        have hden1 : K - 2 + 2 * s ≠ 0 := by linarith
        rw [h2, h1, div_div_div_cancel_right₀ hKne]
        dsimp only [lam_r, slopeLamR, gd0]
        field_simp
  refine ⟨hbdev_nn, hprice_d, hdisp_d, hgd_nn, hrt_nash, hprice_r, ?_⟩
  simp only [↓reduceIte]
  exact div_mul_cancel₀ _ hlamr_pos.ne'

private lemma slopeSequential_stage1_lamd_rel [DecidableEq G] [DecidableEq L]
    [Fintype G] [Fintype L] [Nonempty L] (hG : 2 < Fintype.card G)
    {c : ℝ} (hc : 0 < c) {d : L → ℝ}
    (rtSlope : (G → ℝ) → ℝ → G → ℝ) (rtPrice : (G → ℝ) → ℝ → ℝ)
    {bhat_d : ℝ} (hbhat_d : 0 < bhat_d) {d_d : L → ℝ}
    (hDd_pos : 0 < ∑ l : L, d_d l) (hDd_lt : ∑ l : L, d_d l < totalDemand d)
    (hseq : IsSlopeSequentialNash (fun _ : G ↦ c) d rtSlope rtPrice (fun _ ↦ bhat_d) d_d) :
    let K : ℝ := (Fintype.card G : ℝ) - 1
    let M : ℝ := (Fintype.card L : ℝ)
    let D := totalDemand d
    let Dd := ∑ l : L, d_d l
    let lamd0 := slopeClearingPrice Dd (fun _ : G ↦ bhat_d)
    let lamr0 := (K / (K - 1)) * c * (D / (K + 1))
    lamd0 = Dd / ((K + 1) * bhat_d) ∧ lamd0 = (M / (M + 1)) * lamr0 := by
  dsimp only
  rw [isSlopeSequentialNash_def] at hseq
  rcases hseq with ⟨hrt_sub, -, hstage1⟩
  rw [GameTheory.isNashEquilibriumOn_iff] at hstage1
  rcases hstage1 with ⟨-, hbr⟩
  set N : ℝ := (Fintype.card G : ℝ)
  set K : ℝ := (Fintype.card G : ℝ) - 1
  set M : ℝ := (Fintype.card L : ℝ)
  set D := totalDemand d
  set Dd := ∑ l : L, d_d l
  set Dr := D - Dd
  have hK : 2 ≤ K := by
    have h3 : (3 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_le.mpr hG
    dsimp only [K]; linarith
  have hKpos : 0 < K := by linarith
  have hK1 : 0 < K - 1 := by linarith
  have hKp1 : 0 < K + 1 := by linarith
  have hN_eq : N = K + 1 := by dsimp only [N, K]; ring
  have hM1 : 1 ≤ M := Nat.one_le_cast.mpr Fintype.card_pos
  have hMp1 : 0 < M + 1 := by linarith
  have hDr_pos : 0 < Dr := sub_pos.mpr hDd_lt
  let bd_vec : G → ℝ := fun _ ↦ bhat_d
  have hsum_bd0 : ∑ _ : G, bhat_d = (K + 1) * bhat_d := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN_eq]
  let lamd0 := slopeClearingPrice Dd bd_vec
  have hlamd0_eq : lamd0 = Dd / ((K + 1) * bhat_d) := by
    simp only [lamd0, slopeClearingPrice_def, bd_vec, hsum_bd0]
  let lamr0 := (K / (K - 1)) * c * (D / (K + 1))
  have hrt_at : ∀ δ : ℝ, 0 ≤ Dd + δ → 0 < Dr - δ →
      let dd' := Dd + δ
      let dr' := Dr - δ
      let gd' : G → ℝ := fun _ ↦ dd' / (K + 1)
      rtPrice gd' dr' = lamr0 := by
    intro δ hdd' hdr' dd' dr' gd'
    have hg0 : 0 ≤ dd' / (K + 1) := div_nonneg hdd' hKp1.le
    have hsym := slopeRTSubgameNash_symmetric (G := G) hG hc hg0 hdr'
    dsimp only at hsym
    obtain ⟨hsub', hpr'⟩ := hrt_sub gd' dr' (fun _ ↦ hg0) hdr'
    have huniq' : rtSlope gd' dr' =
        fun _ : G ↦ (K - 1) * dr' / (K * c * ((K + 1) * (dd' / (K + 1)) + dr')) :=
      slopeRTSubgameNash_unique (fun _ ↦ hc) (fun _ ↦ hg0) hdr' hsub' hsym.1
    rw [hpr', huniq', hsym.2]
    dsimp only [lamr0]
    have hsum_D : dd' / (K + 1) + dr' / (K + 1) = D / (K + 1) := by
      have h1 : dd' + dr' = D := by dsimp only [dd', dr', Dr]; ring
      rw [← add_div, h1]
    rw [hsum_D]
  have hload_foc : ∀ l : L, lamd0 - lamr0 + d_d l / ((K + 1) * bhat_d) = 0 := by
    intro l
    set L0 := lamd0 - lamr0 + d_d l / ((K + 1) * bhat_d)
    set Q0 := 1 / ((K + 1) * bhat_d)
    have hQ0_pos : 0 < Q0 := by positivity
    by_contra hLne
    let a := min (min (Dd / 2) (Dr / 2)) (|L0| / (2 * Q0))
    have ha_pos : 0 < a := lt_min (lt_min (half_pos hDd_pos) (half_pos hDr_pos))
      (div_pos (abs_pos.mpr hLne) (by positivity))
    let δ : ℝ := if L0 < 0 then a else -a
    have hδ_abs : |δ| = a := by
      by_cases hLn : L0 < 0 <;> simp [δ, hLn, abs_of_pos ha_pos]
    have hLδ : -(L0 * δ) = |L0| * a := by
      by_cases hLn : L0 < 0
      · simp [δ, hLn, abs_of_neg hLn]
      · have hLp : 0 < L0 := lt_of_le_of_ne (not_lt.mp hLn) (Ne.symm hLne)
        simp [δ, hLn, abs_of_pos hLp]
    have ha1 : a ≤ Dd / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have ha2 : a ≤ Dr / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have ha3 : a ≤ |L0| / (2 * Q0) := min_le_right _ _
    have hdd'_nn : 0 ≤ Dd + δ := by
      have : -a ≤ δ := neg_le_of_abs_le (le_of_eq hδ_abs)
      linarith
    have hdr'_pos : 0 < Dr - δ := by
      have : δ ≤ a := le_of_abs_le (le_of_eq hδ_abs)
      linarith
    have hdev_le := hbr (Sum.inr l) (d_d l + δ) (Set.mem_univ _)
    have hupd_sum : ∑ m : L, Function.update (Sum.elim bd_vec d_d) (Sum.inr l)
        (d_d l + δ) (Sum.inr m) = Dd + δ := by
      have hupd : Function.update (Sum.elim bd_vec d_d) (Sum.inr l) (d_d l + δ) =
          Sum.elim bd_vec (Function.update d_d l (d_d l + δ)) := by
        ext (k | m) <;> simp [Function.update_apply]
      rw [hupd]
      simp only [Sum.elim_inr]
      rw [← Finset.add_sum_erase Finset.univ (Function.update d_d l (d_d l + δ))
        (Finset.mem_univ l), Function.update_self]
      have hcon : ∑ m ∈ Finset.univ.erase l, Function.update d_d l (d_d l + δ) m =
          ∑ m ∈ Finset.univ.erase l, d_d m :=
        Finset.sum_congr rfl fun m hm ↦ Function.update_of_ne (Finset.ne_of_mem_erase hm) _ _
      rw [hcon]
      dsimp only [Dd]
      linarith [Finset.add_sum_erase Finset.univ d_d (Finset.mem_univ l)]
    have hgd_0 : (fun j : G ↦ slopeDispatch (bd_vec j) (slopeClearingPrice Dd bd_vec)) =
        fun _ ↦ Dd / (K + 1) := by
      ext j
      have hlam : slopeClearingPrice Dd bd_vec = Dd / ((K + 1) * bhat_d) := hlamd0_eq
      rw [slopeDispatch_def, hlam]
      change bhat_d * (Dd / ((K + 1) * bhat_d)) = Dd / (K + 1)
      have hb_ne : bhat_d ≠ 0 := hbhat_d.ne'
      field_simp
    have hrt_0 : rtPrice (fun _ : G ↦ Dd / (K + 1)) Dr = lamr0 := by
      have h := hrt_at 0 (by linarith) (by linarith)
      dsimp only at h
      simpa using h
    have hrt_δ : rtPrice (fun _ : G ↦ (Dd + δ) / (K + 1)) (Dr - δ) = lamr0 :=
      hrt_at δ hdd'_nn hdr'_pos
    have hlamd_dev : slopeClearingPrice (Dd + δ) bd_vec = lamd0 + δ / ((K + 1) * bhat_d) := by
      rw [slopeClearingPrice_def, hsum_bd0, hlamd0_eq]
      field_simp
    rw [slopeTwoStageUtility_def, slopeTwoStageUtility_def] at hdev_le
    dsimp only at hdev_le
    simp only [Sum.elim_inr, Sum.elim_inl, Function.update_self] at hdev_le
    have hupd_inl_eq : (fun j : G ↦
        Function.update (Sum.elim bd_vec d_d) (Sum.inr l) (d_d l + δ) (Sum.inl j)) =
        bd_vec := by
      ext j; simp [Function.update_of_ne]
    rw [hupd_sum] at hdev_le
    have hsub_dr : totalDemand d - (Dd + δ) = Dr - δ := by dsimp only [Dr, D]; ring
    change -loadPayment (d l) (d_d l + δ)
        (slopeClearingPrice (Dd + δ) (fun j ↦
          Function.update (Sum.elim bd_vec d_d) (Sum.inr l) (d_d l + δ) (Sum.inl j)))
        (rtPrice (fun j ↦ slopeDispatch
            (Function.update (Sum.elim bd_vec d_d) (Sum.inr l) (d_d l + δ) (Sum.inl j))
            (slopeClearingPrice (Dd + δ) (fun j ↦
              Function.update (Sum.elim bd_vec d_d) (Sum.inr l) (d_d l + δ) (Sum.inl j))))
          (totalDemand d - (Dd + δ))) ≤
      -loadPayment (d l) (d_d l) (slopeClearingPrice Dd bd_vec)
        (rtPrice (fun j ↦ slopeDispatch (bd_vec j)
          (slopeClearingPrice Dd bd_vec)) Dr) at hdev_le
    simp_rw [congrFun hupd_inl_eq _] at hdev_le
    rw [hsub_dr] at hdev_le
    have hgd_dev_eq' : (fun j : G ↦ slopeDispatch (bd_vec j)
        (slopeClearingPrice (Dd + δ) bd_vec)) = fun _ ↦ (Dd + δ) / (K + 1) := by
      ext j
      rw [slopeDispatch_def, hlamd_dev, hlamd0_eq]
      change bhat_d * (Dd / ((K + 1) * bhat_d) + δ / ((K + 1) * bhat_d)) = (Dd + δ) / (K + 1)
      have hb_ne : bhat_d ≠ 0 := hbhat_d.ne'
      field_simp
    rw [hgd_dev_eq', hrt_δ, hgd_0, hrt_0, hlamd_dev] at hdev_le
    change -loadPayment (d l) (d_d l + δ) (lamd0 + δ / ((K + 1) * bhat_d)) lamr0 ≤
      -loadPayment (d l) (d_d l) lamd0 lamr0 at hdev_le
    have hdiff_pay :
        -loadPayment (d l) (d_d l + δ) (lamd0 + δ / ((K + 1) * bhat_d)) lamr0 -
          (-loadPayment (d l) (d_d l) lamd0 lamr0) = -(L0 * δ) - Q0 * δ ^ 2 := by
      simp only [loadPayment_def, L0, Q0]
      ring
    have hquad_pos : 0 < -(L0 * δ) - Q0 * δ ^ 2 := by
      have hQa : (2 * Q0) * a ≤ |L0| := (le_div_iff₀' (by positivity : 0 < 2 * Q0)).mp ha3
      have hQa1 : Q0 * a ≤ |L0| / 2 := by linarith
      have hδ2 : δ ^ 2 = a ^ 2 := by rw [← sq_abs δ, hδ_abs]
      have hQa2 : Q0 * a ^ 2 ≤ |L0| * a / 2 := by
        calc
          Q0 * a ^ 2 = (Q0 * a) * a := by ring
          _ ≤ (|L0| / 2) * a := mul_le_mul_of_nonneg_right hQa1 ha_pos.le
          _ = |L0| * a / 2 := by ring
      have hLa : 0 < |L0| * a := mul_pos (abs_pos.mpr hLne) ha_pos
      rw [hLδ, hδ2]
      linarith
    linarith
  refine ⟨hlamd0_eq, ?_⟩
  have hsum_foc := Finset.sum_eq_zero (s := (Finset.univ : Finset L)) fun l _ ↦ hload_foc l
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_div] at hsum_foc
  have heq0 : M * (lamd0 - lamr0) + lamd0 = 0 := by
    have h1 : (∑ x : L, d_d x) / ((K + 1) * bhat_d) = lamd0 := hlamd0_eq.symm
    rw [h1] at hsum_foc
    exact hsum_foc
  have h2 : (M + 1) * lamd0 = M * lamr0 := by linarith
  have hdiv : lamd0 = M * lamr0 / (M + 1) := (eq_div_iff hMp1.ne').mpr (by linarith)
  change lamd0 = (M / (M + 1)) * lamr0
  rw [hdiv]
  ring

private lemma slopeSequential_pi_hasDerivAt {K M c D Dd Dr bhat_d lamd0 lamr0 : ℝ}
    (hK : 2 ≤ K) (hM1 : 1 ≤ M) (hc : 0 < c) (hD : 0 < D) (hDd : 0 < Dd) (hDr : 0 < Dr)
    (hD_eq : Dd + Dr = D) (hbhat_d : 0 < bhat_d)
    (hlamd0_eq : lamd0 = Dd / ((K + 1) * bhat_d))
    (hlamr0_eq : lamr0 = (K / (K - 1)) * c * (D / (K + 1)))
    (hlamd0_rel : lamd0 = (M / (M + 1)) * lamr0) :
    let s0 : ℝ := 1 / (K + 1)
    let dpi : ℝ :=
      c * D * ((K + 1) * Dd + (K ^ 2 + 1 + K * (M + 1)) * Dr) /
        (K * (K - 1) * (M + 1) * (K + 1))
    slopeGd0 K Dd Dr s0 = Dd / (K + 1) ∧ slopeLamR c K Dd Dr s0 = lamr0 ∧
      slopeLamD K Dd Dr bhat_d s0 = lamd0 ∧ ContinuousAt (slopeGd0 K Dd Dr) s0 ∧
      HasDerivAt (slopePi c K Dd Dr bhat_d) dpi s0 ∧ 0 < dpi := by
  dsimp only
  have hKpos : 0 < K := by linarith
  have hK1 : 0 < K - 1 := by linarith
  have hKp1 : 0 < K + 1 := by linarith
  have hMp1 : 0 < M + 1 := by linarith
  have hlamr0_pos : 0 < lamr0 := by rw [hlamr0_eq]; positivity
  have hlamd0_pos : 0 < lamd0 := by rw [hlamd0_eq]; positivity
  set s0 : ℝ := 1 / (K + 1)
  have hK2 : K - 2 + 2 * s0 = K * (K - 1) / (K + 1) := by dsimp only [s0]; field_simp; ring
  have hK1s : K - 1 + s0 = K ^ 2 / (K + 1) := by dsimp only [s0]; field_simp; ring
  have h1s : 1 - s0 = K / (K + 1) := by dsimp only [s0]; field_simp; ring
  have h12s : 1 - 2 * s0 = (K - 1) / (K + 1) := by dsimp only [s0]; field_simp; ring
  have hA_val0 : slopeA K s0 = 1 / K := by
    rw [slopeA, hK2, hK1s, h1s, h12s]
    field_simp
  have hgd0_val0 : slopeGd0 K Dd Dr s0 = Dd / (K + 1) := by
    rw [slopeGd0, hA_val0]
    dsimp only [s0]
    field_simp
    ring
  have hlamr_val0 : slopeLamR c K Dd Dr s0 = lamr0 := by
    rw [slopeLamR, hgd0_val0, hK2, hK1s, h1s, hlamr0_eq]
    field_simp
    rw [← hD_eq]
    ring
  have hlamd_val0 : slopeLamD K Dd Dr bhat_d s0 = lamd0 := by
    rw [slopeLamD, hgd0_val0, hlamd0_eq]
    field_simp
    ring
  have hden_A : (K - 2 + 2 * s0) * K * (1 - s0) ≠ 0 := by
    rw [hK2, h1s]; positivity
  have hd_A_num : HasDerivAt (fun s : ℝ ↦ (K - 1 + s) * (1 - 2 * s))
      (1 * (1 - 2 * s0) + (K - 1 + s0) * (-2)) s0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ K - 1 + s) (0 + 1) s0 :=
      (hasDerivAt_const s0 (K - 1)).add (hasDerivAt_id s0)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (0 - 2 * 1) s0 :=
      (hasDerivAt_const s0 1).sub ((hasDerivAt_id s0).const_mul 2)
    convert h1.mul h2 using 1
    ring
  have hd_A_den : HasDerivAt (fun s : ℝ ↦ (K - 2 + 2 * s) * K * (1 - s))
      ((2 * K) * (1 - s0) + ((K - 2 + 2 * s0) * K) * (-1)) s0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ K - 2 + 2 * s) (0 + 2 * 1) s0 :=
      (hasDerivAt_const s0 (K - 2)).add ((hasDerivAt_id s0).const_mul 2)
    have h12 : HasDerivAt (fun s : ℝ ↦ (K - 2 + 2 * s) * K) ((0 + 2 * 1) * K) s0 :=
      h1.mul_const K
    have h3 : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) s0 :=
      (hasDerivAt_const s0 1).sub (hasDerivAt_id s0)
    convert h12.mul h3 using 1
    ring
  have hd_A_raw :
      HasDerivAt (slopeA K)
        (((1 * (1 - 2 * s0) + (K - 1 + s0) * (-2)) * ((K - 2 + 2 * s0) * K * (1 - s0)) -
          (K - 1 + s0) * (1 - 2 * s0) *
            ((2 * K) * (1 - s0) + ((K - 2 + 2 * s0) * K) * (-1))) /
          ((K - 2 + 2 * s0) * K * (1 - s0)) ^ 2) s0 :=
    hd_A_num.div hd_A_den hden_A
  set dA : ℝ :=
    ((1 * (1 - 2 * s0) + (K - 1 + s0) * (-2)) * ((K - 2 + 2 * s0) * K * (1 - s0)) -
      (K - 1 + s0) * (1 - 2 * s0) *
        ((2 * K) * (1 - s0) + ((K - 2 + 2 * s0) * K) * (-1))) /
      ((K - 2 + 2 * s0) * K * (1 - s0)) ^ 2
  have hdA_simp : dA = -(K + 1) ^ 3 / (K ^ 3 * (K - 1)) := by
    dsimp only [dA]
    rw [hK2, hK1s, h1s, h12s]
    field_simp
    ring
  have hd_A : HasDerivAt (slopeA K) (-(K + 1) ^ 3 / (K ^ 3 * (K - 1))) s0 := by
    rw [← hdA_simp]; exact hd_A_raw
  have hd_gd0_num : HasDerivAt (fun s : ℝ ↦ slopeA K s * (Dd + (1 - s) * Dr) - s * Dr)
      ((-(K + 1) ^ 3 / (K ^ 3 * (K - 1))) * (Dd + (1 - s0) * Dr) +
        slopeA K s0 * (0 + (-1) * Dr) - 1 * Dr) s0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Dd + (1 - s) * Dr) (0 + (0 - 1) * Dr) s0 :=
      (hasDerivAt_const s0 Dd).add (((hasDerivAt_const s0 1).sub (hasDerivAt_id s0)).mul_const Dr)
    have h2 : HasDerivAt (fun s : ℝ ↦ slopeA K s * (Dd + (1 - s) * Dr))
        ((-(K + 1) ^ 3 / (K ^ 3 * (K - 1))) * (Dd + (1 - s0) * Dr) +
          slopeA K s0 * (0 + (0 - 1) * Dr)) s0 := hd_A.mul h1
    have h3 : HasDerivAt (fun s : ℝ ↦ s * Dr) (1 * Dr) s0 := (hasDerivAt_id s0).mul_const Dr
    convert h2.sub h3 using 1
    ring
  have hd_gd0_den : HasDerivAt (fun s : ℝ ↦ 1 + slopeA K s)
      (0 + (-(K + 1) ^ 3 / (K ^ 3 * (K - 1)))) s0 :=
    (hasDerivAt_const s0 1).add hd_A
  have h1A_ne : 1 + slopeA K s0 ≠ 0 := by rw [hA_val0]; positivity
  have hd_gd0_raw :
      HasDerivAt (slopeGd0 K Dd Dr)
        ((((-(K + 1) ^ 3 / (K ^ 3 * (K - 1))) * (Dd + (1 - s0) * Dr) +
              slopeA K s0 * (0 + (-1) * Dr) - 1 * Dr) * (1 + slopeA K s0) -
            (slopeA K s0 * (Dd + (1 - s0) * Dr) - s0 * Dr) *
              (0 + (-(K + 1) ^ 3 / (K ^ 3 * (K - 1))))) /
          (1 + slopeA K s0) ^ 2) s0 :=
    hd_gd0_num.div hd_gd0_den h1A_ne
  set dgd0 : ℝ := -((K + 1) * Dd + (K ^ 2 + 1) * Dr) / (K * (K - 1))
  have hd_gd0_eq :
      ((((-(K + 1) ^ 3 / (K ^ 3 * (K - 1))) * (Dd + (1 - s0) * Dr) +
            slopeA K s0 * (0 + (-1) * Dr) - 1 * Dr) * (1 + slopeA K s0) -
          (slopeA K s0 * (Dd + (1 - s0) * Dr) - s0 * Dr) *
            (0 + (-(K + 1) ^ 3 / (K ^ 3 * (K - 1))))) /
        (1 + slopeA K s0) ^ 2) = dgd0 := by
    rw [hA_val0, h1s]
    dsimp only [s0, dgd0]
    field_simp
    ring
  have hd_gd0 : HasDerivAt (slopeGd0 K Dd Dr) dgd0 s0 := by
    rw [← hd_gd0_eq]; exact hd_gd0_raw
  have hden_lr : K * (K - 2 + 2 * s0) ≠ 0 := by rw [hK2]; positivity
  have hd_lr_num :
      HasDerivAt (fun s : ℝ ↦ c * ((Dd - slopeGd0 K Dd Dr s + (1 - s) * Dr) * (K - 1 + s)))
        (c * (((0 - dgd0 + (0 - 1) * Dr) * (K - 1 + s0)) +
          (Dd - slopeGd0 K Dd Dr s0 + (1 - s0) * Dr) * (0 + 1))) s0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Dd - slopeGd0 K Dd Dr s + (1 - s) * Dr)
        (0 - dgd0 + (0 - 1) * Dr) s0 :=
      ((hasDerivAt_const s0 Dd).sub hd_gd0).add
        (((hasDerivAt_const s0 1).sub (hasDerivAt_id s0)).mul_const Dr)
    have h2 : HasDerivAt (fun s : ℝ ↦ K - 1 + s) (0 + 1) s0 :=
      (hasDerivAt_const s0 (K - 1)).add (hasDerivAt_id s0)
    exact (h1.mul h2).const_mul c
  have hd_lr_den : HasDerivAt (fun s : ℝ ↦ K * (K - 2 + 2 * s)) (K * (0 + 2 * 1)) s0 :=
    ((hasDerivAt_const s0 (K - 2)).add ((hasDerivAt_id s0).const_mul 2)).const_mul K
  have hd_lr_raw :
      HasDerivAt (slopeLamR c K Dd Dr)
        ((c * (((0 - dgd0 + (0 - 1) * Dr) * (K - 1 + s0)) +
            (Dd - slopeGd0 K Dd Dr s0 + (1 - s0) * Dr) * (0 + 1)) * (K * (K - 2 + 2 * s0)) -
          c * ((Dd - slopeGd0 K Dd Dr s0 + (1 - s0) * Dr) * (K - 1 + s0)) * (K * (0 + 2 * 1))) /
          (K * (K - 2 + 2 * s0)) ^ 2) s0 :=
    hd_lr_num.div hd_lr_den hden_lr
  have hd_lr_zero :
      (c * (((0 - dgd0 + (0 - 1) * Dr) * (K - 1 + s0)) +
          (Dd - slopeGd0 K Dd Dr s0 + (1 - s0) * Dr) * (0 + 1)) * (K * (K - 2 + 2 * s0)) -
        c * ((Dd - slopeGd0 K Dd Dr s0 + (1 - s0) * Dr) * (K - 1 + s0)) * (K * (0 + 2 * 1))) /
        (K * (K - 2 + 2 * s0)) ^ 2 = 0 := by
    rw [hgd0_val0, hK2, hK1s, h1s]
    dsimp only [dgd0]
    field_simp
    ring
  have hd_lr : HasDerivAt (slopeLamR c K Dd Dr) 0 s0 := by
    rw [← hd_lr_zero]; exact hd_lr_raw
  have hd_ld : HasDerivAt (slopeLamD K Dd Dr bhat_d) (-dgd0 / (K * bhat_d)) s0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (Dd - slopeGd0 K Dd Dr s) / (K * bhat_d))
        ((0 - dgd0) / (K * bhat_d)) s0 :=
      ((hasDerivAt_const s0 Dd).sub hd_gd0).div_const (K * bhat_d)
    rw [show (0 - dgd0) / (K * bhat_d) = -dgd0 / (K * bhat_d) by ring] at h1
    exact h1
  have hd_pi_raw : HasDerivAt (slopePi c K Dd Dr bhat_d)
      ((-dgd0 / (K * bhat_d)) * slopeGd0 K Dd Dr s0 + slopeLamD K Dd Dr bhat_d s0 * dgd0 +
        (0 * (s0 * Dr) + slopeLamR c K Dd Dr s0 * (1 * Dr)) -
        (c / 2) * (2 * (slopeGd0 K Dd Dr s0 + s0 * Dr) ^ 1 * (dgd0 + 1 * Dr))) s0 := by
    have h1 := hd_ld.mul hd_gd0
    have h2 := hd_lr.mul ((hasDerivAt_id s0).mul_const Dr)
    have hsum := hd_gd0.add ((hasDerivAt_id s0).mul_const Dr)
    have h3 : HasDerivAt (fun s : ℝ ↦ (c / 2) * (slopeGd0 K Dd Dr s + s * Dr) ^ 2)
        ((c / 2) * (2 * (slopeGd0 K Dd Dr s0 + s0 * Dr) ^ 1 * (dgd0 + 1 * Dr))) s0 := by
      have hp : HasDerivAt (fun s : ℝ ↦ (slopeGd0 K Dd Dr s + s * Dr) ^ 2)
          ((↑(2 : ℕ) * (slopeGd0 K Dd Dr s0 + s0 * Dr) ^ (2 - 1)) * (dgd0 + 1 * Dr)) s0 :=
        hsum.pow 2
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using hp.const_mul (c / 2)
    exact (h1.add h2).sub h3
  set dpi : ℝ :=
    c * D * ((K + 1) * Dd + (K ^ 2 + 1 + K * (M + 1)) * Dr) /
      (K * (K - 1) * (M + 1) * (K + 1))
  have hpi_deriv_eq :
      ((-dgd0 / (K * bhat_d)) * slopeGd0 K Dd Dr s0 + slopeLamD K Dd Dr bhat_d s0 * dgd0 +
          (0 * (s0 * Dr) + slopeLamR c K Dd Dr s0 * (1 * Dr)) -
          (c / 2) * (2 * (slopeGd0 K Dd Dr s0 + s0 * Dr) ^ 1 * (dgd0 + 1 * Dr))) = dpi := by
    rw [hgd0_val0, hlamd_val0, hlamr_val0]
    have hbhat_eq : bhat_d = Dd / ((K + 1) * lamd0) := by
      rw [hlamd0_eq]
      have hb_ne : bhat_d ≠ 0 := hbhat_d.ne'
      have hDd_ne : Dd ≠ 0 := hDd.ne'
      field_simp
    rw [hbhat_eq, hlamd0_rel, hlamr0_eq]
    dsimp only [s0, dgd0, dpi]
    have hlamd_ne : lamd0 ≠ 0 := hlamd0_pos.ne'
    have hDd_ne : Dd ≠ 0 := hDd.ne'
    have hb_ne : bhat_d ≠ 0 := hbhat_d.ne'
    have hM0 : M ≠ 0 := by linarith
    field_simp
    rw [← hD_eq]
    ring
  have hd_pi : HasDerivAt (slopePi c K Dd Dr bhat_d) dpi s0 := by
    rw [← hpi_deriv_eq]; exact hd_pi_raw
  have hdpi_pos : 0 < dpi := by
    dsimp only [dpi]
    have h1 : 0 < (K + 1) * Dd := mul_pos hKp1 hDd
    have h2 : 0 < (K ^ 2 + 1 + K * (M + 1)) * Dr := by positivity
    have h3 : 0 < c * D * ((K + 1) * Dd + (K ^ 2 + 1 + K * (M + 1)) * Dr) :=
      mul_pos (mul_pos hc hD) (add_pos h1 h2)
    have h4 : 0 < K * (K - 1) * (M + 1) * (K + 1) := by positivity
    exact div_pos h3 h4
  exact ⟨hgd0_val0, hlamr_val0, hlamd_val0, hd_gd0.continuousAt, hd_pi, hdpi_pos⟩

/-- General impossibility of a symmetric interior sequential two-stage Nash equilibrium under slope
bidding (`Theorem \ref{strat_eqbm_wout_mpm_slope}`, `main.tex:719-725`): whenever
`|\mathcal{G}| \ge 3`, `|\mathcal{L}| \ge 1`, `c > 0`, `totalDemand d > 0`, symmetric day-ahead
slope `bhat_d > 0`, and interior day-ahead demand `0 < ∑ l, d_d l < totalDemand d`, no choice
of Stage-2 subgame solver `(rtSlope, rtPrice)` can make `(fun _ ↦ bhat_d, d_d)` a sequential
slope Nash equilibrium (`IsSlopeSequentialNash`). -/
theorem slopeSequential_no_symmetric_interior_nash [DecidableEq G] [DecidableEq L]
    [Fintype G] [Fintype L] [Nonempty L] (hG : 2 < Fintype.card G)
    {c : ℝ} (hc : 0 < c) {d : L → ℝ} (hd : 0 < totalDemand d)
    (rtSlope : (G → ℝ) → ℝ → G → ℝ) (rtPrice : (G → ℝ) → ℝ → ℝ)
    {bhat_d : ℝ} (hbhat_d : 0 < bhat_d) {d_d : L → ℝ}
    (hDd_pos : 0 < ∑ l : L, d_d l) (hDd_lt : ∑ l : L, d_d l < totalDemand d) :
    ¬ IsSlopeSequentialNash (fun _ : G ↦ c) d rtSlope rtPrice (fun _ ↦ bhat_d) d_d := by
  intro hseq
  have hrel := slopeSequential_stage1_lamd_rel hG hc rtSlope rtPrice hbhat_d hDd_pos hDd_lt hseq
  dsimp only at hrel
  rcases hrel with ⟨hlamd0_eq, hlamd0_rel⟩
  rw [isSlopeSequentialNash_def] at hseq
  rcases hseq with ⟨hrt_sub, -, hstage1⟩
  rw [GameTheory.isNashEquilibriumOn_iff] at hstage1
  rcases hstage1 with ⟨-, hbr⟩
  obtain ⟨j₀⟩ : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  set K : ℝ := (Fintype.card G : ℝ) - 1
  set M : ℝ := (Fintype.card L : ℝ)
  set D := totalDemand d
  set Dd := ∑ l : L, d_d l
  set Dr := D - Dd
  have hK : 2 ≤ K := by
    have : (3 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_le.mpr hG
    dsimp only [K]; linarith
  have hKp1 : 0 < K + 1 := by linarith
  have hM1 : 1 ≤ M := Nat.one_le_cast.mpr Fintype.card_pos
  have hDr_pos : 0 < Dr := sub_pos.mpr hDd_lt
  have hD_eq : Dd + Dr = D := by dsimp only [Dr]; ring
  let bd_vec : G → ℝ := fun _ ↦ bhat_d
  let lamd0 := slopeClearingPrice Dd bd_vec
  let lamr0 := (K / (K - 1)) * c * (D / (K + 1))
  have hderiv := slopeSequential_pi_hasDerivAt hK hM1 hc hd hDd_pos hDr_pos hD_eq hbhat_d
    hlamd0_eq rfl hlamd0_rel
  dsimp only at hderiv
  rcases hderiv with ⟨hgd0_val0, hlamr_val0, hlamd_val0, hcont_gd0, hd_pi, hdpi_pos⟩
  set s0 : ℝ := 1 / (K + 1)
  have hs0_pos : 0 < s0 := by positivity
  have hs0_lt : s0 < 1 / 2 := by rw [div_lt_div_iff₀ hKp1 two_pos]; linarith
  have hev_gd0_pos : ∀ᶠ s in 𝓝 s0, 0 < slopeGd0 K Dd Dr s := by
    have hval : 0 < slopeGd0 K Dd Dr s0 := by rw [hgd0_val0]; exact div_pos hDd_pos hKp1
    exact hcont_gd0.tendsto (Ioi_mem_nhds hval)
  have hev_gd0_lt : ∀ᶠ s in 𝓝 s0, slopeGd0 K Dd Dr s < Dd := by
    have hval : slopeGd0 K Dd Dr s0 < Dd := by rw [hgd0_val0, div_lt_iff₀ hKp1]; nlinarith
    exact hcont_gd0.tendsto (Iio_mem_nhds hval)
  have hev_slope_pos : ∀ᶠ s in 𝓝[>] s0,
      0 < (s - s0)⁻¹ * (slopePi c K Dd Dr bhat_d s - slopePi c K Dd Dr bhat_d s0) := by
    have htend : Tendsto (slope (slopePi c K Dd Dr bhat_d) s0) (𝓝[>] s0) (𝓝 _) :=
      hd_pi.tendsto_slope.mono_left (nhdsWithin_mono s0 fun _ hx ↦ ne_of_gt hx)
    refine (htend.eventually_const_lt hdpi_pos).mono fun s hs ↦ ?_
    simpa only [slope_def_field, smul_eq_mul, inv_mul_eq_div] using hs
  have hev_right : ∀ᶠ s in 𝓝[>] s0,
      0 < s ∧ s < 1 / 2 ∧ 0 < slopeGd0 K Dd Dr s ∧ slopeGd0 K Dd Dr s < Dd ∧
        0 < (s - s0)⁻¹ * (slopePi c K Dd Dr bhat_d s - slopePi c K Dd Dr bhat_d s0) ∧
        s0 < s := by
    refine ((((((eventually_gt_nhds hs0_pos).filter_mono nhdsWithin_le_nhds).and
      ((eventually_lt_nhds hs0_lt).filter_mono nhdsWithin_le_nhds)).and
      (hev_gd0_pos.filter_mono nhdsWithin_le_nhds)).and
      (hev_gd0_lt.filter_mono nhdsWithin_le_nhds)).and
      (hev_slope_pos.and self_mem_nhdsWithin)).mono fun s hs ↦ ?_
    exact ⟨hs.1.1.1.1, hs.1.1.1.2, hs.1.1.2, hs.1.2, hs.2.1, hs.2.2⟩
  obtain ⟨s₁, hs1_0, hs1_2, hgd1_pos, hgd1_lt, hslope1, hs0_lt_s1⟩ := hev_right.exists
  have hpi_gt : slopePi c K Dd Dr bhat_d s0 < slopePi c K Dd Dr bhat_d s₁ := by
    have hdiff_s : 0 < s₁ - s0 := sub_pos.mpr hs0_lt_s1
    have hmul : 0 < (s₁ - s0) *
        ((s₁ - s0)⁻¹ * (slopePi c K Dd Dr bhat_d s₁ - slopePi c K Dd Dr bhat_d s0)) :=
      mul_pos hdiff_s hslope1
    rw [← mul_assoc, mul_inv_cancel₀ hdiff_s.ne', one_mul] at hmul
    linarith
  have hpi_val0 :
      slopePi c K Dd Dr bhat_d s0 =
        slopeTwoStageUtility (fun _ ↦ c) d rtSlope rtPrice (Sum.inl j₀)
          (Sum.elim bd_vec d_d) := by
    rw [slopeTwoStageUtility_def]
    dsimp only
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hgd0_vec : (fun j : G ↦ slopeDispatch (bd_vec j) (slopeClearingPrice Dd bd_vec)) =
        fun _ ↦ Dd / (K + 1) := by
      ext j
      have hlam : slopeClearingPrice Dd bd_vec = Dd / ((K + 1) * bhat_d) := hlamd0_eq
      rw [slopeDispatch_def, hlam]
      change bhat_d * (Dd / ((K + 1) * bhat_d)) = Dd / (K + 1)
      have hb_ne : bhat_d ≠ 0 := hbhat_d.ne'
      field_simp
    have hsum_dd : ∑ l : L, d_d l = Dd := rfl
    have hsub_dr : totalDemand d - Dd = Dr := rfl
    have hsym := slopeRTSubgameNash_symmetric (G := G) hG hc (div_nonneg hDd_pos.le hKp1.le)
      hDr_pos
    dsimp only at hsym
    obtain ⟨hsub0, hpr0⟩ := hrt_sub (fun _ ↦ Dd / (K + 1)) Dr
      (fun _ ↦ div_nonneg hDd_pos.le hKp1.le) hDr_pos
    have huniq0 : rtSlope (fun _ ↦ Dd / (K + 1)) Dr =
        fun _ : G ↦ (K - 1) * Dr / (K * c * ((K + 1) * (Dd / (K + 1)) + Dr)) :=
      slopeRTSubgameNash_unique (fun _ ↦ hc) (fun _ ↦ div_nonneg hDd_pos.le hKp1.le)
        hDr_pos hsub0 hsym.1
    have hrtP0 : rtPrice (fun _ ↦ Dd / (K + 1)) Dr = lamr0 := by
      rw [hpr0, huniq0, hsym.2]
      dsimp only [lamr0]
      rw [← add_div, hD_eq]
    have hrtD0 :
        slopeDispatch (rtSlope (fun _ ↦ Dd / (K + 1)) Dr j₀) lamr0 = Dr / (K + 1) := by
      rw [slopeDispatch_def, huniq0]
      dsimp only [lamr0]
      have h1 : (K + 1) * (Dd / (K + 1)) + Dr = D := by
        rw [mul_div_cancel₀ _ hKp1.ne']; exact hD_eq
      rw [h1]
      have hKpos : 0 < K := by linarith
      have hK1ne : K - 1 ≠ 0 := by linarith
      field_simp
    have hgd0_j : slopeDispatch (bd_vec j₀) (slopeClearingPrice Dd bd_vec) = Dd / (K + 1) :=
      congrFun hgd0_vec j₀
    rw [hsum_dd, hsub_dr, hgd0_vec, hrtP0, hrtD0, hgd0_j, generatorProfit_def]
    have hlam_p : slopeClearingPrice Dd bd_vec = lamd0 := rfl
    rw [hlam_p, slopePi, hlamd_val0, hlamr_val0, hgd0_val0]
    have hs0_dr : s0 * Dr = Dr / (K + 1) := by dsimp only [s0]; ring
    rw [hs0_dr]
    dsimp only [lamd0, lamr0, bd_vec, s0]
    ring
  have hparam := gen_stage2_param_curve hG hc hDd_pos hDr_pos hs1_0 hs1_2 hgd1_pos.le hgd1_lt
    j₀ bhat_d hbhat_d
  dsimp only at hparam
  rcases hparam with ⟨hbdev_nn, hprice_dev, hdisp_dev, hgd_dev_nn, hrt_nash, hprice_r, hbr0_eq⟩
  set bdev : ℝ := bhat_d * (K * slopeGd0 K Dd Dr s₁) / (Dd - slopeGd0 K Dd Dr s₁)
  have hbr_le := hbr (Sum.inl j₀) bdev hbdev_nn
  have hupd_sum :
      ∑ l : L, Function.update (Sum.elim bd_vec d_d) (Sum.inl j₀) bdev (Sum.inr l) = Dd :=
    Finset.sum_congr rfl fun l _ ↦ Function.update_of_ne (by simp) _ _
  have hupd_b : (fun k : G ↦
      Function.update (Sum.elim bd_vec d_d) (Sum.inl j₀) bdev (Sum.inl k)) =
      Function.update bd_vec j₀ bdev := by
    ext k
    by_cases hk : k = j₀
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  let gd_dev : G → ℝ :=
    fun j ↦ if j = j₀ then slopeGd0 K Dd Dr s₁ else (Dd - slopeGd0 K Dd Dr s₁) / K
  let bhat_r_dev : G → ℝ := fun j ↦
    if j = j₀ then s₁ * Dr / slopeLamR c K Dd Dr s₁
    else ((1 - s₁) / K) * Dr / slopeLamR c K Dd Dr s₁
  have hgd_dev_eq : (fun j : G ↦ slopeDispatch (Function.update bd_vec j₀ bdev j)
      (slopeClearingPrice Dd (Function.update bd_vec j₀ bdev))) = gd_dev := funext hdisp_dev
  obtain ⟨hsub_dev, hpr_dev⟩ := hrt_sub gd_dev Dr hgd_dev_nn hDr_pos
  have huniq_dev : rtSlope gd_dev Dr = bhat_r_dev :=
    slopeRTSubgameNash_unique (fun _ ↦ hc) hgd_dev_nn hDr_pos hsub_dev hrt_nash
  have hrtP_dev : rtPrice gd_dev Dr = slopeLamR c K Dd Dr s₁ := by
    rw [hpr_dev, huniq_dev]; exact hprice_r
  have hrtD0_dev :
      slopeDispatch (rtSlope gd_dev Dr j₀) (rtPrice gd_dev Dr) = s₁ * Dr := by
    rw [huniq_dev, hrtP_dev, slopeDispatch_def]; exact hbr0_eq
  have hutil_dev : slopeTwoStageUtility (fun _ ↦ c) d rtSlope rtPrice (Sum.inl j₀)
      (Function.update (Sum.elim bd_vec d_d) (Sum.inl j₀) bdev) = slopePi c K Dd Dr bhat_d s₁ := by
    rw [slopeTwoStageUtility_def]
    dsimp only
    rw [hupd_sum]
    simp_rw [hupd_b, congrFun hupd_b _]
    have hdisp0 :
        slopeDispatch (Function.update bd_vec j₀ bdev j₀)
          (slopeClearingPrice Dd (Function.update bd_vec j₀ bdev)) =
          slopeGd0 K Dd Dr s₁ := by
      have h := hdisp_dev j₀
      simpa only [↓reduceIte] using h
    have hpr0' :
        slopeClearingPrice Dd (Function.update bd_vec j₀ bdev) =
          (Dd - slopeGd0 K Dd Dr s₁) / (K * bhat_d) := hprice_dev
    change generatorProfit c
      (slopeDispatch (Function.update bd_vec j₀ bdev j₀)
        (slopeClearingPrice Dd (Function.update bd_vec j₀ bdev)))
      (slopeDispatch (rtSlope (fun j ↦ slopeDispatch (Function.update bd_vec j₀ bdev j)
        (slopeClearingPrice Dd (Function.update bd_vec j₀ bdev))) (totalDemand d - Dd) j₀)
        (rtPrice (fun j ↦ slopeDispatch (Function.update bd_vec j₀ bdev j)
          (slopeClearingPrice Dd (Function.update bd_vec j₀ bdev))) (totalDemand d - Dd)))
      (slopeClearingPrice Dd (Function.update bd_vec j₀ bdev))
      (rtPrice (fun j ↦ slopeDispatch (Function.update bd_vec j₀ bdev j)
        (slopeClearingPrice Dd (Function.update bd_vec j₀ bdev))) (totalDemand d - Dd)) =
      slopePi c K Dd Dr bhat_d s₁
    have hsub_dr : totalDemand d - Dd = Dr := rfl
    rw [hsub_dr, hgd_dev_eq, hrtD0_dev, hrtP_dev, hdisp0, hpr0', generatorProfit_def,
      slopePi, slopeLamD]
    ring
  rw [← hpi_val0, hutil_dev] at hbr_le
  linarith

/-- General refutation of `Theorem \ref{strat_eqbm_wout_mpm_slope}` under sequential two-stage
slope bidding (`IsSlopeSequentialNash`): for all `|G| > 2`, nonempty `L`, `c > 0`, and
`totalDemand d > 0`, the claimed profile `\eqref{strat_eqbm_wout_mpm_slope_eq}` is not a
sequential slope Nash equilibrium under any Stage-2 subgame solver `(rtSlope, rtPrice)`. -/
theorem slopeNash_claimed_not_sequential [DecidableEq G] [DecidableEq L]
    [Fintype G] [Fintype L] [Nonempty L] (hG : 2 < Fintype.card G)
    {c : ℝ} (hc : 0 < c) {d : L → ℝ} (hd : 0 < totalDemand d)
    (rtSlope : (G → ℝ) → ℝ → G → ℝ) (rtPrice : (G → ℝ) → ℝ → ℝ) :
    let bd0 := slopeNashClaimedBetaD c (Fintype.card G) (Fintype.card L)
    let dd0 := fun _ : L ↦ slopeNashClaimedLoadDA (Fintype.card G) (Fintype.card L) (totalDemand d)
    ¬ IsSlopeSequentialNash (fun _ : G ↦ c) d rtSlope rtPrice (fun _ ↦ bd0) dd0 := by
  dsimp only
  set N : ℝ := (Fintype.card G : ℝ)
  set M : ℝ := (Fintype.card L : ℝ)
  have hN3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hG
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr Fintype.card_pos
  have hbd_pos : 0 < slopeNashClaimedBetaD c (Fintype.card G) (Fintype.card L) := by
    rw [slopeNashClaimedBetaD_def]
    have h1 : 0 < M * (N - 1) + 1 := by nlinarith
    have h2 : 0 < M * (N - 1) := by nlinarith
    have h3 : 0 < N - 2 := by linarith
    have h4 : 0 < N - 1 := by linarith
    have h5 : 0 < 1 / c := one_div_pos.mpr hc
    change 0 < ((M * (N - 1) + 1) / (M * (N - 1))) * ((N - 2) / (N - 1)) * (1 / c)
    positivity
  have hDd_sum :
      ∑ _ : L, slopeNashClaimedLoadDA (Fintype.card G) (Fintype.card L) (totalDemand d) =
        ((M * (N - 1) + 1) / ((M + 1) * (N - 1))) * totalDemand d := by
    rw [slopeNashClaimedLoadDA_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hMne : M ≠ 0 := by linarith
    have hN1ne : N - 1 ≠ 0 := by linarith
    have hM1ne : M + 1 ≠ 0 := by linarith
    dsimp only [M, N] at hMne hN1ne hM1ne ⊢
    field_simp
  have hDd_pos :
      0 < ∑ _ : L, slopeNashClaimedLoadDA (Fintype.card G) (Fintype.card L) (totalDemand d) := by
    rw [hDd_sum]
    have h1 : 0 < (M * (N - 1) + 1) / ((M + 1) * (N - 1)) := by
      have hn : 0 < M * (N - 1) + 1 := by nlinarith
      have hd' : 0 < (M + 1) * (N - 1) := by nlinarith
      exact div_pos hn hd'
    exact mul_pos h1 hd
  have hDd_lt :
      ∑ _ : L, slopeNashClaimedLoadDA (Fintype.card G) (Fintype.card L) (totalDemand d) <
        totalDemand d := by
    rw [hDd_sum]
    have hfrac : (M * (N - 1) + 1) / ((M + 1) * (N - 1)) < 1 := by
      rw [div_lt_one (by nlinarith)]
      linarith
    nlinarith
  exact slopeSequential_no_symmetric_interior_nash hG hc hd rtSlope rtPrice
    hbd_pos hDd_pos hDd_lt

end SlopeImpossibility

end Papers.arxiv_2308_05570
