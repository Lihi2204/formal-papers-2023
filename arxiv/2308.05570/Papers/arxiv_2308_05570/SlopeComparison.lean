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
public import Papers.arxiv_2308_05570.MarketAnalysis

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slope Counterexamples, PJM/IEEE-300 Study & Non-Vacuity (Section 6)

This module completes Section 6 and intended-domain non-vacuity
verification for *Intercept Function and Quantity Bidding in Two-stage Electricity Market with
Market Power Mitigation* (`arXiv:2308.05570`), providing:

1. **Simultaneous and explicit sequential counterexamples for
   `Theorem \ref{strat_eqbm_wout_mpm_slope}` (`main.tex:719-725`)**:
   - `slopeNash_claimed_not_simultaneous` and `slopeNash_claimed_not_simultaneous_general`:
     explicit counterexample (`|G| = 3`, `|L| = 1`, `c = 1`, `d_1 = 1`) and general refutation under
     simultaneous two-stage slope bidding (`IsSlopeSimultaneousNash`), because load optimality
     forces equal clearing prices $\lambda^d = \lambda^r$, whereas the claimed prices satisfy
     $\lambda^d = \frac{|\mathcal{L}|}{|\mathcal{L}|+1}\lambda^r < \lambda^r$.
   - `slopeNash_claimed_sequential_counterexample`: explicit counterexample on `Fin 3, Fin 1`,
     $c = 1, d_1 = 1$ valid for *every* Stage-2 subgame equilibrium solver `(rtSlope, rtPrice)`:
     generator `0` strictly raises its profit from `1 / 12` to `9091 / 96100` by deviating to
     $\hat{b}_0^d = 13 / 43$.
   (The general sequential impossibility theorem is in `SlopeImpossibility`.)
2. **PJM / IEEE 300-bus numerical study (`main.tex:727-747`)**: `pjmDemand`, `pjm_totalDemand`,
   and `pjm_ieee300_comparison` verifying total demand $332\,\mathrm{MW}$ and comparing standard
   and DA-MPM profit/payment ratios and day-ahead load shares at $c = 0.1$, $\epsilon = 0.025$,
   $b \in \{(c+\epsilon)^{-1}, c^{-1}, (c-\epsilon)^{-1}\}$.
3. **Intended-domain non-vacuity (`intendedDomain_nonvacuity`)**: concrete simultaneous witnesses
   on non-degenerate 3-generator, 2-load markets with heterogeneous and homogeneous positive costs
   for all seven market equilibrium predicates.

## Source correspondence

Anchored to `main.tex` (Section 6):
- Lines 719–725.
- Lines 727–747: PJM/IEEE 300-bus case study and normalized profit/payment comparisons.

## Formalization Notes

3. `Theorem \ref{strat_eqbm_wout_mpm_slope}` (`main.tex:719-725`): the claimed symmetric slope
   profile `\eqref{strat_eqbm_wout_mpm_slope_eq}` violates both simultaneous and sequential Nash
   conditions (see also `SlopeImpossibility`).
-/

@[expose] public section

namespace Papers.arxiv_2308_05570

open GameTheory Finset
open scoped BigOperators

section SlopeCounterexamples

variable {G L : Type*}

/-- Explicit simultaneous-game counterexample to `Theorem \ref{strat_eqbm_wout_mpm_slope}`
(`main.tex:719-725`): for `|G| = 3`, `|L| = 1`, `c_j = 1`, `d_1 = 1`, the claimed profile
(`\hat{b}^d = 3/4`, `\hat{b}^r = 1/8`, `d_1^d = 3/4`) fails `IsSlopeSimultaneousNash` because load
`0` strictly reduces its payment (raising utility from `-5/12` to `-8/21`) by deviating to
`d_0^d = 6/7`. -/
theorem slopeNash_claimed_not_simultaneous :
    let c : Fin 3 → ℝ := fun _ ↦ 1
    let d : Fin 1 → ℝ := fun _ ↦ 1
    let bhat_d : Fin 3 → ℝ := fun _ ↦ slopeNashClaimedBetaD 1 3 1
    let bhat_r : Fin 3 → ℝ := fun _ ↦ slopeNashClaimedBetaR 1 3 1
    let d_d : Fin 1 → ℝ := fun _ ↦ slopeNashClaimedLoadDA 3 1 (totalDemand d)
    ¬ IsSlopeSimultaneousNash c d bhat_d bhat_r d_d := by
  dsimp only
  intro hne
  rw [isSlopeSimultaneousNash_def] at hne
  rcases hne with ⟨_, _, hne_on⟩
  rw [GameTheory.isNashEquilibriumOn_iff] at hne_on
  rcases hne_on with ⟨-, hbr⟩
  have hle := hbr (Sum.inr (0 : Fin 1)) (6 / 7 : ℝ) (Set.mem_univ _)
  have hbd : slopeNashClaimedBetaD 1 3 1 = 3 / 4 := by
    simp only [slopeNashClaimedBetaD_def]; norm_num
  have hbr_v : slopeNashClaimedBetaR 1 3 1 = 1 / 8 := by
    simp only [slopeNashClaimedBetaR_def]; norm_num
  have hdd : slopeNashClaimedLoadDA 3 1 (totalDemand (fun _ : Fin 1 ↦ (1 : ℝ))) = 3 / 4 := by
    simp only [slopeNashClaimedLoadDA_def, totalDemand_def, Fin.sum_univ_one]; norm_num
  let strat0 : (q : Fin 3 ⊕ Fin 1) → Sum.casesOn q (fun _ ↦ ℝ × ℝ) (fun _ ↦ ℝ) :=
    fun q ↦ match q with
      | Sum.inl _ => (slopeNashClaimedBetaD 1 3 1, slopeNashClaimedBetaR 1 3 1)
      | Sum.inr _ => slopeNashClaimedLoadDA 3 1 (totalDemand (fun _ : Fin 1 ↦ (1 : ℝ)))
  have hstrat_r : strat0 (Sum.inr 0) = 3 / 4 := hdd
  have hstrat_l : ∀ k : Fin 3, strat0 (Sum.inl k) = (3 / 4, 1 / 8) := fun _ ↦ by
    dsimp only [strat0]; rw [hbd, hbr_v]
  have hcur :
      (-loadPayment (1 : ℝ) (strat0 (Sum.inr 0))
        (slopeClearingPrice (∑ m : Fin 1, strat0 (Sum.inr m))
          (fun k : Fin 3 ↦ (strat0 (Sum.inl k)).1))
        (slopeClearingPrice (totalDemand (fun _ : Fin 1 ↦ (1 : ℝ)) -
            ∑ m : Fin 1, strat0 (Sum.inr m))
          (fun k : Fin 3 ↦ (strat0 (Sum.inl k)).2))) = -(5 / 12 : ℝ) := by
    simp only [Fin.sum_univ_one, hstrat_r, hstrat_l, totalDemand_def, slopeClearingPrice_def,
      loadPayment_def, Fin.sum_univ_three]
    norm_num
  have hupd_r : Function.update strat0 (Sum.inr 0) (6 / 7 : ℝ) (Sum.inr 0) = (6 / 7 : ℝ) := by
    simp [Function.update]
  have hupd_l : ∀ k : Fin 3,
      Function.update strat0 (Sum.inr 0) (6 / 7 : ℝ) (Sum.inl k) = (3 / 4, 1 / 8) := fun k ↦ by
    simp [Function.update, strat0, hbd, hbr_v]
  have hdev :
      (-loadPayment (1 : ℝ) (Function.update strat0 (Sum.inr 0) (6 / 7 : ℝ) (Sum.inr 0))
        (slopeClearingPrice
          (∑ m : Fin 1, Function.update strat0 (Sum.inr 0) (6 / 7 : ℝ) (Sum.inr m))
          (fun k : Fin 3 ↦
            (Function.update strat0 (Sum.inr 0) (6 / 7 : ℝ) (Sum.inl k)).1))
        (slopeClearingPrice (totalDemand (fun _ : Fin 1 ↦ (1 : ℝ)) -
            ∑ m : Fin 1, Function.update strat0 (Sum.inr 0) (6 / 7 : ℝ) (Sum.inr m))
          (fun k : Fin 3 ↦
            (Function.update strat0 (Sum.inr 0) (6 / 7 : ℝ) (Sum.inl k)).2))) =
        -(8 / 21 : ℝ) := by
    simp only [Fin.sum_univ_one, hupd_r, hupd_l, totalDemand_def, slopeClearingPrice_def,
      loadPayment_def, Fin.sum_univ_three]
    norm_num
  change (-loadPayment (1 : ℝ) (Function.update strat0 (Sum.inr 0) (6 / 7 : ℝ) (Sum.inr 0))
        (slopeClearingPrice
          (∑ m : Fin 1, Function.update strat0 (Sum.inr 0) (6 / 7 : ℝ) (Sum.inr m))
          (fun k : Fin 3 ↦
            (Function.update strat0 (Sum.inr 0) (6 / 7 : ℝ) (Sum.inl k)).1))
        (slopeClearingPrice (totalDemand (fun _ : Fin 1 ↦ (1 : ℝ)) -
            ∑ m : Fin 1, Function.update strat0 (Sum.inr 0) (6 / 7 : ℝ) (Sum.inr m))
          (fun k : Fin 3 ↦
            (Function.update strat0 (Sum.inr 0) (6 / 7 : ℝ) (Sum.inl k)).2))) ≤
      (-loadPayment (1 : ℝ) (strat0 (Sum.inr 0))
        (slopeClearingPrice (∑ m : Fin 1, strat0 (Sum.inr m))
          (fun k : Fin 3 ↦ (strat0 (Sum.inl k)).1))
        (slopeClearingPrice (totalDemand (fun _ : Fin 1 ↦ (1 : ℝ)) -
            ∑ m : Fin 1, strat0 (Sum.inr m))
          (fun k : Fin 3 ↦ (strat0 (Sum.inl k)).2))) at hle
  linarith

/-- General refutation of `Theorem \ref{strat_eqbm_wout_mpm_slope}` under simultaneous two-stage
slope bidding (`IsSlopeSimultaneousNash`): for all `|G| > 2`, nonempty `L`, `c > 0`, and
`totalDemand d ≠ 0`, the claimed profile `\eqref{strat_eqbm_wout_mpm_slope_eq}` is never a
simultaneous Nash equilibrium because the load first-order conditions force equal clearing
prices $\lambda^d = \lambda^r$, contradicting $\lambda^d = \frac{|\mathcal{L}|}{|\mathcal{L}|+1}
\lambda^r$. -/
theorem slopeNash_claimed_not_simultaneous_general [DecidableEq G] [DecidableEq L]
    [Fintype G] [Fintype L] [Nonempty L] (hG : 2 < Fintype.card G)
    {c : ℝ} (hc : 0 < c) {d : L → ℝ} (hd : totalDemand d ≠ 0) :
    let bd0 := slopeNashClaimedBetaD c (Fintype.card G) (Fintype.card L)
    let br0 := slopeNashClaimedBetaR c (Fintype.card G) (Fintype.card L)
    let dd0 := fun _ : L ↦ slopeNashClaimedLoadDA (Fintype.card G) (Fintype.card L) (totalDemand d)
    ¬ IsSlopeSimultaneousNash (fun _ : G ↦ c) d (fun _ ↦ bd0) (fun _ ↦ br0) dd0 := by
  dsimp only
  intro hne
  rw [isSlopeSimultaneousNash_def] at hne
  rcases hne with ⟨hBd_pos, hBr_pos, hne_on⟩
  rw [GameTheory.isNashEquilibriumOn_iff] at hne_on
  rcases hne_on with ⟨-, hbr⟩
  set N : ℝ := (Fintype.card G : ℝ)
  set M : ℝ := (Fintype.card L : ℝ)
  have hN3_nat : 3 ≤ Fintype.card G := hG
  have hN3 : (3 : ℝ) ≤ N := by simpa [N] using (Nat.cast_le (α := ℝ)).mpr hN3_nat
  have hM1_nat : 1 ≤ Fintype.card L := Fintype.card_pos
  have hM1 : (1 : ℝ) ≤ M := by simpa [M] using (Nat.cast_le (α := ℝ)).mpr hM1_nat
  have hN0 : N ≠ 0 := by linarith
  have hN1 : N - 1 ≠ 0 := by linarith
  have hN2 : N - 2 ≠ 0 := by linarith
  have hM0 : M ≠ 0 := by linarith
  have hM1ne : M + 1 ≠ 0 := by linarith
  have hcne : c ≠ 0 := hc.ne'
  let bd0 := slopeNashClaimedBetaD c (Fintype.card G) (Fintype.card L)
  let br0 := slopeNashClaimedBetaR c (Fintype.card G) (Fintype.card L)
  let dd0_val := slopeNashClaimedLoadDA (Fintype.card G) (Fintype.card L) (totalDemand d)
  let Bd : ℝ := ∑ _ : G, bd0
  let Br : ℝ := ∑ _ : G, br0
  have hBd_pos' : 0 < Bd := hBd_pos
  have hBr_pos' : 0 < Br := hBr_pos
  have hBd_ne : Bd ≠ 0 := hBd_pos'.ne'
  have hBr_ne : Br ≠ 0 := hBr_pos'.ne'
  let Dd : ℝ := ∑ _ : L, dd0_val
  let Dr : ℝ := totalDemand d - Dd
  let lam_d := Dd / Bd
  let lam_r := Dr / Br
  have hload_foc : ∀ l : L, lam_d - lam_r + dd0_val / Bd - (d l - dd0_val) / Br = 0 := fun l ↦ by
    set L0 := lam_d - lam_r + dd0_val / Bd - (d l - dd0_val) / Br
    set Q0 := 1 / Bd + 1 / Br
    have hQpos : 0 < Q0 := by positivity
    let strat0 : (q : G ⊕ L) → Sum.casesOn q (fun _ ↦ ℝ × ℝ) (fun _ ↦ ℝ) :=
      fun q ↦ match q with | Sum.inl _ => (bd0, br0) | Sum.inr _ => dd0_val
    have hexp : ∀ δ : ℝ,
        (-loadPayment (d l) (dd0_val + δ) ((Dd + δ) / Bd) ((Dr - δ) / Br)) -
          (-loadPayment (d l) dd0_val lam_d lam_r) = -(L0 * δ + Q0 * δ ^ 2) := fun δ ↦ by
      dsimp only [L0, Q0, lam_d, lam_r]
      simp only [loadPayment_def]
      field_simp
      ring
    have hle_quad : ∀ δ : ℝ, -(L0 * δ) ≤ Q0 * δ ^ 2 := fun δ ↦ by
      have hdev := hbr (Sum.inr l) (dd0_val + δ) (Set.mem_univ _)
      have hupd_sum :
          ∑ m : L, Function.update strat0 (Sum.inr l) (dd0_val + δ) (Sum.inr m) = Dd + δ := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun m : L ↦ Function.update strat0 (Sum.inr l) (dd0_val + δ) (Sum.inr m))
          (Finset.mem_univ l)]
        have hself : Function.update strat0 (Sum.inr l) (dd0_val + δ) (Sum.inr l) =
            dd0_val + δ := by
          simp [Function.update]
        have hrest :
            ∑ m ∈ Finset.univ.erase l,
              Function.update strat0 (Sum.inr l) (dd0_val + δ) (Sum.inr m) =
                ∑ _ ∈ Finset.univ.erase l, dd0_val :=
          Finset.sum_congr rfl fun m hm ↦ by
            have hne : m ≠ l := Finset.ne_of_mem_erase hm
            simp [Function.update, hne, strat0]
        rw [hself, hrest]
        have hsum_dd : dd0_val + ∑ _ ∈ Finset.univ.erase l, dd0_val = Dd :=
          Finset.add_sum_erase Finset.univ (fun _ : L ↦ dd0_val) (Finset.mem_univ l)
        linarith
      have hupd_l : ∀ k : G, Function.update strat0 (Sum.inr l) (dd0_val + δ) (Sum.inl k) =
          (bd0, br0) := fun k ↦ by
        simp [Function.update, strat0]
      have hupd_at : Function.update strat0 (Sum.inr l) (dd0_val + δ) (Sum.inr l) =
          dd0_val + δ := by
        simp [Function.update]
      change (-loadPayment (d l) (Function.update strat0 (Sum.inr l) (dd0_val + δ) (Sum.inr l))
            (slopeClearingPrice
              (∑ m : L, Function.update strat0 (Sum.inr l) (dd0_val + δ) (Sum.inr m))
              (fun k : G ↦ (Function.update strat0 (Sum.inr l) (dd0_val + δ) (Sum.inl k)).1))
            (slopeClearingPrice
              (totalDemand d -
                ∑ m : L, Function.update strat0 (Sum.inr l) (dd0_val + δ) (Sum.inr m))
              (fun k : G ↦ (Function.update strat0 (Sum.inr l) (dd0_val + δ) (Sum.inl k)).2))) ≤
          (-loadPayment (d l) dd0_val lam_d lam_r) at hdev
      rw [hupd_at, hupd_sum] at hdev
      have hbd_eq :
          slopeClearingPrice (Dd + δ)
            (fun k : G ↦ (Function.update strat0 (Sum.inr l) (dd0_val + δ) (Sum.inl k)).1) =
            (Dd + δ) / Bd := by
        simp_rw [hupd_l, slopeClearingPrice_def, Bd]
      have hbr_eq :
          slopeClearingPrice (totalDemand d - (Dd + δ))
            (fun k : G ↦ (Function.update strat0 (Sum.inr l) (dd0_val + δ) (Sum.inl k)).2) =
            (Dr - δ) / Br := by
        simp_rw [hupd_l, slopeClearingPrice_def, Br, Dr]
        ring
      rw [hbd_eq, hbr_eq] at hdev
      linarith [hexp δ]
    by_contra hne0
    have h := hle_quad (-L0 / (2 * Q0))
    have hcontra : -(L0 * (-L0 / (2 * Q0))) - Q0 * (-L0 / (2 * Q0)) ^ 2 = L0 ^ 2 / (4 * Q0) := by
      have hQne : Q0 ≠ 0 := hQpos.ne'
      field_simp; ring
    have hpos : 0 < L0 ^ 2 / (4 * Q0) := div_pos (sq_pos_of_ne_zero hne0) (by linarith)
    linarith
  have hsum_foc := Finset.sum_eq_zero (s := (Finset.univ : Finset L)) fun l _ ↦ hload_foc l
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.sum_div, ← totalDemand_def] at hsum_foc
  have hDd_mul : (Fintype.card L : ℝ) * dd0_val = Dd := by
    simp only [Dd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hDd_mul] at hsum_foc
  have h1 : (Fintype.card L : ℝ) * (dd0_val / Bd) = Dd / Bd := by
    rw [← mul_div_assoc, hDd_mul]
  rw [h1] at hsum_foc
  have hlam_eq : lam_d = lam_r := by
    have h2 : (totalDemand d - Dd) / Br = lam_r := rfl
    have h3 : Dd / Bd = lam_d := rfl
    rw [h2, h3] at hsum_foc
    have hdiff : ((Fintype.card L : ℝ) + 1) * (lam_d - lam_r) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hL | h0
    · exact absurd hL hM1ne
    · exact sub_eq_zero.mp h0
  have hBd_val :
      Bd = N * (((M * (N - 1) + 1) / (M * (N - 1))) * ((N - 2) / (N - 1)) * (1 / c)) := by
    simp only [Bd, bd0, slopeNashClaimedBetaD_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      N, M]
  have hBr_val : Br = N * ((1 / (M + 1)) * ((N - 2) / (N - 1)) ^ 2 * (1 / c)) := by
    simp only [Br, br0, slopeNashClaimedBetaR_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      N, M]
  have hDd_val : Dd = M * (((M * (N - 1) + 1) / (M * (M + 1) * (N - 1))) * totalDemand d) := by
    simp only [Dd, dd0_val, slopeNashClaimedLoadDA_def, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, N, M]
  have hdiff_val : lam_d - lam_r = -(N - 1) / ((M + 1) * N * (N - 2)) * c * totalDemand d := by
    dsimp only [lam_d, lam_r, Dr]
    rw [hBd_val, hBr_val, hDd_val]
    have hMN1 : M * (N - 1) + 1 ≠ 0 := by nlinarith
    have hbd_ne' :
        N * (((M * (N - 1) + 1) / (M * (N - 1))) * ((N - 2) / (N - 1)) * (1 / c)) ≠ 0 := by
      rw [← hBd_val]; exact hBd_ne
    have hbr_ne' : N * ((1 / (M + 1)) * ((N - 2) / (N - 1)) ^ 2 * (1 / c)) ≠ 0 := by
      rw [← hBr_val]; exact hBr_ne
    field_simp
    ring
  have hzero : -(N - 1) / ((M + 1) * N * (N - 2)) * c * totalDemand d = 0 := by
    rw [← hdiff_val, hlam_eq, sub_self]
  have hcoeff_ne : -(N - 1) / ((M + 1) * N * (N - 2)) * c ≠ 0 :=
    mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hN1) (mul_ne_zero (mul_ne_zero hM1ne hN0) hN2)) hcne
  exact hd ((mul_eq_zero.mp hzero).resolve_left hcoeff_ne)

private lemma fin3_stage2_dev_solution {u d_r x s_dev : ℝ}
    (hx1 : x ≤ 1) (hdr : 0 < d_r) (hu : 0 ≤ u)
    (hs0 : 0 < s_dev) (hs2 : s_dev < 1 / 2)
    (hs_foc : (((1 + s_dev) / (4 * s_dev)) * ((1 - x) * u + (1 - s_dev) * d_r) *
        ((1 - 2 * s_dev) / (1 - s_dev))) = x * u + s_dev * d_r) :
    let g_d : Fin 3 → ℝ := fun j ↦ if j = 0 then x * u else ((1 - x) / 2) * u
    let lam_r : ℝ := ((1 + s_dev) / (4 * s_dev)) * ((1 - x) * u + (1 - s_dev) * d_r)
    let bhat_r : Fin 3 → ℝ := fun j ↦
      if j = 0 then s_dev * d_r / lam_r else ((1 - s_dev) / 2) * d_r / lam_r
    IsSlopeRTSubgameNash (fun _ ↦ 1) g_d d_r bhat_r ∧
      slopeClearingPrice d_r bhat_r = lam_r ∧
      bhat_r 0 * lam_r = s_dev * d_r := by
  dsimp only
  have h4s : 4 * s_dev ≠ 0 := by linarith
  have hs1 : 1 - s_dev ≠ 0 := by linarith
  have h1s : 1 + s_dev ≠ 0 := by linarith
  have hr_pos : 0 < (1 - x) * u + (1 - s_dev) * d_r := by
    have h1 : 0 ≤ (1 - x) * u := mul_nonneg (by linarith) hu
    have h2 : 0 < (1 - s_dev) * d_r := mul_pos (by linarith) hdr
    linarith
  have hlam_pos : 0 < ((1 + s_dev) / (4 * s_dev)) * ((1 - x) * u + (1 - s_dev) * d_r) :=
    mul_pos (div_pos (by linarith) (by linarith)) hr_pos
  have hlam_ne : (((1 + s_dev) / (4 * s_dev)) * ((1 - x) * u + (1 - s_dev) * d_r)) ≠ 0 :=
    hlam_pos.ne'
  set lam_r := ((1 + s_dev) / (4 * s_dev)) * ((1 - x) * u + (1 - s_dev) * d_r)
  let g_d : Fin 3 → ℝ := fun j ↦ if j = 0 then x * u else ((1 - x) / 2) * u
  let bhat_r : Fin 3 → ℝ := fun j ↦
    if j = 0 then s_dev * d_r / lam_r else ((1 - s_dev) / 2) * d_r / lam_r
  have hb0 : bhat_r 0 = s_dev * d_r / lam_r := by simp [bhat_r]
  have hb1 : bhat_r 1 = ((1 - s_dev) / 2) * d_r / lam_r := by simp [bhat_r]
  have hb2 : bhat_r 2 = ((1 - s_dev) / 2) * d_r / lam_r := by simp [bhat_r]
  have hg0 : g_d 0 = x * u := by simp [g_d]
  have hg1 : g_d 1 = ((1 - x) / 2) * u := by simp [g_d]
  have hg2 : g_d 2 = ((1 - x) / 2) * u := by simp [g_d]
  have hsum_b : ∑ j : Fin 3, bhat_r j = d_r / lam_r := by
    rw [Fin.sum_univ_three, hb0, hb1, hb2]
    field_simp
    ring
  have hB_pos : 0 < ∑ j : Fin 3, bhat_r j := by rw [hsum_b]; exact div_pos hdr hlam_pos
  have hprice : slopeClearingPrice d_r bhat_r = lam_r := by
    rw [slopeClearingPrice_def, hsum_b]
    field_simp
  refine ⟨?_, hprice, ?_⟩
  · rw [isSlopeRTSubgameNash_iff (fun _ ↦ one_pos) hdr]
    have hnn : ∀ j : Fin 3, 0 ≤ bhat_r j := fun j ↦ by
      fin_cases j <;> dsimp only [bhat_r]
      · exact div_nonneg (mul_nonneg hs0.le hdr.le) hlam_pos.le
      · have : 0 ≤ 1 - s_dev := by linarith
        positivity
      · have : 0 ≤ 1 - s_dev := by linarith
        positivity
    have hlt : ∀ j : Fin 3, bhat_r j < ∑ k : Fin 3, bhat_r k := fun j ↦ by
      rw [hsum_b]
      fin_cases j
      · change bhat_r 0 < d_r / lam_r
        rw [hb0]; exact div_lt_div_of_pos_right (by nlinarith) hlam_pos
      · change bhat_r 1 < d_r / lam_r
        rw [hb1]; exact div_lt_div_of_pos_right (by nlinarith) hlam_pos
      · change bhat_r 2 < d_r / lam_r
        rw [hb2]; exact div_lt_div_of_pos_right (by nlinarith) hlam_pos
    have hother_foc :
        lam_r * ((1 - 2 * ((1 - s_dev) / 2)) / (1 - (1 - s_dev) / 2)) =
          ((1 - x) / 2) * u + ((1 - s_dev) / 2) * d_r := by
      have hden_ne : 1 - (1 - s_dev) / 2 ≠ 0 := by linarith
      have hfrac : (1 - 2 * ((1 - s_dev) / 2)) / (1 - (1 - s_dev) / 2) =
          2 * s_dev / (1 + s_dev) := by
        rw [div_eq_div_iff hden_ne h1s]
        ring
      rw [hfrac]
      dsimp only [lam_r]
      field_simp
      ring
    refine ⟨hnn, hB_pos, hlt, fun j ↦ ⟨fun h0 ↦ absurd h0 ?_, fun _ ↦ ?_⟩⟩
    · fin_cases j <;> dsimp only [bhat_r]
      · exact (div_pos (mul_pos hs0 hdr) hlam_pos).ne'
      · exact (div_pos (mul_pos (by linarith) hdr) hlam_pos).ne'
      · exact (div_pos (mul_pos (by linarith) hdr) hlam_pos).ne'
    · rw [hprice, hsum_b]
      fin_cases j
      · have hs_j : bhat_r 0 / (d_r / lam_r) = s_dev := by
          rw [hb0]; field_simp
        change lam_r * ((1 - 2 * (bhat_r 0 / (d_r / lam_r))) /
            (1 - bhat_r 0 / (d_r / lam_r))) = 1 * (g_d 0 + (bhat_r 0 / (d_r / lam_r)) * d_r)
        rw [hs_j, one_mul, hg0]
        exact hs_foc
      · have hs_j : bhat_r 1 / (d_r / lam_r) = (1 - s_dev) / 2 := by
          rw [hb1]; field_simp
        change lam_r * ((1 - 2 * (bhat_r 1 / (d_r / lam_r))) /
            (1 - bhat_r 1 / (d_r / lam_r))) = 1 * (g_d 1 + (bhat_r 1 / (d_r / lam_r)) * d_r)
        rw [hs_j, one_mul, hg1]
        exact hother_foc
      · have hs_j : bhat_r 2 / (d_r / lam_r) = (1 - s_dev) / 2 := by
          rw [hb2]; field_simp
        change lam_r * ((1 - 2 * (bhat_r 2 / (d_r / lam_r))) /
            (1 - bhat_r 2 / (d_r / lam_r))) = 1 * (g_d 2 + (bhat_r 2 / (d_r / lam_r)) * d_r)
        rw [hs_j, one_mul, hg2]
        exact hother_foc
  · change bhat_r 0 * lam_r = s_dev * d_r
    rw [hb0]
    exact div_mul_cancel₀ _ hlam_ne

/-- Explicit sequential-game counterexample to `Theorem \ref{strat_eqbm_wout_mpm_slope}`
(`main.tex:719-725`): on `Fin 3, Fin 1, c = 1, d_1 = 1`, for *every* Stage-2 equilibrium
solver `(rtSlope, rtPrice)` satisfying subgame optimality, generator `0` strictly increases its
two-stage profit from `1 / 12` to `9091 / 96100` by deviating to day-ahead slope
`b_dev = 13 / 43`. -/
theorem slopeNash_claimed_sequential_counterexample :
    let c : Fin 3 → ℝ := fun _ ↦ 1
    let d : Fin 1 → ℝ := fun _ ↦ 1
    let bhat_d : Fin 3 → ℝ := fun _ ↦ slopeNashClaimedBetaD 1 3 1
    let d_d : Fin 1 → ℝ := fun _ ↦ slopeNashClaimedLoadDA 3 1 (totalDemand d)
    ∀ (rtSlope : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (rtPrice : (Fin 3 → ℝ) → ℝ → ℝ),
      ¬ IsSlopeSequentialNash c d rtSlope rtPrice bhat_d d_d := by
  dsimp only
  intro rtSlope rtPrice hseq
  rw [isSlopeSequentialNash_def] at hseq
  rcases hseq with ⟨hrt_sub, _, hstage1⟩
  rw [GameTheory.isNashEquilibriumOn_iff] at hstage1
  rcases hstage1 with ⟨-, hbr⟩
  have hbd : slopeNashClaimedBetaD 1 3 1 = 3 / 4 := by
    simp only [slopeNashClaimedBetaD_def]; norm_num
  have hdd : slopeNashClaimedLoadDA 3 1 (totalDemand (fun _ : Fin 1 ↦ (1 : ℝ))) = 3 / 4 := by
    simp only [slopeNashClaimedLoadDA_def, totalDemand_def, Fin.sum_univ_one]; norm_num
  let bhat_d : Fin 3 → ℝ := fun _ ↦ slopeNashClaimedBetaD 1 3 1
  let d_d : Fin 1 → ℝ := fun _ ↦ slopeNashClaimedLoadDA 3 1 (totalDemand (fun _ : Fin 1 ↦ (1 : ℝ)))
  let D_d : ℝ := ∑ l : Fin 1, d_d l
  have hD_d : D_d = 3 / 4 := by dsimp only [D_d, d_d]; rw [Fin.sum_univ_one, hdd]
  have hd_r : totalDemand (fun _ : Fin 1 ↦ (1 : ℝ)) - D_d = 1 / 4 := by
    rw [totalDemand_def, Fin.sum_univ_one, hD_d]; norm_num
  have hlam_d0 : slopeClearingPrice D_d bhat_d = 1 / 3 := by
    rw [slopeClearingPrice_def, hD_d]
    simp only [bhat_d, hbd, Fin.sum_univ_three]
    norm_num
  let gd0 : Fin 3 → ℝ := fun j ↦ slopeDispatch (bhat_d j) (slopeClearingPrice D_d bhat_d)
  have hgd0 : ∀ j : Fin 3, gd0 j = 1 / 4 := fun j ↦ by
    dsimp only [gd0]
    rw [hlam_d0, slopeDispatch_def]
    dsimp only [bhat_d]
    rw [hbd]
    norm_num
  have hgd0_eq : gd0 = fun _ ↦ 1 / 4 := funext hgd0
  have hrt0_symm := slopeRTSubgameNash_symmetric (G := Fin 3) (by decide)
    (c := 1) (g₀ := 1 / 4) (d_r := 1 / 4) one_pos (by norm_num) (by norm_num)
  dsimp only at hrt0_symm
  obtain ⟨hsub0, hpr0⟩ := hrt_sub gd0 (1 / 4)
    (fun j ↦ by rw [hgd0 j]; norm_num) (by norm_num)
  have huniq0 : rtSlope gd0 (1 / 4) =
      fun _ : Fin 3 ↦ ((3 : ℝ) - 1 - 1) * (1 / 4) /
        (((3 : ℝ) - 1) * 1 * (((3 : ℝ) - 1 + 1) * (1 / 4) + 1 / 4)) := by
    rw [hgd0_eq] at hsub0 ⊢
    exact slopeRTSubgameNash_unique (fun _ ↦ one_pos)
      (fun _ ↦ by norm_num) (by norm_num) hsub0 hrt0_symm.1
  have hrtP0 : rtPrice gd0 (1 / 4) = 2 / 3 := by
    rw [hpr0, huniq0]
    have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
    have hpr_symm := hrt0_symm.2
    rw [hcard] at hpr_symm
    rw [hpr_symm]
    norm_num
  have hrtS0_0 : rtSlope gd0 (1 / 4) 0 * rtPrice gd0 (1 / 4) = 1 / 12 := by
    rw [hrtP0, huniq0]
    norm_num
  have hutil0 : slopeTwoStageUtility (fun _ ↦ 1) (fun _ ↦ 1) rtSlope rtPrice (Sum.inl 0)
      (Sum.elim bhat_d d_d) = 1 / 12 := by
    rw [slopeTwoStageUtility_def]
    dsimp only
    simp only [Sum.elim_inl, Sum.elim_inr]
    change generatorProfit 1 (gd0 0)
        (slopeDispatch (rtSlope gd0 (totalDemand (fun _ : Fin 1 ↦ 1) - D_d) 0)
          (rtPrice gd0 (totalDemand (fun _ : Fin 1 ↦ 1) - D_d)))
        (slopeClearingPrice D_d bhat_d)
        (rtPrice gd0 (totalDemand (fun _ : Fin 1 ↦ 1) - D_d)) = 1 / 12
    rw [hd_r, hgd0 0, hlam_d0, slopeDispatch_def, hrtS0_0, hrtP0, generatorProfit_def]
    norm_num
  let bdev : ℝ := 13 / 43
  have hbdev_mem : bdev ∈ Set.Ici (0 : ℝ) := by dsimp only [bdev]; norm_num
  have hdev_le := hbr (Sum.inl 0) bdev hbdev_mem
  have hupd_sum_r :
      ∑ l : Fin 1, Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev (Sum.inr l) = 3 / 4 := by
    rw [Fin.sum_univ_one]
    simp [Function.update_of_ne, d_d, hdd]
  have hupd_l : (fun k : Fin 3 ↦
      Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev (Sum.inl k)) =
      Function.update bhat_d 0 bdev := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  have hBdev : ∑ k : Fin 3, Function.update bhat_d 0 bdev k = 155 / 86 := by
    rw [Fin.sum_univ_three]
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), bhat_d, hbd, bdev]
    norm_num
  have hlam_d_dev : slopeClearingPrice (3 / 4) (Function.update bhat_d 0 bdev) = 129 / 310 := by
    rw [slopeClearingPrice_def, hBdev]
    norm_num
  let gd_dev : Fin 3 → ℝ :=
    fun k ↦ slopeDispatch (Function.update bhat_d 0 bdev k)
      (slopeClearingPrice (3 / 4) (Function.update bhat_d 0 bdev))
  have hgd_dev_vals :
      gd_dev 0 = 39 / 310 ∧ gd_dev 1 = 1935 / 6200 ∧ gd_dev 2 = 1935 / 6200 := by
    dsimp only [gd_dev]
    rw [hlam_d_dev]
    simp only [slopeDispatch_def, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), bhat_d, hbd, bdev]
    norm_num
  have hgd_dev_nn : ∀ k : Fin 3, 0 ≤ gd_dev k := fun k ↦ by
    rcases hgd_dev_vals with ⟨hv0, hv1, hv2⟩
    fin_cases k
    · change 0 ≤ gd_dev 0; rw [hv0]; norm_num
    · change 0 ≤ gd_dev 1; rw [hv1]; norm_num
    · change 0 ≤ gd_dev 2; rw [hv2]; norm_num
  have hgd_dev_eq : gd_dev =
      fun j ↦ if j = 0 then (26 / 155) * (3 / 4) else ((1 - 26 / 155) / 2) * (3 / 4) := by
    rcases hgd_dev_vals with ⟨hv0, hv1, hv2⟩
    ext j
    fin_cases j
    · change gd_dev 0 = _; rw [hv0]; simp; norm_num
    · change gd_dev 1 = _; rw [hv1]; simp; norm_num
    · change gd_dev 2 = _; rw [hv2]; simp; norm_num
  have hsol := fin3_stage2_dev_solution (u := 3 / 4) (d_r := 1 / 4)
    (x := 26 / 155) (s_dev := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hsol
  rw [← hgd_dev_eq] at hsol
  obtain ⟨hsub_dev, hpr_dev⟩ := hrt_sub gd_dev (1 / 4) hgd_dev_nn (by norm_num)
  have huniq_dev : rtSlope gd_dev (1 / 4) =
      fun j ↦ if j = 0 then
        (2 / 5) * (1 / 4) /
          (((1 + 2 / 5) / (4 * (2 / 5))) * ((1 - 26 / 155) * (3 / 4) +
            (1 - 2 / 5) * (1 / 4)))
      else
        ((1 - 2 / 5) / 2) * (1 / 4) /
          (((1 + 2 / 5) / (4 * (2 / 5))) * ((1 - 26 / 155) * (3 / 4) +
            (1 - 2 / 5) * (1 / 4))) :=
    slopeRTSubgameNash_unique (fun _ ↦ one_pos) hgd_dev_nn (by norm_num) hsub_dev hsol.1
  have hrtP_dev : rtPrice gd_dev (1 / 4) = 21 / 31 := by
    rw [hpr_dev, huniq_dev, hsol.2.1]
    norm_num
  have hrtS_dev_0 : rtSlope gd_dev (1 / 4) 0 * rtPrice gd_dev (1 / 4) = 1 / 10 := by
    rw [hrtP_dev, huniq_dev]
    norm_num
  have hutil_dev : slopeTwoStageUtility (fun _ ↦ 1) (fun _ ↦ 1) rtSlope rtPrice (Sum.inl 0)
      (Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev) = 9091 / 96100 := by
    rw [slopeTwoStageUtility_def]
    dsimp only
    rw [hupd_sum_r]
    have htot1 : totalDemand (fun _ : Fin 1 ↦ (1 : ℝ)) - 3 / 4 = 1 / 4 := by
      rw [totalDemand_def, Fin.sum_univ_one]; norm_num
    rw [htot1]
    have hgd_upd : (fun j : Fin 3 ↦
        slopeDispatch (Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev (Sum.inl j))
          (slopeClearingPrice (3 / 4)
            (fun k ↦ Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev (Sum.inl k)))) =
        gd_dev := by
      ext j
      rw [hupd_l]
      have h_j : Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev (Sum.inl j) =
          Function.update bhat_d 0 bdev j := congrFun hupd_l j
      rw [h_j]
    have hgd_upd0 :
        slopeDispatch (Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev (Sum.inl 0))
          (slopeClearingPrice (3 / 4)
            (fun k ↦ Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev (Sum.inl k))) =
        gd_dev 0 := congrFun hgd_upd 0
    change generatorProfit 1
        (slopeDispatch (Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev (Sum.inl 0))
          (slopeClearingPrice (3 / 4)
            (fun k ↦ Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev (Sum.inl k))))
        (slopeDispatch
          (rtSlope
            (fun j ↦ slopeDispatch
              (Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev (Sum.inl j))
              (slopeClearingPrice (3 / 4)
                (fun k ↦ Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev (Sum.inl k))))
            (1 / 4) 0)
          (rtPrice
            (fun j ↦ slopeDispatch
              (Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev (Sum.inl j))
              (slopeClearingPrice (3 / 4)
                (fun k ↦ Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev (Sum.inl k))))
            (1 / 4)))
        (slopeClearingPrice (3 / 4)
          (fun k ↦ Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev (Sum.inl k)))
        (rtPrice
          (fun j ↦ slopeDispatch
            (Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev (Sum.inl j))
            (slopeClearingPrice (3 / 4)
              (fun k ↦ Function.update (Sum.elim bhat_d d_d) (Sum.inl 0) bdev (Sum.inl k))))
          (1 / 4)) =
      9091 / 96100
    rw [hgd_upd, hgd_upd0, hupd_l, hgd_dev_vals.1, hlam_d_dev, slopeDispatch_def, hrtS_dev_0,
      hrtP_dev, generatorProfit_def]
    norm_num
  rw [hutil0, hutil_dev] at hdev_le
  norm_num at hdev_le

end SlopeCounterexamples

section PJMIEEE300AndNonVacuity

/-- PJM data-miner day-ahead demand vector $[0.2, 25.6, 106.6, 199.6]^\top\,\mathrm{MW}$
(`main.tex:727-728`) for the 4-load IEEE 300-bus numerical study. -/
noncomputable def pjmDemand : Fin 4 → ℝ := ![1 / 5, 128 / 5, 533 / 5, 998 / 5]

/-- Definitional unfolding of `pjmDemand`. -/
theorem pjmDemand_def : pjmDemand = ![1 / 5, 128 / 5, 533 / 5, 998 / 5] := rfl

/-- Total PJM demand $d = \sum_{l=1}^4 d_l = 332\,\mathrm{MW}$ (`main.tex:728`). -/
theorem pjm_totalDemand : totalDemand pjmDemand = 332 := by
  rw [totalDemand_def, pjmDemand_def, Fin.sum_univ_four]
  norm_num

/-- Quantitative verification of the PJM / IEEE 300-bus comparison (`main.tex:727-747`):
for $4$ homogeneous generators with $c = 0.1 = 1/10$, $4$ loads with $d = 332$, $\epsilon = 1/40$,
and slopes $b \in \{(c+\epsilon)^{-1}, c^{-1}, (c-\epsilon)^{-1}\} = \{8, 10, 40/3\}$:
1. Standard market generator profit and load payment ratios are strictly above `1`, whereas
   DA-MPM generator profit and load payment ratios are strictly below `1`.
2. Increasing the slope parameter $b$ (`8 < 10 < 40/3`) strictly lowers the standard equilibrium
   day-ahead share and profit ratio (`main.tex:736-740`). -/
theorem pjm_ieee300_comparison :
    let c : ℝ := 1 / 10
    let eps : ℝ := 1 / 40
    let b1 : ℝ := (c + eps)⁻¹
    let b2 : ℝ := c⁻¹
    let b3 : ℝ := (c - eps)⁻¹
    b1 = 8 ∧ b2 = 10 ∧ b3 = 40 / 3 ∧
      totalDemand pjmDemand = 332 ∧
      (1 < stdProfitRatio b1 b1 c 4 4 ∧ 1 < stdProfitRatio b2 b2 c 4 4 ∧
        1 < stdProfitRatio b3 b3 c 4 4) ∧
      (daMPMProfitRatio b1 c 4 4 < 1 ∧ daMPMProfitRatio b2 c 4 4 < 1 ∧
        daMPMProfitRatio b3 c 4 4 < 1) ∧
      (daMPMPaymentRatio b1 c 4 4 < 1 ∧ daMPMPaymentRatio b2 c 4 4 < 1 ∧
        daMPMPaymentRatio b3 c 4 4 < 1) ∧
      (stdNashTotalDA b3 b3 c 4 4 (totalDemand pjmDemand) <
          stdNashTotalDA b2 b2 c 4 4 (totalDemand pjmDemand) ∧
        stdNashTotalDA b2 b2 c 4 4 (totalDemand pjmDemand) <
          stdNashTotalDA b1 b1 c 4 4 (totalDemand pjmDemand)) ∧
      (stdProfitRatio b3 b3 c 4 4 < stdProfitRatio b2 b2 c 4 4 ∧
        stdProfitRatio b2 b2 c 4 4 < stdProfitRatio b1 b1 c 4 4) := by
  dsimp only
  have hD : totalDemand pjmDemand = 332 := pjm_totalDemand
  refine ⟨by norm_num, by norm_num, by norm_num, hD, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [stdProfitRatio_def, stdNashDenom_def]
    norm_num
  · simp only [daMPMProfitRatio_def]
    norm_num
  · simp only [daMPMPaymentRatio_def]
    norm_num
  · rw [hD]
    simp only [stdNashTotalDA_def, stdNashDenom_def]
    norm_num
  · simp only [stdProfitRatio_def, stdNashDenom_def]
    norm_num

/-- Intended-domain joint non-vacuity sanity check (`|G| = 3`, `|L| = 2`, positive demand
`d = ![4, 6]`, positive slopes `bd = 1/2`, `br = 1/3`) exhibiting explicit concrete witnesses
for both heterogeneous costs `c = ![1, 2, 3]` and homogeneous costs `c = fun _ ↦ 2` across all
seven market equilibrium predicates: `IsCompetitiveEquilibrium`, `IsTwoStageNash`,
`IsRealTimeMPMCompetitiveEquilibrium`, `IsRealTimeMPMNash`,
`IsDayAheadMPMCompetitiveEquilibrium`, `IsDayAheadMPMNash`, and
`IsSlopeCompetitiveEquilibrium`. -/
theorem intendedDomain_nonvacuity :
    let cHet : Fin 3 → ℝ := ![1, 2, 3]
    let cHom : Fin 3 → ℝ := fun _ ↦ 2
    let d : Fin 2 → ℝ := ![4, 6]
    let bd : ℝ := 1 / 2
    let br : ℝ := 1 / 3
    (∃ beta_d beta_r d_d lam_d lam_r,
      IsCompetitiveEquilibrium cHet d bd br beta_d beta_r d_d lam_d lam_r) ∧
    IsTwoStageNash cHom d bd br
      (fun g_d d_r ↦ augDispatch cHom g_d br d_r)
      (fun g_d d_r ↦ augPrice cHom g_d br d_r)
      (fun _ ↦ stdNashBetaD bd br 2 3 2 (totalDemand d))
      (stdNashLoadDA bd br 2 3 2 d) ∧
    (∃ beta_d d_d lam_d lam_r,
      IsRealTimeMPMCompetitiveEquilibrium cHet d bd beta_d d_d lam_d lam_r) ∧
    IsRealTimeMPMNash cHet d bd (fun _ ↦ bd * socialPlannerPrice cHet d) (fun _ ↦ 0) ∧
    (∃ beta_r d_d lam_d lam_r,
      IsDayAheadMPMCompetitiveEquilibrium cHet d br beta_r d_d lam_d lam_r) ∧
    IsDayAheadMPMNash cHet d br
      (fun D_d ↦ augDispatch cHet (daMPMDispatch cHet D_d) br (totalDemand d - D_d))
      (fun D_d ↦ augPrice cHet (daMPMDispatch cHet D_d) br (totalDemand d - D_d))
      (daMPMNashLoadDA br cHet 2 d) ∧
    (∃ bhat_d bhat_r d_d lam_d lam_r,
      IsSlopeCompetitiveEquilibrium cHet d bhat_d bhat_r d_d lam_d lam_r) := by
  dsimp only
  have hcHet : ∀ j : Fin 3, (0 : ℝ) < ![1, 2, 3] j := fun j ↦ by
    fin_cases j <;> norm_num
  have hbd : (0 : ℝ) < 1 / 2 := by norm_num
  have hbr : (0 : ℝ) < 1 / 3 := by norm_num
  have hcHom : (0 : ℝ) < 2 := by norm_num
  have hG1 : 1 < Fintype.card (Fin 3) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact exists_isCompetitiveEquilibrium hcHet ![4, 6] (1 / 2) (1 / 3)
  · exact stdNash_isTwoStageNash hbd hbr hcHom hG1 ![4, 6]
  · exact exists_isRealTimeMPMCompetitiveEquilibrium hcHet ![4, 6] (1 / 2)
  · exact (isRealTimeMPMNash_iff ![4, 6] hbd hG1 _ _).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact exists_isDayAheadMPMCompetitiveEquilibrium hcHet ![4, 6] (1 / 3)
  · exact (isDayAheadMPMNash_iff hcHet ![4, 6] hbr hG1 _ _ _).mpr
      ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact exists_isSlopeCompetitiveEquilibrium hcHet ![4, 6]

end PJMIEEE300AndNonVacuity

end Papers.arxiv_2308_05570
