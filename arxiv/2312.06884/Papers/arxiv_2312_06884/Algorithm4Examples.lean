module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J Brust, Philip E Gill, "An
   $LDL^T$ Trust-Region Quasi-Newton Method", arXiv:2312.06884 (v1),
   https://arxiv.org/abs/2312.06884v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06884.Algorithm4

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 4 Discrepancies, Standard Thresholds, and Outer-Step Executions

Concrete `Fin 2` counterexamples, standard threshold definitions, and closed-loop outer-step
executions (including adaptive `γ` doubling, halving, and unchanged outcomes across `iAlg3Max = 1`
and `iAlg3Max = 3`) for Section 3 of Johannes J. Brust and Philip E. Gill,
*"An $LDL^T$ Trust-Region Quasi-Newton Method"*, `arXiv:2312.06884v1`, under standard Lean axioms.

## Main declarations

- **Source discrepancies**: `alg4_paper_ratio_neg_on_exact_quadratic`,
  `alg4_stalling_at_nonstationary_iterate`.
- **Standard thresholds & closed-loop executions**: `stdThresholds`,
  `ldlTrStep_quadratic_decrease`, `ldlTrStep_gamma_halves_one`, `ldlTrStep_gamma_halves_three`,
  `ldlTrStep_gamma_unchanged_mid_three`, `ldlTrStep_gamma_doubles_three`.

## Source correspondence

- `article.tex` (`arXiv:2312.06884v1`), Section 3 (Algorithm 4,
  lines 449–492, 545–550, 560) and Section 3.2 (lines 571–575).

## Formalization Notes

- In `arXiv:2312.06884v1` (`article.tex`, Section 3, Algorithm 4, line 470), the model decrease
  denominator in `ρ_k = (f(x_k) - f(x_k + s_k)) / (s_kᵀ g_k + (1 / 2) s_kᵀ h_k)` omits the leading
  minus sign (`alg4_paper_ratio_neg_on_exact_quadratic`); `ldlTrRatio` uses `trPredDec B_k g_k s_k`.
- In `arXiv:2312.06884v1` (`article.tex`, Section 3, Algorithm 4, line 453), `0 < c₁ ≤ c₂` and
  `0 < c₅ ≤ c₆ ≤ c₂` permit `c₅ ≤ c₁`, allowing permanent stalling at a nonstationary point when
  `c₅ ≤ ρ_k ≤ c₁` (`alg4_stalling_at_nonstationary_iterate`).
-/

public section

namespace Papers.arxiv_2312_06884

open Optimization Filter Matrix Set
open scoped Topology RealInnerProductSpace

section DiscrepanciesAndExecution

/-- On the quadratic `f x = (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)` at `x = ![1, 0]` with `B = 1`,
`g = ![1, 0]`, and exact minimizer step `s = ![-1, 0]` (`B *ᵥ h = s` with `h = ![-1, 0]`), the
unnegated denominator `s ⬝ᵥ g + (1 / 2) * s ⬝ᵥ h` equals `-1 / 2 < 0`, yielding `-1 < cfg.c1`,
whereas `ldlTrRatio f B x g s = 1`. -/
theorem alg4_paper_ratio_neg_on_exact_quadratic (cfg : LDLtrThresholds) :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x : Fin 2 → ℝ := ![1, 0]; let g : Fin 2 → ℝ := ![1, 0]
    let s : Fin 2 → ℝ := ![-1, 0]; let h : Fin 2 → ℝ := ![-1, 0]
    B *ᵥ h = s ∧
      dotProduct s g + (1 / 2) * dotProduct s h = -1 / 2 ∧
      (f x - f (x + s)) / (dotProduct s g + (1 / 2) * dotProduct s h) = -1 ∧
      (f x - f (x + s)) / (dotProduct s g + (1 / 2) * dotProduct s h) < cfg.c1 ∧
      ldlTrRatio f B x g s = 1 := by
  intro f B x g s h
  have hden : dotProduct s g + (1 / 2) * dotProduct s h = -1 / 2 := by
    norm_num [s, g, h, dotProduct, Fin.sum_univ_two]
  have hnum : f x - f (x + s) = 1 / 2 := by norm_num [f, x, s]
  have hratio_paper : (f x - f (x + s)) / (dotProduct s g + (1 / 2) * dotProduct s h) = -1 := by
    rw [hnum, hden]; norm_num
  have htr : trPredDec B g s = 1 / 2 := by
    rw [trPredDec_eq_neg_dotProduct_sub]; norm_num [B, g, s, dotProduct, mulVec, Fin.sum_univ_two]
  exact ⟨by simp [B, h, s], hden, hratio_paper, by rw [hratio_paper]; linarith [cfg.hc1],
    by rw [ldlTrRatio_def, hnum, htr]; norm_num⟩

private noncomputable def stallingThresholds : LDLtrThresholds :=
  { c1 := 1 / 2, c2 := 3 / 4, c3 := 1 / 2, c4 := 2, c5 := 1 / 4, c6 := 1 / 2, c7 := 1 / 2
    γ0 := 1 / 4, γMin := 1 / 16, γMax := 1 / 4, ε := 1 / 100, nMax := 5, kMax := 10, iAlg3Max := 0
    hc1 := by norm_num, hc12 := by norm_num, hc3 := by norm_num, hc3_lt := by norm_num
    hc4 := by norm_num, hc5 := by norm_num, hc56 := by norm_num, hc62 := by norm_num
    hc7 := by norm_num, hc7_lt := by norm_num, hγMin := by norm_num, hγMax := by norm_num
    hγ0_lo := by norm_num, hγ0_hi := by norm_num, hε := by norm_num }

/-- Permanent stalling of `ldlTrIter` at a nonstationary point when `c₅ ≤ c₁`: on the strictly
convex quadratic `f x = (4 / 5) * x 0 ^ 2 - x 0 + (1 / 2) * x 1 ^ 2` starting at `x₀ = 0`
(`grad x₀ = ![-1, 0] ≠ 0`) with `c₁ = 1 / 2`, `c₅ = 1 / 4`, `c₆ = 1 / 2`, and `c₂ = 3 / 4`, the
unconstrained step `s = ![1, 0]` achieves `ρ = 2 / 5 ∈ [c₅, c₆]` with `ρ ≤ c₁`, so every step is
rejected while keeping `Δ_k = 2` and all factors unchanged for all `k : ℕ`. -/
theorem alg4_stalling_at_nonstationary_iterate :
    ∃ (cfg : LDLtrThresholds),
      cfg.c1 = 1 / 2 ∧ cfg.c2 = 3 / 4 ∧ cfg.c5 = 1 / 4 ∧ cfg.c6 = 1 / 2 ∧ cfg.iAlg3Max = 0 ∧
      let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (4 / 5) * x 0 ^ 2 - x 0 + (1 / 2) * x 1 ^ 2
      let grad : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ ![(8 / 5) * x 0 - 1, x 1]
      let it0 : LDLtrIterate 2 :=
        { x := 0, T := 1, gInv := fun _ ↦ 1, Δ := 2, γ := 1 / 4, iter := 0 }
      it0.HasPosFactors cfg ∧ grad it0.x ≠ 0 ∧
        ∀ k : ℕ, ldlTrIter cfg f grad it0 k = { it0 with iter := k } := by
  refine ⟨stallingThresholds, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro f grad it0
  have hit0 : it0.HasPosFactors stallingThresholds :=
    (LDLtrIterate.hasPosFactors_iff _ _).mpr
      ⟨Matrix.isUpperUnitriangular_one, fun _ ↦ zero_lt_one, by norm_num,
        by norm_num [stallingThresholds], by norm_num [stallingThresholds]⟩
  have hg0_eq : grad (0 : Fin 2 → ℝ) = ![-1, 0] := by ext i; fin_cases i <;> simp [grad]
  have hg_ne : grad it0.x ≠ 0 := fun h0 ↦ by have h00 := congrFun h0 0; simp [it0, grad] at h00
  have hstep_fixed : ∀ k : ℕ,
      ldlTrStep stallingThresholds f grad { it0 with iter := k } = { it0 with iter := k + 1 } := by
    intro k; set itk : LDLtrIterate 2 := { it0 with iter := k }
    have hitk : itk.HasPosFactors stallingThresholds :=
      (LDLtrIterate.hasPosFactors_iff itk stallingThresholds).mpr
        ((LDLtrIterate.hasPosFactors_iff it0 stallingThresholds).mp hit0)
    have hs0 : -((itk.T * Matrix.diagonal itk.gInv * itk.Tᵀ) *ᵥ grad itk.x) = ![1, 0] := by
      ext i; fin_cases i <;> simp [itk, it0, hg0_eq]
    have hnorm_s0 : ‖WithLp.toLp 2 (![(1 : ℝ), 0])‖ ≤ 2 := by
      have hsq : ‖WithLp.toLp 2 (![(1 : ℝ), 0])‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 (![(1 : ℝ), 0]))]
    have hnot_branch : ¬ ((∃ i : Fin 2, itk.gInv i ≤ 0) ∨
        itk.Δ < ‖WithLp.toLp 2
          (-((itk.T * Matrix.diagonal itk.gInv * itk.Tᵀ) *ᵥ grad itk.x))‖) := by
      rw [hs0]; push Not; exact ⟨fun _ ↦ zero_lt_one, hnorm_s0⟩
    have hph1 : ldlTrPhaseOne stallingThresholds itk.T itk.gInv (grad itk.x) itk.Δ =
        (![1, 0], 0) := by
      rw [ldlTrPhaseOne_def]; dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot_branch h).elim, hs0]
    have htrial : ldlTrTrialStep stallingThresholds f grad itk = ![1, 0] := by
      rw [ldlTrStep_eq_phaseOne_of_smallDim_zero_iAlg3
        (by norm_num [stallingThresholds]) rfl f grad hitk, hph1]
    have hB : (itk.Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (itk.gInv i)⁻¹) * itk.T⁻¹ = 1 := by
      simp [itk, it0]
    have hpred : trPredDec 1 (grad itk.x) ![1, 0] = 1 / 2 := by
      rw [trPredDec_eq_neg_dotProduct_sub]
      simp only [itk, it0, hg0_eq, dotProduct, Matrix.one_mulVec, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    have hρ : ldlTrRatio f 1 itk.x (grad itk.x) ![1, 0] = 2 / 5 := by
      rw [ldlTrRatio_def, hpred]
      change (f 0 - f ((0 : Fin 2 → ℝ) + ![1, 0])) / (1 / 2) = 2 / 5; norm_num [f]
    have hnot_acc : ¬ (0 < (1 / 2 : ℝ) ∧ stallingThresholds.c1 < 2 / 5) := by
      norm_num [stallingThresholds]
    have hnot_c2 : ¬ (stallingThresholds.c2 < 2 / 5) := by norm_num [stallingThresholds]
    have hmid : stallingThresholds.c5 ≤ 2 / 5 ∧ (2 / 5 : ℝ) ≤ stallingThresholds.c6 := by
      norm_num [stallingThresholds]
    rw [ldlTrStep_def]; dsimp only
    rw [hB, hph1, htrial, hpred, hρ, ite_eq_right_iff.mpr fun h ↦ (hnot_acc h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hnot_acc h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hnot_acc h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hnot_c2 h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hmid).elim]
  refine ⟨hit0, hg_ne, fun k ↦ ?_⟩
  induction k with
  | zero => rw [ldlTrIter_zero]
  | succ k ih => rw [ldlTrIter_succ, ih, hstep_fixed k]

/-- Standard `LDLtr` threshold configuration satisfying `0 < c₁ < c₅ ≤ c₆ ≤ c₂ < 1`,
`0 < c₃ < 1 < c₄`, and `0 < c₇ < 1`. -/
noncomputable def stdThresholds : LDLtrThresholds :=
  { c1 := 1 / 4, c2 := 3 / 4, c3 := 1 / 2, c4 := 2, c5 := 3 / 8, c6 := 1 / 2, c7 := 1 / 2
    γ0 := 1 / 4, γMin := 1 / 16, γMax := 1 / 4, ε := 1 / 100, nMax := 5, kMax := 10, iAlg3Max := 0
    hc1 := by norm_num, hc12 := by norm_num, hc3 := by norm_num, hc3_lt := by norm_num
    hc4 := by norm_num, hc5 := by norm_num, hc56 := by norm_num, hc62 := by norm_num
    hc7 := by norm_num, hc7_lt := by norm_num, hγMin := by norm_num, hγMax := by norm_num
    hγ0_lo := by norm_num, hγ0_hi := by norm_num, hε := by norm_num }
@[simp, grind =] theorem stdThresholds_c1 : stdThresholds.c1 = 1 / 4 := by rfl
@[simp, grind =] theorem stdThresholds_c2 : stdThresholds.c2 = 3 / 4 := by rfl
@[simp, grind =] theorem stdThresholds_c5 : stdThresholds.c5 = 3 / 8 := by rfl
@[simp, grind =] theorem stdThresholds_γMin : stdThresholds.γMin = 1 / 16 := by rfl
@[simp, grind =] theorem stdThresholds_γMax : stdThresholds.γMax = 1 / 4 := by rfl
@[simp, grind =] theorem stdThresholds_nMax : stdThresholds.nMax = 5 := by rfl
@[simp, grind =] theorem stdThresholds_iAlg3Max : stdThresholds.iAlg3Max = 0 := by rfl

/-- Closed-loop `Fin 2` execution of `ldlTrStep` on `f x = (1 / 2) * (x 0 ^ 2 + 2 * x 1 ^ 2)`
from `x₀ = ![2, 1]` with `T₀ = 1`, `gInv₀ = fun _ ↦ 1`, and active trust-region radius `Δ₀ = 2`
(`‖![-2, -2]‖₂ = √8 > 2`): verifies factor positivity invariants, strict objective decrease, and
the updated inverse BFGS secant equation `(T₁ * diagonal gInv₁ * T₁ᵀ) *ᵥ (g₁ - g₀) = x₁ - x₀`. -/
theorem ldlTrStep_quadratic_decrease :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2) * (x 0 ^ 2 + 2 * x 1 ^ 2)
    let grad : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ ![x 0, 2 * x 1]
    let it0 : LDLtrIterate 2 :=
      { x := ![2, 1], T := 1, gInv := fun _ ↦ 1, Δ := 2, γ := 1 / 4, iter := 0 }
    let it1 := ldlTrStep stdThresholds f grad it0
    it0.HasPosFactors stdThresholds ∧ it1.HasPosFactors stdThresholds ∧ f it1.x < f it0.x ∧
      (it1.T * Matrix.diagonal it1.gInv * it1.Tᵀ) *ᵥ (grad it1.x - grad it0.x) =
        it1.x - it0.x := by
  intro f grad it0 it1
  have hit0 : it0.HasPosFactors stdThresholds :=
    (LDLtrIterate.hasPosFactors_iff _ _).mpr
      ⟨Matrix.isUpperUnitriangular_one, fun _ ↦ zero_lt_one, by norm_num,
        by norm_num [stdThresholds], by norm_num [stdThresholds]⟩
  have hit0' := (LDLtrIterate.hasPosFactors_iff _ _).mp hit0
  have hit1 : it1.HasPosFactors stdThresholds := hasPosFactors_ldlTrStep stdThresholds f grad hit0
  have hg0 : grad it0.x = ![2, 2] := by ext i; fin_cases i <;> simp [grad, it0]
  have hB0 : (it0.Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (it0.gInv i)⁻¹) * it0.T⁻¹ = 1 := by simp [it0]
  set ph1 := ldlTrPhaseOne stdThresholds it0.T it0.gInv (grad it0.x) it0.Δ
  set sPlus := ph1.1; set σPlus := ph1.2
  obtain ⟨hKKT, -⟩ := ldlTrPhaseOne_isTrBallKKT (cfg := stdThresholds)
    (by norm_num [stdThresholds]) hit0'.1 hit0'.2.1 (grad it0.x) hit0'.2.2.1
  rw [hB0] at hKKT
  have hσ : 0 ≤ σPlus := hKKT.lam_nonneg; have h1σ : 0 < 1 + σPlus := by linarith
  have hsPlus_coord : ∀ i : Fin 2, sPlus i = -grad it0.x i / (1 + σPlus) := fun i ↦ by
    have hi := congrFun hKKT.stationarity i
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi
    exact (eq_div_iff h1σ.ne').mpr (by linarith)
  have hs0_val : sPlus 0 = -2 / (1 + σPlus) := by rw [hsPlus_coord 0, hg0]; simp
  have hs1_val : sPlus 1 = -2 / (1 + σPlus) := by rw [hsPlus_coord 1, hg0]; simp
  have htrial : ldlTrTrialStep stdThresholds f grad it0 = sPlus :=
    ldlTrStep_eq_phaseOne_of_smallDim_zero_iAlg3 (by norm_num [stdThresholds]) rfl f grad hit0
  have hf_diff : f it0.x - f (it0.x + sPlus) = (8 * (1 + σPlus) - 6) / (1 + σPlus) ^ 2 := by
    have hfx0 : f it0.x = 3 := by
      change (1 / 2 : ℝ) * (it0.x 0 ^ 2 + 2 * it0.x 1 ^ 2) = 3; norm_num [it0]
    have hfx1 : f (it0.x + sPlus) =
        (1 / 2 : ℝ) * ((2 + -2 / (1 + σPlus)) ^ 2 + 2 * (1 + -2 / (1 + σPlus)) ^ 2) := by
      change (1 / 2 : ℝ) * ((it0.x 0 + sPlus 0) ^ 2 + 2 * (it0.x 1 + sPlus 1) ^ 2) = _
      rw [hs0_val, hs1_val]; rfl
    rw [hfx0, hfx1]; field_simp [h1σ.ne']; ring
  have hf_dec : f (it0.x + sPlus) < f it0.x := by
    linarith [div_pos (by linarith : 0 < 8 * (1 + σPlus) - 6) (sq_pos_of_ne_zero h1σ.ne'), hf_diff]
  have hpred_val : trPredDec 1 (grad it0.x) sPlus = (8 * (1 + σPlus) - 4) / (1 + σPlus) ^ 2 := by
    rw [trPredDec_eq_neg_dotProduct_sub]
    simp only [dotProduct, Matrix.one_mulVec, Fin.sum_univ_two, hg0, hs0_val, hs1_val,
      Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [h1σ.ne']; ring
  have hpred_pos : 0 < trPredDec 1 (grad it0.x) sPlus := by
    rw [hpred_val]; exact div_pos (by linarith) (sq_pos_of_ne_zero h1σ.ne')
  have hρ_gt : stdThresholds.c1 < ldlTrRatio f 1 it0.x (grad it0.x) sPlus := by
    rw [ldlTrRatio_def, lt_div_iff₀ hpred_pos, hpred_val, hf_diff,
      show stdThresholds.c1 = 1 / 4 from rfl]
    linarith [div_pos (by linarith : 0 < 6 * (1 + σPlus) - 5) (sq_pos_of_ne_zero h1σ.ne'),
      show ((8 * (1 + σPlus) - 6) / (1 + σPlus) ^ 2) -
        (1 / 4 : ℝ) * ((8 * (1 + σPlus) - 4) / (1 + σPlus) ^ 2) =
        (6 * (1 + σPlus) - 5) / (1 + σPlus) ^ 2 by ring]
  have hacc : 0 < trPredDec 1 (grad it0.x) sPlus ∧
      stdThresholds.c1 < ldlTrRatio f 1 it0.x (grad it0.x) sPlus := ⟨hpred_pos, hρ_gt⟩
  have hit1_x : it1.x = it0.x + sPlus := by
    change (ldlTrStep stdThresholds f grad it0).x = it0.x + sPlus
    rw [ldlTrStep_x, hB0, htrial, ite_eq_left_iff.mpr fun h ↦ (h hacc).elim]
  have hy_dot : 0 < dotProduct (grad (it0.x + sPlus) - grad it0.x) sPlus := by
    have hy0 : (grad (it0.x + sPlus) - grad it0.x) 0 = sPlus 0 := by
      change (it0.x 0 + sPlus 0) - it0.x 0 = sPlus 0; ring
    have hy1 : (grad (it0.x + sPlus) - grad it0.x) 1 = 2 * sPlus 1 := by
      change 2 * (it0.x 1 + sPlus 1) - 2 * it0.x 1 = 2 * sPlus 1; ring
    rw [dotProduct, Fin.sum_univ_two, hy0, hy1, hs0_val, hs1_val]
    have hval : (-2 / (1 + σPlus)) * (-2 / (1 + σPlus)) +
        2 * (-2 / (1 + σPlus)) * (-2 / (1 + σPlus)) = 12 / (1 + σPlus) ^ 2 := by
      field_simp [h1σ.ne']; ring
    rw [hval]; exact div_pos (by norm_num) (sq_pos_of_ne_zero h1σ.ne')
  have hsecant : (it1.T * Matrix.diagonal it1.gInv * it1.Tᵀ) *ᵥ (grad it1.x - grad it0.x) =
      it1.x - it0.x := by
    have htg : (it1.T, it1.gInv) =
        tgtBfgsUpdate it0.T it0.gInv sPlus (grad (it0.x + sPlus) - grad it0.x) := by
      change ((ldlTrStep stdThresholds f grad it0).T,
        (ldlTrStep stdThresholds f grad it0).gInv) = _
      rw [ldlTrStep_factors, hB0, htrial, ite_eq_left_iff.mpr fun h ↦ (h hacc).elim,
        safeTgtBfgsUpdate_of_pos _ _ hy_dot]
    have hfac : it1.T * Matrix.diagonal it1.gInv * it1.Tᵀ =
        bfgsInvUpdate (it0.T * Matrix.diagonal it0.gInv * it0.Tᵀ) sPlus
          (grad (it0.x + sPlus) - grad it0.x) := by
      rw [show it1.T = _ from congrArg Prod.fst htg,
        show it1.gInv = _ from congrArg Prod.snd htg]
      exact (tgtBfgsUpdate_spec hit0'.1 hit0'.2.1 hy_dot).2.2
    rw [hfac, hit1_x, bfgsInvUpdate_mulVec _ hy_dot.ne', add_sub_cancel_left]
  exact ⟨hit0, hit1, hit1_x ▸ hf_dec, hsecant⟩

/-- Non-negative large-dimension (`nMax = 1 < 2`) `LDLtrThresholds` constructor for outer-step
adaptive-`γ` tests. -/
noncomputable def largeDimThresholds (γ0 : ℝ) (hγ0_lo : 1 / 16 ≤ γ0)
    (hγ0_hi : γ0 ≤ 3 / 4) (iAlg3Max : ℕ) : LDLtrThresholds :=
  { c1 := 1 / 4, c2 := 3 / 4, c3 := 1 / 2, c4 := 2, c5 := 3 / 8, c6 := 1 / 2, c7 := 1 / 2
    γ0 := γ0, γMin := 1 / 16, γMax := 3 / 4, ε := 1 / 100, nMax := 1, kMax := 10
    iAlg3Max := iAlg3Max
    hc1 := by norm_num, hc12 := by norm_num, hc3 := by norm_num, hc3_lt := by norm_num
    hc4 := by norm_num, hc5 := by norm_num, hc56 := by norm_num, hc62 := by norm_num
    hc7 := by norm_num, hc7_lt := by norm_num, hγMin := by norm_num, hγMax := by norm_num
    hγ0_lo := hγ0_lo, hγ0_hi := hγ0_hi, hε := by norm_num }

@[simp, grind =] theorem largeDimThresholds_nMax (γ0 : ℝ) (hlo : 1 / 16 ≤ γ0)
    (hhi : γ0 ≤ 3 / 4) (iAlg3Max : ℕ) :
    (largeDimThresholds γ0 hlo hhi iAlg3Max).nMax = 1 := by rfl
@[simp, grind =] theorem largeDimThresholds_c1 (γ0 : ℝ) (hlo : 1 / 16 ≤ γ0)
    (hhi : γ0 ≤ 3 / 4) (iAlg3Max : ℕ) :
    (largeDimThresholds γ0 hlo hhi iAlg3Max).c1 = 1 / 4 := by rfl
@[simp, grind =] theorem largeDimThresholds_γMin (γ0 : ℝ) (hlo : 1 / 16 ≤ γ0)
    (hhi : γ0 ≤ 3 / 4) (iAlg3Max : ℕ) :
    (largeDimThresholds γ0 hlo hhi iAlg3Max).γMin = 1 / 16 := by rfl
@[simp, grind =] theorem largeDimThresholds_γMax (γ0 : ℝ) (hlo : 1 / 16 ≤ γ0)
    (hhi : γ0 ≤ 3 / 4) (iAlg3Max : ℕ) :
    (largeDimThresholds γ0 hlo hhi iAlg3Max).γMax = 3 / 4 := by rfl
@[simp, grind =] theorem largeDimThresholds_iAlg3Max (γ0 : ℝ) (hlo : 1 / 16 ≤ γ0)
    (hhi : γ0 ≤ 3 / 4) (iAlg3Max : ℕ) :
    (largeDimThresholds γ0 hlo hhi iAlg3Max).iAlg3Max = iAlg3Max := by rfl

private lemma shiftedStep_id_fin2 {c σ : ℝ} (hσ : 1 + σ ≠ 0) :
    shiftedStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![c, 0] σ = ![-(c / (1 + σ)), 0] := by
  have hinv : (phaseTwoOp (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) σ)⁻¹ =
      Matrix.diagonal (fun _ : Fin 2 ↦ (1 + σ)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [phaseTwoOp_def, Matrix.mul_apply, Fin.sum_univ_two, hσ]
  rw [shiftedStep_def, hinv, Matrix.one_mulVec, Matrix.transpose_one, Matrix.one_mulVec]
  ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal, div_eq_inv_mul, mul_comm]

private lemma phaseOne_largeDim_id_fin2 (cfg : LDLtrThresholds) (hn : cfg.nMax < 2)
    {c Δ : ℝ} (hΔ : 0 < Δ) (hlt : Δ < c) :
    ldlTrPhaseOne cfg (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![c, 0] Δ =
      (![-Δ, 0], c / Δ - 1) := by
  have hKKT := ldlTrPhaseOne_isModShiftKKT hn Matrix.isUpperUnitriangular_one
    (fun _ ↦ zero_lt_one) ![c, 0] hΔ
  set ph1 := ldlTrPhaseOne cfg (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![c, 0] Δ
  have hσ_pos : 0 < ph1.2 := by
    refine lt_of_le_of_ne hKKT.sigma_nonneg (Ne.symm fun h0 ↦ ?_)
    have hstat := hKKT.stationarity
    rw [h0] at hstat
    have hs0 : ph1.1 0 = -c := by
      have h := congrFun hstat 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have hnorm := hKKT.norm_le
    have hsq : c ^ 2 ≤ ‖WithLp.toLp 2 ph1.1‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [hs0, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (ph1.1 1)]
    nlinarith [norm_nonneg (WithLp.toLp 2 ph1.1), hnorm, hlt, hΔ]
  have hnorm_eq : ‖WithLp.toLp 2 ph1.1‖ = Δ := hKKT.norm_eq_of_pos hσ_pos
  have hden : 0 < 1 + ph1.2 := by linarith
  have hs0 : ph1.1 0 = -c / (1 + ph1.2) := by
    have h := congrFun hKKT.stationarity 0
    simp only [Matrix.transpose_one, diagGramDiag_one, inv_one, mul_one,
      Matrix.one_mul, Matrix.mulVec_diagonal, Pi.neg_apply, Matrix.cons_val_zero] at h
    exact (eq_div_iff hden.ne').mpr (by linarith)
  have hs1 : ph1.1 1 = 0 := by
    have h := congrFun hKKT.stationarity 1
    simp only [Matrix.transpose_one, diagGramDiag_one, inv_one, mul_one,
      Matrix.one_mul, Matrix.mulVec_diagonal, Pi.neg_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, neg_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hden.ne'
  have hsq : (c / (1 + ph1.2)) ^ 2 = Δ ^ 2 := by
    have hn2 : ‖WithLp.toLp 2 ph1.1‖ ^ 2 = Δ ^ 2 := by rw [hnorm_eq]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hn2
    simp only [Real.norm_eq_abs, sq_abs] at hn2
    rw [hs0, hs1] at hn2
    simpa [neg_div] using hn2
  have hc_pos : 0 < c := hΔ.trans hlt
  have hc_div_eq : c / (1 + ph1.2) = Δ := by
    nlinarith [div_pos hc_pos hden]
  have hσ_eq : ph1.2 = c / Δ - 1 := by
    have : (1 + ph1.2) * Δ = c := by
      calc (1 + ph1.2) * Δ = (1 + ph1.2) * (c / (1 + ph1.2)) := by rw [hc_div_eq]
        _ = c := mul_div_cancel₀ _ hden.ne'
    have : 1 + ph1.2 = c / Δ := (eq_div_iff hΔ.ne').mpr this
    linarith
  have hs_eq : ph1.1 = ![-Δ, 0] := by
    ext i; fin_cases i <;> dsimp
    · rw [hs0, neg_div, hc_div_eq]
    · rw [hs1]
  exact Prod.ext hs_eq hσ_eq

/-- When `cfg.iAlg3Max = 1` and both shifts `σ₀` and `γ σ₀` strictly improve `f`, `ldlTrStep`
halves `γ` (instead of colliding with `i = 2` doubling). -/
theorem ldlTrStep_gamma_halves_one :
    let cfg := largeDimThresholds (1 / 2) (by norm_num) (by norm_num) 1
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)
    let grad : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ x
    let it0 : LDLtrIterate 2 :=
      { x := ![2, 0], T := 1, gInv := fun _ ↦ 1, Δ := 1 / 2, γ := 1 / 2, iter := 0 }
    (ldlTrStep cfg f grad it0).γ = 1 / 4 := by
  intro cfg f grad it0
  have hph1 := phaseOne_largeDim_id_fin2 cfg (by norm_num [cfg])
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2)
  have hph1_1 : (ldlTrPhaseOne cfg (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![2, 0] (1 / 2)).1 =
      ![-1 / 2, 0] := by rw [hph1]; norm_num
  have hph1_2 : (ldlTrPhaseOne cfg (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![2, 0] (1 / 2)).2 =
      3 := by rw [hph1]; norm_num
  have hs0 : shiftedStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![2, 0] 3 = ![-1 / 2, 0] := by
    rw [shiftedStep_id_fin2 (by norm_num)]; norm_num
  have hs1 : shiftedStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![2, 0] (1 / 2 * 3) =
      ![-4 / 5, 0] := by rw [shiftedStep_id_fin2 (by norm_num)]; norm_num
  have hbt : backtrackShift f it0.x 1 (fun _ ↦ 1) ![2, 0] 3 (1 / 2) 1 =
      (![-4 / 5, 0], 3 / 2, 1) := by
    rw [backtrackShift_def, hs0]
    have hlt0 : f (it0.x + ![-1 / 2, 0]) < f it0.x := by norm_num [f, it0]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt0).elim, backtrackShiftLoop_succ, hs1]
    have hlt1 : f (it0.x + ![-4 / 5, 0]) < f (it0.x + ![-1 / 2, 0]) := by norm_num [f, it0]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt1).elim, backtrackShiftLoop_zero]
    norm_num
  have htrial : ldlTrTrialStep cfg f grad it0 = ![-4 / 5, 0] := by
    rw [ldlTrTrialStep_def]; dsimp only [it0, grad, cfg]
    simp only [inv_one, largeDimThresholds_iAlg3Max]
    rw [hph1_1, hph1_2, hbt]
    have hlt : ¬ (f (![2, 0] + ![-1 / 2, 0]) < f (![2, 0] + ![-4 / 5, 0])) := by norm_num [f]
    exact ite_eq_right_iff.mpr fun h ↦ (hlt h).elim
  have hpred : trPredDec 1 (grad it0.x) ![-4 / 5, 0] = 32 / 25 := by
    rw [trPredDec_eq_neg_dotProduct_sub]
    norm_num [it0, grad, dotProduct, Matrix.one_mulVec, Fin.sum_univ_two]
  have hρ : ldlTrRatio f 1 it0.x (grad it0.x) ![-4 / 5, 0] = 1 := by
    rw [ldlTrRatio_def, hpred]; norm_num [f, it0]
  rw [ldlTrStep_γ]; dsimp only [it0, grad, cfg]
  simp only [inv_one, Matrix.transpose_one, Matrix.diagonal_one, Matrix.mul_one,
    largeDimThresholds_c1, largeDimThresholds_γMin, largeDimThresholds_γMax,
    largeDimThresholds_iAlg3Max]
  rw [hph1_2, htrial, hs0, hbt, hpred, hρ]
  have hacc : 0 < (32 / 25 : ℝ) ∧ (1 / 4 : ℝ) < 1 := by norm_num
  have himp : decide (f (![2, 0] + ![-1 / 2, 0]) < f ![2, 0]) = true := by
    rw [decide_eq_true_iff]; norm_num [f]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hacc).elim, himp,
    gammaUpdate_of_all_improved _ _ _ (by norm_num)]
  norm_num

/-- When `cfg.iAlg3Max = 3` and all four shifts `j = 0 .. 3` strictly improve `f`, `ldlTrStep`
halves `γ`. -/
theorem ldlTrStep_gamma_halves_three :
    let cfg := largeDimThresholds (1 / 2) (by norm_num) (by norm_num) 3
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)
    let grad : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ x
    let it0 : LDLtrIterate 2 :=
      { x := ![2, 0], T := 1, gInv := fun _ ↦ 1, Δ := 1 / 2, γ := 1 / 2, iter := 0 }
    (ldlTrStep cfg f grad it0).γ = 1 / 4 := by
  intro cfg f grad it0
  have hph1 := phaseOne_largeDim_id_fin2 cfg (by norm_num [cfg])
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2)
  have hph1_1 : (ldlTrPhaseOne cfg (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![2, 0] (1 / 2)).1 =
      ![-1 / 2, 0] := by rw [hph1]; norm_num
  have hph1_2 : (ldlTrPhaseOne cfg (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![2, 0] (1 / 2)).2 =
      3 := by rw [hph1]; norm_num
  have hs0 : shiftedStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![2, 0] 3 = ![-1 / 2, 0] := by
    rw [shiftedStep_id_fin2 (by norm_num)]; norm_num
  have hs1 : shiftedStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![2, 0] (1 / 2 * 3) =
      ![-4 / 5, 0] := by rw [shiftedStep_id_fin2 (by norm_num)]; norm_num
  have hs2 : shiftedStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![2, 0] (1 / 2 * (1 / 2 * 3)) =
      ![-8 / 7, 0] := by rw [shiftedStep_id_fin2 (by norm_num)]; norm_num
  have hs3 : shiftedStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![2, 0]
      (1 / 2 * (1 / 2 * (1 / 2 * 3))) = ![-16 / 11, 0] := by
    rw [shiftedStep_id_fin2 (by norm_num)]; norm_num
  have hbt : backtrackShift f it0.x 1 (fun _ ↦ 1) ![2, 0] 3 (1 / 2) 3 =
      (![-16 / 11, 0], 3 / 8, 3) := by
    rw [backtrackShift_def, hs0]
    have hlt0 : f (it0.x + ![-1 / 2, 0]) < f it0.x := by norm_num [f, it0]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt0).elim, backtrackShiftLoop_succ, hs1]
    have hlt1 : f (it0.x + ![-4 / 5, 0]) < f (it0.x + ![-1 / 2, 0]) := by norm_num [f, it0]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt1).elim, backtrackShiftLoop_succ, hs2]
    have hlt2 : f (it0.x + ![-8 / 7, 0]) < f (it0.x + ![-4 / 5, 0]) := by norm_num [f, it0]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt2).elim, backtrackShiftLoop_succ, hs3]
    have hlt3 : f (it0.x + ![-16 / 11, 0]) < f (it0.x + ![-8 / 7, 0]) := by norm_num [f, it0]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt3).elim, backtrackShiftLoop_zero]
    norm_num
  have htrial : ldlTrTrialStep cfg f grad it0 = ![-16 / 11, 0] := by
    rw [ldlTrTrialStep_def]; dsimp only [it0, grad, cfg]
    simp only [inv_one, largeDimThresholds_iAlg3Max]
    rw [hph1_1, hph1_2, hbt]
    have hlt : ¬ (f (![2, 0] + ![-1 / 2, 0]) < f (![2, 0] + ![-16 / 11, 0])) := by norm_num [f]
    exact ite_eq_right_iff.mpr fun h ↦ (hlt h).elim
  have hpred : trPredDec 1 (grad it0.x) ![-16 / 11, 0] = 224 / 121 := by
    rw [trPredDec_eq_neg_dotProduct_sub]
    norm_num [it0, grad, dotProduct, Matrix.one_mulVec, Fin.sum_univ_two]
  have hρ : ldlTrRatio f 1 it0.x (grad it0.x) ![-16 / 11, 0] = 1 := by
    rw [ldlTrRatio_def, hpred]; norm_num [f, it0]
  rw [ldlTrStep_γ]; dsimp only [it0, grad, cfg]
  simp only [inv_one, Matrix.transpose_one, Matrix.diagonal_one, Matrix.mul_one,
    largeDimThresholds_c1, largeDimThresholds_γMin, largeDimThresholds_γMax,
    largeDimThresholds_iAlg3Max]
  rw [hph1_2, htrial, hs0, hbt, hpred, hρ]
  have hacc : 0 < (224 / 121 : ℝ) ∧ (1 / 4 : ℝ) < 1 := by norm_num
  have himp : decide (f (![2, 0] + ![-1 / 2, 0]) < f ![2, 0]) = true := by
    rw [decide_eq_true_iff]; norm_num [f]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hacc).elim, himp,
    gammaUpdate_of_all_improved _ _ _ (by norm_num)]
  norm_num

/-- When `cfg.iAlg3Max = 3` and trials `0, 1, 2` strictly improve `f` while trial `3` fails
(`bestIdx = 2`), `ldlTrStep` leaves `γ` unchanged (avoiding false halving). -/
theorem ldlTrStep_gamma_unchanged_mid_three :
    let cfg := largeDimThresholds (1 / 2) (by norm_num) (by norm_num) 3
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2) * (3 * x 0 ^ 2 + x 1 ^ 2)
    let grad : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ ![3 * x 0, x 1]
    let it0 : LDLtrIterate 2 :=
      { x := ![2, 0], T := 1, gInv := fun _ ↦ 1, Δ := 1 / 2, γ := 1 / 2, iter := 0 }
    (ldlTrStep cfg f grad it0).γ = 1 / 2 := by
  intro cfg f grad it0
  have hg0 : grad it0.x = ![6, 0] := by ext i; fin_cases i <;> norm_num [grad, it0]
  have hph1 := phaseOne_largeDim_id_fin2 cfg (by norm_num [cfg])
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 6)
  have hph1_1 : (ldlTrPhaseOne cfg (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![6, 0] (1 / 2)).1 =
      ![-1 / 2, 0] := by rw [hph1]; norm_num
  have hph1_2 : (ldlTrPhaseOne cfg (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![6, 0] (1 / 2)).2 =
      11 := by rw [hph1]; norm_num
  have hs0 : shiftedStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![6, 0] 11 =
      ![-1 / 2, 0] := by rw [shiftedStep_id_fin2 (by norm_num)]; norm_num
  have hs1 : shiftedStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![6, 0] (1 / 2 * 11) =
      ![-12 / 13, 0] := by rw [shiftedStep_id_fin2 (by norm_num)]; norm_num
  have hs2 : shiftedStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![6, 0]
      (1 / 2 * (1 / 2 * 11)) = ![-8 / 5, 0] := by
    rw [shiftedStep_id_fin2 (by norm_num)]; norm_num
  have hs3 : shiftedStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![6, 0]
      (1 / 2 * (1 / 2 * (1 / 2 * 11))) = ![-48 / 19, 0] := by
    rw [shiftedStep_id_fin2 (by norm_num)]; norm_num
  have hbt : backtrackShift f it0.x 1 (fun _ ↦ 1) ![6, 0] 11 (1 / 2) 3 =
      (![-8 / 5, 0], 11 / 4, 2) := by
    rw [backtrackShift_def, hs0]
    have hlt0 : f (it0.x + ![-1 / 2, 0]) < f it0.x := by norm_num [f, it0]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt0).elim, backtrackShiftLoop_succ, hs1]
    have hlt1 : f (it0.x + ![-12 / 13, 0]) < f (it0.x + ![-1 / 2, 0]) := by norm_num [f, it0]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt1).elim, backtrackShiftLoop_succ, hs2]
    have hlt2 : f (it0.x + ![-8 / 5, 0]) < f (it0.x + ![-12 / 13, 0]) := by norm_num [f, it0]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt2).elim, backtrackShiftLoop_succ, hs3]
    have hnot3 : ¬ (f (it0.x + ![-48 / 19, 0]) < f (it0.x + ![-8 / 5, 0])) := by norm_num [f, it0]
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot3 h).elim]
    norm_num
  have htrial : ldlTrTrialStep cfg f grad it0 = ![-8 / 5, 0] := by
    rw [ldlTrTrialStep_def]; dsimp only [it0, cfg]
    simp only [inv_one, largeDimThresholds_iAlg3Max]
    rw [hg0, hph1_1, hph1_2, hbt]
    have hlt : ¬ (f (![2, 0] + ![-1 / 2, 0]) < f (![2, 0] + ![-8 / 5, 0])) := by norm_num [f]
    exact ite_eq_right_iff.mpr fun h ↦ (hlt h).elim
  have hpred : trPredDec 1 (grad it0.x) ![-8 / 5, 0] = 208 / 25 := by
    rw [trPredDec_eq_neg_dotProduct_sub, hg0]
    norm_num [dotProduct, Matrix.one_mulVec, Fin.sum_univ_two]
  have hρ : ldlTrRatio f 1 it0.x (grad it0.x) ![-8 / 5, 0] = 9 / 13 := by
    rw [ldlTrRatio_def, hpred]; norm_num [f, it0]
  rw [ldlTrStep_γ]; dsimp only [it0, cfg]
  simp only [inv_one, Matrix.transpose_one, Matrix.diagonal_one, Matrix.mul_one,
    largeDimThresholds_c1, largeDimThresholds_γMin, largeDimThresholds_γMax,
    largeDimThresholds_iAlg3Max]
  rw [htrial, hpred, hρ, hg0, hph1_2, hs0, hbt]
  have hacc : 0 < (208 / 25 : ℝ) ∧ (1 / 4 : ℝ) < 9 / 13 := by norm_num
  have himp : decide (f (![2, 0] + ![-1 / 2, 0]) < f ![2, 0]) = true := by
    rw [decide_eq_true_iff]; norm_num [f]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hacc).elim, himp,
    gammaUpdate_of_interior_failed _ _ _ (by norm_num) (by norm_num)]
  norm_num

/-- When `cfg.iAlg3Max = 3` and initial shift `σ₀` improves `f` while first contraction `γ σ₀`
fails (`bestIdx = 0`), `ldlTrStep` doubles `γ`. -/
theorem ldlTrStep_gamma_doubles_three :
    let cfg := largeDimThresholds (1 / 4) (by norm_num) (by norm_num) 3
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2) * (16 * x 0 ^ 2 + x 1 ^ 2)
    let grad : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ ![16 * x 0, x 1]
    let it0 : LDLtrIterate 2 :=
      { x := ![2, 0], T := 1, gInv := fun _ ↦ 1, Δ := 1, γ := 1 / 4, iter := 0 }
    (ldlTrStep cfg f grad it0).γ = 1 / 2 := by
  intro cfg f grad it0
  have hg0 : grad it0.x = ![32, 0] := by ext i; fin_cases i <;> norm_num [grad, it0]
  have hph1 := phaseOne_largeDim_id_fin2 cfg (by norm_num [cfg])
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 32)
  have hph1_1 : (ldlTrPhaseOne cfg (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![32, 0] 1).1 =
      ![-1, 0] := by rw [hph1]
  have hph1_2 : (ldlTrPhaseOne cfg (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![32, 0] 1).2 =
      31 := by rw [hph1]; norm_num
  have hs0 : shiftedStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![32, 0] 31 = ![-1, 0] := by
    rw [shiftedStep_id_fin2 (by norm_num)]; norm_num
  have hs1 : shiftedStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ![32, 0] (1 / 4 * 31) =
      ![-128 / 35, 0] := by rw [shiftedStep_id_fin2 (by norm_num)]; norm_num
  have hbt : backtrackShift f it0.x 1 (fun _ ↦ 1) ![32, 0] 31 (1 / 4) 3 = (![-1, 0], 31, 0) := by
    rw [backtrackShift_def, hs0]
    have hlt0 : f (it0.x + ![-1, 0]) < f it0.x := by norm_num [f, it0]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt0).elim, backtrackShiftLoop_succ, hs1]
    have hnot1 : ¬ (f (it0.x + ![-128 / 35, 0]) < f (it0.x + ![-1, 0])) := by norm_num [f, it0]
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim]
  have htrial : ldlTrTrialStep cfg f grad it0 = ![-1, 0] := by
    rw [ldlTrTrialStep_def]; dsimp only [it0, cfg]
    simp only [inv_one, largeDimThresholds_iAlg3Max]
    rw [hg0, hph1_1, hph1_2, hbt]; simp
  have hpred : trPredDec 1 (grad it0.x) ![-1, 0] = 63 / 2 := by
    rw [trPredDec_eq_neg_dotProduct_sub, hg0]
    norm_num [dotProduct, Matrix.one_mulVec, Fin.sum_univ_two]
  have hρ : ldlTrRatio f 1 it0.x (grad it0.x) ![-1, 0] = 16 / 21 := by
    rw [ldlTrRatio_def, hpred]; norm_num [f, it0]
  rw [ldlTrStep_γ]; dsimp only [it0, cfg]
  simp only [inv_one, Matrix.transpose_one, Matrix.diagonal_one, Matrix.mul_one,
    largeDimThresholds_c1, largeDimThresholds_γMin, largeDimThresholds_γMax,
    largeDimThresholds_iAlg3Max]
  rw [htrial, hpred, hρ, hg0, hph1_2, hs0, hbt]
  have hacc : 0 < (63 / 2 : ℝ) ∧ (1 / 4 : ℝ) < 16 / 21 := by norm_num
  have himp : decide (f (![2, 0] + ![-1, 0]) < f ![2, 0]) = true := by
    rw [decide_eq_true_iff]; norm_num [f]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hacc).elim, himp,
    gammaUpdate_of_first_contraction_failed _ _ _ (by norm_num)]
  norm_num

end DiscrepanciesAndExecution

end Papers.arxiv_2312_06884

end
