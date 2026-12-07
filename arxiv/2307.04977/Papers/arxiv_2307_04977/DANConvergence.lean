module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Xie, Hengtao He, Shenghui Song, Yonina
   C. Eldar, "Model-Driven Sensing-Node Selection and Power Allocation for Tracking Maneuvering
   Targets in Perceptive Mobile Networks", arXiv:2307.04977 (v2),
   https://arxiv.org/abs/2307.04977. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04977.DANDefs

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Matrix.Order

/-!
# Repaired Convex Regret Analysis for DAN (`arXiv:2307.04977v2`, Section III-B & Appendix A)

Formalizes the sharp repaired `O(√L)` convergence/regret bound for the Deep-Alternative-Network
(DAN) iterates on the convex log-det PCRLB objective `logDetCost` (`ρ = 0`), after restoring the
missing constraint `β₁ < √β₂`, replacing the invalid Appendix A telescoping/product/dimension/sign
bounds (`Theorem1Refutation.lean`) with exact bounds `danRepairedCSqrt` and `danRepairedCConst`,
and verifying joint non-vacuity on the 4D NCV + 2-SN instance
(`dan_convex_regret_repaired_nonvacuity`)
for Section III-B and Appendix A of Lei Xie, Hengtao He, Shenghui Song, and Yonina C. Eldar,
*Model-Driven Sensing-Node Selection and Power Allocation for Tracking Maneuvering Targets in
Perceptive Mobile Networks*, `arXiv:2307.04977v2`.

All results are proved under standard Lean axioms.

## Main declarations

- `danRepairedCSqrt`, `danRepairedCConst`: explicit `√L` and `O(1)` constants in the repaired
  convex regret bound.
- `logDetCost_sub_le_dotProduct`: first-order convexity inequality for `logDetCost` via
  `Matrix.log_det_le_add_trace_mul_sub`.
- `sum_phiInv_mul_dStar_sub_nu_sq_le`: orthogonal projection bound for the simplex Lagrange
  multiplier `danNu`.
- `dan_convex_regret_le_repaired`, `dan_convex_regret_le_repaired_of_rhoa_pos`: sharp repaired
  `O(√L)` regret theorems in the convex `ρ = 0` regime under `β₁ < √β₂`.
- `dan_convex_regret_repaired_nonvacuity`: joint non-vacuity witness instantiating every hypothesis
  of `dan_convex_regret_le_repaired_of_rhoa_pos` on the 4D NCV + 2-SN model.

## Source correspondence

Compiled `main.tex` (`arXiv:2307.04977v2`):
- Section III-B (`main.tex:1168-1208`) and Appendix A (`main.tex:1725-2095`): repaired
  convex regret bound.

## Formalization Notes

- Refutes the literal Theorem 1 statement and four Appendix A proof steps
  in `Theorem1Refutation.lean`; this module establishes the sharp repaired positive theorem in the
  convex regime (`ρ = 0`, `β₁ < √β₂`).
-/

public section

namespace Papers.arxiv_2307_04977

open scoped BigOperators Matrix

/-! ### Sharp Repaired Positive Convex Regret Theorem -/

section RepairedConvexRegret

/-- Explicit `√L` coefficient in the repaired convex regret bound `dan_convex_regret_le_repaired`.
-/
noncomputable def danRepairedCSqrt (N : ℕ) (β₁ β₂ α₁Minus α₁Plus Du1 DΔ : ℝ) : ℝ :=
  DΔ * (N : ℝ) * Du1 / (2 * (1 - β₁) * α₁Minus) +
    2 * α₁Plus * Du1 / ((1 - β₁) ^ 2 * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂))

lemma danRepairedCSqrt_def (N : ℕ) (β₁ β₂ α₁Minus α₁Plus Du1 DΔ : ℝ) :
    danRepairedCSqrt N β₁ β₂ α₁Minus α₁Plus Du1 DΔ =
      DΔ * (N : ℝ) * Du1 / (2 * (1 - β₁) * α₁Minus) +
        2 * α₁Plus * Du1 / ((1 - β₁) ^ 2 * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) := by
  rw [danRepairedCSqrt]

/-- Explicit `O(1)` constant term in the repaired convex regret bound
`dan_convex_regret_le_repaired`. -/
noncomputable def danRepairedCConst (N : ℕ) (β₁ η₁ ρa ηa Du1 DΔ Db2 : ℝ) : ℝ :=
  DΔ * (N : ℝ) * ρa / (2 * (1 - β₁)) +
    ρa * ηa * Db2 / ((1 - β₁) * (1 - ηa)) +
    β₁ * η₁ * Du1 * Real.sqrt DΔ / ((1 - β₁) ^ 2 * (1 - η₁)) +
    ρa * ηa * Real.sqrt Db2 * Real.sqrt DΔ / ((1 - β₁) * (1 - ηa))

lemma danRepairedCConst_def (N : ℕ) (β₁ η₁ ρa ηa Du1 DΔ Db2 : ℝ) :
    danRepairedCConst N β₁ η₁ ρa ηa Du1 DΔ Db2 =
      DΔ * (N : ℝ) * ρa / (2 * (1 - β₁)) +
        ρa * ηa * Db2 / ((1 - β₁) * (1 - ηa)) +
        β₁ * η₁ * Du1 * Real.sqrt DΔ / ((1 - β₁) ^ 2 * (1 - η₁)) +
        ρa * ηa * Real.sqrt Db2 * Real.sqrt DΔ / ((1 - β₁) * (1 - ηa)) := by
  rw [danRepairedCConst]

/-- First-order convexity tangent bound for `logDetCost` via
`Matrix.log_det_le_add_trace_mul_sub`. -/
theorem logDetCost_sub_le_dotProduct {d : Type*} [Fintype d] [DecidableEq d] {N : ℕ}
    {JP : Matrix d d ℝ} (hJP : JP.PosDef) {M : Fin N → Matrix d d ℝ}
    (hM : ∀ n, (M n).PosSemidef) {u uStar : Fin N → ℝ}
    (hu : ∀ n, 0 ≤ u n) (huStar : ∀ n, 0 ≤ uStar n) :
    logDetCost JP M u - logDetCost JP M uStar ≤ gradLogDetCost JP M u ⬝ᵥ (u - uStar) := by
  have hJu : (JP + ∑ n : Fin N, u n • M n).PosDef := by
    simpa [totalFIM_def, dataFIM_def] using totalFIM_posDef hJP zero_le_one hu hM
  have hJuStar : (JP + ∑ n : Fin N, uStar n • M n).PosDef := by
    simpa [totalFIM_def, dataFIM_def] using totalFIM_posDef hJP zero_le_one huStar hM
  have hlog := Matrix.log_det_le_add_trace_mul_sub hJu hJuStar
  have hdiff : (JP + ∑ n : Fin N, uStar n • M n) - (JP + ∑ n : Fin N, u n • M n) =
      ∑ n : Fin N, (uStar n - u n) • M n := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [sub_smul]
  have htr : ((JP + ∑ n : Fin N, u n • M n)⁻¹ *
        ((JP + ∑ n : Fin N, uStar n • M n) - (JP + ∑ n : Fin N, u n • M n))).trace =
      gradLogDetCost JP M u ⬝ᵥ (u - uStar) := by
    rw [hdiff, Matrix.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, dotProduct, gradLogDetCost_apply,
      Pi.sub_apply]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [logDetCost_def, logDetCost_def]; linarith

/-- Orthogonal projection bound for the simplex Lagrange multiplier:
`∑ i, φInv i * (dStar i - danNu φInv dStar)^2 ≤ ∑ i, φInv i * dStar i ^ 2` when `φInv ≥ 0`. -/
theorem sum_phiInv_mul_dStar_sub_nu_sq_le {N : ℕ} {φInv dStar : Fin N → ℝ}
    (hφ : ∀ i : Fin N, 0 ≤ φInv i) :
    ∑ i : Fin N, φInv i * (dStar i - danNu φInv dStar) ^ 2 ≤
      ∑ i : Fin N, φInv i * dStar i ^ 2 := by
  by_cases hsum : ∑ i : Fin N, φInv i = 0
  · have hzero : ∀ i : Fin N, φInv i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hφ j).mp hsum i (Finset.mem_univ i)
    simp [hzero]
  · have hν : (∑ i : Fin N, φInv i) * danNu φInv dStar = ∑ i : Fin N, φInv i * dStar i := by
      rw [danNu_def, mul_div_cancel₀ _ hsum]
    have hexpand :
        ∑ i : Fin N, φInv i * (dStar i - danNu φInv dStar) ^ 2 =
          ∑ i : Fin N, φInv i * dStar i ^ 2 -
            2 * danNu φInv dStar * ∑ i : Fin N, φInv i * dStar i +
            (danNu φInv dStar) ^ 2 * ∑ i : Fin N, φInv i := by
      have hterm : ∀ i : Fin N,
          φInv i * (dStar i - danNu φInv dStar) ^ 2 =
            φInv i * dStar i ^ 2 - 2 * danNu φInv dStar * (φInv i * dStar i) +
              (danNu φInv dStar) ^ 2 * φInv i := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : 2 * danNu φInv dStar * ∑ i : Fin N, φInv i * dStar i =
        2 * (danNu φInv dStar) ^ 2 * ∑ i : Fin N, φInv i := by rw [← hν]; ring
    have hsq_nn : 0 ≤ (danNu φInv dStar) ^ 2 * ∑ i : Fin N, φInv i :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ hφ i)
    rw [hexpand, h2]; linarith

private lemma sum_phiInv_mul_danMomentum1_sq_le {N L : ℕ} (hL : 1 ≤ L)
    {ρa ηa β₁ β₂ η₁ α₁Plus Du1 : ℝ} {αbar : ℕ → ℝ} {grad : ℕ → Fin N → ℝ}
    (hρa : 0 ≤ ρa) (hηa0 : 0 ≤ ηa) (hβ₁0 : 0 ≤ β₁) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hβ_ratio : β₁ < Real.sqrt β₂) (hη₁0 : 0 ≤ η₁) (hη₁1 : η₁ ≤ 1) (hαPlus : 0 < α₁Plus)
    (hαbar : ∀ l ∈ Finset.Icc 1 L, 0 < αbar l ∧ αbar l ≤ α₁Plus)
    (hDu1 : ∀ l ∈ Finset.Icc 1 L, ∑ i : Fin N, |grad l i| ≤ Du1) :
    ∑ l ∈ Finset.Icc 1 L, ∑ i : Fin N,
        danPhiInv ρa ηa αbar (danMomentum2 β₂ grad) l i *
          (danMomentum1 β₁ η₁ grad l i) ^ 2 ≤
      2 * α₁Plus * Du1 /
        ((1 - β₁) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) * Real.sqrt L := by
  let mHat := danMomentum1 β₁ η₁ grad
  let vHat := danMomentum2 β₂ grad
  have hsqrt_β₂ : 0 < Real.sqrt β₂ := Real.sqrt_pos.mpr hβ₂0
  have hsqrt_β₂_le : Real.sqrt β₂ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hβ₂0.le hβ₂1
  have hβ₁1 : β₁ < 1 := lt_trans hβ_ratio hsqrt_β₂_le
  have h1mβ₂ : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr (by linarith)
  have hratio_0 : 0 ≤ β₁ / Real.sqrt β₂ := div_nonneg hβ₁0 hsqrt_β₂.le
  have hratio_1 : β₁ / Real.sqrt β₂ < 1 := (div_lt_one hsqrt_β₂).mpr hβ_ratio
  have hDu1_nn : 0 ≤ Du1 :=
    le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (hDu1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩))
  have hstep : ∀ l ∈ Finset.Icc 1 L, ∀ i : Fin N,
      danPhiInv ρa ηa αbar vHat l i * (mHat l i) ^ 2 ≤
        α₁Plus / ((1 - β₁) * Real.sqrt (1 - β₂)) *
          ∑ p ∈ Finset.Icc 1 l, (β₁ / Real.sqrt β₂) ^ (l - p) * (|grad p i| / Real.sqrt p) := by
    intro l hl i
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hv_nn : 0 ≤ vHat l i := danMomentum2_nonneg hβ₂0.le hβ₂1.le grad l i
    rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
    · have hzero : ∀ p ∈ Finset.Icc 1 l, grad p i = 0 := fun p hp ↦ by
        have hterm_nn : ∀ q ∈ Finset.Icc 1 l,
            0 ≤ (1 - β₂) * β₂ ^ (l - q) * (grad q i) ^ 2 := fun _ _ ↦
          mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hβ₂0.le _)) (sq_nonneg _)
        have hsum_zero :
            ∑ q ∈ Finset.Icc 1 l, (1 - β₂) * β₂ ^ (l - q) * (grad q i) ^ 2 = 0 := by
          rw [← danMomentum2_eq_sum]; exact hv0.symm
        have hp_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero p hp
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hp_zero).resolve_left
          (mul_pos (by linarith) (pow_pos hβ₂0 _)).ne')
      have hm_zero : mHat l i = 0 := by
        have hle := abs_danMomentum1_le hβ₁0 hβ₁1.le hη₁0 hη₁1 grad l i
        rw [Finset.sum_eq_zero fun p hp ↦ by rw [hzero p hp, abs_zero, mul_zero]] at hle
        exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
      rw [show danPhiInv ρa ηa αbar vHat l i * (mHat l i) ^ 2 = 0 by simp [hm_zero]]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun p _ ↦ mul_nonneg (pow_nonneg hratio_0 _) (by positivity))
    · have hα_pos : 0 < αbar l := (hαbar l hl).1
      have hα_le : αbar l ≤ α₁Plus := (hαbar l hl).2
      have hsqrt_l : 0 < Real.sqrt l := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < l))
      have hdiag_lb :
          Real.sqrt (vHat l i) * Real.sqrt l / α₁Plus ≤ danPhiDiag ρa ηa αbar vHat l i := by
        rw [danPhiDiag_apply, danStepSize_def, abs_of_nonneg hv_nn]
        have hrho_nn : 0 ≤ danRhoA ρa ηa l := by rw [danRhoA_def]; positivity
        have hfrac : Real.sqrt (vHat l i) * Real.sqrt l / α₁Plus ≤
            Real.sqrt (vHat l i) / (αbar l / Real.sqrt l) := by
          rw [div_div_eq_mul_div]; exact div_le_div_of_nonneg_left (by positivity) hα_pos hα_le
        linarith
      have hphiInv_le : danPhiInv ρa ηa αbar vHat l i ≤
          α₁Plus / (Real.sqrt l * Real.sqrt (vHat l i)) := by
        rw [danPhiInv_apply]
        have hinv := inv_anti₀
          (by positivity : 0 < Real.sqrt (vHat l i) * Real.sqrt l / α₁Plus) hdiag_lb
        simpa [inv_div, mul_comm] using hinv
      have hm_cs : (mHat l i) ^ 2 ≤
          (∑ p ∈ Finset.Icc 1 l, β₁ ^ (l - p)) *
            (∑ p ∈ Finset.Icc 1 l, β₁ ^ (l - p) * (grad p i) ^ 2) := by
        have hsq : (mHat l i) ^ 2 ≤ (∑ p ∈ Finset.Icc 1 l, β₁ ^ (l - p) * |grad p i|) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            (abs_danMomentum1_le hβ₁0 hβ₁1.le hη₁0 hη₁1 grad l i) 2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 l)
          (fun p ↦ Real.sqrt (β₁ ^ (l - p))) (fun p ↦ Real.sqrt (β₁ ^ (l - p)) * |grad p i|)
        have hprod : (∑ p ∈ Finset.Icc 1 l,
              Real.sqrt (β₁ ^ (l - p)) * (Real.sqrt (β₁ ^ (l - p)) * |grad p i|)) =
            ∑ p ∈ Finset.Icc 1 l, β₁ ^ (l - p) * |grad p i| :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hβ₁0 _)]
        have hsq1 : (∑ p ∈ Finset.Icc 1 l, (Real.sqrt (β₁ ^ (l - p))) ^ 2) =
            ∑ p ∈ Finset.Icc 1 l, β₁ ^ (l - p) :=
          Finset.sum_congr rfl fun p _ ↦ Real.sq_sqrt (pow_nonneg hβ₁0 _)
        have hsq2 : (∑ p ∈ Finset.Icc 1 l, (Real.sqrt (β₁ ^ (l - p)) * |grad p i|) ^ 2) =
            ∑ p ∈ Finset.Icc 1 l, β₁ ^ (l - p) * (grad p i) ^ 2 :=
          Finset.sum_congr rfl fun p _ ↦ by rw [mul_pow, Real.sq_sqrt (pow_nonneg hβ₁0 _), sq_abs]
        rw [hprod, hsq1, hsq2] at hcs; exact hsq.trans hcs
      have hgeom : ∑ p ∈ Finset.Icc 1 l, β₁ ^ (l - p) ≤ 1 / (1 - β₁) :=
        sum_Icc_rev_geom_le hβ₁0 hβ₁1 l
      have hterm_le : ∀ p ∈ Finset.Icc 1 l,
          β₁ ^ (l - p) * (grad p i) ^ 2 / Real.sqrt (vHat l i) ≤
            (β₁ / Real.sqrt β₂) ^ (l - p) * |grad p i| / Real.sqrt (1 - β₂) := fun p hp ↦ by
        have hv_ge : (1 - β₂) * β₂ ^ (l - p) * (grad p i) ^ 2 ≤ vHat l i := by
          dsimp only [vHat]; rw [danMomentum2_eq_sum]
          exact Finset.single_le_sum (f := fun q ↦ (1 - β₂) * β₂ ^ (l - q) * (grad q i) ^ 2)
            (fun q _ ↦ mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hβ₂0.le _)) (sq_nonneg _))
            hp
        have hrt_ge : Real.sqrt (1 - β₂) * (Real.sqrt β₂) ^ (l - p) * |grad p i| ≤
            Real.sqrt (vHat l i) := by
          have hsq_eq : (Real.sqrt (1 - β₂) * (Real.sqrt β₂) ^ (l - p) * |grad p i|) ^ 2 =
              (1 - β₂) * β₂ ^ (l - p) * (grad p i) ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm (l - p) 2, pow_mul,
              Real.sq_sqrt (by linarith), Real.sq_sqrt hβ₂0.le, sq_abs]
          exact Real.le_sqrt_of_sq_le (hsq_eq ▸ hv_ge)
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hv_pos) h1mβ₂]
        have hpow_div : (β₁ / Real.sqrt β₂) ^ (l - p) * (Real.sqrt β₂) ^ (l - p) =
            β₁ ^ (l - p) := by
          rw [div_pow, div_mul_cancel₀ _ (pow_pos hsqrt_β₂ _).ne']
        calc β₁ ^ (l - p) * (grad p i) ^ 2 * Real.sqrt (1 - β₂)
            = (β₁ / Real.sqrt β₂) ^ (l - p) * |grad p i| *
                (Real.sqrt (1 - β₂) * (Real.sqrt β₂) ^ (l - p) * |grad p i|) := by
              have hsg : (grad p i) ^ 2 = |grad p i| * |grad p i| := by rw [← sq, sq_abs]
              rw [hsg]; linear_combination -(|grad p i| ^ 2 * Real.sqrt (1 - β₂)) * hpow_div
          _ ≤ (β₁ / Real.sqrt β₂) ^ (l - p) * |grad p i| * Real.sqrt (vHat l i) :=
              mul_le_mul_of_nonneg_left hrt_ge (by positivity)
      have hsqrt_v_pos : 0 < Real.sqrt (vHat l i) := Real.sqrt_pos.mpr hv_pos
      calc danPhiInv ρa ηa αbar vHat l i * (mHat l i) ^ 2
          ≤ (α₁Plus / (Real.sqrt l * Real.sqrt (vHat l i))) *
              ((1 / (1 - β₁)) * ∑ p ∈ Finset.Icc 1 l, β₁ ^ (l - p) * (grad p i) ^ 2) := by
            refine mul_le_mul hphiInv_le (hm_cs.trans (mul_le_mul_of_nonneg_right hgeom
              (Finset.sum_nonneg fun p _ ↦ mul_nonneg (pow_nonneg hβ₁0 _) (sq_nonneg _))))
              (sq_nonneg _) (by positivity)
        _ = (α₁Plus / (Real.sqrt l * (1 - β₁))) *
              ∑ p ∈ Finset.Icc 1 l, (β₁ ^ (l - p) * (grad p i) ^ 2 / Real.sqrt (vHat l i)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ ↦ by field_simp
        _ ≤ (α₁Plus / (Real.sqrt l * (1 - β₁))) *
              ∑ p ∈ Finset.Icc 1 l,
                ((β₁ / Real.sqrt β₂) ^ (l - p) * |grad p i| / Real.sqrt (1 - β₂)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
        _ ≤ α₁Plus / ((1 - β₁) * Real.sqrt (1 - β₂)) *
              ∑ p ∈ Finset.Icc 1 l, (β₁ / Real.sqrt β₂) ^ (l - p) * (|grad p i| / Real.sqrt p) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp_pos : 0 < p := (Finset.mem_Icc.mp hp).1
            have hinv_le : (Real.sqrt l)⁻¹ ≤ (Real.sqrt p)⁻¹ :=
              inv_anti₀ (Real.sqrt_pos.mpr (by exact_mod_cast hp_pos))
                (Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_Icc.mp hp).2))
            calc α₁Plus / (Real.sqrt l * (1 - β₁)) *
                  ((β₁ / Real.sqrt β₂) ^ (l - p) * |grad p i| / Real.sqrt (1 - β₂))
                = α₁Plus / ((1 - β₁) * Real.sqrt (1 - β₂)) *
                    ((β₁ / Real.sqrt β₂) ^ (l - p) * (|grad p i| * (Real.sqrt l)⁻¹)) := by
                  field_simp
              _ ≤ α₁Plus / ((1 - β₁) * Real.sqrt (1 - β₂)) *
                    ((β₁ / Real.sqrt β₂) ^ (l - p) * (|grad p i| * (Real.sqrt p)⁻¹)) := by
                  gcongr
              _ = α₁Plus / ((1 - β₁) * Real.sqrt (1 - β₂)) *
                    ((β₁ / Real.sqrt β₂) ^ (l - p) * (|grad p i| / Real.sqrt p)) := by
                  rw [show |grad p i| * (Real.sqrt p)⁻¹ = |grad p i| / Real.sqrt p from
                    (div_eq_mul_inv _ _).symm]
  calc ∑ l ∈ Finset.Icc 1 L, ∑ i : Fin N, danPhiInv ρa ηa αbar vHat l i * (mHat l i) ^ 2
      ≤ ∑ l ∈ Finset.Icc 1 L, ∑ i : Fin N,
          α₁Plus / ((1 - β₁) * Real.sqrt (1 - β₂)) *
            ∑ p ∈ Finset.Icc 1 l, (β₁ / Real.sqrt β₂) ^ (l - p) * (|grad p i| / Real.sqrt p) :=
        Finset.sum_le_sum fun l hl ↦ Finset.sum_le_sum fun i _ ↦ hstep l hl i
    _ = α₁Plus / ((1 - β₁) * Real.sqrt (1 - β₂)) *
          ∑ l ∈ Finset.Icc 1 L, ∑ p ∈ Finset.Icc 1 l,
            (β₁ / Real.sqrt β₂) ^ (l - p) * ((∑ i : Fin N, |grad p i|) / Real.sqrt p) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.mul_sum, ← Finset.sum_div]
    _ ≤ α₁Plus / ((1 - β₁) * Real.sqrt (1 - β₂)) *
          ∑ l ∈ Finset.Icc 1 L, ∑ p ∈ Finset.Icc 1 l,
            (β₁ / Real.sqrt β₂) ^ (l - p) * (Du1 / Real.sqrt p) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun l hl ↦ Finset.sum_le_sum fun p hp ↦ ?_
        have hp_mem : p ∈ Finset.Icc 1 L :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp).1,
            (Finset.mem_Icc.mp hp).2.trans (Finset.mem_Icc.mp hl).2⟩
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hDu1 p hp_mem) (Real.sqrt_nonneg _)) (pow_nonneg hratio_0 _)
    _ = α₁Plus / ((1 - β₁) * Real.sqrt (1 - β₂)) *
          ∑ p ∈ Finset.Icc 1 L, (Du1 / Real.sqrt p) *
            ∑ l ∈ Finset.Icc p L, (β₁ / Real.sqrt β₂) ^ (l - p) := by
        rw [sum_Icc_Icc_swap]; congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    _ ≤ α₁Plus / ((1 - β₁) * Real.sqrt (1 - β₂)) *
          ∑ p ∈ Finset.Icc 1 L, (Du1 / Real.sqrt p) * (1 / (1 - β₁ / Real.sqrt β₂)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
          (sum_Icc_sub_geom_le hratio_0 hratio_1 p L) (div_nonneg hDu1_nn (Real.sqrt_nonneg _))
    _ = α₁Plus * Du1 / ((1 - β₁) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) *
          ∑ p ∈ Finset.Icc 1 L, (Real.sqrt p)⁻¹ := by
        have h1mβ₁ : 1 - β₁ ≠ 0 := by linarith
        have h1mr : 1 - β₁ / Real.sqrt β₂ ≠ 0 := by linarith
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [show Du1 / Real.sqrt p = Du1 * (Real.sqrt p)⁻¹ from div_eq_mul_inv _ _]
        field_simp
    _ ≤ 2 * α₁Plus * Du1 /
          ((1 - β₁) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) * Real.sqrt L := by
        have hpref_nn : 0 ≤ α₁Plus * Du1 /
            ((1 - β₁) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) :=
          div_nonneg (mul_nonneg hαPlus.le hDu1_nn)
            (mul_nonneg (mul_nonneg (by linarith) h1mβ₂.le) (by linarith))
        calc α₁Plus * Du1 / ((1 - β₁) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) *
              ∑ p ∈ Finset.Icc 1 L, (Real.sqrt p)⁻¹
            ≤ α₁Plus * Du1 / ((1 - β₁) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) *
                (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le L) hpref_nn
          _ = _ := by ring

/-- **Sharp repaired positive convex regret theorem**: for convex `logDetCost JP M` (`ρ = 0`),
assuming `β₁ < √β₂`, `0 < β₂ < 1`, `0 ≤ η₁ < 1`, `0 ≤ ηa < 1`, `0 ≤ ρa`, bounded step sizes
`0 < α₁⁻ ≤ αbar l ≤ α₁⁺`, feasible `snSimplexSet` iterates with positive diagonal entries
`0 < danPhiDiag ... l i` and non-increasing inverse steps `φ_{l,i}^{-1} ≤ φ_{l-1,i}^{-1}`, the
DAN regret satisfies an explicit `O(√L)` bound. -/
theorem dan_convex_regret_le_repaired {d : Type*} [Fintype d] [DecidableEq d]
    {N L : ℕ} (hL : 1 ≤ L) {Nmax ρa ηa β₁ β₂ η₁ α₁Minus α₁Plus Du1 DΔ Db2 : ℝ}
    {JP : Matrix d d ℝ} (hJP : JP.PosDef) {M : Fin N → Matrix d d ℝ}
    (hM : ∀ n, (M n).PosSemidef)
    (hρa : 0 ≤ ρa) (hηa0 : 0 ≤ ηa) (hηa1 : ηa < 1)
    (hβ₁0 : 0 ≤ β₁) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hβ_ratio : β₁ < Real.sqrt β₂)
    (hη₁0 : 0 ≤ η₁) (hη₁1 : η₁ < 1)
    (hα₁Minus : 0 < α₁Minus) {αbar : ℕ → ℝ}
    (hαbar : ∀ l ∈ Finset.Icc 1 L, α₁Minus ≤ αbar l ∧ αbar l ≤ α₁Plus)
    {uSeq vStar zStar : ℕ → Fin N → ℝ} {uStar : Fin N → ℝ}
    (huStar : uStar ∈ snSimplexSet N Nmax)
    (huSeq : ∀ l ∈ Finset.Icc 1 L, uSeq l ∈ snSimplexSet N Nmax)
    (hφ_pos : ∀ l ∈ Finset.Icc 1 L, ∀ i : Fin N,
      0 < danPhiDiag ρa ηa αbar
        (danMomentum2 β₂ (fun k ↦ gradLogDetCost JP M (uSeq k))) l i)
    (hφ_mono : ∀ l ∈ Finset.Icc 2 L, ∀ i : Fin N,
      danPhiInv ρa ηa αbar (danMomentum2 β₂ (fun k ↦ gradLogDetCost JP M (uSeq k))) l i ≤
        danPhiInv ρa ηa αbar
          (danMomentum2 β₂ (fun k ↦ gradLogDetCost JP M (uSeq k))) (l - 1) i)
    (h_update : ∀ l ∈ Finset.Icc 1 L,
      uSeq (l + 1) = danUpdate (uSeq l)
        (danPhiInv ρa ηa αbar (danMomentum2 β₂ (fun k ↦ gradLogDetCost JP M (uSeq k))) l)
        (danDStar (danMomentum1 β₁ η₁ (fun k ↦ gradLogDetCost JP M (uSeq k)) l)
          (danRhoA ρa ηa l) (vStar l) (zStar l)))
    (hDu1 : ∀ l ∈ Finset.Icc 1 L, ∑ i : Fin N, |gradLogDetCost JP M (uSeq l) i| ≤ Du1)
    (hDΔ : ∀ l ∈ Finset.Icc 1 L, ∑ i : Fin N, (uSeq l i - uStar i) ^ 2 ≤ DΔ)
    (hDb2 : ∀ l ∈ Finset.Icc 1 L, ∑ i : Fin N, (vStar l i - zStar l i) ^ 2 ≤ Db2) :
    danRegret (logDetCost JP M) uSeq uStar L ≤
      danRepairedCSqrt N β₁ β₂ α₁Minus α₁Plus Du1 DΔ * Real.sqrt L +
        danRepairedCConst N β₁ η₁ ρa ηa Du1 DΔ Db2 := by
  let grad : ℕ → Fin N → ℝ := fun k ↦ gradLogDetCost JP M (uSeq k)
  let mHat := danMomentum1 β₁ η₁ grad
  let vHat := danMomentum2 β₂ grad
  let φ := fun l i ↦ danPhiDiag ρa ηa αbar vHat l i
  let φInv := fun l i ↦ danPhiInv ρa ηa αbar vHat l i
  let dStar := fun l ↦ danDStar (mHat l) (danRhoA ρa ηa l) (vStar l) (zStar l)
  let bHat := fun l i ↦ vStar l i - zStar l i
  let Δu := fun l i ↦ uSeq l i - uStar i
  have hsqrt_β₂ : 0 < Real.sqrt β₂ := Real.sqrt_pos.mpr hβ₂0
  have hsqrt_β₂_le : Real.sqrt β₂ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hβ₂0.le hβ₂1
  have hβ₁1 : β₁ < 1 := lt_trans hβ_ratio hsqrt_β₂_le
  have hαPlus : 0 < α₁Plus := by have := hαbar 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩); linarith
  have hDu1_nn : 0 ≤ Du1 :=
    le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hDu1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩))
  have hDΔ_nn : 0 ≤ DΔ :=
    le_trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hDΔ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩))
  have hDb2_nn : 0 ≤ Db2 :=
    le_trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hDb2 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩))
  have hβ1l_bounds : ∀ l : ℕ, 0 ≤ danBeta1 β₁ η₁ l ∧ danBeta1 β₁ η₁ l ≤ β₁ := fun l ↦ by
    rw [danBeta1_def]; exact ⟨mul_nonneg hβ₁0 (pow_nonneg hη₁0 _),
      mul_le_of_le_one_right hβ₁0 (pow_le_one₀ hη₁0 hη₁1.le)⟩
  have hstep_ineq : ∀ l ∈ Finset.Icc 1 L,
      ∑ i : Fin N, grad l i * Δu l i ≤
        (∑ i : Fin N, φ l i * ((Δu l i) ^ 2 - (Δu (l + 1) i) ^ 2)) /
            (2 * (1 - danBeta1 β₁ η₁ l)) +
          (∑ i : Fin N, φInv l i * (mHat l i) ^ 2) / (1 - β₁) +
          (∑ i : Fin N, (danRhoA ρa ηa l) ^ 2 * φInv l i * (bHat l i) ^ 2) / (1 - β₁) +
          danBeta1 β₁ η₁ l / (1 - danBeta1 β₁ η₁ l) * ∑ i : Fin N, |mHat (l - 1) i| * |Δu l i| +
          danRhoA ρa ηa l / (1 - danBeta1 β₁ η₁ l) * ∑ i : Fin N, |bHat l i| * |Δu l i| := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have h1m_pos : 0 < 1 - danBeta1 β₁ η₁ l := by linarith [(hβ1l_bounds l).2]
    have h1m_le : 1 - β₁ ≤ 1 - danBeta1 β₁ η₁ l := by linarith [(hβ1l_bounds l).2]
    have hΔ_sum0 : ∑ i : Fin N, Δu l i = 0 := by
      simp only [Δu, Finset.sum_sub_distrib,
        (mem_snSimplexSet_iff.mp (huSeq l hl)).1, (mem_snSimplexSet_iff.mp huStar).1, sub_self]
    have hcoord_sq : ∀ i : Fin N,
        2 * (dStar l i - danNu (φInv l) (dStar l)) * Δu l i =
          φ l i * ((Δu l i) ^ 2 - (Δu (l + 1) i) ^ 2) +
            φInv l i * (dStar l i - danNu (φInv l) (dStar l)) ^ 2 := fun i ↦ by
      have hupd_i :
          Δu (l + 1) i = Δu l i - φInv l i * (dStar l i - danNu (φInv l) (dStar l)) := by
        dsimp only [Δu]; rw [h_update l hl, danUpdate_apply]; ring
      have hmul1 : φ l i * φInv l i = 1 := by
        dsimp only [φ, φInv]; rw [danPhiInv_apply, mul_inv_cancel₀ (hφ_pos l hl i).ne']
      have hmul2 : φ l i * (φInv l i) ^ 2 = φInv l i := by
        calc φ l i * (φInv l i) ^ 2 = (φ l i * φInv l i) * φInv l i := by ring
          _ = φInv l i := by rw [hmul1, one_mul]
      rw [hupd_i]
      linear_combination (-2 * Δu l i * (dStar l i - danNu (φInv l) (dStar l))) * hmul1 +
        ((dStar l i - danNu (φInv l) (dStar l)) ^ 2) * hmul2
    have hsum_dStar :
        2 * ∑ i : Fin N, dStar l i * Δu l i ≤
          ∑ i : Fin N, φ l i * ((Δu l i) ^ 2 - (Δu (l + 1) i) ^ 2) +
            ∑ i : Fin N, φInv l i * (dStar l i) ^ 2 := by
      have hnu0 : ∑ i : Fin N, 2 * danNu (φInv l) (dStar l) * Δu l i = 0 := by
        rw [← Finset.mul_sum, hΔ_sum0, mul_zero]
      have hproj := sum_phiInv_mul_dStar_sub_nu_sq_le (dStar := dStar l) (φInv := φInv l)
        fun i ↦ by dsimp only [φInv]; rw [danPhiInv_apply]; exact inv_nonneg.mpr (hφ_pos l hl i).le
      have hsum_eq : 2 * ∑ i : Fin N, dStar l i * Δu l i =
          ∑ i : Fin N, φ l i * ((Δu l i) ^ 2 - (Δu (l + 1) i) ^ 2) +
            ∑ i : Fin N, φInv l i * (dStar l i - danNu (φInv l) (dStar l)) ^ 2 := by
        calc 2 * ∑ i : Fin N, dStar l i * Δu l i
            = 2 * ∑ i : Fin N, dStar l i * Δu l i -
                ∑ i : Fin N, 2 * danNu (φInv l) (dStar l) * Δu l i := by rw [hnu0, sub_zero]
          _ = ∑ i : Fin N, 2 * (dStar l i - danNu (φInv l) (dStar l)) * Δu l i := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = _ := by simp_rw [hcoord_sq, Finset.sum_add_distrib]
      change _ ≤ _
      linarith [show ∑ i : Fin N, φInv l i * (dStar l i - danNu (φInv l) (dStar l)) ^ 2 ≤
        ∑ i : Fin N, φInv l i * (dStar l i) ^ 2 from hproj]
    have hm_rec : ∀ i : Fin N,
        (1 - danBeta1 β₁ η₁ l) * grad l i =
          dStar l i - danBeta1 β₁ η₁ l * mHat (l - 1) i + danRhoA ρa ηa l * bHat l i := fun i ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      dsimp only [dStar, bHat, mHat]
      rw [danDStar_apply, danMomentum1_succ_apply, Nat.succ_sub_one]; ring
    have hφInv_nn : ∀ i : Fin N, 0 ≤ φInv l i := fun i ↦ by
      dsimp only [φInv]; rw [danPhiInv_apply]; exact inv_nonneg.mpr (hφ_pos l hl i).le
    have hdStar_sq :
        ∑ i : Fin N, φInv l i * (dStar l i) ^ 2 ≤
          2 * ∑ i : Fin N, φInv l i * (mHat l i) ^ 2 +
            2 * ∑ i : Fin N, (danRhoA ρa ηa l) ^ 2 * φInv l i * (bHat l i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hφ_nn : 0 ≤ φInv l i := hφInv_nn i
      have hsq_ab : (mHat l i - danRhoA ρa ηa l * bHat l i) ^ 2 ≤
          2 * (mHat l i) ^ 2 + 2 * (danRhoA ρa ηa l * bHat l i) ^ 2 := by
        nlinarith [sq_nonneg (mHat l i + danRhoA ρa ηa l * bHat l i)]
      have hd_eq : dStar l i = mHat l i - danRhoA ρa ηa l * bHat l i := by
        dsimp only [dStar, bHat]; rw [danDStar_apply]
      rw [hd_eq]; nlinarith
    have hgrad_id :
        2 * (1 - danBeta1 β₁ η₁ l) * ∑ i : Fin N, grad l i * Δu l i =
          2 * ∑ i : Fin N, dStar l i * Δu l i -
            2 * danBeta1 β₁ η₁ l * ∑ i : Fin N, mHat (l - 1) i * Δu l i +
            2 * danRhoA ρa ηa l * ∑ i : Fin N, bHat l i * Δu l i := by
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by linear_combination (2 * Δu l i) * hm_rec i
    have hm_abs : - ∑ i : Fin N, mHat (l - 1) i * Δu l i ≤
        ∑ i : Fin N, |mHat (l - 1) i| * |Δu l i| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa [abs_mul] using neg_le_abs (mHat (l - 1) i * Δu l i)
    have hb_abs : ∑ i : Fin N, bHat l i * Δu l i ≤ ∑ i : Fin N, |bHat l i| * |Δu l i| :=
      Finset.sum_le_sum fun i _ ↦ by simpa [abs_mul] using le_abs_self (bHat l i * Δu l i)
    have hrho_nn : 0 ≤ danRhoA ρa ηa l := by rw [danRhoA_def]; positivity
    have hcomb :
        2 * (1 - danBeta1 β₁ η₁ l) * ∑ i : Fin N, grad l i * Δu l i ≤
          ∑ i : Fin N, φ l i * ((Δu l i) ^ 2 - (Δu (l + 1) i) ^ 2) +
            2 * ∑ i : Fin N, φInv l i * (mHat l i) ^ 2 +
            2 * ∑ i : Fin N, (danRhoA ρa ηa l) ^ 2 * φInv l i * (bHat l i) ^ 2 +
            2 * danBeta1 β₁ η₁ l * ∑ i : Fin N, |mHat (l - 1) i| * |Δu l i| +
            2 * danRhoA ρa ηa l * ∑ i : Fin N, |bHat l i| * |Δu l i| := by
      have hm_m := mul_le_mul_of_nonneg_left hm_abs
        (by nlinarith [(hβ1l_bounds l).1] : 0 ≤ 2 * danBeta1 β₁ η₁ l)
      have hb_m := mul_le_mul_of_nonneg_left hb_abs (by linarith : 0 ≤ 2 * danRhoA ρa ηa l)
      linarith
    have hdiv := div_le_div_of_nonneg_right hcomb (by linarith : 0 ≤ 2 * (1 - danBeta1 β₁ η₁ l))
    rw [mul_div_cancel_left₀ _ (by linarith)] at hdiv
    have hm_nn : 0 ≤ ∑ i : Fin N, φInv l i * (mHat l i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hφInv_nn i) (sq_nonneg _)
    have hb_nn : 0 ≤ ∑ i : Fin N, (danRhoA ρa ηa l) ^ 2 * φInv l i * (bHat l i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (hφInv_nn i)) (sq_nonneg _)
    have hm_div : 2 * (∑ i : Fin N, φInv l i * (mHat l i) ^ 2) / (2 * (1 - danBeta1 β₁ η₁ l)) ≤
        (∑ i : Fin N, φInv l i * (mHat l i) ^ 2) / (1 - β₁) := by
      rw [show 2 * (∑ i : Fin N, φInv l i * (mHat l i) ^ 2) / (2 * (1 - danBeta1 β₁ η₁ l)) =
        (∑ i : Fin N, φInv l i * (mHat l i) ^ 2) / (1 - danBeta1 β₁ η₁ l) by field_simp]
      exact div_le_div_of_nonneg_left hm_nn (by linarith) h1m_le
    have hb_div : 2 * (∑ i : Fin N, (danRhoA ρa ηa l) ^ 2 * φInv l i * (bHat l i) ^ 2) /
          (2 * (1 - danBeta1 β₁ η₁ l)) ≤
        (∑ i : Fin N, (danRhoA ρa ηa l) ^ 2 * φInv l i * (bHat l i) ^ 2) / (1 - β₁) := by
      rw [show 2 * (∑ i : Fin N, (danRhoA ρa ηa l) ^ 2 * φInv l i * (bHat l i) ^ 2) /
          (2 * (1 - danBeta1 β₁ η₁ l)) =
        (∑ i : Fin N, (danRhoA ρa ηa l) ^ 2 * φInv l i * (bHat l i) ^ 2) /
          (1 - danBeta1 β₁ η₁ l) by field_simp]
      exact div_le_div_of_nonneg_left hb_nn (by linarith) h1m_le
    have hsplit_div :
        (∑ i : Fin N, φ l i * ((Δu l i) ^ 2 - (Δu (l + 1) i) ^ 2) +
            2 * ∑ i : Fin N, φInv l i * (mHat l i) ^ 2 +
            2 * ∑ i : Fin N, (danRhoA ρa ηa l) ^ 2 * φInv l i * (bHat l i) ^ 2 +
            2 * danBeta1 β₁ η₁ l * ∑ i : Fin N, |mHat (l - 1) i| * |Δu l i| +
            2 * danRhoA ρa ηa l * ∑ i : Fin N, |bHat l i| * |Δu l i|) /
          (2 * (1 - danBeta1 β₁ η₁ l)) =
        (∑ i : Fin N, φ l i * ((Δu l i) ^ 2 - (Δu (l + 1) i) ^ 2)) / (2 * (1 - danBeta1 β₁ η₁ l)) +
          2 * (∑ i : Fin N, φInv l i * (mHat l i) ^ 2) / (2 * (1 - danBeta1 β₁ η₁ l)) +
          2 * (∑ i : Fin N, (danRhoA ρa ηa l) ^ 2 * φInv l i * (bHat l i) ^ 2) /
            (2 * (1 - danBeta1 β₁ η₁ l)) +
          danBeta1 β₁ η₁ l / (1 - danBeta1 β₁ η₁ l) * ∑ i : Fin N, |mHat (l - 1) i| * |Δu l i| +
          danRhoA ρa ηa l / (1 - danBeta1 β₁ η₁ l) * ∑ i : Fin N, |bHat l i| * |Δu l i| := by
      field_simp
    linarith
  have hpieceA :
      ∑ l ∈ Finset.Icc 1 L,
          (∑ i : Fin N, φ l i * ((Δu l i) ^ 2 - (Δu (l + 1) i) ^ 2)) /
            (2 * (1 - danBeta1 β₁ η₁ l)) ≤
        DΔ * (N : ℝ) * Du1 / (2 * (1 - β₁) * α₁Minus) * Real.sqrt L +
          DΔ * (N : ℝ) * ρa / (2 * (1 - β₁)) := by
    let A := fun l ↦ (∑ i : Fin N, φ l i * (Δu l i) ^ 2) / (2 * (1 - danBeta1 β₁ η₁ l))
    let B := fun l ↦ (∑ i : Fin N, φ l i * (Δu (l + 1) i) ^ 2) / (2 * (1 - danBeta1 β₁ η₁ l))
    have hsplit :
        ∑ l ∈ Finset.Icc 1 L,
            (∑ i : Fin N, φ l i * ((Δu l i) ^ 2 - (Δu (l + 1) i) ^ 2)) /
              (2 * (1 - danBeta1 β₁ η₁ l)) =
          A 1 - B L + ∑ l ∈ Finset.Icc 2 L, (A l - B (l - 1)) := by
      have hterm : ∀ l, (∑ i : Fin N, φ l i * ((Δu l i) ^ 2 - (Δu (l + 1) i) ^ 2)) /
          (2 * (1 - danBeta1 β₁ η₁ l)) = A l - B l := fun l ↦ by
        simp only [A, B, mul_sub, Finset.sum_sub_distrib, sub_div]
      simp_rw [hterm]; exact sum_Icc_sub_shift L hL A B
    have hBL_nn : 0 ≤ B L := div_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hφ_pos L (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩) i).le (sq_nonneg _))
      (by linarith [(hβ1l_bounds L).2])
    have hA1 : A 1 ≤ DΔ / (2 * (1 - β₁)) * ∑ i : Fin N, φ 1 i := by
      have h1 : ∑ i : Fin N, φ 1 i * (Δu 1 i) ^ 2 ≤ DΔ * ∑ i : Fin N, φ 1 i := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have hΔi : (Δu 1 i) ^ 2 ≤ DΔ :=
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (Δu 1 j)) (Finset.mem_univ i)).trans
            (hDΔ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩))
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hΔi (hφ_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩) i).le
      calc A 1 ≤ (DΔ * ∑ i : Fin N, φ 1 i) / (2 * (1 - danBeta1 β₁ η₁ 1)) :=
            div_le_div_of_nonneg_right h1 (by linarith [(hβ1l_bounds 1).2])
        _ ≤ (DΔ * ∑ i : Fin N, φ 1 i) / (2 * (1 - β₁)) :=
            div_le_div_of_nonneg_left (mul_nonneg hDΔ_nn
              (Finset.sum_nonneg fun i _ ↦ (hφ_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩) i).le))
              (by linarith) (by linarith [(hβ1l_bounds 1).2])
        _ = DΔ / (2 * (1 - β₁)) * ∑ i : Fin N, φ 1 i := by ring
    have hstep_tel : ∀ l ∈ Finset.Icc 2 L,
        A l - B (l - 1) ≤ DΔ / (2 * (1 - β₁)) * ∑ i : Fin N, (φ l i - φ (l - 1) i) := by
      intro l hl
      have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
      have hlL : l ≤ L := (Finset.mem_Icc.mp hl).2
      have hlm1_mem : l - 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hl_mem : l ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, hlL⟩
      have hβ_mono : danBeta1 β₁ η₁ l ≤ danBeta1 β₁ η₁ (l - 1) := by
        rw [danBeta1_def, danBeta1_def]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hη₁0 hη₁1.le (Nat.sub_le l 1)) hβ₁0
      have hB_ge : (∑ i : Fin N, φ (l - 1) i * (Δu l i) ^ 2) / (2 * (1 - danBeta1 β₁ η₁ l)) ≤
          B (l - 1) := by
        have hnum_nn : 0 ≤ ∑ i : Fin N, φ (l - 1) i * (Δu l i) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hφ_pos (l - 1) hlm1_mem i).le (sq_nonneg _)
        dsimp only [B]; rw [show l - 1 + 1 = l by omega]
        exact div_le_div_of_nonneg_left hnum_nn
          (by linarith [(hβ1l_bounds (l - 1)).2]) (by linarith)
      have hφ_ge : ∀ i : Fin N, φ (l - 1) i ≤ φ l i := fun i ↦ by
        have hinv := hφ_mono l hl i
        rw [danPhiInv_apply, danPhiInv_apply] at hinv
        exact (inv_le_inv₀ (hφ_pos l hl_mem i) (hφ_pos (l - 1) hlm1_mem i)).mp hinv
      have hdiff_nn : 0 ≤ ∑ i : Fin N, (φ l i - φ (l - 1) i) * (Δu l i) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hφ_ge i)) (sq_nonneg _)
      have hnum_ub : ∑ i : Fin N, (φ l i - φ (l - 1) i) * (Δu l i) ^ 2 ≤
          DΔ * ∑ i : Fin N, (φ l i - φ (l - 1) i) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have hΔi : (Δu l i) ^ 2 ≤ DΔ :=
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (Δu l j)) (Finset.mem_univ i)).trans
            (hDΔ l hl_mem)
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hΔi (sub_nonneg.mpr (hφ_ge i))
      calc A l - B (l - 1)
          ≤ (∑ i : Fin N, (φ l i - φ (l - 1) i) * (Δu l i) ^ 2) /
              (2 * (1 - danBeta1 β₁ η₁ l)) := by
            have hsub : A l - (∑ i : Fin N, φ (l - 1) i * (Δu l i) ^ 2) /
                  (2 * (1 - danBeta1 β₁ η₁ l)) =
                (∑ i : Fin N, (φ l i - φ (l - 1) i) * (Δu l i) ^ 2) /
                  (2 * (1 - danBeta1 β₁ η₁ l)) := by
              dsimp only [A]; simp_rw [← sub_div, ← Finset.sum_sub_distrib, sub_mul]
            linarith
        _ ≤ (∑ i : Fin N, (φ l i - φ (l - 1) i) * (Δu l i) ^ 2) / (2 * (1 - β₁)) :=
            div_le_div_of_nonneg_left hdiff_nn (by linarith) (by linarith [(hβ1l_bounds l).2])
        _ ≤ (DΔ * ∑ i : Fin N, (φ l i - φ (l - 1) i)) / (2 * (1 - β₁)) :=
            div_le_div_of_nonneg_right hnum_ub (by linarith)
        _ = DΔ / (2 * (1 - β₁)) * ∑ i : Fin N, (φ l i - φ (l - 1) i) := by ring
    have htel_phi :
        ∑ i : Fin N, φ 1 i + ∑ l ∈ Finset.Icc 2 L, ∑ i : Fin N, (φ l i - φ (l - 1) i) =
          ∑ i : Fin N, φ L i := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have htel_i :
          ∀ K : ℕ, 1 ≤ K → φ 1 i + ∑ l ∈ Finset.Icc 2 K, (φ l i - φ (l - 1) i) = φ K i :=
        fun K hK ↦ by induction K, hK using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
              rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), Nat.add_sub_cancel]; linarith
      exact htel_i L hL
    have hφL_ub : ∀ i : Fin N, φ L i ≤ Du1 * Real.sqrt L / α₁Minus + ρa := fun i ↦ by
      have hv_ub : vHat L i ≤ Du1 ^ 2 := by
        dsimp only [vHat]; rw [danMomentum2_eq_sum]
        have hgeom_sum : ∑ p ∈ Finset.Icc 1 L, (1 - β₂) * β₂ ^ (L - p) ≤ 1 := by
          rw [← Finset.mul_sum]
          have hmul := mul_le_mul_of_nonneg_left (sum_Icc_rev_geom_le hβ₂0.le hβ₂1 L)
            (by linarith : 0 ≤ 1 - β₂)
          rwa [mul_one_div_cancel (by linarith : 1 - β₂ ≠ 0)] at hmul
        calc ∑ p ∈ Finset.Icc 1 L, (1 - β₂) * β₂ ^ (L - p) * (grad p i) ^ 2
            ≤ ∑ p ∈ Finset.Icc 1 L, (1 - β₂) * β₂ ^ (L - p) * Du1 ^ 2 := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hgp := (Finset.single_le_sum (fun j _ ↦ abs_nonneg (grad p j))
                (Finset.mem_univ i)).trans (hDu1 p hp)
              exact mul_le_mul_of_nonneg_left
                (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hgp 2)
                (mul_nonneg (by linarith) (pow_nonneg hβ₂0.le _))
          _ = (∑ p ∈ Finset.Icc 1 L, (1 - β₂) * β₂ ^ (L - p)) * Du1 ^ 2 := by rw [← Finset.sum_mul]
          _ ≤ 1 * Du1 ^ 2 := mul_le_mul_of_nonneg_right hgeom_sum (sq_nonneg _)
          _ = Du1 ^ 2 := one_mul _
      have hsqrt_v : Real.sqrt |vHat L i| ≤ Du1 := by
        rw [abs_of_nonneg (danMomentum2_nonneg hβ₂0.le hβ₂1.le grad L i)]
        exact Real.sqrt_le_iff.mpr ⟨hDu1_nn, hv_ub⟩
      have hαL := hαbar L (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩)
      have hterm1 : Real.sqrt |vHat L i| / danStepSize αbar L ≤ Du1 * Real.sqrt L / α₁Minus := by
        rw [danStepSize_def, div_div_eq_mul_div]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hsqrt_v (Real.sqrt_nonneg _))
          hα₁Minus hαL.1
      have hterm2 : danRhoA ρa ηa L ≤ ρa := by
        rw [danRhoA_def]; exact mul_le_of_le_one_right hρa (pow_le_one₀ hηa0 hηa1.le)
      dsimp only [φ]; rw [danPhiDiag_apply]; linarith
    have hsum_phiL : ∑ i : Fin N, φ L i ≤ (N : ℝ) * (Du1 * Real.sqrt L / α₁Minus + ρa) := by
      calc ∑ i : Fin N, φ L i
          ≤ ∑ _i : Fin N, (Du1 * Real.sqrt L / α₁Minus + ρa) :=
            Finset.sum_le_sum fun i _ ↦ hφL_ub i
        _ = (N : ℝ) * (Du1 * Real.sqrt L / α₁Minus + ρa) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc ∑ l ∈ Finset.Icc 1 L, (∑ i : Fin N, φ l i * ((Δu l i) ^ 2 - (Δu (l + 1) i) ^ 2)) /
            (2 * (1 - danBeta1 β₁ η₁ l))
        ≤ A 1 + ∑ l ∈ Finset.Icc 2 L, (A l - B (l - 1)) := by linarith
      _ ≤ DΔ / (2 * (1 - β₁)) * ∑ i : Fin N, φ 1 i +
            ∑ l ∈ Finset.Icc 2 L, (DΔ / (2 * (1 - β₁)) * ∑ i : Fin N, (φ l i - φ (l - 1) i)) :=
          add_le_add hA1 (Finset.sum_le_sum hstep_tel)
      _ = DΔ / (2 * (1 - β₁)) * ∑ i : Fin N, φ L i := by
          rw [← Finset.mul_sum, ← mul_add, htel_phi]
      _ ≤ DΔ / (2 * (1 - β₁)) * ((N : ℝ) * (Du1 * Real.sqrt L / α₁Minus + ρa)) :=
          mul_le_mul_of_nonneg_left hsum_phiL (div_nonneg hDΔ_nn (by linarith))
      _ = DΔ * (N : ℝ) * Du1 / (2 * (1 - β₁) * α₁Minus) * Real.sqrt L +
            DΔ * (N : ℝ) * ρa / (2 * (1 - β₁)) := by field_simp
  have hpieceB1 :
      ∑ l ∈ Finset.Icc 1 L, (∑ i : Fin N, φInv l i * (mHat l i) ^ 2) / (1 - β₁) ≤
        2 * α₁Plus * Du1 /
          ((1 - β₁) ^ 2 * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) * Real.sqrt L := by
    have hsum_adam := sum_phiInv_mul_danMomentum1_sq_le hL hρa hηa0 hβ₁0 hβ₂0 hβ₂1 hβ_ratio hη₁0
      hη₁1.le hαPlus (fun l hl ↦ ⟨lt_of_lt_of_le hα₁Minus (hαbar l hl).1, (hαbar l hl).2⟩) hDu1
    rw [← Finset.sum_div]
    calc (∑ l ∈ Finset.Icc 1 L, ∑ i : Fin N, φInv l i * (mHat l i) ^ 2) / (1 - β₁)
        ≤ (2 * α₁Plus * Du1 /
            ((1 - β₁) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt β₂)) * Real.sqrt L) /
            (1 - β₁) := div_le_div_of_nonneg_right hsum_adam (by linarith)
      _ = _ := by field_simp
  have hpieceB2 :
      ∑ l ∈ Finset.Icc 1 L,
          (∑ i : Fin N, (danRhoA ρa ηa l) ^ 2 * φInv l i * (bHat l i) ^ 2) / (1 - β₁) ≤
        ρa * ηa * Db2 / ((1 - β₁) * (1 - ηa)) := by
    have hrho_phi : ∀ l ∈ Finset.Icc 1 L, ∀ i : Fin N,
        (danRhoA ρa ηa l) ^ 2 * φInv l i ≤ danRhoA ρa ηa l := fun l hl i ↦ by
      have hrho_nn : 0 ≤ danRhoA ρa ηa l := by rw [danRhoA_def]; positivity
      rcases eq_or_lt_of_le hrho_nn with h0 | hpos
      · simp [← h0]
      · have hdiag_ge : danRhoA ρa ηa l ≤ φ l i := by
          dsimp only [φ]; rw [danPhiDiag_apply]
          have hstep_pos : 0 ≤ danStepSize αbar l := by
            rw [danStepSize_def]
            exact div_nonneg (lt_of_lt_of_le hα₁Minus (hαbar l hl).1).le (Real.sqrt_nonneg _)
          linarith [div_nonneg (Real.sqrt_nonneg |vHat l i|) hstep_pos]
        dsimp only [φInv]; rw [danPhiInv_apply]
        calc (danRhoA ρa ηa l) ^ 2 * (φ l i)⁻¹
            ≤ (danRhoA ρa ηa l) ^ 2 * (danRhoA ρa ηa l)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ hpos hdiag_ge) (sq_nonneg _)
          _ = danRhoA ρa ηa l := by field_simp [hpos.ne']
    calc ∑ l ∈ Finset.Icc 1 L,
            (∑ i : Fin N, (danRhoA ρa ηa l) ^ 2 * φInv l i * (bHat l i) ^ 2) / (1 - β₁)
        ≤ ∑ l ∈ Finset.Icc 1 L, ρa * Db2 / (1 - β₁) * ηa ^ l := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hsum_le : ∑ i : Fin N, (danRhoA ρa ηa l) ^ 2 * φInv l i * (bHat l i) ^ 2 ≤
              danRhoA ρa ηa l * Db2 := by
            calc ∑ i : Fin N, (danRhoA ρa ηa l) ^ 2 * φInv l i * (bHat l i) ^ 2
                ≤ ∑ i : Fin N, danRhoA ρa ηa l * (bHat l i) ^ 2 :=
                  Finset.sum_le_sum fun i _ ↦
                    mul_le_mul_of_nonneg_right (hrho_phi l hl i) (sq_nonneg _)
              _ = danRhoA ρa ηa l * ∑ i : Fin N, (bHat l i) ^ 2 := by rw [← Finset.mul_sum]
              _ ≤ danRhoA ρa ηa l * Db2 :=
                  mul_le_mul_of_nonneg_left (hDb2 l hl) (by rw [danRhoA_def]; positivity)
          calc (∑ i : Fin N, (danRhoA ρa ηa l) ^ 2 * φInv l i * (bHat l i) ^ 2) / (1 - β₁)
              ≤ (danRhoA ρa ηa l * Db2) / (1 - β₁) :=
                div_le_div_of_nonneg_right hsum_le (by linarith)
            _ = ρa * Db2 / (1 - β₁) * ηa ^ l := by rw [danRhoA_def]; ring
      _ = ρa * Db2 / (1 - β₁) * ∑ l ∈ Finset.Icc 1 L, ηa ^ l := by rw [← Finset.mul_sum]
      _ ≤ ρa * Db2 / (1 - β₁) * (ηa / (1 - ηa)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_pow_le hηa0 hηa1 L) (by positivity)
      _ = _ := by field_simp
  have hpieceC :
      ∑ l ∈ Finset.Icc 1 L,
          danBeta1 β₁ η₁ l / (1 - danBeta1 β₁ η₁ l) *
            ∑ i : Fin N, |mHat (l - 1) i| * |Δu l i| ≤
        β₁ * η₁ * Du1 * Real.sqrt DΔ / ((1 - β₁) ^ 2 * (1 - η₁)) := by
    have hstep_c : ∀ l ∈ Finset.Icc 1 L,
        danBeta1 β₁ η₁ l / (1 - danBeta1 β₁ η₁ l) *
            ∑ i : Fin N, |mHat (l - 1) i| * |Δu l i| ≤
          β₁ * Du1 * Real.sqrt DΔ / (1 - β₁) ^ 2 * η₁ ^ l := fun l hl ↦ by
      have hΔ_i : ∀ i : Fin N, |Δu l i| ≤ Real.sqrt DΔ := fun i ↦ by
        have hΔ_sq : (Δu l i) ^ 2 ≤ DΔ :=
          (Finset.single_le_sum (f := fun j ↦ (Δu l j) ^ 2) (fun j _ ↦ sq_nonneg _)
            (Finset.mem_univ i)).trans (hDΔ l hl)
        exact Real.le_sqrt_of_sq_le (by simpa [sq_abs] using hΔ_sq)
      have hm_sum : ∑ i : Fin N, |mHat (l - 1) i| ≤ Du1 / (1 - β₁) := by
        calc ∑ i : Fin N, |mHat (l - 1) i|
            ≤ ∑ i : Fin N, ∑ p ∈ Finset.Icc 1 (l - 1), β₁ ^ (l - 1 - p) * |grad p i| :=
              Finset.sum_le_sum fun i _ ↦
                abs_danMomentum1_le hβ₁0 hβ₁1.le hη₁0 hη₁1.le grad (l - 1) i
          _ = ∑ p ∈ Finset.Icc 1 (l - 1), β₁ ^ (l - 1 - p) * ∑ i : Fin N, |grad p i| := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.mul_sum]
          _ ≤ ∑ p ∈ Finset.Icc 1 (l - 1), β₁ ^ (l - 1 - p) * Du1 :=
              Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
                (hDu1 p (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp).1,
                  by have := (Finset.mem_Icc.mp hp).2; have := (Finset.mem_Icc.mp hl).2; omega⟩))
                (pow_nonneg hβ₁0 _)
          _ = (∑ p ∈ Finset.Icc 1 (l - 1), β₁ ^ (l - 1 - p)) * Du1 := by rw [← Finset.sum_mul]
          _ ≤ (1 / (1 - β₁)) * Du1 :=
              mul_le_mul_of_nonneg_right (sum_Icc_rev_geom_le hβ₁0 hβ₁1 (l - 1)) hDu1_nn
          _ = Du1 / (1 - β₁) := by ring
      have hdot_le : ∑ i : Fin N, |mHat (l - 1) i| * |Δu l i| ≤ Du1 / (1 - β₁) * Real.sqrt DΔ :=
        calc ∑ i : Fin N, |mHat (l - 1) i| * |Δu l i|
            ≤ ∑ i : Fin N, |mHat (l - 1) i| * Real.sqrt DΔ :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hΔ_i i) (abs_nonneg _)
          _ = (∑ i : Fin N, |mHat (l - 1) i|) * Real.sqrt DΔ := by rw [← Finset.sum_mul]
          _ ≤ Du1 / (1 - β₁) * Real.sqrt DΔ :=
              mul_le_mul_of_nonneg_right hm_sum (Real.sqrt_nonneg _)
      have hcoeff_le : danBeta1 β₁ η₁ l / (1 - danBeta1 β₁ η₁ l) ≤ β₁ * η₁ ^ l / (1 - β₁) := by
        have hb := (hβ1l_bounds l).2
        rw [danBeta1_def] at hb ⊢
        exact div_le_div₀ (mul_nonneg hβ₁0 (pow_nonneg hη₁0 _)) le_rfl (by linarith)
          (by linarith)
      calc danBeta1 β₁ η₁ l / (1 - danBeta1 β₁ η₁ l) * ∑ i : Fin N, |mHat (l - 1) i| * |Δu l i|
          ≤ (β₁ * η₁ ^ l / (1 - β₁)) * (Du1 / (1 - β₁) * Real.sqrt DΔ) :=
            mul_le_mul hcoeff_le hdot_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = β₁ * Du1 * Real.sqrt DΔ / (1 - β₁) ^ 2 * η₁ ^ l := by field_simp
    calc ∑ l ∈ Finset.Icc 1 L,
            danBeta1 β₁ η₁ l / (1 - danBeta1 β₁ η₁ l) * ∑ i : Fin N, |mHat (l - 1) i| * |Δu l i|
        ≤ ∑ l ∈ Finset.Icc 1 L, β₁ * Du1 * Real.sqrt DΔ / (1 - β₁) ^ 2 * η₁ ^ l :=
          Finset.sum_le_sum hstep_c
      _ = β₁ * Du1 * Real.sqrt DΔ / (1 - β₁) ^ 2 * ∑ l ∈ Finset.Icc 1 L, η₁ ^ l := by
          rw [← Finset.mul_sum]
      _ ≤ β₁ * Du1 * Real.sqrt DΔ / (1 - β₁) ^ 2 * (η₁ / (1 - η₁)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_pow_le hη₁0 hη₁1 L) (by positivity)
      _ = _ := by field_simp
  have hpieceD :
      ∑ l ∈ Finset.Icc 1 L,
          danRhoA ρa ηa l / (1 - danBeta1 β₁ η₁ l) *
            ∑ i : Fin N, |bHat l i| * |Δu l i| ≤
        ρa * ηa * Real.sqrt Db2 * Real.sqrt DΔ / ((1 - β₁) * (1 - ηa)) := by
    have hstep_d : ∀ l ∈ Finset.Icc 1 L,
        danRhoA ρa ηa l / (1 - danBeta1 β₁ η₁ l) * ∑ i : Fin N, |bHat l i| * |Δu l i| ≤
          ρa * Real.sqrt Db2 * Real.sqrt DΔ / (1 - β₁) * ηa ^ l := fun l hl ↦ by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun i ↦ |bHat l i|) (fun i ↦ |Δu l i|)
      have hsum_sq : (∑ i : Fin N, |bHat l i| * |Δu l i|) ^ 2 ≤ Db2 * DΔ := by
        simp only [sq_abs] at hcs
        exact hcs.trans (mul_le_mul (hDb2 l hl) (hDΔ l hl)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hDb2_nn)
      have hdot_le : ∑ i : Fin N, |bHat l i| * |Δu l i| ≤ Real.sqrt Db2 * Real.sqrt DΔ := by
        rw [← Real.sqrt_mul hDb2_nn]; exact Real.le_sqrt_of_sq_le hsum_sq
      have hcoeff_le : danRhoA ρa ηa l / (1 - danBeta1 β₁ η₁ l) ≤ ρa * ηa ^ l / (1 - β₁) := by
        rw [danRhoA_def]
        exact div_le_div₀ (mul_nonneg hρa (pow_nonneg hηa0 _)) le_rfl (by linarith)
          (by linarith [(hβ1l_bounds l).2])
      calc danRhoA ρa ηa l / (1 - danBeta1 β₁ η₁ l) * ∑ i : Fin N, |bHat l i| * |Δu l i|
          ≤ (ρa * ηa ^ l / (1 - β₁)) * (Real.sqrt Db2 * Real.sqrt DΔ) :=
            mul_le_mul hcoeff_le hdot_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = ρa * Real.sqrt Db2 * Real.sqrt DΔ / (1 - β₁) * ηa ^ l := by ring
    calc ∑ l ∈ Finset.Icc 1 L,
            danRhoA ρa ηa l / (1 - danBeta1 β₁ η₁ l) * ∑ i : Fin N, |bHat l i| * |Δu l i|
        ≤ ∑ l ∈ Finset.Icc 1 L, ρa * Real.sqrt Db2 * Real.sqrt DΔ / (1 - β₁) * ηa ^ l :=
          Finset.sum_le_sum hstep_d
      _ = ρa * Real.sqrt Db2 * Real.sqrt DΔ / (1 - β₁) * ∑ l ∈ Finset.Icc 1 L, ηa ^ l := by
          rw [← Finset.mul_sum]
      _ ≤ ρa * Real.sqrt Db2 * Real.sqrt DΔ / (1 - β₁) * (ηa / (1 - ηa)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_pow_le hηa0 hηa1 L) (by positivity)
      _ = _ := by field_simp
  have hconvex : danRegret (logDetCost JP M) uSeq uStar L ≤
      ∑ l ∈ Finset.Icc 1 L, ∑ i : Fin N, grad l i * Δu l i := by
    rw [danRegret_def]
    exact Finset.sum_le_sum fun l hl ↦ logDetCost_sub_le_dotProduct hJP hM
      (fun n ↦ ((mem_snSimplexSet_iff.mp (huSeq l hl)).2 n).1)
      (fun n ↦ ((mem_snSimplexSet_iff.mp huStar).2 n).1)
  have h1 := Finset.sum_le_sum hstep_ineq
  simp_rw [Finset.sum_add_distrib] at h1
  rw [danRepairedCSqrt_def, danRepairedCConst_def]
  linarith [hconvex, h1, hpieceA, hpieceB1, hpieceB2, hpieceC, hpieceD]

/-- Corollary of `dan_convex_regret_le_repaired` when `0 < ρa` and `0 < ηa < 1`, which
automatically guarantees `0 < danPhiDiag ρa ηa αbar vHat l i` everywhere. -/
theorem dan_convex_regret_le_repaired_of_rhoa_pos {d : Type*} [Fintype d] [DecidableEq d]
    {N L : ℕ} (hL : 1 ≤ L) {Nmax ρa ηa β₁ β₂ η₁ α₁Minus α₁Plus Du1 DΔ Db2 : ℝ}
    {JP : Matrix d d ℝ} (hJP : JP.PosDef) {M : Fin N → Matrix d d ℝ}
    (hM : ∀ n, (M n).PosSemidef)
    (hρa : 0 < ρa) (hηa0 : 0 < ηa) (hηa1 : ηa < 1)
    (hβ₁0 : 0 ≤ β₁) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hβ_ratio : β₁ < Real.sqrt β₂)
    (hη₁0 : 0 ≤ η₁) (hη₁1 : η₁ < 1)
    (hα₁Minus : 0 < α₁Minus) {αbar : ℕ → ℝ}
    (hαbar : ∀ l ∈ Finset.Icc 1 L, α₁Minus ≤ αbar l ∧ αbar l ≤ α₁Plus)
    {uSeq vStar zStar : ℕ → Fin N → ℝ} {uStar : Fin N → ℝ}
    (huStar : uStar ∈ snSimplexSet N Nmax)
    (huSeq : ∀ l ∈ Finset.Icc 1 L, uSeq l ∈ snSimplexSet N Nmax)
    (hφ_mono : ∀ l ∈ Finset.Icc 2 L, ∀ i : Fin N,
      danPhiInv ρa ηa αbar (danMomentum2 β₂ (fun k ↦ gradLogDetCost JP M (uSeq k))) l i ≤
        danPhiInv ρa ηa αbar
          (danMomentum2 β₂ (fun k ↦ gradLogDetCost JP M (uSeq k))) (l - 1) i)
    (h_update : ∀ l ∈ Finset.Icc 1 L,
      uSeq (l + 1) = danUpdate (uSeq l)
        (danPhiInv ρa ηa αbar (danMomentum2 β₂ (fun k ↦ gradLogDetCost JP M (uSeq k))) l)
        (danDStar (danMomentum1 β₁ η₁ (fun k ↦ gradLogDetCost JP M (uSeq k)) l)
          (danRhoA ρa ηa l) (vStar l) (zStar l)))
    (hDu1 : ∀ l ∈ Finset.Icc 1 L, ∑ i : Fin N, |gradLogDetCost JP M (uSeq l) i| ≤ Du1)
    (hDΔ : ∀ l ∈ Finset.Icc 1 L, ∑ i : Fin N, (uSeq l i - uStar i) ^ 2 ≤ DΔ)
    (hDb2 : ∀ l ∈ Finset.Icc 1 L, ∑ i : Fin N, (vStar l i - zStar l i) ^ 2 ≤ Db2) :
    danRegret (logDetCost JP M) uSeq uStar L ≤
      danRepairedCSqrt N β₁ β₂ α₁Minus α₁Plus Du1 DΔ * Real.sqrt L +
        danRepairedCConst N β₁ η₁ ρa ηa Du1 DΔ Db2 := by
  refine dan_convex_regret_le_repaired hL hJP hM hρa.le hηa0.le hηa1 hβ₁0 hβ₂0 hβ₂1 hβ_ratio
    hη₁0 hη₁1 hα₁Minus hαbar huStar huSeq (fun l hl i ↦ ?_) hφ_mono h_update hDu1 hDΔ hDb2
  rw [danPhiDiag_apply, danStepSize_def, danRhoA_def]
  have hterm1_nn :
      0 ≤ Real.sqrt |danMomentum2 β₂ (fun k ↦ gradLogDetCost JP M (uSeq k)) l i| /
        (αbar l / Real.sqrt l) :=
    div_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (hα₁Minus.trans_le (hαbar l hl).1).le (Real.sqrt_nonneg _))
  have hrho_pos : 0 < ρa * ηa ^ l := mul_pos hρa (pow_pos hηa0 l)
  linarith

/-- Joint non-vacuity witness for every hypothesis of `dan_convex_regret_le_repaired_of_rhoa_pos`
on the 4D NCV + 2-SN instance (`ncvTwoSensorM`, `N = 2`, `L = 20`, `uSeq _ = ![1/2, 1/2]`,
`uStar = ![1, 0]`, `β₁ = 1/2 < √(1/2)`). -/
theorem dan_convex_regret_repaired_nonvacuity :
    let JP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let uHalf : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let uOneZero : Fin 2 → ℝ := fun n ↦ if n = 0 then (1 : ℝ) else 0
    let uSeq : ℕ → Fin 2 → ℝ := fun _ ↦ uHalf
    let vStar : ℕ → Fin 2 → ℝ := fun _ ↦ uHalf
    let zStar : ℕ → Fin 2 → ℝ := fun _ ↦ 0
    let ρa : ℝ := 1 / 4
    let ηa : ℝ := 1 / 2
    let β₁ : ℝ := 1 / 2
    let β₂ : ℝ := 1 / 2
    let η₁ : ℝ := 1 / 2
    let α₁Minus : ℝ := 1
    let α₁Plus : ℝ := 1
    let αbar : ℕ → ℝ := fun _ ↦ 1
    let grad : ℕ → Fin 2 → ℝ := fun k ↦ gradLogDetCost JP ncvTwoSensorM (uSeq k)
    let Du1 : ℝ := 8 / 3
    let DΔ : ℝ := 1 / 2
    let Db2 : ℝ := 1 / 2
    JP.PosDef ∧
      (∀ n, (ncvTwoSensorM n).PosSemidef) ∧
      (0 < ρa ∧ 0 < ηa ∧ ηa < 1) ∧
      (0 ≤ β₁ ∧ 0 < β₂ ∧ β₂ < 1 ∧ β₁ < Real.sqrt β₂) ∧
      (0 ≤ η₁ ∧ η₁ < 1 ∧ 0 < α₁Minus) ∧
      (∀ l ∈ Finset.Icc 1 20, α₁Minus ≤ αbar l ∧ αbar l ≤ α₁Plus) ∧
      uOneZero ∈ snSimplexSet 2 1 ∧
      (∀ l ∈ Finset.Icc 1 20, uSeq l ∈ snSimplexSet 2 1) ∧
      (∀ l ∈ Finset.Icc 2 20, ∀ i : Fin 2,
        danPhiInv ρa ηa αbar (danMomentum2 β₂ grad) l i ≤
          danPhiInv ρa ηa αbar (danMomentum2 β₂ grad) (l - 1) i) ∧
      (∀ l ∈ Finset.Icc 1 20,
        uSeq (l + 1) = danUpdate (uSeq l)
          (danPhiInv ρa ηa αbar (danMomentum2 β₂ grad) l)
          (danDStar (danMomentum1 β₁ η₁ grad l) (danRhoA ρa ηa l) (vStar l) (zStar l))) ∧
      (∀ l ∈ Finset.Icc 1 20, ∑ i : Fin 2, |grad l i| ≤ Du1) ∧
      (∀ l ∈ Finset.Icc 1 20, ∑ i : Fin 2, (uSeq l i - uOneZero i) ^ 2 ≤ DΔ) ∧
      (∀ l ∈ Finset.Icc 1 20, ∑ i : Fin 2, (vStar l i - zStar l i) ^ 2 ≤ Db2) ∧
      danRegret (logDetCost JP ncvTwoSensorM) uSeq uOneZero 20 ≤
        danRepairedCSqrt 2 β₁ β₂ α₁Minus α₁Plus Du1 DΔ * Real.sqrt 20 +
          danRepairedCConst 2 β₁ η₁ ρa ηa Du1 DΔ Db2 := by
  intro JP uHalf uOneZero uSeq vStar zStar ρa ηa β₁ β₂ η₁ α₁Minus α₁Plus αbar grad
    Du1 DΔ Db2
  have huOneZero : uOneZero ∈ snSimplexSet 2 1 :=
    mem_snSimplexSet_iff.mpr ⟨by simp [uOneZero], fun n ↦ by fin_cases n <;> simp [uOneZero]⟩
  have huSeq : ∀ l ∈ Finset.Icc 1 20, uSeq l ∈ snSimplexSet 2 1 := fun _ _ ↦
    mem_snSimplexSet_iff.mpr ⟨by simp [uSeq, uHalf], fun _ ↦ by norm_num [uSeq, uHalf]⟩
  have hβ_lt : β₁ < Real.sqrt β₂ := by
    rw [show β₁ = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num [β₂])
  have hgrad_c : ∀ k, grad k = fun _ ↦ (-4 / 3 : ℝ) := fun _ ↦ ncvTwoSensor_grad_uHalf
  have hv_eq : ∀ k i, danMomentum2 β₂ grad k i = (1 - (1 / 2 : ℝ) ^ k) * (16 / 9) := by
    intro k i
    induction k with
    | zero => simp [β₂]
    | succ m ih => rw [danMomentum2_succ_apply, ih, hgrad_c (m + 1)]; norm_num [β₂]; ring
  have hv_mono_eq : ∀ l ∈ Finset.Icc 2 20, ∀ i : Fin 2,
      danPhiInv ρa ηa αbar (danMomentum2 β₂ grad) l i ≤
        danPhiInv ρa ηa αbar (danMomentum2 β₂ grad) (l - 1) i := by
    intro l hl i
    have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
    have hv_lb : ∀ k ≥ 1, (8 / 9 : ℝ) ≤ Real.sqrt (danMomentum2 β₂ grad k i) := fun k hk ↦ by
      rw [hv_eq k i]
      have hp : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
        simpa [pow_one] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hk
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    have hv_mono : danMomentum2 β₂ grad (l - 1) i ≤ danMomentum2 β₂ grad l i := by
      rw [hv_eq (l - 1) i, hv_eq l i]
      have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (Nat.sub_le l 1)
      nlinarith
    have hphi_pos : 0 < danPhiDiag ρa ηa αbar (danMomentum2 β₂ grad) (l - 1) i := by
      rw [danPhiDiag_apply, danStepSize_def, danRhoA_def]
      have hrho : 0 < ρa * ηa ^ (l - 1) := mul_pos (by norm_num [ρa]) (pow_pos (by norm_num [ηa]) _)
      have hterm : 0 ≤ Real.sqrt |danMomentum2 β₂ grad (l - 1) i| / (αbar (l - 1) /
          Real.sqrt (l - 1 : ℕ)) :=
        div_nonneg (Real.sqrt_nonneg _) (div_nonneg (by norm_num [αbar]) (Real.sqrt_nonneg _))
      exact add_pos_of_nonneg_of_pos hterm hrho
    have hphi_le : danPhiDiag ρa ηa αbar (danMomentum2 β₂ grad) (l - 1) i ≤
        danPhiDiag ρa ηa αbar (danMomentum2 β₂ grad) l i := by
      rw [danPhiDiag_apply, danPhiDiag_apply, danStepSize_def, danStepSize_def, danRhoA_def,
        danRhoA_def, abs_of_nonneg (danMomentum2_nonneg (by norm_num) (by norm_num) grad _ i),
        abs_of_nonneg (danMomentum2_nonneg (by norm_num) (by norm_num) grad _ i)]
      simp only [αbar, div_div_eq_mul_div, div_one]
      have h1 : Real.sqrt (danMomentum2 β₂ grad (l - 1) i) * Real.sqrt (l - 1 : ℕ) ≤
          Real.sqrt (danMomentum2 β₂ grad l i) * Real.sqrt (l - 1 : ℕ) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hv_mono) (Real.sqrt_nonneg _)
      have h2 : (8 / 9 : ℝ) * (1 / 2 : ℝ) ^ l ≤
          Real.sqrt (danMomentum2 β₂ grad l i) * (Real.sqrt l - Real.sqrt (l - 1 : ℕ)) := by
        have hsd : (1 : ℝ) * (1 / 2 : ℝ) ^ l ≤ Real.sqrt l - Real.sqrt (l - 1 : ℕ) := by
          simpa [one_div, inv_pow] using sqrt_sub_sqrt_pred_ge hl2
        have hsv := hv_lb l (by omega)
        have hle : ((l - 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.sub_le l 1
        nlinarith [sub_nonneg.mpr (Real.sqrt_le_sqrt hle)]
      have hpow_diff : ρa * ηa ^ (l - 1) = ρa * ηa ^ l + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ l := by
        have hp : ηa ^ (l - 1) = 2 * ηa ^ l := by
          cases l with | zero => omega | succ m => simp [ηa, pow_succ]; ring
        rw [hp]; simp [ρa, ηa]; ring
      have hrho_le : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ l ≤ (8 / 9 : ℝ) * (1 / 2 : ℝ) ^ l := by
        have hp : 0 ≤ (1 / 2 : ℝ) ^ l := by positivity
        linarith
      have hdiff' : ρa * ηa ^ (l - 1) ≤ ρa * ηa ^ l + (8 / 9 : ℝ) * (1 / 2 : ℝ) ^ l := by
        rw [hpow_diff]; exact add_le_add le_rfl hrho_le
      have h3 : Real.sqrt (danMomentum2 β₂ grad l i) * Real.sqrt (l - 1 : ℕ) +
          (8 / 9 : ℝ) * (1 / 2 : ℝ) ^ l ≤ Real.sqrt (danMomentum2 β₂ grad l i) * Real.sqrt l := by
        rw [mul_sub] at h2; exact le_sub_iff_add_le'.mp h2
      calc Real.sqrt (danMomentum2 β₂ grad (l - 1) i) * Real.sqrt (l - 1 : ℕ) + ρa * ηa ^ (l - 1)
          ≤ Real.sqrt (danMomentum2 β₂ grad l i) * Real.sqrt (l - 1 : ℕ) +
              (ρa * ηa ^ l + (8 / 9 : ℝ) * (1 / 2 : ℝ) ^ l) := add_le_add h1 hdiff'
        _ = (Real.sqrt (danMomentum2 β₂ grad l i) * Real.sqrt (l - 1 : ℕ) +
              (8 / 9 : ℝ) * (1 / 2 : ℝ) ^ l) + ρa * ηa ^ l := by ring
        _ ≤ Real.sqrt (danMomentum2 β₂ grad l i) * Real.sqrt l + ρa * ηa ^ l :=
            add_le_add h3 le_rfl
    rw [danPhiInv_apply, danPhiInv_apply]
    exact inv_anti₀ hphi_pos hphi_le
  have hupd : ∀ l ∈ Finset.Icc 1 20, uSeq (l + 1) = danUpdate (uSeq l)
      (danPhiInv ρa ηa αbar (danMomentum2 β₂ grad) l)
      (danDStar (danMomentum1 β₁ η₁ grad l) (danRhoA ρa ηa l) (vStar l) (zStar l)) := by
    intro l hl
    have hm_const : ∃ m : ℝ, danMomentum1 β₁ η₁ grad l = fun _ ↦ m := by
      clear hl
      induction l with
      | zero => exact ⟨0, by rw [danMomentum1_zero]; rfl⟩
      | succ k ih =>
          rcases ih with ⟨m, hm⟩
          exact ⟨danBeta1 β₁ η₁ (k + 1) * m + (1 - danBeta1 β₁ η₁ (k + 1)) * (-4 / 3),
            funext fun i ↦ by rw [danMomentum1_succ_apply, hm, hgrad_c (k + 1)]⟩
    rcases hm_const with ⟨m, hm⟩
    let d0 := m - danRhoA ρa ηa l * (1 / 2)
    have hd_const : ∀ i : Fin 2,
        danDStar (danMomentum1 β₁ η₁ grad l) (danRhoA ρa ηa l) (vStar l) (zStar l) i = d0 := by
      intro i; rw [danDStar_apply, hm]; simp [vStar, zStar, uHalf, d0]
    have hsum_pos : 0 < ∑ i : Fin 2, danPhiInv ρa ηa αbar (danMomentum2 β₂ grad) l i :=
      Finset.sum_pos (fun i _ ↦ by
        rw [danPhiInv_apply, danPhiDiag_apply, danStepSize_def, danRhoA_def]
        have h1 : 0 ≤ Real.sqrt |danMomentum2 β₂ grad l i| / (αbar l / Real.sqrt l) :=
          div_nonneg (Real.sqrt_nonneg _) (div_nonneg (by norm_num [αbar]) (Real.sqrt_nonneg _))
        have h2 : 0 < ρa * ηa ^ l := mul_pos (by norm_num [ρa]) (pow_pos (by norm_num [ηa]) _)
        positivity) ⟨0, Finset.mem_univ 0⟩
    have hν : danNu (danPhiInv ρa ηa αbar (danMomentum2 β₂ grad) l)
        (danDStar (danMomentum1 β₁ η₁ grad l) (danRhoA ρa ηa l) (vStar l) (zStar l)) = d0 := by
      rw [danNu_def]; simp_rw [hd_const, ← Finset.sum_mul, mul_div_cancel_left₀ _ hsum_pos.ne']
    ext i; dsimp only [uSeq]; rw [danUpdate_apply, hd_const i, hν, sub_self, mul_zero, sub_zero]
  have hDu1 : ∀ l ∈ Finset.Icc 1 20, ∑ i : Fin 2, |grad l i| ≤ Du1 := fun l _ ↦ by
    simp [hgrad_c l]; norm_num [Du1]
  have hDΔ : ∀ l ∈ Finset.Icc 1 20, ∑ i : Fin 2, (uSeq l i - uOneZero i) ^ 2 ≤ DΔ := fun _ _ ↦ by
    simp [uSeq, uHalf, uOneZero, Fin.sum_univ_two]; norm_num [DΔ]
  have hDb2 : ∀ l ∈ Finset.Icc 1 20, ∑ i : Fin 2, (vStar l i - zStar l i) ^ 2 ≤ Db2 := fun _ _ ↦ by
    simp [vStar, zStar, uHalf]; norm_num [Db2]
  have hreg := dan_convex_regret_le_repaired_of_rhoa_pos (N := 2) (L := 20) (by norm_num)
    (Nmax := 1) (α₁Minus := α₁Minus) (α₁Plus := α₁Plus) Matrix.PosDef.one
    ncvTwoSensorM_posSemidef (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ_lt (by norm_num) (by norm_num)
    (by norm_num) (fun _ _ ↦ by norm_num [αbar, α₁Minus, α₁Plus]) huOneZero huSeq hv_mono_eq
    hupd hDu1 hDΔ hDb2
  exact ⟨Matrix.PosDef.one, ncvTwoSensorM_posSemidef, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, hβ_lt⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
    fun _ _ ↦ by norm_num [αbar, α₁Minus, α₁Plus], huOneZero, huSeq, hv_mono_eq, hupd, hDu1, hDΔ,
    hDb2, hreg⟩

end RepairedConvexRegret

end Papers.arxiv_2307_04977
