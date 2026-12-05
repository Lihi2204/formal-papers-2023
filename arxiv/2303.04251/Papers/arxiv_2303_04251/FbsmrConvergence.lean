module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangmin Jiao, "Optimal Solutions of
   Well-Posed Linear Systems via Low-Precision Right-Preconditioned GMRES with Forward and
   Backward Stabilization", arXiv:2303.04251, https://arxiv.org/abs/2303.04251. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04251.EFBSTransfer
public import Papers.arxiv_2303_04251.GivensQRAndRpGmres

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# FBSMR Cycle Convergence, Halting, and Asymptotic EFBS

Formalization of the outer-cycle contraction, finite-step halting, restart-count bounds,
asymptotic `IsEFBS` theorem, and `Fin 2` non-vacuity witness for `alg:FBSMR` from
Xiangmin Jiao, *Optimal Solutions of Well-Posed Linear Systems via Low-Precision
Right-Preconditioned GMRES with Forward and Backward Stabilization* (`arXiv:2303.04251v1`) over
`RCLike` fields (`ℝ` and `ℂ`) under standard Lean axioms:

1. **Single-cycle contraction**: under `‖A * M⁻¹ - 1‖ ≤ δ < 1`, each inner `rpgmresQmStep A M m`
   contracts the true residual norm by `(2 * √δ / (1 + δ)) ^ m ∈ [0, 1)`.
2. **Outer FBSMR halting and restart bounds**: invariant relative-residual bound for
   `fbsmrIterate`, stationarity once `fbsmrRelativeResidual ≤ τ`, finite-step halting, and
   sharp `Real.logb` restart bounds.
3. **Asymptotic `IsEFBS`**: combining halting `fbsmrRelativeResidual ≤ τ = O(εw)` with
   intrinsic well-conditioning (`IsIntrinsicallyWellConditionedWith`) and componentwise rounding
   (`IsComponentwiseRounded`) yields `IsEFBS`.
4. **Non-vacuity**: explicit `Fin 2` witness satisfying non-symmetry, `‖A * M⁻¹ - 1‖ ≤ 1 / 2`,
   intrinsic well-conditioning, and finite-step FBSMR halting.

## Main declarations

- `Papers.«arxiv-2303.04251».norm_linearResidual_add_rpgmresQmStep_le`
- `Papers.«arxiv-2303.04251».fbsmrCycle_contraction_nonneg_lt_one`
- `Papers.«arxiv-2303.04251».fbsmrRelativeResidual_fbsmrIterate_le_max`
- `Papers.«arxiv-2303.04251».fbsmrIterate_add_eq_of_relResidual_le`
- `Papers.«arxiv-2303.04251».exists_cycles_fbsmrRelativeResidual_le`
- `Papers.«arxiv-2303.04251».fbsmrRelativeResidual_fbsmrIterate_le_of_logb_restarts`
- `Papers.«arxiv-2303.04251».exists_cycles_rpgmresQmStep_fbsmrRelativeResidual_le`
- `Papers.«arxiv-2303.04251».fbsmrRelativeResidual_rpgmresQmStep_le_of_logb_restarts`
- `Papers.«arxiv-2303.04251».isEFBS_of_fbsmrIterate`
- `Papers.«arxiv-2303.04251».isEFBS_of_fbsmrIterate_rpgmresQmStep`
- `Papers.«arxiv-2303.04251».exists_fbsmr_convergence_fin_two`

## Source correspondence

- `fbsmr.tex` (`arXiv:2303.04251v1`):
  - `\label{def:fs-ebs}` (lines 834–852): `isEFBS_of_fbsmrIterate`,
    `isEFBS_of_fbsmrIterate_rpgmresQmStep`.
  - `\label{thm:restarted-rpgmres}` (lines 974–1000):
    `fbsmrRelativeResidual_fbsmrIterate_le_of_logb_restarts`,
    `fbsmrRelativeResidual_rpgmresQmStep_le_of_logb_restarts`.
  - `\label{alg:FBSMR}` (lines 1054–1196): `norm_linearResidual_add_rpgmresQmStep_le`,
    `fbsmrCycle_contraction_nonneg_lt_one`, `fbsmrRelativeResidual_fbsmrIterate_le_max`,
    `fbsmrIterate_add_eq_of_relResidual_le`, `exists_cycles_fbsmrRelativeResidual_le`,
    `exists_cycles_rpgmresQmStep_fbsmrRelativeResidual_le`, `isEFBS_of_fbsmrIterate`,
    `isEFBS_of_fbsmrIterate_rpgmresQmStep`, `exists_fbsmr_convergence_fin_two`.
-/

public section

namespace Papers.arxiv_2303_04251

open Matrix Filter
open scoped Matrix.Norms.L2Operator Asymptotics Topology

section PrivateHelpers

private lemma toEuclideanLin_mul {m p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin p) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inv_toEuclideanLin_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (v : EuclideanSpace 𝕜 (Fin n)) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧
      A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  refine ⟨?_, ?_⟩ <;> apply WithLp.ofLp_injective 2
  · simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet]
  · simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet]

private lemma isUnit_left_of_isUnit_mul {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hAB : IsUnit (A * B)) : IsUnit A := by
  have hdet : IsUnit (A * B).det := (Matrix.isUnit_iff_isUnit_det _).mp hAB
  rw [Matrix.det_mul] at hdet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (isUnit_iff_ne_zero.mp hdet)))

private lemma linearResidual_sub_inv {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A)
    (b x : EuclideanSpace 𝕜 (Fin n)) :
    A⁻¹.toEuclideanLin b - x = A⁻¹.toEuclideanLin (A.linearResidual b x) := by
  rw [Matrix.linearResidual_def, map_sub, (inv_toEuclideanLin_apply hA x).1]

private lemma inv_toEuclideanLin_ne_zero {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A)
    {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0) : A⁻¹.toEuclideanLin b ≠ 0 := fun h ↦ by
  have h1 := (inv_toEuclideanLin_apply hA b).2
  rw [h, map_zero] at h1
  exact hb h1.symm

private lemma div_pow_le_of_logb_ge {C εw r0 bnorm : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (hεw : 0 < εw) (hr0 : 0 < r0) (hb : 0 < bnorm) {m : ℕ}
    (hm : Real.logb C εw + Real.logb C (bnorm / r0) ≤ (m : ℝ)) :
    C ^ m * r0 / bnorm ≤ εw := by
  have hlogC : Real.log C < 0 := Real.log_neg hC0 hC1
  have hratio : 0 < bnorm / r0 := div_pos hb hr0
  have hsum :
      Real.logb C εw + Real.logb C (bnorm / r0) = Real.logb C (εw * (bnorm / r0)) := by
    rw [Real.logb, Real.logb, Real.logb, ← add_div, ← Real.log_mul hεw.ne' hratio.ne']
  rw [hsum, Real.logb] at hm
  have hmul : (m : ℝ) * Real.log C ≤ Real.log (εw * (bnorm / r0)) := by
    have h1 := mul_le_mul_of_nonpos_right hm hlogC.le
    rwa [div_mul_cancel₀ _ hlogC.ne] at h1
  have hexp : C ^ m ≤ εw * (bnorm / r0) := by
    rw [← Real.rpow_natCast C m, Real.rpow_def_of_pos hC0, mul_comm]
    exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log (mul_pos hεw hratio))
  calc C ^ m * r0 / bnorm ≤ (εw * (bnorm / r0)) * r0 / bnorm := by gcongr
    _ = εw := by field_simp [hr0.ne', hb.ne']

private lemma fbsmrIterate_zero_rhs {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜)
    (qmStep : EuclideanSpace 𝕜 (Fin n) → EuclideanSpace 𝕜 (Fin n))
    {τ : ℝ} (hτ : 0 ≤ τ) (q : ℕ) :
    fbsmrIterate A M 0 qmStep τ q = 0 := by
  induction q with
  | zero => simp [fbsmrInitialGuess_apply]
  | succ q ih =>
    rw [fbsmrIterate_succ, ih, fbsmrCycleStep_def]
    exact ite_eq_left_iff.mpr fun h ↦
      False.elim (h (by simpa [fbsmrRelativeResidual_apply] using hτ))

end PrivateHelpers

/-! ### Section 4: FBSMR Cycle Contraction, Halting, and Asymptotic EFBS -/

section FbsmrConvergence

/-- **Single-cycle contraction for `rpgmresQmStep A M m`** under `‖A * M⁻¹ - 1‖ ≤ δ < 1`. -/
theorem norm_linearResidual_add_rpgmresQmStep_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A M : Matrix (Fin n) (Fin n) 𝕜} {δ : ℝ} (hδ1 : δ < 1) (hAM : ‖A * M⁻¹ - 1‖ ≤ δ)
    (b x : EuclideanSpace 𝕜 (Fin n)) (m : ℕ) :
    ‖A.linearResidual b (x + rpgmresQmStep A M m (A.linearResidual b x))‖ ≤
      (2 * Real.sqrt δ / (1 + δ)) ^ m * ‖A.linearResidual b x‖ := by
  have hgmres := Matrix.norm_sub_gmresIterate_le_of_l2_opNorm_sub_one_le hδ1 hAM
    (A.linearResidual b x) 0 m
  simp only [map_zero, sub_zero] at hgmres
  rw [linearResidual_add_eq_sub, rpgmresQmStep_apply, ← toEuclideanLin_mul]; exact hgmres

/-- For `0 ≤ δ < 1` and `1 ≤ m`, `(2 * √δ / (1 + δ)) ^ m ∈ [0, 1)`. -/
theorem fbsmrCycle_contraction_nonneg_lt_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ (2 * Real.sqrt δ / (1 + δ)) ^ m ∧ (2 * Real.sqrt δ / (1 + δ)) ^ m < 1 :=
  ⟨pow_nonneg (by positivity) m,
    pow_lt_one₀ (by positivity) (Matrix.two_mul_sqrt_div_one_add_lt_one hδ0 hδ1) (by omega)⟩

/-- Relative residual bound for `fbsmrIterate` under `C`-contraction (`C ≥ 0`). -/
theorem fbsmrRelativeResidual_fbsmrIterate_le_max {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n))
    (qmStep : EuclideanSpace 𝕜 (Fin n) → EuclideanSpace 𝕜 (Fin n)) (τ : ℝ)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hcontract : ∀ x : EuclideanSpace 𝕜 (Fin n),
      ‖A.linearResidual b (x + qmStep (A.linearResidual b x))‖ ≤ C * ‖A.linearResidual b x‖)
    (q : ℕ) :
    fbsmrRelativeResidual A b (fbsmrIterate A M b qmStep τ q) ≤
      max τ (C ^ q * fbsmrRelativeResidual A b (fbsmrInitialGuess M b)) := by
  induction q with
  | zero => rw [fbsmrIterate_zero, pow_zero, one_mul]; exact le_max_right _ _
  | succ q ih =>
    rw [fbsmrIterate_succ, fbsmrCycleStep_def]
    let x := fbsmrIterate A M b qmStep τ q
    change fbsmrRelativeResidual A b (if fbsmrRelativeResidual A b x ≤ τ then x
        else x + qmStep (A.linearResidual b x)) ≤ _
    split_ifs with hstop
    · exact hstop.trans (le_max_left _ _)
    · have ih' : fbsmrRelativeResidual A b x ≤
          C ^ q * fbsmrRelativeResidual A b (fbsmrInitialGuess M b) := by
        rcases le_total τ (C ^ q * fbsmrRelativeResidual A b (fbsmrInitialGuess M b)) with
          hle | hle
        · rwa [max_eq_right hle] at ih
        · rw [max_eq_left hle] at ih; exact absurd ih hstop
      have hdiv : fbsmrRelativeResidual A b (x + qmStep (A.linearResidual b x)) ≤
          C * fbsmrRelativeResidual A b x := by
        rw [fbsmrRelativeResidual_apply, fbsmrRelativeResidual_apply, mul_div_assoc']
        exact div_le_div_of_nonneg_right (hcontract x) (norm_nonneg b)
      exact (hdiv.trans (mul_le_mul_of_nonneg_left ih' hC0)).trans_eq
        (by rw [pow_succ', mul_assoc]) |>.trans (le_max_right _ _)

/-- Once `fbsmrRelativeResidual ≤ τ`, further cycles leave `fbsmrIterate` unchanged. -/
theorem fbsmrIterate_add_eq_of_relResidual_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n))
    (qmStep : EuclideanSpace 𝕜 (Fin n) → EuclideanSpace 𝕜 (Fin n)) (τ : ℝ) {q : ℕ}
    (hq : fbsmrRelativeResidual A b (fbsmrIterate A M b qmStep τ q) ≤ τ) (p : ℕ) :
    fbsmrIterate A M b qmStep τ (q + p) = fbsmrIterate A M b qmStep τ q := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [← Nat.add_assoc, fbsmrIterate_succ, ih, fbsmrCycleStep_def]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hq)

/-- Finite-step halting of `fbsmrIterate` for `0 < τ` and `0 ≤ C < 1`. -/
theorem exists_cycles_fbsmrRelativeResidual_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n))
    (qmStep : EuclideanSpace 𝕜 (Fin n) → EuclideanSpace 𝕜 (Fin n)) {τ C : ℝ} (hτ : 0 < τ)
    (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hcontract : ∀ x : EuclideanSpace 𝕜 (Fin n),
      ‖A.linearResidual b (x + qmStep (A.linearResidual b x))‖ ≤ C * ‖A.linearResidual b x‖) :
    ∃ q : ℕ, fbsmrRelativeResidual A b (fbsmrIterate A M b qmStep τ q) ≤ τ := by
  have htend :
      Tendsto (fun q : ℕ ↦ C ^ q * fbsmrRelativeResidual A b (fbsmrInitialGuess M b))
        atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hC0 hC1).mul_const
      (fbsmrRelativeResidual A b (fbsmrInitialGuess M b))
  obtain ⟨q, hq⟩ := (htend.eventually (gt_mem_nhds hτ)).exists
  exact ⟨q, (fbsmrRelativeResidual_fbsmrIterate_le_max A M b qmStep τ hC0 hcontract q).trans
    (max_le le_rfl hq.le)⟩

/-- Sharp restart bound for `fbsmrIterate` with `0 < C < 1` and `0 < τ`. -/
theorem fbsmrRelativeResidual_fbsmrIterate_le_of_logb_restarts {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A M : Matrix (Fin n) (Fin n) 𝕜) {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0)
    (qmStep : EuclideanSpace 𝕜 (Fin n) → EuclideanSpace 𝕜 (Fin n)) {τ C : ℝ} (hτ : 0 < τ)
    (hC0 : 0 < C) (hC1 : C < 1)
    (hcontract : ∀ x : EuclideanSpace 𝕜 (Fin n),
      ‖A.linearResidual b (x + qmStep (A.linearResidual b x))‖ ≤ C * ‖A.linearResidual b x‖)
    {q : ℕ}
    (hq : ‖A.linearResidual b (fbsmrInitialGuess M b)‖ = 0 ∨
      Real.logb C τ + Real.logb C (‖b‖ / ‖A.linearResidual b (fbsmrInitialGuess M b)‖) ≤
        (q : ℝ)) :
    fbsmrRelativeResidual A b (fbsmrIterate A M b qmStep τ q) ≤ τ := by
  refine (fbsmrRelativeResidual_fbsmrIterate_le_max A M b qmStep τ hC0.le hcontract q).trans
    (max_le le_rfl ?_)
  by_cases hr0 : ‖A.linearResidual b (fbsmrInitialGuess M b)‖ = 0
  · rw [fbsmrRelativeResidual_apply, hr0, zero_div, mul_zero]; exact hτ.le
  · rw [fbsmrRelativeResidual_apply, mul_div_assoc']
    exact div_pow_le_of_logb_ge hC0 hC1 hτ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0))
      (norm_pos_iff.mpr hb) (hq.resolve_left hr0)

/-- Finite-step halting of `alg:FBSMR` with `rpgmresQmStep A M m` under
`‖A * M⁻¹ - 1‖ ≤ δ < 1`. -/
theorem exists_cycles_rpgmresQmStep_fbsmrRelativeResidual_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A M : Matrix (Fin n) (Fin n) 𝕜} {δ : ℝ} (hδ1 : δ < 1) (hAM : ‖A * M⁻¹ - 1‖ ≤ δ)
    (b : EuclideanSpace 𝕜 (Fin n)) {m : ℕ} (hm : 1 ≤ m) {τ : ℝ} (hτ : 0 < τ) :
    ∃ q : ℕ, fbsmrRelativeResidual A b (fbsmrIterate A M b (rpgmresQmStep A M m) τ q) ≤ τ := by
  obtain ⟨hC0, hC1⟩ := fbsmrCycle_contraction_nonneg_lt_one ((norm_nonneg _).trans hAM) hδ1 hm
  exact exists_cycles_fbsmrRelativeResidual_le A M b (rpgmresQmStep A M m) hτ hC0 hC1
    (fun x ↦ norm_linearResidual_add_rpgmresQmStep_le hδ1 hAM b x m)

/-- Sharp restart bound for `alg:FBSMR` with `rpgmresQmStep A M m`. -/
theorem fbsmrRelativeResidual_rpgmresQmStep_le_of_logb_restarts {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A M : Matrix (Fin n) (Fin n) 𝕜} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hAM : ‖A * M⁻¹ - 1‖ ≤ δ) {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {τ : ℝ} (hτ : 0 < τ) {q : ℕ}
    (hq : ‖A.linearResidual b (fbsmrInitialGuess M b)‖ = 0 ∨
      Real.logb ((2 * Real.sqrt δ / (1 + δ)) ^ m) τ +
        Real.logb ((2 * Real.sqrt δ / (1 + δ)) ^ m)
          (‖b‖ / ‖A.linearResidual b (fbsmrInitialGuess M b)‖) ≤ (q : ℝ)) :
    fbsmrRelativeResidual A b (fbsmrIterate A M b (rpgmresQmStep A M m) τ q) ≤ τ :=
  fbsmrRelativeResidual_fbsmrIterate_le_of_logb_restarts A M hb (rpgmresQmStep A M m) hτ
    (pow_pos (div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hδ0)) (by linarith)) m)
    (fbsmrCycle_contraction_nonneg_lt_one hδ0.le hδ1 hm).2
    (fun x ↦ norm_linearResidual_add_rpgmresQmStep_le hδ1 hAM b x m) hq

/-- **Asymptotic Essential Forward-and-Backward Stability (`IsEFBS`) of FBSMR**. -/
theorem isEFBS_of_fbsmrIterate {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {l : Filter ι} {A M : ι → Matrix (Fin n) (Fin n) 𝕜}
    {b xHat : ι → EuclideanSpace 𝕜 (Fin n)}
    {qmStep : ι → EuclideanSpace 𝕜 (Fin n) → EuclideanSpace 𝕜 (Fin n)}
    {τ εw : ι → ℝ} {cycles : ι → ℕ} {K : ℝ}
    (hA : ∀ᶠ i in l, IsUnit (A i))
    (hK : ∀ᶠ i in l, IsIntrinsicallyWellConditionedWith (A i)⁻¹.toEuclideanLin (b i) K)
    (hτ_nonneg : ∀ᶠ i in l, 0 ≤ τ i)
    (hτ : τ =O[l] εw)
    (hcomp : IsComponentwiseRounded l (fun i ↦ (A i)⁻¹.toEuclideanLin (b i)) xHat
      (fun i ↦ fbsmrIterate (A i) (M i) (b i) (qmStep i) (τ i) (cycles i)) εw)
    (hstop : ∀ᶠ i in l,
      fbsmrRelativeResidual (A i) (b i)
        (fbsmrIterate (A i) (M i) (b i) (qmStep i) (τ i) (cycles i)) ≤ τ i) :
    IsEFBS l A b xHat
      (fun i ↦ fbsmrIterate (A i) (M i) (b i) (qmStep i) (τ i) (cycles i)) εw := by
  let xTilde : ι → EuclideanSpace 𝕜 (Fin n) :=
    fun i ↦ fbsmrIterate (A i) (M i) (b i) (qmStep i) (τ i) (cycles i)
  have hres_le : ∀ᶠ i in l, ‖(A i).linearResidual (b i) (xTilde i)‖ ≤ τ i * ‖b i‖ := by
    refine (hstop.and hτ_nonneg).mono fun i ⟨hst, hτ0⟩ ↦ ?_
    by_cases hb0 : b i = 0
    · simp [xTilde, hb0, fbsmrIterate_zero_rhs (A i) (M i) (qmStep i) hτ0 (cycles i)]
    · rw [fbsmrRelativeResidual_apply] at hst
      exact (div_le_iff₀ (norm_pos_iff.mpr hb0)).mp hst
  have hEBS : IsEssentiallyBackwardStable l A b xTilde εw := by
    rw [isEssentiallyBackwardStable_iff]
    exact (Asymptotics.IsBigO.of_bound 1 (hres_le.mono fun i hi ↦ by
      rw [one_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
      exact hi.trans (le_abs_self _))).trans (hτ.mul (Asymptotics.isBigO_refl _ _))
  have hEFS : IsEssentiallyForwardStable l A b xHat εw := by
    rw [isEssentiallyForwardStable_iff]
    let xExact : ι → EuclideanSpace 𝕜 (Fin n) := fun i ↦ (A i)⁻¹.toEuclideanLin (b i)
    have hinv_le : ∀ᶠ i in l, ‖xExact i - xTilde i‖ ≤ max K 0 * (|τ i| * ‖xExact i‖) := by
      refine ((hA.and hK).and (hres_le.and hτ_nonneg)).mono fun i h ↦ ?_
      rcases h with ⟨⟨hiA, hiK⟩, ⟨hres, hτ0⟩⟩
      have hK_pos : 0 < K := (isIntrinsicallyWellConditionedWith_iff.mp hiK).1
      rw [max_eq_left hK_pos.le, abs_of_nonneg hτ0]
      by_cases hb0 : b i = 0
      · have hres0 : (A i).linearResidual (b i) (xTilde i) = 0 :=
          norm_eq_zero.mp (le_antisymm (by simpa [hb0] using hres) (norm_nonneg _))
        rw [linearResidual_sub_inv hiA (b i) (xTilde i), hres0, map_zero, norm_zero]
        exact mul_nonneg hK_pos.le (mul_nonneg hτ0 (norm_nonneg _))
      · have hK_bound : ‖(A i)⁻¹‖ * ‖b i‖ / ‖xExact i‖ ≤ K := by
          have hle := (le_of_isIntrinsicallyWellConditionedWith_inv hiA hb0 hiK).2
          rwa [linearIntrinsicCondRhs_eq hiA hb0] at hle
        have hx_pos : 0 < ‖xExact i‖ := norm_pos_iff.mpr (inv_toEuclideanLin_ne_zero hiA hb0)
        calc ‖xExact i - xTilde i‖
            ≤ ‖(A i)⁻¹‖ * ‖(A i).linearResidual (b i) (xTilde i)‖ := by
              rw [linearResidual_sub_inv hiA]; exact (A i)⁻¹.l2_opNorm_mulVec _
          _ ≤ ‖(A i)⁻¹‖ * (τ i * ‖b i‖) := mul_le_mul_of_nonneg_left hres (norm_nonneg _)
          _ = (‖(A i)⁻¹‖ * ‖b i‖ / ‖xExact i‖) * (τ i * ‖xExact i‖) := by
              field_simp [hx_pos.ne']
          _ ≤ K * (τ i * ‖xExact i‖) :=
              mul_le_mul_of_nonneg_right hK_bound (mul_nonneg hτ0 (norm_nonneg _))
    have htilde_err : (fun i ↦ ‖xExact i - xTilde i‖) =O[l] fun i ↦ εw i * ‖xExact i‖ :=
      (Asymptotics.IsBigO.of_bound (max K 0) (hinv_le.mono fun i hi ↦ by
        rwa [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (norm_nonneg _)])).trans (hτ.mul (Asymptotics.isBigO_refl _ _))
    obtain ⟨C, hC⟩ := ((norm_sub_isBigO_of_isComponentwiseRounded hcomp).add htilde_err).bound
    refine Asymptotics.IsBigO.of_bound C (hC.mono fun i hi ↦ ?_)
    have htri : ‖xHat i - xExact i‖ ≤ ‖xTilde i - xHat i‖ + ‖xExact i - xTilde i‖ :=
      calc ‖xHat i - xExact i‖ = ‖(xHat i - xTilde i) + (xTilde i - xExact i)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖xHat i - xTilde i‖ + ‖xTilde i - xExact i‖ := norm_add_le _ _
        _ = ‖xTilde i - xHat i‖ + ‖xExact i - xTilde i‖ := by
            rw [norm_sub_rev (xHat i) (xTilde i), norm_sub_rev (xTilde i) (xExact i)]
    have hnn : 0 ≤ ‖xTilde i - xHat i‖ + ‖xExact i - xTilde i‖ := by positivity
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    rw [Real.norm_of_nonneg hnn] at hi
    exact htri.trans hi
  exact isEFBS_iff.mpr ⟨hcomp, hEFS, hEBS⟩

/-- **Concrete `alg:FBSMR` `IsEFBS` theorem** using `rpgmresQmStep` and `Real.logb` cycle
count. -/
theorem isEFBS_of_fbsmrIterate_rpgmresQmStep {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {l : Filter ι} {A M : ι → Matrix (Fin n) (Fin n) 𝕜}
    {b xHat : ι → EuclideanSpace 𝕜 (Fin n)}
    {δ τ εw : ι → ℝ} {m cycles : ι → ℕ} {K : ℝ}
    (hδ0 : ∀ᶠ i in l, 0 < δ i) (hδ1 : ∀ᶠ i in l, δ i < 1)
    (hAM : ∀ᶠ i in l, ‖A i * (M i)⁻¹ - 1‖ ≤ δ i) (hm : ∀ᶠ i in l, 1 ≤ m i)
    (hK : ∀ᶠ i in l, IsIntrinsicallyWellConditionedWith (A i)⁻¹.toEuclideanLin (b i) K)
    (hτ_pos : ∀ᶠ i in l, 0 < τ i) (hτ : τ =O[l] εw)
    (hcomp : IsComponentwiseRounded l (fun i ↦ (A i)⁻¹.toEuclideanLin (b i)) xHat
      (fun i ↦ fbsmrIterate (A i) (M i) (b i) (rpgmresQmStep (A i) (M i) (m i)) (τ i)
        (cycles i)) εw)
    (hcycles : ∀ᶠ i in l,
      b i = 0 ∨ ‖(A i).linearResidual (b i) (fbsmrInitialGuess (M i) (b i))‖ = 0 ∨
        Real.logb ((2 * Real.sqrt (δ i) / (1 + δ i)) ^ m i) (τ i) +
          Real.logb ((2 * Real.sqrt (δ i) / (1 + δ i)) ^ m i)
            (‖b i‖ / ‖(A i).linearResidual (b i) (fbsmrInitialGuess (M i) (b i))‖) ≤
          (cycles i : ℝ)) :
    IsEFBS l A b xHat
      (fun i ↦ fbsmrIterate (A i) (M i) (b i) (rpgmresQmStep (A i) (M i) (m i)) (τ i)
        (cycles i)) εw := by
  have hA : ∀ᶠ i in l, IsUnit (A i) := (hδ1.and hAM).mono fun i ⟨h1, hnorm⟩ ↦
    isUnit_left_of_isUnit_mul (Matrix.isUnit_of_l2_opNorm_sub_one_lt_one (hnorm.trans_lt h1))
  have hstop : ∀ᶠ i in l,
      fbsmrRelativeResidual (A i) (b i)
        (fbsmrIterate (A i) (M i) (b i) (rpgmresQmStep (A i) (M i) (m i)) (τ i)
          (cycles i)) ≤ τ i := by
    refine (((hδ0.and hδ1).and (hAM.and hm)).and (hτ_pos.and hcycles)).mono
      fun i ⟨⟨⟨hd0, hd1⟩, ⟨ham, him⟩⟩, ⟨htpos, hcy⟩⟩ ↦ ?_
    by_cases hb0 : b i = 0
    · rw [hb0, fbsmrIterate_zero_rhs (A i) (M i) (rpgmresQmStep (A i) (M i) (m i)) htpos.le
        (cycles i), fbsmrRelativeResidual_apply]
      simpa using htpos.le
    · exact fbsmrRelativeResidual_rpgmresQmStep_le_of_logb_restarts hd0 hd1 ham hb0 him htpos
        (hcy.resolve_left hb0)
  exact isEFBS_of_fbsmrIterate hA hK (hτ_pos.mono fun _ h ↦ h.le) hτ hcomp hstop

/-- Non-vacuity witness on `Fin 2` for FBSMR convergence and well-conditioning. -/
theorem exists_fbsmr_convergence_fin_two :
    ∃ (A M : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      A ≠ Aᵀ ∧ IsUnit A ∧ ‖A * M⁻¹ - 1‖ ≤ (1 / 2 : ℝ) ∧
        IsIntrinsicallyWellConditionedWith A⁻¹.toEuclideanLin b 2 ∧
        ∃ q : ℕ,
          fbsmrRelativeResidual A b (fbsmrIterate A M b (rpgmresQmStep A M 1) (1 / 10) q) ≤
            1 / 10 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 (1 / 2 : ℝ)
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1 + S
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hnsym : A ≠ Aᵀ := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1; simp [A, S, Matrix.single] at h01
  have hS_sq : S * S = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Matrix.single]
  have hS_norm : ‖S‖ ≤ 1 / 2 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hx1 : |x.ofLp 1| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2)
    have hSx : ‖S.toEuclideanLin x‖ ≤ 1 / 2 * |x.ofLp 1| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : (S.toEuclideanLin x).ofLp 0 = 1 / 2 * x.ofLp 1 := by
        simp [S, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.single]
      have h1 : (S.toEuclideanLin x).ofLp 1 = 0 := by
        simp [S, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.single]
      rw [h0, h1]; simp [Real.norm_eq_abs]
    exact hSx.trans (mul_le_mul_of_nonneg_left hx1 (by norm_num))
  have hAM : ‖A * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ - 1‖ ≤ (1 / 2 : ℝ) := by
    simpa [A] using hS_norm
  have hA : IsUnit A :=
    Matrix.isUnit_of_l2_opNorm_sub_one_lt_one (by simpa using hAM.trans_lt (by norm_num))
  have hAinv : A⁻¹ = 1 - S := Matrix.inv_eq_right_inv (by
    calc A * (1 - S) = (1 + S) * (1 - S) := rfl
      _ = 1 - S * S := by noncomm_ring
      _ = 1 := by rw [hS_sq, sub_zero])
  have hAinv_norm : ‖A⁻¹‖ ≤ 3 / 2 := by
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      simp
    rw [hAinv]
    exact (norm_sub_le _ _).trans (add_le_add h1 hS_norm) |>.trans_eq (by norm_num)
  have hAb : A.toEuclideanLin b = b := WithLp.ofLp_injective 2 (by
    ext i
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    fin_cases i <;> simp [A, S, b, Matrix.single])
  have hAinv_b : A⁻¹.toEuclideanLin b = b := by
    calc A⁻¹.toEuclideanLin b = A⁻¹.toEuclideanLin (A.toEuclideanLin b) := by rw [hAb]
      _ = b := (inv_toEuclideanLin_apply hA b).1
  have hbn : ‖b‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [b]
  have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hbn]; norm_num)
  have hAinv_b_ne : A⁻¹.toEuclideanLin b ≠ 0 := by rw [hAinv_b]; exact hb_ne
  have hcond_le : ‖A⁻¹‖ * ‖b‖ / ‖A⁻¹.toEuclideanLin b‖ ≤ 2 := by
    rw [hAinv_b, hbn, mul_one, div_one]; linarith
  exact ⟨A, 1, b, hnsym, hA, hAM,
    isIntrinsicallyWellConditionedWith_iff.mpr
      ⟨by norm_num, _, hasIntrinsicCondNumber_linear A⁻¹ hb_ne hAinv_b_ne, hcond_le⟩,
    exists_cycles_rpgmresQmStep_fbsmrRelativeResidual_le
      (by norm_num) hAM b le_rfl (by norm_num)⟩

end FbsmrConvergence

end Papers.arxiv_2303_04251
