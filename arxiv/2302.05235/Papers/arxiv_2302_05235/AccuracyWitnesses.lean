module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Biswas, David I. Ketcheson,
   "Multiple-Relaxation Runge Kutta Methods for Conservative Dynamical Systems",
   arXiv:2302.05235, https://arxiv.org/abs/2302.05235, DOI:
   https://doi.org/10.1007/s10915-023-02312-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05235.Accuracy
public import Papers.arxiv_2302_05235.Obstructions
public import Papers.arxiv_2302_05235.Convergence
public import PaperLib.NumericalAnalysis.TimeIntegration.Relaxation.OrderFour

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Harmonic-Oscillator Sharpness and Order-Four Conservation Witnesses

Concrete planar and two-frequency harmonic-oscillator witnesses for Sections 4–5 of Biswas and
Ketcheson (`arXiv:2302.05235`):
- Order-drop sharpness witness (`body.tex:233`): 3rd-order `shuOsherRK3Tableau` attains order `2`
  at `t₀ + Δt`, fails order `3` at `t₀ + Δt`, and attains order `3` at `t₀ + (1 + γ(Δt)) Δt`.
- Planar `ℓ = 1` order-4 witness (`body.tex:360`): `rk4Tableau` RRK method conserves
  `planarOscillatorInv` with `|γ(Δt) - 1| ≤ 4 |Δt|³`, order `3` at `Δt`, and order `4` at
  `γ(Δt) * Δt`.
- Two-frequency `ℓ = 2` order-4 witness (`body.tex:169-264`): `twoFreqOscillatorPerturbedDir` with
  baseline `rk4Tableau` instantiates `mrrk_existence_conservation_accuracy` (`det B = 1 / 2 ≠ 0`)
  and achieves exact conservation of both energies, `γ_i = O(Δt³)`, order `3` at `Δt`, and
  order `4` at `(1 + Γ(Δt)) * Δt`.

## Main declarations

- `planarOscillator_step_order_drops`, `planarOscillator_conservation_order_four`.
- `twoFreqOscillatorPerturbedDir`, `twoFreqOscillator_existence_conservation_accuracy`.

## Source correspondence

- `body.tex` (`arXiv:2302.05235`):
  - Section 4 (`body.tex:233`): `planarOscillator_step_order_drops`.
  - Section 4–5 (`body.tex:169-264, 360`): `planarOscillator_conservation_order_four`,
    `twoFreqOscillator_existence_conservation_accuracy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_05235

section AccuracyWitnesses

open scoped Asymptotics Topology
open Filter Metric
open NumericalAnalysis (EmbeddedButcherSet)
open ButcherTableau (HasLocalOrderAt contDiffAt_solution_of_hasDerivAt explicitStagesNonauto_apply
  explicitStepNonauto_apply rk4Tableau rk4Tableau_hasOrder_four rk4Tableau_isExplicit
  shuOsherRK3Tableau_hasOrder_three stageOutNonauto_apply)
open NumericalAnalysis.EmbeddedButcherSet (HasOrderProfile mrrkDirection_apply mrrkGradDirMatrix
  mrrkGradDirMatrix_apply mrrkStepUpdate mrrkStepUpdate_apply mrrkTotalGamma
  mrrkTotalGamma_apply mrrkTotalTime mrrkUpdate_apply)

local notation "Euc" n:arg => EuclideanSpace ℝ (Fin n)

private noncomputable def eucProj2 (m : ℕ) (i : Fin m) : Euc m →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i

private lemma planarOscillator_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 ![Real.cos s, Real.sin s] : Euc 2))
      (planarOscillatorField t (WithLp.toLp 2 ![Real.cos t, Real.sin t])) t := by
  have hpi : HasFDerivAt (fun s : ℝ ↦ ![Real.cos s, Real.sin s])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((![-Real.sin t, Real.cos t] : Fin 2 → ℝ) i)) t :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact (Real.hasDerivAt_cos t).hasFDerivAt
      · exact (Real.hasDerivAt_sin t).hasFDerivAt
  rw [show (ContinuousLinearMap.pi fun i : Fin 2 ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      ((![-Real.sin t, Real.cos t] : Fin 2 → ℝ) i)) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ![-Real.sin t, Real.cos t] by
    ext i; simp] at hpi
  have hd := ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ]
    Euc 2).hasFDerivAt.comp_hasDerivAt t hpi.hasDerivAt
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  ext i; fin_cases i <;> simp [planarOscillatorField_apply]

private lemma planarOscillator_field_contDiff (k : ℕ) (t : ℝ) (u : Euc 2) :
    ContDiffAt ℝ k (Function.uncurry planarOscillatorField) (t, u) := by
  rw [show Function.uncurry planarOscillatorField =
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then -eucProj2 2 1 else eucProj2 2 0)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Euc 2)) by
    ext ⟨_, x⟩ i; fin_cases i <;> simp [eucProj2, PiLp.proj_apply, planarOscillatorField_apply]]
  exact (ContinuousLinearMap.contDiff _).contDiffAt

private lemma planarOscillator_inv_fderiv (x : Euc 2) :
    HasFDerivAt planarOscillatorInv
      (((EuclideanSpace.equiv (Fin 1) ℝ).symm : (Fin 1 → ℝ) →L[ℝ] Euc 1).comp
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ x 0 • eucProj2 2 0 + x 1 • eucProj2 2 1)) x := by
  have hsq : ∀ c : Fin 2, HasFDerivAt (fun y : Euc 2 ↦ y c ^ 2) ((2 * x c) • eucProj2 2 c) x :=
    fun c ↦ by simpa [eucProj2, PiLp.proj_apply] using (eucProj2 2 c).hasFDerivAt (x := x) |>.pow 2
  have hq : HasFDerivAt (fun y : Euc 2 ↦ (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2))
      (x 0 • eucProj2 2 0 + x 1 • eucProj2 2 1) x := by
    convert ((hsq 0).add (hsq 1)).const_mul (1 / 2 : ℝ) using 1
    ext v; simp [eucProj2, PiLp.proj_apply]; ring
  have heq : (fun y : Euc 2 ↦ ((EuclideanSpace.equiv (Fin 1) ℝ).symm : (Fin 1 → ℝ) →L[ℝ] Euc 1)
      (fun _ : Fin 1 ↦ (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2))) = planarOscillatorInv := by
    funext y; ext i; fin_cases i; simp [planarOscillatorInv_apply]
  rw [← heq]
  exact ((EuclideanSpace.equiv (Fin 1) ℝ).symm : (Fin 1 → ℝ) →L[ℝ] Euc 1).hasFDerivAt.comp x <|
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i; exact hq

private lemma shuOsher_planarOscillator_estimates (Δt : ℝ) :
    let u₀ : Euc 2 := WithLp.toLp 2 ![1, 0]
    let Y := shuOsherRK3Tableau.explicitStagesNonauto planarOscillatorField 0 Δt u₀
    let d₀ := ∑ j : Fin 3, shuOsherRK3Tableau.weights j •
      planarOscillatorField (0 + Δt * shuOsherRK3Tableau.nodes j) (Y j)
    let x := shuOsherRK3Tableau.explicitStepNonauto planarOscillatorField 0 Δt u₀ 0
    let y := shuOsherRK3Tableau.explicitStepNonauto planarOscillatorField 0 Δt u₀ 1
    d₀ 0 = -Δt / 2 ∧ d₀ 1 = 1 - Δt ^ 2 / 6 ∧ x = 1 - Δt ^ 2 / 2 ∧ y = Δt - Δt ^ 3 / 6 ∧
    (|Δt| < 1 →
      |(1 / 2 : ℝ) * (x ^ 2 + y ^ 2) - 1 / 2| ≤ 1 * |Δt| ^ 4 ∧
      |d₀ 0| + |d₀ 1| ≤ 2 ∧
      |x * d₀ 0 + y * d₀ 1 - Δt * (1 / 2)| ≤ 1 * |Δt| ^ 2) := by
  intro u₀ Y d₀ x y
  have stg : ∀ k : Fin 3, Y k = u₀ + Δt • ∑ j : Fin 3,
      (if j.1 < k.1 then shuOsherRK3Tableau.matrix k j •
        planarOscillatorField (0 + Δt * shuOsherRK3Tableau.nodes j) (Y j) else 0) :=
    shuOsherRK3Tableau.explicitStagesNonauto_apply planarOscillatorField 0 Δt u₀
  have h0a : Y 0 0 = 1 := by simp [Y, u₀]
  have h0b : Y 0 1 = 0 := by simp [Y, u₀]
  have h1a : Y 1 0 = 1 := by
    have h := congrArg (· 0) (stg 1); rw [Fin.sum_univ_three] at h
    simp [h, u₀, h0b]
  have h1b : Y 1 1 = Δt := by
    have h := congrArg (· 1) (stg 1); rw [Fin.sum_univ_three] at h
    simp [h, u₀, h0a]
  have h2a : Y 2 0 = 1 - Δt ^ 2 / 4 := by
    have h := congrArg (· 0) (stg 2); rw [Fin.sum_univ_three] at h
    simp [h, u₀, h0b, h1b]; ring
  have h2b : Y 2 1 = Δt / 2 := by
    have h := congrArg (· 1) (stg 2); rw [Fin.sum_univ_three] at h
    simp [h, u₀, h0a, h1a]; ring
  have hd0a : d₀ 0 = -Δt / 2 := by
    dsimp only [d₀]; rw [Fin.sum_univ_three]
    simp [h0b, h1b, h2b]; ring
  have hd0b : d₀ 1 = 1 - Δt ^ 2 / 6 := by
    dsimp only [d₀]; rw [Fin.sum_univ_three]
    simp [h0a, h1a, h2a]; ring
  have hx : x = 1 - Δt ^ 2 / 2 := by
    simp only [x, explicitStepNonauto_apply, stageOutNonauto_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change u₀ 0 + Δt * d₀ 0 = _; rw [hd0a]; simp [u₀]; ring
  have hy : y = Δt - Δt ^ 3 / 6 := by
    simp only [y, explicitStepNonauto_apply, stageOutNonauto_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change u₀ 1 + Δt * d₀ 1 = _; rw [hd0b]; simp [u₀]; ring
  refine ⟨hd0a, hd0b, hx, hy, fun hΔt ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [show (1 / 2 : ℝ) * (x ^ 2 + y ^ 2) - 1 / 2 =
        Δt ^ 4 * (-1 / 24 + Δt ^ 2 / 72) by rw [hx, hy]; ring,
      abs_mul, abs_pow, mul_comm (|Δt| ^ 4), one_mul]
    refine mul_le_of_le_one_left (pow_nonneg (abs_nonneg Δt) 4) ?_
    have hsq : |Δt| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg Δt) hΔt.le
    rw [abs_le]; constructor <;> nlinarith [sq_abs Δt]
  · have h2 : Δt ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hΔt]
    have h1 : |Δt| / 2 ≤ 1 / 2 := by linarith
    have h3 : |1 - Δt ^ 2 / 6| ≤ 1 :=
      abs_le.mpr ⟨by linarith [sq_nonneg Δt], by linarith [sq_nonneg Δt]⟩
    rw [hd0a, hd0b, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rw [show x * d₀ 0 + y * d₀ 1 - Δt * (1 / 2) =
        Δt ^ 2 * (-Δt / 12 + Δt ^ 3 / 36) by rw [hx, hy, hd0a, hd0b]; ring,
      abs_mul, abs_pow, mul_comm (|Δt| ^ 2), one_mul]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    have h1 : |Δt| ≤ 1 := hΔt.le
    have h3 : |Δt| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg Δt) h1
    calc |-Δt / 12 + Δt ^ 3 / 36| ≤ |-Δt / 12| + |Δt ^ 3 / 36| := abs_add_le _ _
      _ = |Δt| / 12 + |Δt| ^ 3 / 36 := by
          simp [abs_div, abs_neg, abs_pow]
      _ ≤ 1 / 12 + 1 / 36 := by linarith
      _ ≤ 1 := by norm_num

private lemma planarOscillator_inv_contDiff : ContDiff ℝ ⊤ planarOscillatorInv := by
  have heq : planarOscillatorInv = fun y : Euc 2 ↦
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm : (Fin 1 → ℝ) →L[ℝ] Euc 1)
        (fun _ : Fin 1 ↦ (1 / 2 : ℝ) * (eucProj2 2 0 y ^ 2 + eucProj2 2 1 y ^ 2)) := by
    funext y; ext i; fin_cases i; simp [planarOscillatorInv_apply, eucProj2, PiLp.proj_apply]
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin 1) ℝ).symm : (Fin 1 → ℝ) →L[ℝ] Euc 1).contDiff.comp
    (contDiff_pi.mpr fun _ ↦ contDiff_const.mul
      (((eucProj2 2 0).contDiff.pow 2).add ((eucProj2 2 1).contDiff.pow 2)))

private lemma euc1_norm_eq (v : Euc 1) : ‖v‖ = |v 0| := by
  have hv := congrArg (‖·‖) (show v = v 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) by
    ext i; fin_cases i; simp)
  simpa [norm_smul, PiLp.norm_single] using hv

private noncomputable def shuOsherOscT3 : EmbeddedButcherSet 3 1 :=
  ⟨shuOsherRK3Tableau.matrix, fun _ ↦ shuOsherRK3Tableau.weights, shuOsherRK3Tableau.nodes⟩

private lemma planarOscillator_shuOsher_exists :
    let u₀ : Euc 2 := WithLp.toLp 2 ![1, 0]
    let Y : ℝ → Fin 3 → Euc 2 :=
      fun Δt ↦ shuOsherRK3Tableau.explicitStagesNonauto planarOscillatorField 0 Δt u₀
    let uNext : ℝ → Euc 2 :=
      fun Δt ↦ shuOsherRK3Tableau.explicitStepNonauto planarOscillatorField 0 Δt u₀
    let d : ℝ → Fin 1 → Euc 2 :=
      fun Δt ↦ shuOsherOscT3.mrrkDirection planarOscillatorField 0 Δt (Y Δt)
    let B₁ : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 2 : ℝ)]
    ∃ r > 0, ∃ δ > 0, ∃ γ : ℝ → Euc 1, r < 1 ∧ γ 0 = 0 ∧
      ∀ Δt ∈ Set.Ioo (-δ) δ \ {0}, γ Δt ∈ closedBall (0 : Euc 1) r ∧
        mrrkDivDiffEuc planarOscillatorInv uNext d u₀ Δt (γ Δt) = 0 ∧
        HasMRRKConservation planarOscillatorInv (uNext Δt) Δt (d Δt) u₀ (WithLp.ofLp (γ Δt)) ∧
        (∀ γ' ∈ closedBall (0 : Euc 1) r,
          (mrrkDivDiffEuc planarOscillatorInv uNext d u₀ Δt γ' = 0 ∨
            HasMRRKConservation planarOscillatorInv (uNext Δt) Δt (d Δt) u₀
              (WithLp.ofLp γ')) → γ' = γ Δt) ∧
        ‖γ Δt‖ ≤ 2 * ‖B₁⁻¹.toEuclideanLin.toContinuousLinearMap‖ * 1 * |Δt| ^ 2 := by
  intro u₀ Y uNext d B₁
  have hB1 : IsUnit B₁.det := by simp [B₁]
  have hest := shuOsher_planarOscillator_estimates
  have hdd : ∀ Δt, d Δt 0 = ∑ j : Fin 3, shuOsherRK3Tableau.weights j •
      planarOscillatorField (0 + Δt * shuOsherRK3Tableau.nodes j) (Y Δt j) := fun Δt ↦ by
    ext i; simp [d, mrrkDirection_apply, shuOsherOscT3]
  refine existsUnique_mrrk_conservation_of_isUnit_det (G := planarOscillatorInv) (uNext := uNext)
    (d := d) (u₀ := u₀) (p := 3) (δ₀ := 1) (C_inv := 1) (M_D := 2) (C_B := 1) (by norm_num)
    zero_lt_one (planarOscillator_inv_contDiff.contDiffAt.of_le (by simp))
    (fun Δt hΔt ↦ by
      rw [euc1_norm_eq]; have ⟨_, _, _, _, h5⟩ := hest Δt
      simpa [planarOscillatorInv_apply, u₀] using (h5 hΔt).1)
    (fun Δt hΔt ↦ by
      refine (EmbeddedButcherSet.norm_mrrkDirOp_le (d Δt)).trans ?_; rw [Fin.sum_univ_one]
      have hn (i : Fin 2) (c : ℝ) : ‖c • EuclideanSpace.single i (1 : ℝ)‖ = |c| := by
        rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
      have hv : d Δt 0 = d Δt 0 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          d Δt 0 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> simp
      have hsum : ‖d Δt 0‖ ≤ |d Δt 0 0| + |d Δt 0 1| := calc
        ‖d Δt 0‖ ≤ ‖d Δt 0 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ +
            ‖d Δt 0 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ := by
          conv_lhs => rw [hv]
          exact norm_add_le _ _
        _ = |d Δt 0 0| + |d Δt 0 1| := by rw [hn 0, hn 1]
      have ⟨_, _, _, _, h5⟩ := hest Δt
      exact hsum.trans (by simpa [hdd Δt] using (h5 hΔt).2.1))
    (by
      rw [show uNext = fun Δt ↦ WithLp.toLp 2 ![1 - Δt ^ 2 / 2, Δt - Δt ^ 3 / 6] from
        funext fun Δt ↦ by
          have ⟨_, _, hx, hy, _⟩ := hest Δt; ext i; fin_cases i <;> [exact hx; exact hy]]
      refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto ![1, 0]).comp
        (tendsto_pi_nhds.mpr fun i ↦ ?_); fin_cases i <;>
        [simpa using (by fun_prop : Continuous fun Δt : ℝ ↦ 1 - Δt ^ 2 / 2).tendsto 0;
         simpa using (by fun_prop : Continuous fun Δt : ℝ ↦ Δt - Δt ^ 3 / 6).tendsto 0])
    B₁ hB1
    (fun Δt hΔt r j ↦ by
      obtain rfl : r = 0 := Subsingleton.elim _ _; obtain rfl : j = 0 := Subsingleton.elim _ _
      have ⟨_, _, _, _, h5⟩ := hest Δt
      rw [EmbeddedButcherSet.mrrkGradDirMatrix_apply, (planarOscillator_inv_fderiv _).fderiv]
      change |uNext Δt 0 * d Δt 0 0 + uNext Δt 1 * d Δt 0 1 - Δt * (1 / 2)| ≤ _
      simpa [hdd Δt] using (h5 hΔt).2.2)

private lemma planarOscillator_shuOsher_lowerBound {r δ : ℝ} (hδ : 0 < δ)
    (hr1 : r < 1) {γE : ℝ → Euc 1} (hγ0 : γE 0 = 0)
    (hbr : ∀ Δt ∈ Set.Ioo (-δ) δ \ {0}, γE Δt ∈ closedBall (0 : Euc 1) r ∧
      HasMRRKConservation planarOscillatorInv
        (shuOsherRK3Tableau.explicitStepNonauto planarOscillatorField 0 Δt (WithLp.toLp 2 ![1, 0]))
        Δt
        (shuOsherOscT3.mrrkDirection planarOscillatorField 0 Δt
          (shuOsherRK3Tableau.explicitStagesNonauto planarOscillatorField 0 Δt
            (WithLp.toLp 2 ![1, 0])))
        (WithLp.toLp 2 ![1, 0]) (WithLp.ofLp (γE Δt))) :
    ∀ᶠ Δt in 𝓝[≥] 0,
      (1 / 96 : ℝ) * Δt ^ 2 ≤ |mrrkTotalGamma (fun i ↦ (γE Δt) i)| := by
  let u₀ : Euc 2 := WithLp.toLp 2 ![1, 0]
  let Y := fun Δt ↦ shuOsherRK3Tableau.explicitStagesNonauto planarOscillatorField 0 Δt u₀
  let uNext := fun Δt ↦ shuOsherRK3Tableau.explicitStepNonauto planarOscillatorField 0 Δt u₀
  let d := fun Δt ↦ shuOsherOscT3.mrrkDirection planarOscillatorField 0 Δt (Y Δt)
  have hest := shuOsher_planarOscillator_estimates
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2)))] with
    Δt h0 hlt
  have hΔtδ : Δt < δ := hlt.trans_le (min_le_left _ _)
  have hΔth : Δt < 1 / 2 := hlt.trans_le (min_le_right _ _)
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · simp [hγ0]
  · have hm : Δt ∈ Set.Ioo (-δ) δ \ {0} := ⟨⟨by linarith, hΔtδ⟩, hpos.ne'⟩
    have ⟨hmB, hcons⟩ := hbr Δt hm
    have hg1 : |γE Δt 0| ≤ 1 := by
      have hle : ‖γE Δt‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hmB
      rw [euc1_norm_eq] at hle; exact hle.trans hr1.le
    have ⟨hd0a, hd0b, hx, hy, _⟩ := hest Δt
    have hdd : d Δt 0 = ∑ j : Fin 3, shuOsherRK3Tableau.weights j •
        planarOscillatorField (0 + Δt * shuOsherRK3Tableau.nodes j) (Y Δt j) := by
      ext i; simp [d, mrrkDirection_apply, shuOsherOscT3]
    have hceq : ((uNext Δt 0 + Δt * (γE Δt 0 * d Δt 0 0)) ^ 2 +
          (uNext Δt 1 + Δt * (γE Δt 0 * d Δt 0 1)) ^ 2) = 1 := by
      rw [hasMRRKConservation_iff] at hcons
      have hc0 := congrArg (· 0) hcons
      simp only [mrrkStepUpdate_apply, Fin.sum_univ_one, planarOscillatorInv_apply,
        WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hc0
      linarith
    have hq : Δt * γE Δt 0 * ((uNext Δt 0 * d Δt 0 0 + uNext Δt 1 * d Δt 0 1) +
          (1 / 2 : ℝ) * Δt * γE Δt 0 * (d Δt 0 0 ^ 2 + d Δt 0 1 ^ 2)) =
        Δt ^ 4 / 24 - Δt ^ 6 / 72 := by
      have hdiff : ((uNext Δt 0 + Δt * (γE Δt 0 * d Δt 0 0)) ^ 2 +
          (uNext Δt 1 + Δt * (γE Δt 0 * d Δt 0 1)) ^ 2) -
          (uNext Δt 0 ^ 2 + uNext Δt 1 ^ 2) =
          2 * (Δt * γE Δt 0 * ((uNext Δt 0 * d Δt 0 0 + uNext Δt 1 * d Δt 0 1) +
            (1 / 2 : ℝ) * Δt * γE Δt 0 * (d Δt 0 0 ^ 2 + d Δt 0 1 ^ 2))) := by ring
      rw [hceq, hx, hy] at hdiff; rw [hx, hy]; linarith
    have hbd_dot : |uNext Δt 0 * d Δt 0 0 + uNext Δt 1 * d Δt 0 1| ≤ Δt := by
      have hlt1 : |Δt| < 1 := by rw [abs_of_pos hpos]; linarith
      have ⟨_, _, _, _, h5⟩ := hest Δt
      have hb := (h5 hlt1).2.2
      have heq : uNext Δt 0 * d Δt 0 0 + uNext Δt 1 * d Δt 0 1 =
          (uNext Δt 0 * d Δt 0 0 + uNext Δt 1 * d Δt 0 1 - Δt * (1 / 2)) + Δt * (1 / 2) := by ring
      rw [heq]; refine (abs_add_le _ _).trans ?_
      rw [hdd, abs_mul, abs_of_pos hpos, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith [abs_of_pos hpos]
    have hbd_d2 : d Δt 0 0 ^ 2 + d Δt 0 1 ^ 2 ≤ 2 := by
      rw [hdd, hd0a, hd0b]
      have hsq : Δt ^ 2 ≤ 1 / 4 := by nlinarith
      have hsq2 : (1 - Δt ^ 2 / 6) ^ 2 ≤ 1 := by nlinarith [sq_nonneg Δt]
      nlinarith [sq_nonneg Δt]
    have hbd_fac : |(uNext Δt 0 * d Δt 0 0 + uNext Δt 1 * d Δt 0 1) +
        (1 / 2 : ℝ) * Δt * γE Δt 0 * (d Δt 0 0 ^ 2 + d Δt 0 1 ^ 2)| ≤ 2 * Δt := by
      refine (abs_add_le _ _).trans ?_
      have h2 : |(1 / 2 : ℝ) * Δt * γE Δt 0 * (d Δt 0 0 ^ 2 + d Δt 0 1 ^ 2)| ≤ Δt := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos hpos, abs_of_nonneg (by positivity : 0 ≤ d Δt 0 0 ^ 2 + d Δt 0 1 ^ 2)]
        calc (1 / 2 : ℝ) * Δt * |γE Δt 0| * (d Δt 0 0 ^ 2 + d Δt 0 1 ^ 2)
            ≤ (1 / 2 : ℝ) * Δt * 1 * 2 := by gcongr
          _ = Δt := by ring
      linarith
    have hlow_rhs : Δt ^ 4 / 48 ≤ |Δt ^ 4 / 24 - Δt ^ 6 / 72| := by
      have hsq4 : Δt ^ 2 ≤ 1 / 4 := by nlinarith
      have hfac : Δt ^ 4 / 48 ≤ Δt ^ 4 * (1 / 24 - Δt ^ 2 / 72) := by
        nlinarith [pow_nonneg hpos.le 4]
      exact (hfac.trans_eq (by ring)).trans (le_abs_self _)
    have hmul_ub : |Δt ^ 4 / 24 - Δt ^ 6 / 72| ≤ (2 * Δt ^ 2) * |γE Δt 0| := by
      rw [← hq, abs_mul, abs_mul, abs_of_pos hpos]
      calc Δt * |γE Δt 0| * |(uNext Δt 0 * d Δt 0 0 + uNext Δt 1 * d Δt 0 1) +
              (1 / 2 : ℝ) * Δt * γE Δt 0 * (d Δt 0 0 ^ 2 + d Δt 0 1 ^ 2)|
          ≤ Δt * |γE Δt 0| * (2 * Δt) := by gcongr
        _ = (2 * Δt ^ 2) * |γE Δt 0| := by ring
    have hg_low : (1 / 96 : ℝ) * Δt ^ 2 ≤ |γE Δt 0| := by
      have h2d : 0 < 2 * Δt ^ 2 := by positivity
      nlinarith [pow_pos hpos 2]
    simpa [mrrkTotalGamma_apply, Fin.sum_univ_one] using hg_low

/-- Sharpness witness (`body.tex:233`): for the 3rd-order Shu–Osher tableau on the planar
oscillator `u₀ = (1, 0)`, the conservative RRK parameter satisfies `|γ(Δt)| ≥ (1/96) Δt²` as
`Δt → 0⁺`, so the step preserves `planarOscillatorInv`, attains order `2` at `t₀ + Δt` and order
`3` at `t₀ + (1 + γ(Δt)) Δt`, and fails order `3` at `t₀ + Δt`. -/
theorem planarOscillator_step_order_drops :
    let u₀ : Euc 2 := WithLp.toLp 2 ![1, 0]
    let u : ℝ → Euc 2 := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
    let T3 : EmbeddedButcherSet 3 1 :=
      ⟨shuOsherRK3Tableau.matrix, fun _ ↦ shuOsherRK3Tableau.weights, shuOsherRK3Tableau.nodes⟩
    let Y : ℝ → Fin 3 → Euc 2 :=
      fun Δt ↦ shuOsherRK3Tableau.explicitStagesNonauto planarOscillatorField 0 Δt u₀
    let uNext : ℝ → Euc 2 :=
      fun Δt ↦ shuOsherRK3Tableau.explicitStepNonauto planarOscillatorField 0 Δt u₀
    let d : ℝ → Fin 1 → Euc 2 := fun Δt ↦ T3.mrrkDirection planarOscillatorField 0 Δt (Y Δt)
    ∃ r > 0, ∃ δ > 0, ∃ γ : ℝ → Fin 1 → ℝ, r < 1 ∧ γ 0 = 0 ∧
      (∀ Δt ∈ Set.Ioo (-δ) δ \ {0}, ‖γ Δt 0‖ ≤ r ∧
        HasMRRKConservation planarOscillatorInv (uNext Δt) Δt (d Δt) u₀ (γ Δt)) ∧
      HasLocalOrderAt (fun Δt ↦ T3.mrrkUpdate planarOscillatorField 0 Δt u₀ (Y Δt) (γ Δt)) u 0 2 ∧
      ¬ HasLocalOrderAt (fun Δt ↦ T3.mrrkUpdate planarOscillatorField 0 Δt u₀ (Y Δt) (γ Δt)) u 0 3 ∧
      (fun Δt : ℝ ↦ T3.mrrkUpdate planarOscillatorField 0 Δt u₀ (Y Δt) (γ Δt) -
        u (mrrkTotalTime 0 Δt (mrrkTotalGamma (γ Δt)))) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 4 := by
  intro u₀ u T3 Y uNext d
  rcases planarOscillator_shuOsher_exists with ⟨r, hr, δ, hδ, γE, hr1, hγ0, hbr⟩
  let γ : ℝ → Fin 1 → ℝ := fun Δt ↦ WithLp.ofLp (γE Δt)
  have hT3 : T3.toButcherTableau 0 = shuOsherRK3Tableau := by ext <;> rfl
  have hProf : T3.HasOrderProfile (fun _ ↦ 3) := fun i ↦ by
    rw [Fin.eq_zero i, hT3]; exact shuOsherRK3Tableau_hasOrder_three
  have hu0 : u 0 = u₀ := by ext i; fin_cases i <;> simp [u, u₀]
  have hu_sol : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (planarOscillatorField t (u t)) t :=
    Eventually.of_forall planarOscillator_hasDerivAt
  have hcf3 : ContDiffAt ℝ 3 (Function.uncurry planarOscillatorField) (0, u 0) := by
    rw [hu0]; exact planarOscillator_field_contDiff 3 0 u₀
  have hY_sol : ∀ᶠ Δt in 𝓝[≥] 0,
      (T3.toButcherTableau 0).IsStageSolutionNonauto planarOscillatorField 0 Δt (u 0) (Y Δt) := by
    rw [hu0, hT3]; exact Eventually.of_forall fun Δt ↦
      shuOsherRK3Tableau.isStageSolutionNonauto_explicitStagesNonauto
        shuOsherRK3Tableau_isExplicit planarOscillatorField 0 Δt u₀
  have hYt : Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin 3 ↦ u 0)) := by
    rw [hu0]
    exact (shuOsherRK3Tableau_isExplicit.tendsto_explicitStagesNonauto
      (planarOscillator_field_contDiff 1 0 u₀).continuousAt).mono_left nhdsWithin_le_nhds
  have hγ_bigO : ∀ i : Fin 1, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2 := fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    let B₁ : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 2 : ℝ)]
    refine Asymptotics.isBigO_iff.mpr
      ⟨2 * ‖B₁⁻¹.toEuclideanLin.toContinuousLinearMap‖ * 1, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with Δt h0 hδ'
    rcases eq_or_lt_of_le h0 with rfl | hpos
    · simp [γ, hγ0]
    · have hm : Δt ∈ Set.Ioo (-δ) δ \ {0} := ⟨⟨by linarith, hδ'⟩, hpos.ne'⟩
      have hnb := (hbr Δt hm).2.2.2.2
      rw [euc1_norm_eq] at hnb
      simpa [γ, B₁, Real.norm_eq_abs, abs_pow, abs_of_pos hpos] using hnb
  have hacc := mrrkUpdate_accuracy T3 hProf (by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ hcf3) hu_sol hY_sol hYt hγ_bigO
  rw [hu0] at hacc
  have hlb := planarOscillator_shuOsher_lowerBound hδ hr1 hγ0
    (fun Δt hm ↦ ⟨(hbr Δt hm).1, (hbr Δt hm).2.2.1⟩)
  have hder0 : deriv u 0 ≠ 0 := by
    rw [(planarOscillator_hasDerivAt 0).deriv]; intro hz
    have h1 := congrArg (· (1 : Fin 2)) hz
    norm_num [planarOscillatorField_apply] at h1
  have hu2 : ContDiffAt ℝ 2 u 0 :=
    (contDiffAt_solution_of_hasDerivAt 2 (hcf3.of_le (by norm_num)) hu_sol).of_le (by norm_num)
  have h0_3 : HasLocalOrderAt
      (fun Δt ↦ (T3.toButcherTableau 0).stageOutNonauto planarOscillatorField 0 Δt (u 0) (Y Δt))
      u 0 3 := hProf 0 hcf3 hu_sol hY_sol hYt
  have hnot3 : ¬ HasLocalOrderAt
      (fun Δt ↦ T3.mrrkUpdate planarOscillatorField 0 Δt u₀ (Y Δt) (γ Δt)) u 0 3 := by
    have h := not_mrrkUpdate_hasLocalOrderAt_step_of_lowerBound T3 (p := 3) (by norm_num) hu2 h0_3
      (fun i ↦ mrrkDirection_smul_sub_deriv_of_hasOrder T3 (by norm_num) (hProf i)
        hcf3 hu_sol hY_sol hYt)
      hγ_bigO hder0 (c₀ := (1 / 96 : ℝ)) (by norm_num) hlb
    rwa [hu0] at h
  refine ⟨r, hr, min δ (1 / 2), lt_min hδ (by norm_num), γ, hr1, by simp [γ, hγ0],
    fun Δt ⟨⟨h1, h2⟩, hne⟩ ↦ ?_, hacc.1, hnot3, hacc.2⟩
  have hm : Δt ∈ Set.Ioo (-δ) δ \ {0} :=
    ⟨⟨by linarith [min_le_left δ (1 / 2), h1], h2.trans_le (min_le_left _ _)⟩, hne⟩
  have ⟨hmB, _, hcons, _, _⟩ := hbr Δt hm
  have hle : ‖γ Δt 0‖ ≤ r := by
    have hrB : ‖γE Δt‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hmB
    simpa [γ, euc1_norm_eq] using hrB
  exact ⟨hle, hcons⟩

/-- Joint Section 5 witness (`body.tex:360`): the 4th-order planar harmonic oscillator RRK method
built on `rk4Tableau` conserves `planarOscillatorInv`, satisfies `|γ(Δt) - 1| ≤ 4 |Δt|³`, attains
order `3` at `Δt`, and attains order `4` at `γ(Δt) * Δt`. -/
theorem planarOscillator_conservation_order_four :
    let u₀ : Euc 2 := WithLp.toLp 2 ![1, 0]
    let u : ℝ → Euc 2 := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
    let Y : ℝ → Fin 4 → Euc 2 :=
      fun Δt ↦ rk4Tableau.explicitStagesNonauto planarOscillatorField 0 Δt u₀
    ∃ r > 0, ∃ δ > 0, ∃ γ_RRK : ℝ → ℝ, r < 1 ∧ γ_RRK 0 = 1 ∧
      (∀ Δt ∈ Set.Ioo (-δ) δ \ {0}, |γ_RRK Δt - 1| ≤ r ∧
        |γ_RRK Δt - 1| ≤ 4 * |Δt| ^ 3 ∧
        planarOscillatorInv (rrkUpdate rk4Tableau planarOscillatorField 0 Δt u₀ (Y Δt) (γ_RRK Δt)) =
          planarOscillatorInv u₀) ∧
      HasLocalOrderAt (fun Δt ↦ rrkUpdate rk4Tableau planarOscillatorField 0 Δt u₀ (Y Δt)
        (γ_RRK Δt)) u 0 3 ∧
      (fun Δt : ℝ ↦ rrkUpdate rk4Tableau planarOscillatorField 0 Δt u₀ (Y Δt) (γ_RRK Δt) -
        u (rrkTime 0 Δt (γ_RRK Δt))) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 5 := by
  intro u₀ u Y
  rcases planarOscillator_joint_witness with ⟨_, _, _, _, r, hr, δ, hδ, γ, hr1, hγ0, hbr⟩
  let B₁ : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 2 : ℝ)]
  have hB1_le : ‖B₁⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ 2 := by
    have hinv : B₁⁻¹ = !![(2 : ℝ)] := by
      have hm : B₁ * !![(2 : ℝ)] = 1 := by
        ext i j; fin_cases i; fin_cases j; simp [B₁]
      exact Matrix.inv_eq_right_inv hm
    rw [hinv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hnorm_map : ‖Matrix.toEuclideanLin !![(2 : ℝ)] v‖ = 2 * |v 0| := by
      have hm : (Matrix.toEuclideanLin !![(2 : ℝ)] v) =
          (2 * v 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        ext i; fin_cases i; simp [Matrix.toLpLin_apply, dotProduct]
      change ‖Matrix.toEuclideanLin !![(2 : ℝ)] v‖ = _
      rw [hm, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        PiLp.norm_single, norm_one, mul_one]
    change ‖Matrix.toEuclideanLin !![(2 : ℝ)] v‖ ≤ 2 * ‖v‖
    rw [hnorm_map, euc1_norm_eq]
  let γ_RRK : ℝ → ℝ := fun Δt ↦ 1 + γ Δt 0
  have hγO : (fun Δt : ℝ ↦ γ_RRK Δt - 1) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 3 := by
    refine Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with Δt h0 hδ'
    rcases eq_or_lt_of_le h0 with rfl | hpos
    · simp [γ_RRK, hγ0]
    · have hm : Δt ∈ Set.Ioo (-δ) δ \ {0} := ⟨⟨by linarith, hδ'⟩, hpos.ne'⟩
      have hnb := (hbr Δt hm).2.2
      rw [euc1_norm_eq] at hnb
      have h4 : |γ Δt 0| ≤ 4 * |Δt| ^ 3 :=
        hnb.trans (mul_le_mul_of_nonneg_right (by linarith [hB1_le]) (pow_nonneg (abs_nonneg Δt) 3))
      simpa [γ_RRK, Real.norm_eq_abs, abs_pow, abs_of_pos hpos] using h4
  have hu0 : u 0 = u₀ := by ext i; fin_cases i <;> simp [u, u₀]
  have hYt : Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin 4 ↦ u₀)) :=
    (rk4Tableau_isExplicit.tendsto_explicitStagesNonauto
      (planarOscillator_field_contDiff 1 0 u₀).continuousAt).mono_left nhdsWithin_le_nhds
  have hY_sol : ∀ᶠ Δt in 𝓝[≥] 0,
      rk4Tableau.IsStageSolutionNonauto planarOscillatorField 0 Δt u₀ (Y Δt) :=
    Eventually.of_forall fun Δt ↦
      rk4Tableau.isStageSolutionNonauto_explicitStagesNonauto rk4Tableau_isExplicit
        planarOscillatorField 0 Δt u₀
  have hacc := rrkUpdate_accuracy rk4Tableau (t₀ := 0) (by norm_num) rk4Tableau_hasOrder_four
    (by simpa [hu0] using planarOscillator_field_contDiff 4 0 u₀)
    (Eventually.of_forall planarOscillator_hasDerivAt) (by simpa [hu0] using hY_sol)
    (by simpa [hu0] using hYt) hγO
  refine ⟨r, hr, δ, hδ, γ_RRK, hr1, by simp [γ_RRK, hγ0], fun Δt hΔt ↦ ?_,
    by simpa [hu0] using hacc.1, by simpa [hu0] using hacc.2⟩
  rcases hbr Δt hΔt with ⟨hm, hc, hnb⟩
  have hm_abs : |γ_RRK Δt - 1| ≤ r := by
    have hrB : ‖γ Δt‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hm
    rw [euc1_norm_eq] at hrB; simpa [γ_RRK] using hrB
  have h4 : |γ_RRK Δt - 1| ≤ 4 * |Δt| ^ 3 := by
    rw [euc1_norm_eq] at hnb
    simpa [γ_RRK] using
      hnb.trans (mul_le_mul_of_nonneg_right (by linarith [hB1_le]) (pow_nonneg (abs_nonneg Δt) 3))
  have hc' : planarOscillatorInv
      (rrkUpdate rk4Tableau planarOscillatorField 0 Δt u₀ (Y Δt) (γ_RRK Δt)) =
      planarOscillatorInv u₀ := by
    have heq : EmbeddedButcherSet.mrrkStepUpdate
        (rk4Tableau.explicitStepNonauto planarOscillatorField 0 Δt u₀) Δt
        (planarOscillatorTableau.mrrkDirection planarOscillatorField 0 Δt (Y Δt))
        (WithLp.ofLp (γ Δt)) =
        rrkUpdate rk4Tableau planarOscillatorField 0 Δt u₀ (Y Δt) (γ_RRK Δt) := by
      have hup := mrrkUpdate_finOne_eq_rrkUpdate planarOscillatorTableau planarOscillatorField 0 Δt
        u₀ (Y Δt) (WithLp.ofLp (γ Δt))
      rw [planarOscillatorTableau_toButcherTableau_zero] at hup
      simpa [mrrkUpdate_apply, explicitStepNonauto_apply,
        planarOscillatorTableau_toButcherTableau_zero, γ_RRK] using hup
    rw [hasMRRKConservation_iff] at hc
    rwa [heq] at hc
  exact ⟨hm_abs, h4, hc'⟩

private lemma twoFreqOscillator_field_contDiff (k : ℕ) (t : ℝ) (u : Euc 4) :
    ContDiffAt ℝ k (Function.uncurry twoFreqOscillatorField) (t, u) := by
  rw [show Function.uncurry twoFreqOscillatorField = ((EuclideanSpace.equiv (Fin 4)
      ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i : Fin 4 ↦
        match i.1 with
        | 0 => -eucProj2 4 1
        | 1 => eucProj2 4 0
        | 2 => (-2 : ℝ) • eucProj2 4 3
        | _ => (2 : ℝ) • eucProj2 4 2)).comp (ContinuousLinearMap.snd ℝ ℝ (Euc 4)) by
    ext ⟨_, x⟩ i; fin_cases i <;> simp [eucProj2, PiLp.proj_apply, twoFreqOscillatorField_apply]]
  exact (ContinuousLinearMap.contDiff _).contDiffAt

private lemma twoFreqOscillator_inv_fderiv (x : Euc 4) :
    HasFDerivAt twoFreqOscillatorInv
      (((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] Euc 2).comp
        (ContinuousLinearMap.pi fun r : Fin 2 ↦
          if r = 0 then x 0 • eucProj2 4 0 + x 1 • eucProj2 4 1
          else x 2 • eucProj2 4 2 + x 3 • eucProj2 4 3)) x := by
  have hq : ∀ a b : Fin 4, HasFDerivAt (fun y : Euc 4 ↦ (1 / 2 : ℝ) * (y a ^ 2 + y b ^ 2))
      (x a • eucProj2 4 a + x b • eucProj2 4 b) x := fun a b ↦ by
    have hsq : ∀ c : Fin 4,
        HasFDerivAt (fun y : Euc 4 ↦ y c ^ 2) ((2 * x c) • eucProj2 4 c) x := fun c ↦ by
      simpa [eucProj2, PiLp.proj_apply] using (eucProj2 4 c).hasFDerivAt (x := x) |>.pow 2
    convert ((hsq a).add (hsq b)).const_mul (1 / 2 : ℝ) using 1
    ext v; simp [eucProj2, PiLp.proj_apply]; ring
  have heq : (fun y : Euc 4 ↦ ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] Euc 2)
      fun r : Fin 2 ↦ if r = 0 then (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2)
        else (1 / 2 : ℝ) * (y 2 ^ 2 + y 3 ^ 2)) = twoFreqOscillatorInv := by
    funext y; ext r; fin_cases r <;> simp [twoFreqOscillatorInv_apply]
  rw [← heq]
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] Euc 2).hasFDerivAt.comp x <|
    hasFDerivAt_pi.mpr fun r ↦ by fin_cases r <;> [simpa using hq 0 1; simpa using hq 2 3]

private lemma twoFreqOscillator_inv_fderiv_apply (x v : Euc 4) :
    fderiv ℝ twoFreqOscillatorInv x v 0 = x 0 * v 0 + x 1 * v 1 ∧
    fderiv ℝ twoFreqOscillatorInv x v 1 = x 2 * v 2 + x 3 * v 3 := by
  rw [(twoFreqOscillator_inv_fderiv x).fderiv]
  simp [eucProj2, PiLp.proj_apply]

private lemma twoFreqOscillator_inv_contDiff : ContDiff ℝ ⊤ twoFreqOscillatorInv := by
  have heq : twoFreqOscillatorInv = fun y : Euc 4 ↦
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] Euc 2) fun r : Fin 2 ↦
        if r = 0 then (1 / 2 : ℝ) * (eucProj2 4 0 y ^ 2 + eucProj2 4 1 y ^ 2)
        else (1 / 2 : ℝ) * (eucProj2 4 2 y ^ 2 + eucProj2 4 3 y ^ 2) := by
    funext y; ext r; fin_cases r <;> simp [twoFreqOscillatorInv_apply, eucProj2, PiLp.proj_apply]
  rw [heq]
  refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] Euc 2).contDiff.comp
    (contDiff_pi.mpr fun r ↦ ?_)
  fin_cases r
  · simpa using contDiff_const.mul (((eucProj2 4 0).contDiff.pow 2).add
      ((eucProj2 4 1).contDiff.pow 2))
  · simpa using contDiff_const.mul (((eucProj2 4 2).contDiff.pow 2).add
      ((eucProj2 4 3).contDiff.pow 2))

/-- Perturbed 2-direction family for the two-frequency harmonic oscillator: baseline RK4 increment
`d₀(Δt)` and `d₁(Δt) = d₀(Δt) + Δt • e₂`, breaking the rank-1 collapse (`det B = 1 / 2 ≠ 0`)
while retaining `Δt • d_i(Δt) = Δt • u'(0 + Δt) + O(Δt²)`. -/
noncomputable def twoFreqOscillatorPerturbedDir (u₀ : Euc 4) (Δt : ℝ) : Fin 2 → Euc 4 :=
  let Y := rk4Tableau.explicitStagesNonauto twoFreqOscillatorField 0 Δt u₀
  let d₀ : Euc 4 := ∑ j : Fin 4, rk4Tableau.weights j •
    twoFreqOscillatorField (0 + Δt * rk4Tableau.nodes j) (Y j)
  ![d₀, d₀ + Δt • WithLp.toLp 2 ![0, 0, 1, 0]]

/-- Zero-th search direction of `twoFreqOscillatorPerturbedDir`. -/
@[simp, grind =] lemma twoFreqOscillatorPerturbedDir_zero (u₀ : Euc 4) (Δt : ℝ) :
    twoFreqOscillatorPerturbedDir u₀ Δt 0 = ∑ j : Fin 4, rk4Tableau.weights j •
      twoFreqOscillatorField (0 + Δt * rk4Tableau.nodes j)
        (rk4Tableau.explicitStagesNonauto twoFreqOscillatorField 0 Δt u₀ j) := by
  unfold twoFreqOscillatorPerturbedDir; rfl

/-- First search direction of `twoFreqOscillatorPerturbedDir`. -/
@[simp, grind =] lemma twoFreqOscillatorPerturbedDir_one (u₀ : Euc 4) (Δt : ℝ) :
    twoFreqOscillatorPerturbedDir u₀ Δt 1 =
      twoFreqOscillatorPerturbedDir u₀ Δt 0 + Δt • WithLp.toLp 2 ![0, 0, 1, 0] := by
  unfold twoFreqOscillatorPerturbedDir; rfl

/-- Non-vacuous `ℓ = 2` order-4 witness instantiating `mrrk_existence_conservation_accuracy`: on
the two-frequency harmonic oscillator with baseline RK4 step and `twoFreqOscillatorPerturbedDir`
(`B = !![1 / 2, 1 / 2; 2, 3]`, `det B = 1 / 2 ≠ 0`), there exist `r ∈ (0, 1)`, `δ > 0`, and
locally unique `γ(Δt) = O(Δt³)` achieving exact conservation of both energies, order `3` at `Δt`,
and order `4` at `(1 + Γ(Δt)) * Δt`. -/
theorem twoFreqOscillator_existence_conservation_accuracy :
    let u₀ : Euc 4 := WithLp.toLp 2 ![1, 0, 1, 0]
    let u : ℝ → Euc 4 := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t, Real.cos (2 * t),
      Real.sin (2 * t)]
    let uNext : ℝ → Euc 4 :=
      fun Δt ↦ rk4Tableau.explicitStepNonauto twoFreqOscillatorField 0 Δt u₀
    let d : ℝ → Fin 2 → Euc 4 := twoFreqOscillatorPerturbedDir u₀
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 2, 3]
    IsODEIVP twoFreqOscillatorField 0 u₀ u Set.univ ∧
    IsConservedInvariantOn twoFreqOscillatorInv twoFreqOscillatorField Set.univ ∧
    B.det = 1 / 2 ∧ IsUnit B.det ∧
    ∃ r > 0, ∃ δ > 0, ∃ γ : ℝ → Euc 2, r < 1 ∧ γ 0 = 0 ∧
      (∀ Δt ∈ Set.Ioo 0 δ, γ Δt ∈ closedBall (0 : Euc 2) r ∧
        HasMRRKConservation twoFreqOscillatorInv (uNext Δt) Δt (d Δt) u₀ (WithLp.ofLp (γ Δt)) ∧
        (∀ γ' ∈ closedBall (0 : Euc 2) r,
          HasMRRKConservation twoFreqOscillatorInv (uNext Δt) Δt (d Δt) u₀ (WithLp.ofLp γ') →
            γ' = γ Δt)) ∧
      (∀ i : Fin 2, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 3) ∧
      HasLocalOrderAt
        (fun Δt ↦ mrrkStepUpdate (uNext Δt) Δt (d Δt) (WithLp.ofLp (γ Δt))) u 0 3 ∧
      (fun Δt : ℝ ↦ mrrkStepUpdate (uNext Δt) Δt (d Δt) (WithLp.ofLp (γ Δt)) -
        u (mrrkTotalTime 0 Δt (mrrkTotalGamma (WithLp.ofLp (γ Δt))))) =O[𝓝[≥] 0]
        fun Δt : ℝ ↦ Δt ^ 5 := by
  intro u₀ u uNext d B
  rcases twoFreqOscillator_joint_witness with ⟨hode, hinv, _, _, _, _⟩
  have hu0 : u 0 = u₀ := hode.1
  have hu_sol : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (twoFreqOscillatorField t (u t)) t :=
    Eventually.of_forall fun t ↦ hode.2 t (Set.mem_univ t)
  have hf4 : ContDiffAt ℝ 4 (Function.uncurry twoFreqOscillatorField) (0, u 0) := by
    rw [hu0]; exact twoFreqOscillator_field_contDiff 4 0 u₀
  have hord : HasLocalOrderAt uNext u 0 4 := by
    simpa [uNext, hu0] using
      rk4Tableau_hasOrder_four.explicitStepNonauto rk4Tableau_isExplicit hf4 hu_sol
  have hu2 : ContDiffAt ℝ 2 u 0 :=
    (contDiffAt_solution_of_hasDerivAt 4 hf4 hu_sol).of_le (by norm_num)
  let T4 : EmbeddedButcherSet 4 1 :=
    ⟨rk4Tableau.matrix, fun _ ↦ rk4Tableau.weights, rk4Tableau.nodes⟩
  have hi0 : (fun Δt : ℝ ↦ Δt • d Δt 0 - Δt • deriv u (0 + Δt)) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ 2 := by
    have h0_1 : HasLocalOrderAt (fun Δt ↦ (T4.toButcherTableau 0).stageOutNonauto
        twoFreqOscillatorField 0 Δt (u 0)
        (rk4Tableau.explicitStagesNonauto twoFreqOscillatorField 0 Δt u₀)) u 0 1 := by
      simpa [T4, hu0, uNext, explicitStepNonauto_apply, stageOutNonauto_apply] using
        hord.mono (by norm_num : 1 ≤ 4)
    simpa [T4, d] using mrrkDirection_smul_sub_deriv_eq_bigO T4 0 hu2 h0_1
  have hi : ∀ i : Fin 2, (fun Δt : ℝ ↦ Δt • d Δt i - Δt • deriv u (0 + Δt)) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ 2 := fun i ↦ by
    fin_cases i
    · exact hi0
    · change (fun Δt : ℝ ↦ Δt • d Δt 1 - Δt • deriv u (0 + Δt)) =O[𝓝[≥] 0]
          fun Δt : ℝ ↦ Δt ^ 2
      let e₂ : Euc 4 := WithLp.toLp 2 ![0, 0, 1, 0]
      have he2 : (fun Δt : ℝ ↦ (Δt ^ 2) • e₂) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2 := by
        refine Asymptotics.isBigO_iff.mpr ⟨‖e₂‖, Eventually.of_forall fun Δt ↦ ?_⟩
        simp only [norm_smul, Real.norm_eq_abs, abs_pow, sq_abs]
        exact (mul_comm _ _).le
      refine (hi0.add he2).congr' (Eventually.of_forall fun Δt ↦ ?_) EventuallyEq.rfl
      simp only [d, twoFreqOscillatorPerturbedDir_one, e₂, smul_add, smul_smul, ← pow_two]
      abel
  have hb1 := fun Δt ↦ rk4_osc_estimates (f := twoFreqOscillatorField) (u₀ := u₀) (a := 0)
    (b := 1) 1 16 (by simp [u₀]) (by simp [u₀]) (fun _ x ↦ by simp [twoFreqOscillatorField_apply])
    (fun _ x ↦ by simp [twoFreqOscillatorField_apply]) zero_le_one (by norm_num) (by norm_num) Δt
  have hb2 := fun Δt ↦ rk4_osc_estimates (f := twoFreqOscillatorField) (u₀ := u₀) (a := 2)
    (b := 3) 2 16 (by simp [u₀]) (by simp [u₀]) (fun _ x ↦ by simp [twoFreqOscillatorField_apply])
    (fun _ x ↦ by simp [twoFreqOscillatorField_apply]) (by norm_num) le_rfl (by norm_num) Δt
  have hB_det : B.det = 1 / 2 := by rw [Matrix.det_fin_two_of]; norm_num
  have hB_unit : IsUnit B.det := by rw [hB_det]; exact (by norm_num : (1 / 2 : ℝ) ≠ 0).isUnit
  have hB : ∀ r j : Fin 2,
      (fun Δt : ℝ ↦ mrrkGradDirMatrix (fderiv ℝ twoFreqOscillatorInv (uNext Δt)) (d Δt) r j -
        Δt * B r j) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2 := fun r j ↦ by
    refine Asymptotics.isBigO_iff.mpr ⟨19, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) zero_lt_one)] with Δt hΔt'
    have hΔt : |Δt| < 1 := by simpa [Real.dist_eq] using hΔt'
    have ⟨_, _, _, _, h51⟩ := hb1 Δt
    have ⟨_, _, hx2, _, h52⟩ := hb2 Δt
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    fin_cases r <;> fin_cases j <;> dsimp only <;> rw [mrrkGradDirMatrix_apply]
    · change |fderiv ℝ twoFreqOscillatorInv (uNext Δt) (d Δt 0) 0 - Δt * (1 / 2)| ≤
          19 * |Δt| ^ 2
      rw [(twoFreqOscillator_inv_fderiv_apply _ _).1]
      have h00 : |uNext Δt 0 * d Δt 0 0 + uNext Δt 1 * d Δt 0 1 - Δt * (1 / 2)| ≤ 16 * |Δt| ^ 2 :=
        by simpa [uNext, d] using (h51 hΔt).2.2
      linarith [sq_nonneg |Δt|]
    · change |fderiv ℝ twoFreqOscillatorInv (uNext Δt) (d Δt 1) 0 - Δt * (1 / 2)| ≤
          19 * |Δt| ^ 2
      rw [(twoFreqOscillator_inv_fderiv_apply _ _).1]
      have h00 : |uNext Δt 0 * d Δt 0 0 + uNext Δt 1 * d Δt 0 1 - Δt * (1 / 2)| ≤ 16 * |Δt| ^ 2 :=
        by simpa [uNext, d] using (h51 hΔt).2.2
      have hd0 : d Δt 1 0 = d Δt 0 0 := by simp [d]
      have hd1 : d Δt 1 1 = d Δt 0 1 := by simp [d]
      rw [hd0, hd1]; linarith [sq_nonneg |Δt|]
    · change |fderiv ℝ twoFreqOscillatorInv (uNext Δt) (d Δt 0) 1 - Δt * 2| ≤ 19 * |Δt| ^ 2
      rw [(twoFreqOscillator_inv_fderiv_apply _ _).2]
      have h10 : |uNext Δt 2 * d Δt 0 2 + uNext Δt 3 * d Δt 0 3 - Δt * 2| ≤ 16 * |Δt| ^ 2 := by
        simpa [uNext, d, show (2 : ℝ) ^ 2 / 2 = 2 by norm_num] using (h52 hΔt).2.2
      linarith [sq_nonneg |Δt|]
    · change |fderiv ℝ twoFreqOscillatorInv (uNext Δt) (d Δt 1) 1 - Δt * 3| ≤ 19 * |Δt| ^ 2
      rw [(twoFreqOscillator_inv_fderiv_apply _ _).2]
      have h10 : |uNext Δt 2 * d Δt 0 2 + uNext Δt 3 * d Δt 0 3 - Δt * 2| ≤ 16 * |Δt| ^ 2 := by
        simpa [uNext, d, show (2 : ℝ) ^ 2 / 2 = 2 by norm_num] using (h52 hΔt).2.2
      have hd2 : d Δt 1 2 = d Δt 0 2 + Δt := by simp [d]
      have hd3 : d Δt 1 3 = d Δt 0 3 := by simp [d]
      rw [hd2, hd3]
      have hsplit : uNext Δt 2 * (d Δt 0 2 + Δt) + uNext Δt 3 * d Δt 0 3 - Δt * 3 =
          (uNext Δt 2 * d Δt 0 2 + uNext Δt 3 * d Δt 0 3 - Δt * 2) +
            Δt ^ 2 * (-2 * Δt + 2 / 3 * Δt ^ 3) := by
        have hx2' : uNext Δt 2 = 1 - 2 * Δt ^ 2 + 2 / 3 * Δt ^ 4 := by
          calc (rk4Tableau.explicitStepNonauto twoFreqOscillatorField 0 Δt u₀).ofLp 2
              = 1 - (2 * Δt) ^ 2 / 2 + (2 * Δt) ^ 4 / 24 := hx2
            _ = 1 - 2 * Δt ^ 2 + 2 / 3 * Δt ^ 4 := by ring
        rw [show uNext Δt 2 * (d Δt 0 2 + Δt) + uNext Δt 3 * d Δt 0 3 - Δt * 3 =
            (uNext Δt 2 * d Δt 0 2 + uNext Δt 3 * d Δt 0 3 - Δt * 2) +
              (uNext Δt 2 - 1) * Δt by ring, hx2']
        ring
      have hp3 : |Δt| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg Δt) hΔt.le
      have hpert : |Δt ^ 2 * (-2 * Δt + 2 / 3 * Δt ^ 3)| ≤ 3 * |Δt| ^ 2 := by
        rw [abs_mul, abs_pow]
        have hlin : |-2 * Δt + 2 / 3 * Δt ^ 3| ≤ 3 := calc
          |-2 * Δt + 2 / 3 * Δt ^ 3| ≤ |-2 * Δt| + |2 / 3 * Δt ^ 3| := abs_add_le _ _
          _ = 2 * |Δt| + 2 / 3 * |Δt| ^ 3 := by
              simp [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
          _ ≤ 2 * 1 + 2 / 3 * 1 := by gcongr
          _ ≤ 3 := by norm_num
        calc |Δt| ^ 2 * |-2 * Δt + 2 / 3 * Δt ^ 3| ≤ |Δt| ^ 2 * 3 := by gcongr
          _ = 3 * |Δt| ^ 2 := mul_comm _ _
      rw [hsplit]
      exact (abs_add_le _ _).trans (by linarith)
  rcases mrrk_existence_conservation_accuracy (by norm_num : 2 ≤ 4) hord hu2
      (twoFreqOscillator_inv_contDiff.contDiffAt.of_le (by simp)) hinv
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) hu_sol hi B hB_unit hB with
    ⟨r, hr, δ, hδ, γ, hr1, hγ0, hstep, hγO, hacc1, hacc2⟩
  refine ⟨hode, hinv, hB_det, hB_unit, r, hr, δ, hδ, γ, hr1, hγ0, ?_, hγO, hacc1, hacc2⟩
  simpa [hu0] using hstep

end AccuracyWitnesses

end Papers.arxiv_2302_05235
