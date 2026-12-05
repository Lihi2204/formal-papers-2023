module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johan Ulander, "Boundary-preserving Lamperti-splitting schemes for some stochastic differential
equations", arXiv:2308.04075 (v2), https://arxiv.org/abs/2308.04075. Original paper copyright
(c) 2023 Johan Ulander, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import TauCeti.Analysis.ODE.GlobalSolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Deterministic ODE Integrators, Discrete Grönwall, and Benchmark Lamperti Formulas

Deterministic ODE flow bounds, the local order-2 ODE integrator assumption
with explicit Euler verification, a cumulative-sum discrete Grönwall inequality, and the exact
Lamperti transforms, transformed drift identities, closed-form ODE flows, and one-step update
formulas for the three benchmark SDEs (SIS, Nagumo, and Allen–Cahn) from Johan Ulander,
*Boundary-preserving Lamperti-splitting schemes for some stochastic differential equations*
(`arXiv:2308.04075v2`).

## Main declarations

* **Autonomous ODE flow estimates**: `abs_globalSolution_sub_init_le`,
  `abs_integral_comp_globalSolution_sub_le`, `continuous_globalSolution_init`.
* **Local order-2 ODE integrator**: `IsLocalOrderTwoIntegrator`, `isLocalOrderTwoIntegrator_def`,
  `isLocalOrderTwoIntegrator_iff`, `isLocalOrderTwoIntegrator_exact`, `eulerStep`,
  `continuous_eulerStep`, `isLocalOrderTwoIntegrator_euler`.
* **Cumulative discrete Grönwall lemma**: `le_mul_exp_of_le_add_sum`,
  `le_mul_exp_max_of_le_add_sum`.
* **SIS SDE benchmark**: `sisPhi`, `sisPhiInv`, `sisODE`, `sisPhiInv_mem_Ioo`,
  `sisPhi_sisPhiInv`, `sisPhiInv_sisPhi`, `sisDrift_identity`, `sisODE_init`,
  `hasDerivAt_sisODE`, `sisPhiInv_oneStep_eq`.
* **Nagumo SDE benchmark**: `nagumoPhi`, `nagumoPhiInv`, `nagumoODE`, `nagumoPhiInv_mem_Ioo`,
  `nagumoPhi_nagumoPhiInv`, `nagumoPhiInv_nagumoPhi`, `nagumoDrift_identity`, `nagumoODE_init`,
  `hasDerivAt_nagumoODE`, `nagumoPhiInv_oneStep_eq`.
* **Allen–Cahn SDE benchmark**: `allenCahnPhi`, `allenCahnPhiInv`, `allenCahnODE`, `allenCahnV`,
  `allenCahnPhiInv_mem_Ioo`, `allenCahnPhi_allenCahnPhiInv`, `allenCahnPhiInv_allenCahnPhi`,
  `allenCahnDrift_identity`, `allenCahnODE_init`, `hasDerivAt_allenCahnODE`,
  `allenCahnPhiInv_oneStep_eq`.

## Source correspondence

* `\label{ass:localInt}` and remarks (§4, lines 430–446): `IsLocalOrderTwoIntegrator`,
  `isLocalOrderTwoIntegrator_exact`, `eulerStep`, `isLocalOrderTwoIntegrator_euler`.
* Discrete Grönwall step (§3.2, line 400; §4.2, lines 530, 642): `le_mul_exp_of_le_add_sum`,
  `le_mul_exp_max_of_le_add_sum`.
* `\label{sec:app-SIS}`, `\label{eq:SISy}` (§5, Appendix B.1, lines 727–737, 916–949):
  `sisPhi`, `sisPhiInv`, `sisODE`, `sisDrift_identity`, `sisODE_init`, `hasDerivAt_sisODE`,
  `sisPhiInv_oneStep_eq`.
* `\label{sec:app-NAG}`, `\label{eq:Nany}` (§5, Appendix B.2, lines 775–784, 952–983):
  `nagumoPhi`, `nagumoPhiInv`, `nagumoODE`, `nagumoDrift_identity`, `nagumoODE_init`,
  `hasDerivAt_nagumoODE`, `nagumoPhiInv_oneStep_eq`.
* `\label{sec:app-AC}`, `\label{eq:ACy}` (§5, Appendix B.3, lines 821–831, 986–1027):
  `allenCahnPhi`, `allenCahnPhiInv`, `allenCahnODE`, `allenCahnV`, `allenCahnDrift_identity`,
  `allenCahnODE_init`, `hasDerivAt_allenCahnODE`, `allenCahnPhiInv_oneStep_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace Papers.arxiv_2308_04075

/-! ### 1. Autonomous ODE Flow Estimates -/

/-- Displacement bound for a globally bounded Lipschitz autonomous ODE: if `H` is `L`-Lipschitz
and `|H y| ≤ B` everywhere, then for `t ≥ 0` the global solution starting at `y₀` satisfies
`|y(t) - y₀| ≤ B * t`. -/
theorem abs_globalSolution_sub_init_le {H : ℝ → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L H)
    {B : ℝ} (hB : ∀ y, |H y| ≤ B) (y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |ODE.globalSolution H hLip y₀ t - y₀| ≤ B * t := by
  have hint_eq : ODE.globalSolution H hLip y₀ t - y₀ =
      ∫ s in (0 : ℝ)..t, H (ODE.globalSolution H hLip y₀ s) := by
    rw [ODE.globalSolution_eq_integral H hLip y₀ t, add_sub_cancel_left]
  have hcont : Continuous fun s ↦ H (ODE.globalSolution H hLip y₀ s) :=
    hLip.continuous.comp (ODE.continuous_globalSolution_apply H hLip y₀)
  rw [hint_eq]
  calc |∫ s in (0 : ℝ)..t, H (ODE.globalSolution H hLip y₀ s)|
      ≤ ∫ s in (0 : ℝ)..t, |H (ODE.globalSolution H hLip y₀ s)| :=
        intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ _ in (0 : ℝ)..t, B :=
        intervalIntegral.integral_mono_on ht (hcont.abs.intervalIntegrable 0 t)
          intervalIntegrable_const fun s _ ↦ hB _
    _ = B * t := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]

private theorem abs_integral_comp_globalSolution_sub_le_half {H : ℝ → ℝ} {L : ℝ≥0}
    (hLip : LipschitzWith L H) {B : ℝ} (hB : ∀ y, |H y| ≤ B) (y₀ : ℝ)
    {dt : ℝ} (hdt : 0 ≤ dt) :
    |∫ s in (0 : ℝ)..dt, (H (ODE.globalSolution H hLip y₀ s) - H y₀)| ≤
      (L : ℝ) * B / 2 * dt ^ 2 := by
  have hcont_sol : Continuous fun s ↦ ODE.globalSolution H hLip y₀ s :=
    ODE.continuous_globalSolution_apply H hLip y₀
  have hcont_diff : Continuous fun s ↦ H (ODE.globalSolution H hLip y₀ s) - H y₀ :=
    (hLip.continuous.comp hcont_sol).sub continuous_const
  calc |∫ s in (0 : ℝ)..dt, (H (ODE.globalSolution H hLip y₀ s) - H y₀)|
      ≤ ∫ s in (0 : ℝ)..dt, |H (ODE.globalSolution H hLip y₀ s) - H y₀| :=
        intervalIntegral.abs_integral_le_integral_abs hdt
    _ ≤ ∫ s in (0 : ℝ)..dt, ((L : ℝ) * B) * s := by
        refine intervalIntegral.integral_mono_on hdt (hcont_diff.abs.intervalIntegrable 0 dt)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 dt) fun s hs ↦ ?_
        have hLip_s : |H (ODE.globalSolution H hLip y₀ s) - H y₀| ≤
            (L : ℝ) * |ODE.globalSolution H hLip y₀ s - y₀| := by
          simpa [Real.dist_eq] using hLip.dist_le_mul (ODE.globalSolution H hLip y₀ s) y₀
        calc |H (ODE.globalSolution H hLip y₀ s) - H y₀|
            ≤ (L : ℝ) * |ODE.globalSolution H hLip y₀ s - y₀| := hLip_s
          _ ≤ (L : ℝ) * (B * s) :=
              mul_le_mul_of_nonneg_left
                (abs_globalSolution_sub_init_le hLip hB y₀ hs.1) L.coe_nonneg
          _ = ((L : ℝ) * B) * s := by ring
    _ = (L : ℝ) * B / 2 * dt ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring

/-- Integral increment bound along the autonomous ODE flow: if `H` is `L`-Lipschitz and
`|H y| ≤ B` everywhere, then for `dt ≥ 0`,
`|∫ s in 0..dt, (H (y(s)) - H y₀)| ≤ L * B * dt ^ 2`. -/
theorem abs_integral_comp_globalSolution_sub_le {H : ℝ → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L H)
    {B : ℝ} (hB : ∀ y, |H y| ≤ B) (y₀ : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) :
    |∫ s in (0 : ℝ)..dt, (H (ODE.globalSolution H hLip y₀ s) - H y₀)| ≤ (L : ℝ) * B * dt ^ 2 := by
  have hB0 : 0 ≤ B := (abs_nonneg (H y₀)).trans (hB y₀)
  have hhalf := abs_integral_comp_globalSolution_sub_le_half hLip hB y₀ hdt
  have hle : (L : ℝ) * B / 2 * dt ^ 2 ≤ (L : ℝ) * B * dt ^ 2 := by
    have hLB : 0 ≤ (L : ℝ) * B := mul_nonneg L.coe_nonneg hB0
    linarith [mul_nonneg hLB (sq_nonneg dt)]
  exact hhalf.trans hle

/-- Continuity of the autonomous ODE flow map in its initial value at any fixed time `t`,
following directly from the exponential Lipschitz bound `ODE.dist_globalSolution_le`. -/
theorem continuous_globalSolution_init (H : ℝ → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L H) (t : ℝ) :
    Continuous (fun y₀ ↦ ODE.globalSolution H hLip y₀ t) := by
  let C : ℝ≥0 := ⟨Real.exp ((L : ℝ) * |t|), (Real.exp_pos _).le⟩
  have hLipInit : LipschitzWith C (fun y₀ ↦ ODE.globalSolution H hLip y₀ t) :=
    LipschitzWith.of_dist_le_mul fun x y ↦
      (ODE.dist_globalSolution_le H hLip x y t).trans_eq (mul_comm _ _)
  exact hLipInit.continuous

/-! ### 2. Local Order-2 ODE Integrator -/

/-- A one-step ODE integrator `step y₀ dt t` has local error of order `dt ^ 2` with constant
`K > 0` for the autonomous ODE `y' = H(y)` when `|step y₀ dt t - y(t)| ≤ K * √(1 + y₀ ^ 2) * dt ^ 2`
for all `y₀ : ℝ`, `dt ≥ 0`, and `t ∈ [0, dt]`. -/
def IsLocalOrderTwoIntegrator (H : ℝ → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L H)
    (K : ℝ) (step : ℝ → ℝ → ℝ → ℝ) : Prop :=
  0 < K ∧
  ∀ (y₀ dt : ℝ), 0 ≤ dt →
    ∀ t ∈ Set.Icc 0 dt,
      |step y₀ dt t - ODE.globalSolution H hLip y₀ t| ≤ K * Real.sqrt (1 + y₀ ^ 2) * dt ^ 2

/-- Functional definitional unfolding of `IsLocalOrderTwoIntegrator`. -/
theorem isLocalOrderTwoIntegrator_def (H : ℝ → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L H) (K : ℝ) :
    IsLocalOrderTwoIntegrator H hLip K = fun step ↦
      0 < K ∧
      ∀ (y₀ dt : ℝ), 0 ≤ dt →
        ∀ t ∈ Set.Icc 0 dt,
          |step y₀ dt t - ODE.globalSolution H hLip y₀ t| ≤
            K * Real.sqrt (1 + y₀ ^ 2) * dt ^ 2 := rfl

/-- Characterization of `IsLocalOrderTwoIntegrator`. -/
@[simp, grind =]
theorem isLocalOrderTwoIntegrator_iff (H : ℝ → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L H)
    (K : ℝ) (step : ℝ → ℝ → ℝ → ℝ) :
    IsLocalOrderTwoIntegrator H hLip K step ↔
      0 < K ∧
      ∀ (y₀ dt : ℝ), 0 ≤ dt →
        ∀ t ∈ Set.Icc 0 dt,
          |step y₀ dt t - ODE.globalSolution H hLip y₀ t| ≤ K * Real.sqrt (1 + y₀ ^ 2) * dt ^ 2 :=
  Iff.rfl

/-- The exact autonomous ODE flow satisfies `IsLocalOrderTwoIntegrator` for every `K > 0`. -/
theorem isLocalOrderTwoIntegrator_exact (H : ℝ → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L H)
    {K : ℝ} (hK : 0 < K) :
    IsLocalOrderTwoIntegrator H hLip K (fun y₀ _dt t ↦ ODE.globalSolution H hLip y₀ t) := by
  refine ⟨hK, fun y₀ dt _ t _ ↦ ?_⟩
  rw [sub_self, abs_zero]
  positivity

/-- The explicit Euler step `y₀ + t * H y₀` for `y' = H(y)`. -/
def eulerStep (H : ℝ → ℝ) (y₀ _dt t : ℝ) : ℝ := y₀ + t * H y₀

/-- Functional definitional unfolding of `eulerStep`. -/
theorem eulerStep_def (H : ℝ → ℝ) : eulerStep H = fun y₀ _dt t ↦ y₀ + t * H y₀ := rfl

/-- Evaluation of `eulerStep`. -/
@[simp, grind =]
theorem eulerStep_apply (H : ℝ → ℝ) (y₀ dt t : ℝ) : eulerStep H y₀ dt t = y₀ + t * H y₀ := rfl

/-- Continuity of the explicit Euler step in the initial state `y₀` when `H` is continuous. -/
theorem continuous_eulerStep {H : ℝ → ℝ} (hH : Continuous H) (dt t : ℝ) :
    Continuous (fun y₀ ↦ eulerStep H y₀ dt t) := by
  simp only [eulerStep_apply]
  fun_prop

/-- The explicit Euler scheme satisfies `IsLocalOrderTwoIntegrator` with any constant `K > 0`
satisfying `L * B / 2 ≤ K`, where `L` is a Lipschitz constant of `H` and `B` is a uniform bound
on `|H|`. -/
theorem isLocalOrderTwoIntegrator_euler {H : ℝ → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L H)
    {B K : ℝ} (hB : ∀ y, |H y| ≤ B) (hK_pos : 0 < K) (hK : (L : ℝ) * B / 2 ≤ K) :
    IsLocalOrderTwoIntegrator H hLip K (eulerStep H) := by
  refine ⟨hK_pos, fun y₀ dt hdt t ht ↦ ?_⟩
  have hsol : ODE.globalSolution H hLip y₀ t =
      y₀ + ∫ s in (0 : ℝ)..t, H (ODE.globalSolution H hLip y₀ s) :=
    ODE.globalSolution_eq_integral H hLip y₀ t
  have hsub : eulerStep H y₀ dt t - ODE.globalSolution H hLip y₀ t =
      -(∫ s in (0 : ℝ)..t, (H (ODE.globalSolution H hLip y₀ s) - H y₀)) := by
    have hconst : t * H y₀ = ∫ _ in (0 : ℝ)..t, H y₀ := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    have hcont : Continuous fun s ↦ H (ODE.globalSolution H hLip y₀ s) :=
      hLip.continuous.comp (ODE.continuous_globalSolution_apply H hLip y₀)
    rw [eulerStep_apply, hsol, hconst]
    have hint :
        (∫ s in (0 : ℝ)..t, H (ODE.globalSolution H hLip y₀ s)) - ∫ _ in (0 : ℝ)..t, H y₀ =
          ∫ s in (0 : ℝ)..t, (H (ODE.globalSolution H hLip y₀ s) - H y₀) :=
      (intervalIntegral.integral_sub (hcont.intervalIntegrable 0 t)
        intervalIntegrable_const).symm
    linarith
  have hhalf := abs_integral_comp_globalSolution_sub_le_half hLip hB y₀ ht.1
  have ht_sq : t ^ 2 ≤ dt ^ 2 := by nlinarith [ht.1, ht.2]
  have hsqrt : 1 ≤ Real.sqrt (1 + y₀ ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [sq_nonneg y₀]
  rw [hsub, abs_neg]
  calc |∫ s in (0 : ℝ)..t, (H (ODE.globalSolution H hLip y₀ s) - H y₀)|
      ≤ (L : ℝ) * B / 2 * t ^ 2 := hhalf
    _ ≤ K * t ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg t)
    _ ≤ K * dt ^ 2 := mul_le_mul_of_nonneg_left ht_sq hK_pos.le
    _ = K * 1 * dt ^ 2 := by ring
    _ ≤ K * Real.sqrt (1 + y₀ ^ 2) * dt ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hK_pos.le) (sq_nonneg dt)

/-! ### 3. Cumulative-Sum Discrete Grönwall Lemma -/

/-- Discrete Grönwall inequality for cumulative sums: if `0 ≤ A`, `0 ≤ C`, and
`u m ≤ A + C * ∑ k ∈ Finset.range m, u k` for all `m ≤ M`, then
`u m ≤ A * Real.exp (C * m)` for all `m ≤ M`. -/
theorem le_mul_exp_of_le_add_sum {u : ℕ → ℝ} {A C : ℝ} {M : ℕ}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hu : ∀ m ≤ M, u m ≤ A + C * ∑ k ∈ Finset.range m, u k) :
    ∀ m ≤ M, u m ≤ A * Real.exp (C * (m : ℝ)) := by
  let S : ℕ → ℝ := fun m ↦ A + C * ∑ k ∈ Finset.range m, u k
  have hS : ∀ m ≤ M, S m ≤ A * Real.exp (C * (m : ℝ)) := by
    intro m hm
    induction m with
    | zero => simp [S]
    | succ m ih =>
      have hm_le : m ≤ M := Nat.le_of_succ_le hm
      have hSm_bound : S m ≤ A * Real.exp (C * (m : ℝ)) := ih hm_le
      have hstep : S (m + 1) ≤ (1 + C) * S m := by
        have hum : u m ≤ S m := hu m hm_le
        calc S (m + 1)
            = S m + C * u m := by simp only [S, Finset.sum_range_succ, mul_add]; ring
          _ ≤ S m + C * S m := add_le_add_right (mul_le_mul_of_nonneg_left hum hC) (S m)
          _ = (1 + C) * S m := by ring
      rcases le_total 0 (S m) with hSm_nn | hSm_np
      · calc S (m + 1)
            ≤ (1 + C) * S m := hstep
          _ ≤ Real.exp C * S m :=
              mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C]) hSm_nn
          _ ≤ Real.exp C * (A * Real.exp (C * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hSm_bound (Real.exp_pos C).le
          _ = A * Real.exp (C * ((m + 1 : ℕ) : ℝ)) := by
              push_cast; rw [mul_add, mul_one, Real.exp_add]; ring
      · have h1C : 0 ≤ 1 + C := by linarith
        exact (hstep.trans (mul_nonpos_of_nonneg_of_nonpos h1C hSm_np)).trans
          (mul_nonneg hA (Real.exp_pos _).le)
  intro m hm
  exact (hu m hm).trans (hS m hm)

/-- Uniform horizon form of `le_mul_exp_of_le_add_sum`: under the same hypotheses,
`u m ≤ A * Real.exp (C * M)` for all `m ≤ M`. -/
theorem le_mul_exp_max_of_le_add_sum {u : ℕ → ℝ} {A C : ℝ} {M : ℕ}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hu : ∀ m ≤ M, u m ≤ A + C * ∑ k ∈ Finset.range m, u k) :
    ∀ m ≤ M, u m ≤ A * Real.exp (C * (M : ℝ)) := by
  intro m hm
  refine (le_mul_exp_of_le_add_sum hA hC hu m hm).trans ?_
  have hle : C * (m : ℝ) ≤ C * (M : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hC
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hA

/-! ### 4. Benchmark Lamperti Transforms & ODEs: SIS and Nagumo Shared Logit Core -/

/-- The Lamperti transform `Φ` for the SIS SDE on `(0, 1)` anchored at `w₀ ∈ (0, 1)`. -/
noncomputable def sisPhi (w₀ x : ℝ) : ℝ :=
  Real.log x - Real.log (1 - x) - Real.log w₀ + Real.log (1 - w₀)

/-- Definitional unfolding of `sisPhi`. -/
theorem sisPhi_def (w₀ : ℝ) :
    sisPhi w₀ = fun x ↦ Real.log x - Real.log (1 - x) - Real.log w₀ + Real.log (1 - w₀) := rfl

/-- Evaluation of `sisPhi`. -/
theorem sisPhi_apply (w₀ x : ℝ) :
    sisPhi w₀ x = Real.log x - Real.log (1 - x) - Real.log w₀ + Real.log (1 - w₀) := rfl

/-- The inverse Lamperti transform `Φ⁻¹` for the SIS SDE anchored at `w₀ ∈ (0, 1)`. -/
noncomputable def sisPhiInv (w₀ y : ℝ) : ℝ :=
  w₀ * Real.exp y / (w₀ * Real.exp y + (1 - w₀))

/-- Definitional unfolding of `sisPhiInv`. -/
theorem sisPhiInv_def (w₀ : ℝ) :
    sisPhiInv w₀ = fun y ↦ w₀ * Real.exp y / (w₀ * Real.exp y + (1 - w₀)) := rfl

/-- Evaluation of `sisPhiInv`. -/
theorem sisPhiInv_apply (w₀ y : ℝ) :
    sisPhiInv w₀ y = w₀ * Real.exp y / (w₀ * Real.exp y + (1 - w₀)) := rfl

/-- The SIS inverse Lamperti transform maps all of `ℝ` into `(0, 1)` when `w₀ ∈ (0, 1)`. -/
theorem sisPhiInv_mem_Ioo {w₀ : ℝ} (hw₀ : w₀ ∈ Set.Ioo 0 1) (y : ℝ) :
    sisPhiInv w₀ y ∈ Set.Ioo 0 1 := by
  have h1 : 0 < w₀ * Real.exp y := mul_pos hw₀.1 (Real.exp_pos y)
  have h2 : 0 < 1 - w₀ := sub_pos.mpr hw₀.2
  rw [sisPhiInv_apply, Set.mem_Ioo]
  refine ⟨div_pos h1 (add_pos h1 h2), ?_⟩
  rw [div_lt_one (add_pos h1 h2)]
  linarith

/-- Right-inverse identity for the SIS Lamperti transform on `(0, 1)`. -/
theorem sisPhi_sisPhiInv {w₀ : ℝ} (hw₀ : w₀ ∈ Set.Ioo 0 1) (y : ℝ) :
    sisPhi w₀ (sisPhiInv w₀ y) = y := by
  have hx : sisPhiInv w₀ y ∈ Set.Ioo 0 1 := sisPhiInv_mem_Ioo hw₀ y
  have hx_pos : 0 < sisPhiInv w₀ y := hx.1
  have hx_1sub : 0 < 1 - sisPhiInv w₀ y := sub_pos.mpr hx.2
  have hw0_pos : 0 < w₀ := hw₀.1
  have hw0_1sub : 0 < 1 - w₀ := sub_pos.mpr hw₀.2
  have hden : 0 < w₀ * Real.exp y + (1 - w₀) := add_pos (mul_pos hw0_pos (Real.exp_pos y)) hw0_1sub
  have hratio : sisPhiInv w₀ y / (1 - sisPhiInv w₀ y) = w₀ * Real.exp y / (1 - w₀) := by
    rw [sisPhiInv_apply]
    field_simp [hden.ne', hw0_1sub.ne']
    ring
  rw [sisPhi_apply]
  have hlog : Real.log (sisPhiInv w₀ y) - Real.log (1 - sisPhiInv w₀ y) =
      Real.log (w₀ * Real.exp y / (1 - w₀)) := by
    rw [← Real.log_div hx_pos.ne' hx_1sub.ne', hratio]
  rw [hlog, Real.log_div (mul_pos hw0_pos (Real.exp_pos y)).ne' hw0_1sub.ne',
    Real.log_mul hw0_pos.ne' (Real.exp_pos y).ne', Real.log_exp]
  ring

/-- Left-inverse identity for the SIS Lamperti transform on `(0, 1)`. -/
theorem sisPhiInv_sisPhi {w₀ x : ℝ} (hw₀ : w₀ ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioo 0 1) :
    sisPhiInv w₀ (sisPhi w₀ x) = x := by
  have hx_pos : 0 < x := hx.1
  have hx_1sub : 0 < 1 - x := sub_pos.mpr hx.2
  have hw0_pos : 0 < w₀ := hw₀.1
  have hw0_1sub : 0 < 1 - w₀ := sub_pos.mpr hw₀.2
  have hexp : Real.exp (sisPhi w₀ x) = (x / (1 - x)) * ((1 - w₀) / w₀) := by
    rw [sisPhi_apply, show Real.log x - Real.log (1 - x) - Real.log w₀ + Real.log (1 - w₀) =
      (Real.log x - Real.log (1 - x)) + (Real.log (1 - w₀) - Real.log w₀) by ring,
      Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log hx_pos, Real.exp_log hx_1sub,
      Real.exp_log hw0_1sub, Real.exp_log hw0_pos]
  rw [sisPhiInv_apply, hexp]
  field_simp [hw0_pos.ne', hw0_1sub.ne', hx_1sub.ne']
  ring

private noncomputable def logitODE (w₀ α x_m t_m t : ℝ) : ℝ :=
  Real.lambertW
      ((1 - x_m) * Real.exp ((1 - x_m) / x_m) / (x_m * Real.exp (α * (t - t_m)))) +
    α * (t - t_m) +
    Real.log (x_m / (1 - x_m) * ((1 - w₀) / w₀)) -
    (1 - x_m) / x_m

private theorem logitODE_arg_pos {x_m : ℝ} (hx_m : x_m ∈ Set.Ioo 0 1) (α dt : ℝ) :
    0 < (1 - x_m) * Real.exp ((1 - x_m) / x_m) / (x_m * Real.exp (α * dt)) := by
  have h1 : 0 < 1 - x_m := sub_pos.mpr hx_m.2
  have h2 : 0 < x_m := hx_m.1
  positivity

private theorem logitODE_init {w₀ x_m : ℝ} (hw₀ : w₀ ∈ Set.Ioo 0 1) (hx_m : x_m ∈ Set.Ioo 0 1)
    (α t_m : ℝ) :
    logitODE w₀ α x_m t_m t_m = sisPhi w₀ x_m := by
  have hx_pos : 0 < x_m := hx_m.1
  have hx_1sub : 0 < 1 - x_m := sub_pos.mpr hx_m.2
  have hw0_pos : 0 < w₀ := hw₀.1
  have hw0_1sub : 0 < 1 - w₀ := sub_pos.mpr hw₀.2
  have harg : (1 - x_m) * Real.exp ((1 - x_m) / x_m) / (x_m * Real.exp (α * (t_m - t_m))) =
      ((1 - x_m) / x_m) * Real.exp ((1 - x_m) / x_m) := by
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    ring
  have hW : Real.lambertW (((1 - x_m) / x_m) * Real.exp ((1 - x_m) / x_m)) = (1 - x_m) / x_m :=
    Real.lambertW_mul_exp_self (by linarith [div_pos hx_1sub hx_pos])
  have hlog : Real.log (x_m / (1 - x_m) * ((1 - w₀) / w₀)) =
      Real.log x_m - Real.log (1 - x_m) - Real.log w₀ + Real.log (1 - w₀) := by
    rw [Real.log_mul (div_pos hx_pos hx_1sub).ne' (div_pos hw0_1sub hw0_pos).ne',
      Real.log_div hx_pos.ne' hx_1sub.ne', Real.log_div hw0_1sub.ne' hw0_pos.ne']
    ring
  rw [logitODE, harg, hW, hlog, sisPhi_apply]
  ring

private theorem sisPhiInv_logitODE_add {w₀ x_m : ℝ} (hw₀ : w₀ ∈ Set.Ioo 0 1)
    (hx_m : x_m ∈ Set.Ioo 0 1) (α t_m t Δ : ℝ) :
    sisPhiInv w₀ (logitODE w₀ α x_m t_m t + Δ) =
      Real.exp Δ /
        (Real.exp Δ +
          Real.lambertW
            ((1 - x_m) * Real.exp ((1 - x_m) / x_m) / (x_m * Real.exp (α * (t - t_m))))) := by
  set A : ℝ := (1 - x_m) * Real.exp ((1 - x_m) / x_m) / (x_m * Real.exp (α * (t - t_m)))
  have hA_pos : 0 < A := logitODE_arg_pos hx_m α (t - t_m)
  have hA_ge : -Real.exp (-1) ≤ A := (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hA_pos.le
  have hW_pos : 0 < Real.lambertW A := Real.lambertW_pos hA_pos
  have hexpW : Real.exp (Real.lambertW A) = A / Real.lambertW A :=
    Real.exp_lambertW hA_ge hW_pos.ne'
  have hx_pos : 0 < x_m := hx_m.1
  have hx_1sub : 0 < 1 - x_m := sub_pos.mpr hx_m.2
  have hw0_pos : 0 < w₀ := hw₀.1
  have hw0_1sub : 0 < 1 - w₀ := sub_pos.mpr hw₀.2
  have hratio_pos : 0 < x_m / (1 - x_m) * ((1 - w₀) / w₀) :=
    mul_pos (div_pos hx_pos hx_1sub) (div_pos hw0_1sub hw0_pos)
  have hexp_y : Real.exp (logitODE w₀ α x_m t_m t) = (1 - w₀) / (w₀ * Real.lambertW A) := by
    rw [logitODE, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add, hexpW,
      Real.exp_log hratio_pos, Real.exp_neg]
    dsimp only [A]
    field_simp [hx_pos.ne', hx_1sub.ne', hw0_pos.ne', hW_pos.ne',
      (Real.exp_pos ((1 - x_m) / x_m)).ne', (Real.exp_pos (α * (t - t_m))).ne']
  rw [sisPhiInv_apply, Real.exp_add, hexp_y]
  field_simp [hw0_pos.ne', hw0_1sub.ne', hW_pos.ne']

private theorem hasDerivAt_logitODE {w₀ x_m : ℝ} (hw₀ : w₀ ∈ Set.Ioo 0 1)
    (hx_m : x_m ∈ Set.Ioo 0 1) (α t_m t : ℝ) :
    HasDerivAt (logitODE w₀ α x_m t_m) (α * sisPhiInv w₀ (logitODE w₀ α x_m t_m t)) t := by
  let A : ℝ → ℝ :=
    fun s ↦ (1 - x_m) * Real.exp ((1 - x_m) / x_m) / (x_m * Real.exp (α * (s - t_m)))
  let C : ℝ := (1 - x_m) * Real.exp ((1 - x_m) / x_m) / x_m
  have hA_eq : A = fun s ↦ C * Real.exp (-(α * (s - t_m))) := by
    ext s
    rw [Real.exp_neg]
    dsimp only [A, C]
    ring
  have hA_pos : 0 < A t := logitODE_arg_pos hx_m α (t - t_m)
  have hA_gt : -Real.exp (-1) < A t := (neg_lt_zero.mpr (Real.exp_pos (-1))).trans hA_pos
  have hlin : HasDerivAt (fun s ↦ -(α * (s - t_m))) (-α) t := by
    have h1 : HasDerivAt (fun s ↦ α * (s - t_m)) α t := by
      simpa using ((hasDerivAt_id t).sub_const t_m).const_mul α
    exact h1.neg
  have hA_deriv : HasDerivAt A (-α * A t) t := by
    rw [hA_eq]
    convert (hlin.exp.const_mul C) using 1
    dsimp only
    ring
  have hW_deriv : HasDerivAt (fun s ↦ Real.lambertW (A s))
      ((Real.lambertW (A t) / (A t * (1 + Real.lambertW (A t)))) * (-α * A t)) t :=
    (Real.hasDerivAt_lambertW_of_ne_zero hA_gt hA_pos.ne').comp t hA_deriv
  have hlin2 : HasDerivAt (fun s ↦ α * (s - t_m)) α t := by
    simpa using ((hasDerivAt_id t).sub_const t_m).const_mul α
  have hsum0 := ((hW_deriv.add hlin2).add_const
    (Real.log (x_m / (1 - x_m) * ((1 - w₀) / w₀)))).sub_const ((1 - x_m) / x_m)
  have hsum : HasDerivAt (logitODE w₀ α x_m t_m)
      (Real.lambertW (A t) / (A t * (1 + Real.lambertW (A t))) * (-α * A t) + α) t :=
    hsum0.congr_of_eventuallyEq (.of_forall fun s ↦ by
      simp only [logitODE, Pi.add_apply, A])
  have hphi := sisPhiInv_logitODE_add hw₀ hx_m α t_m t 0
  rw [add_zero, Real.exp_zero] at hphi
  have hW_pos : 0 < Real.lambertW (A t) := Real.lambertW_pos hA_pos
  have h1W : 1 + Real.lambertW (A t) ≠ 0 := by linarith
  convert hsum using 1
  rw [hphi]
  change α * (1 / (1 + Real.lambertW (A t))) =
    Real.lambertW (A t) / (A t * (1 + Real.lambertW (A t))) * (-α * A t) + α
  set a : ℝ := A t
  set W : ℝ := Real.lambertW a
  have ha_ne : a ≠ 0 := hA_pos.ne'
  have h1W' : 1 + W ≠ 0 := h1W
  field_simp [ha_ne, h1W']
  ring

/-! #### 4a. SIS SDE -/

/-- Exact ODE solution `y(t)` for the SIS splitting subproblem. -/
noncomputable def sisODE (w₀ lam x_m t_m t : ℝ) : ℝ :=
  Real.lambertW
      ((1 - x_m) * Real.exp ((1 - x_m) / x_m) / (x_m * Real.exp (lam ^ 2 * (t - t_m)))) +
    lam ^ 2 * (t - t_m) +
    Real.log (x_m / (1 - x_m) * ((1 - w₀) / w₀)) -
    (1 - x_m) / x_m

/-- Functional definitional unfolding of `sisODE`. -/
theorem sisODE_def (w₀ lam x_m t_m : ℝ) :
    sisODE w₀ lam x_m t_m = fun t ↦
      Real.lambertW
          ((1 - x_m) * Real.exp ((1 - x_m) / x_m) / (x_m * Real.exp (lam ^ 2 * (t - t_m)))) +
        lam ^ 2 * (t - t_m) + Real.log (x_m / (1 - x_m) * ((1 - w₀) / w₀)) -
        (1 - x_m) / x_m := rfl

/-- Evaluation of `sisODE`. -/
theorem sisODE_apply (w₀ lam x_m t_m t : ℝ) :
    sisODE w₀ lam x_m t_m t =
      Real.lambertW
          ((1 - x_m) * Real.exp ((1 - x_m) / x_m) / (x_m * Real.exp (lam ^ 2 * (t - t_m)))) +
        lam ^ 2 * (t - t_m) + Real.log (x_m / (1 - x_m) * ((1 - w₀) / w₀)) -
        (1 - x_m) / x_m := rfl

/-- Transformed drift identity for the SIS SDE on `(0, 1)`:
`f(x) / g(x) - (λ ^ 2 / 2) * g'(x) = λ ^ 2 * x + (1 - λ ^ 2 / 2)` for `f(x) = g(x) = x(1 - x)`. -/
theorem sisDrift_identity (lam : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    (x * (1 - x)) / (x * (1 - x)) - (lam ^ 2 / 2) * deriv (fun z : ℝ ↦ z * (1 - z)) x =
      lam ^ 2 * x + (1 - lam ^ 2 / 2) := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hderiv : HasDerivAt (fun z : ℝ ↦ z * (1 - z)) (1 - 2 * x) x := by
    have h : HasDerivAt (fun z : ℝ ↦ z * (1 - z)) (1 * (1 - x) + x * (0 - 1)) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))
    convert h using 1; ring
  rw [hderiv.deriv, div_self (mul_ne_zero hx0 hx1)]
  ring

/-- Initial condition for the SIS ODE formula: `sisODE w₀ lam x_m t_m t_m = sisPhi w₀ x_m`. -/
theorem sisODE_init {w₀ x_m : ℝ} (hw₀ : w₀ ∈ Set.Ioo 0 1) (hx_m : x_m ∈ Set.Ioo 0 1)
    (lam t_m : ℝ) :
    sisODE w₀ lam x_m t_m t_m = sisPhi w₀ x_m :=
  logitODE_init hw₀ hx_m (lam ^ 2) t_m

/-- Differential equation satisfied by `sisODE`: `y'(t) = λ ^ 2 * sisPhiInv w₀ (y(t))`. -/
theorem hasDerivAt_sisODE {w₀ x_m : ℝ} (hw₀ : w₀ ∈ Set.Ioo 0 1) (hx_m : x_m ∈ Set.Ioo 0 1)
    (lam t_m t : ℝ) :
    HasDerivAt (sisODE w₀ lam x_m t_m) (lam ^ 2 * sisPhiInv w₀ (sisODE w₀ lam x_m t_m t)) t :=
  hasDerivAt_logitODE hw₀ hx_m (lam ^ 2) t_m t

/-- Exact one-step Lamperti-splitting update formula for the SIS SDE. -/
theorem sisPhiInv_oneStep_eq {w₀ x_m : ℝ} (hw₀ : w₀ ∈ Set.Ioo 0 1) (hx_m : x_m ∈ Set.Ioo 0 1)
    (lam t_m t_next dB : ℝ) :
    sisPhiInv w₀
        (sisODE w₀ lam x_m t_m t_next + (1 - lam ^ 2 / 2) * (t_next - t_m) + lam * dB) =
      (Real.exp ((1 - lam ^ 2 / 2) * (t_next - t_m)) * Real.exp (lam * dB)) /
        (Real.exp ((1 - lam ^ 2 / 2) * (t_next - t_m)) * Real.exp (lam * dB) +
          Real.lambertW
            ((1 - x_m) * Real.exp ((1 - x_m) / x_m) /
              (x_m * Real.exp (lam ^ 2 * (t_next - t_m))))) := by
  have h := sisPhiInv_logitODE_add hw₀ hx_m (lam ^ 2) t_m t_next
    ((1 - lam ^ 2 / 2) * (t_next - t_m) + lam * dB)
  rw [add_assoc]
  rw [Real.exp_add] at h
  exact h

/-! #### 4b. Nagumo SDE -/

/-- The Lamperti transform `Φ` for the Nagumo SDE on `(0, 1)` anchored at `w₀ ∈ (0, 1)`. -/
noncomputable def nagumoPhi (w₀ x : ℝ) : ℝ :=
  Real.log (1 - x) - Real.log x - Real.log (1 - w₀) + Real.log w₀

/-- Definitional unfolding of `nagumoPhi`. -/
theorem nagumoPhi_def (w₀ : ℝ) :
    nagumoPhi w₀ = fun x ↦ Real.log (1 - x) - Real.log x - Real.log (1 - w₀) + Real.log w₀ := rfl

/-- Evaluation of `nagumoPhi`. -/
theorem nagumoPhi_apply (w₀ x : ℝ) :
    nagumoPhi w₀ x = Real.log (1 - x) - Real.log x - Real.log (1 - w₀) + Real.log w₀ := rfl

/-- The inverse Lamperti transform `Φ⁻¹` for the Nagumo SDE anchored at `w₀ ∈ (0, 1)`. -/
noncomputable def nagumoPhiInv (w₀ y : ℝ) : ℝ :=
  w₀ / ((1 - w₀) * Real.exp y + w₀)

/-- Definitional unfolding of `nagumoPhiInv`. -/
theorem nagumoPhiInv_def (w₀ : ℝ) :
    nagumoPhiInv w₀ = fun y ↦ w₀ / ((1 - w₀) * Real.exp y + w₀) := rfl

/-- Evaluation of `nagumoPhiInv`. -/
theorem nagumoPhiInv_apply (w₀ y : ℝ) :
    nagumoPhiInv w₀ y = w₀ / ((1 - w₀) * Real.exp y + w₀) := rfl

private theorem nagumoPhi_eq_neg_sisPhi (w₀ x : ℝ) : nagumoPhi w₀ x = -sisPhi w₀ x := by
  rw [nagumoPhi_apply, sisPhi_apply]
  ring

private theorem nagumoPhiInv_eq_sisPhiInv_neg (w₀ y : ℝ) :
    nagumoPhiInv w₀ y = sisPhiInv w₀ (-y) := by
  rw [nagumoPhiInv_apply, sisPhiInv_apply, Real.exp_neg]
  have hexp : (Real.exp y)⁻¹ ≠ 0 := (inv_pos.mpr (Real.exp_pos y)).ne'
  calc w₀ / ((1 - w₀) * Real.exp y + w₀)
      = (w₀ * (Real.exp y)⁻¹) / (((1 - w₀) * Real.exp y + w₀) * (Real.exp y)⁻¹) :=
        (mul_div_mul_right _ _ hexp).symm
    _ = w₀ * (Real.exp y)⁻¹ / (w₀ * (Real.exp y)⁻¹ + (1 - w₀)) := by
        congr 1; rw [add_mul, mul_assoc, mul_inv_cancel₀ (Real.exp_pos y).ne', mul_one, add_comm]

/-- Exact ODE solution `y(t)` for the Nagumo splitting subproblem. -/
noncomputable def nagumoODE (w₀ lam x_m t_m t : ℝ) : ℝ :=
  -Real.lambertW
      ((1 - x_m) * Real.exp ((1 - x_m) / x_m) / (x_m * Real.exp ((1 + lam ^ 2) * (t - t_m)))) -
    (1 + lam ^ 2) * (t - t_m) +
    Real.log ((1 - x_m) / x_m * (w₀ / (1 - w₀))) +
    (1 - x_m) / x_m

/-- Functional definitional unfolding of `nagumoODE`. -/
theorem nagumoODE_def (w₀ lam x_m t_m : ℝ) :
    nagumoODE w₀ lam x_m t_m = fun t ↦
      -Real.lambertW
          ((1 - x_m) * Real.exp ((1 - x_m) / x_m) /
            (x_m * Real.exp ((1 + lam ^ 2) * (t - t_m)))) -
        (1 + lam ^ 2) * (t - t_m) + Real.log ((1 - x_m) / x_m * (w₀ / (1 - w₀))) +
        (1 - x_m) / x_m := rfl

/-- Evaluation of `nagumoODE`. -/
theorem nagumoODE_apply (w₀ lam x_m t_m t : ℝ) :
    nagumoODE w₀ lam x_m t_m t =
      -Real.lambertW
          ((1 - x_m) * Real.exp ((1 - x_m) / x_m) /
            (x_m * Real.exp ((1 + lam ^ 2) * (t - t_m)))) -
        (1 + lam ^ 2) * (t - t_m) + Real.log ((1 - x_m) / x_m * (w₀ / (1 - w₀))) +
        (1 - x_m) / x_m := rfl

private theorem nagumoODE_eq_neg_logitODE {w₀ x_m : ℝ} (hw₀ : w₀ ∈ Set.Ioo 0 1)
    (hx_m : x_m ∈ Set.Ioo 0 1) (lam t_m t : ℝ) :
    nagumoODE w₀ lam x_m t_m t = -logitODE w₀ (1 + lam ^ 2) x_m t_m t := by
  have hx_pos : 0 < x_m := hx_m.1
  have hx_1sub : 0 < 1 - x_m := sub_pos.mpr hx_m.2
  have hw0_pos : 0 < w₀ := hw₀.1
  have hw0_1sub : 0 < 1 - w₀ := sub_pos.mpr hw₀.2
  have hlog : Real.log ((1 - x_m) / x_m * (w₀ / (1 - w₀))) =
      -Real.log (x_m / (1 - x_m) * ((1 - w₀) / w₀)) := by
    rw [← Real.log_inv]
    congr 1
    field_simp [hx_pos.ne', hx_1sub.ne', hw0_pos.ne', hw0_1sub.ne']
  rw [nagumoODE_apply, logitODE, hlog]
  ring

/-- The Nagumo inverse Lamperti transform maps all of `ℝ` into `(0, 1)` when `w₀ ∈ (0, 1)`. -/
theorem nagumoPhiInv_mem_Ioo {w₀ : ℝ} (hw₀ : w₀ ∈ Set.Ioo 0 1) (y : ℝ) :
    nagumoPhiInv w₀ y ∈ Set.Ioo 0 1 := by
  rw [nagumoPhiInv_eq_sisPhiInv_neg]
  exact sisPhiInv_mem_Ioo hw₀ (-y)

/-- Right-inverse identity for the Nagumo Lamperti transform on `(0, 1)`. -/
theorem nagumoPhi_nagumoPhiInv {w₀ : ℝ} (hw₀ : w₀ ∈ Set.Ioo 0 1) (y : ℝ) :
    nagumoPhi w₀ (nagumoPhiInv w₀ y) = y := by
  rw [nagumoPhi_eq_neg_sisPhi, nagumoPhiInv_eq_sisPhiInv_neg, sisPhi_sisPhiInv hw₀, neg_neg]

/-- Left-inverse identity for the Nagumo Lamperti transform on `(0, 1)`. -/
theorem nagumoPhiInv_nagumoPhi {w₀ x : ℝ} (hw₀ : w₀ ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioo 0 1) :
    nagumoPhiInv w₀ (nagumoPhi w₀ x) = x := by
  rw [nagumoPhiInv_eq_sisPhiInv_neg, nagumoPhi_eq_neg_sisPhi, neg_neg, sisPhiInv_sisPhi hw₀ hx]

/-- Transformed drift identity for the Nagumo SDE on `(0, 1)`:
`f(x) / g(x) - (λ ^ 2 / 2) * g'(x) = (1 + λ ^ 2 / 2) - (1 + λ ^ 2) * x` for
`f(x) = -x (1 - x) ^ 2`, `g(x) = -x (1 - x)`. -/
theorem nagumoDrift_identity (lam : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    (-x * (1 - x) ^ 2) / (-x * (1 - x)) -
        (lam ^ 2 / 2) * deriv (fun z : ℝ ↦ -z * (1 - z)) x =
      (1 + lam ^ 2 / 2) - (1 + lam ^ 2) * x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hderiv : HasDerivAt (fun z : ℝ ↦ -z * (1 - z)) (2 * x - 1) x := by
    have h : HasDerivAt (fun z : ℝ ↦ -z * (1 - z)) (-1 * (1 - x) + (-x) * (0 - 1)) x :=
      (hasDerivAt_id x).neg.mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))
    convert h using 1
    ring
  rw [hderiv.deriv]
  field_simp [hx0, hx1]
  ring

/-- Initial condition for the Nagumo ODE formula:
`nagumoODE w₀ lam x_m t_m t_m = nagumoPhi w₀ x_m`. -/
theorem nagumoODE_init {w₀ x_m : ℝ} (hw₀ : w₀ ∈ Set.Ioo 0 1) (hx_m : x_m ∈ Set.Ioo 0 1)
    (lam t_m : ℝ) :
    nagumoODE w₀ lam x_m t_m t_m = nagumoPhi w₀ x_m := by
  rw [nagumoODE_eq_neg_logitODE hw₀ hx_m, logitODE_init hw₀ hx_m, nagumoPhi_eq_neg_sisPhi]

/-- Differential equation satisfied by `nagumoODE`:
`y'(t) = -(1 + λ ^ 2) * nagumoPhiInv w₀ (y(t))`. -/
theorem hasDerivAt_nagumoODE {w₀ x_m : ℝ} (hw₀ : w₀ ∈ Set.Ioo 0 1) (hx_m : x_m ∈ Set.Ioo 0 1)
    (lam t_m t : ℝ) :
    HasDerivAt (nagumoODE w₀ lam x_m t_m)
      (-(1 + lam ^ 2) * nagumoPhiInv w₀ (nagumoODE w₀ lam x_m t_m t)) t := by
  have hfun : nagumoODE w₀ lam x_m t_m = fun s ↦ -logitODE w₀ (1 + lam ^ 2) x_m t_m s :=
    funext (nagumoODE_eq_neg_logitODE hw₀ hx_m lam t_m)
  have hd := (hasDerivAt_logitODE hw₀ hx_m (1 + lam ^ 2) t_m t).neg
  change HasDerivAt (fun s ↦ -logitODE w₀ (1 + lam ^ 2) x_m t_m s) _ t at hd
  rw [← hfun] at hd
  convert hd using 1
  rw [nagumoPhiInv_eq_sisPhiInv_neg, nagumoODE_eq_neg_logitODE hw₀ hx_m, neg_neg]
  ring

/-- Exact one-step Lamperti-splitting update formula for the Nagumo SDE. -/
theorem nagumoPhiInv_oneStep_eq {w₀ x_m : ℝ} (hw₀ : w₀ ∈ Set.Ioo 0 1) (hx_m : x_m ∈ Set.Ioo 0 1)
    (lam t_m t_next dB : ℝ) :
    nagumoPhiInv w₀
        (nagumoODE w₀ lam x_m t_m t_next + (1 + lam ^ 2 / 2) * (t_next - t_m) + lam * dB) =
      (Real.lambertW
          ((1 - x_m) * Real.exp ((1 - x_m) / x_m) /
            (x_m * Real.exp ((1 + lam ^ 2) * (t_next - t_m)))) *
        Real.exp ((1 + lam ^ 2 / 2) * (t_next - t_m) + lam * dB) + 1)⁻¹ := by
  set Δ : ℝ := (1 + lam ^ 2 / 2) * (t_next - t_m) + lam * dB
  have hW_pos : 0 < Real.lambertW
      ((1 - x_m) * Real.exp ((1 - x_m) / x_m) /
        (x_m * Real.exp ((1 + lam ^ 2) * (t_next - t_m)))) :=
    Real.lambertW_pos (logitODE_arg_pos hx_m (1 + lam ^ 2) (t_next - t_m))
  have hden_pos : 0 <
      Real.lambertW ((1 - x_m) * Real.exp ((1 - x_m) / x_m) /
        (x_m * Real.exp ((1 + lam ^ 2) * (t_next - t_m)))) * Real.exp Δ + 1 := by
    positivity
  have hden2_pos : 0 <
      (Real.exp Δ)⁻¹ + Real.lambertW ((1 - x_m) * Real.exp ((1 - x_m) / x_m) /
        (x_m * Real.exp ((1 + lam ^ 2) * (t_next - t_m)))) := by
    positivity
  rw [add_assoc, nagumoPhiInv_eq_sisPhiInv_neg, nagumoODE_eq_neg_logitODE hw₀ hx_m]
  rw [show -(-logitODE w₀ (1 + lam ^ 2) x_m t_m t_next + Δ) =
    logitODE w₀ (1 + lam ^ 2) x_m t_m t_next + (-Δ) by ring]
  rw [sisPhiInv_logitODE_add hw₀ hx_m (1 + lam ^ 2) t_m t_next (-Δ), Real.exp_neg]
  field_simp [(Real.exp_pos Δ).ne', hden_pos.ne', hden2_pos.ne']
  ring

/-! #### 4c. Allen–Cahn SDE -/

/-- The Lamperti transform `Φ` for the Allen–Cahn SDE on `(-1, 1)` anchored at `w₀ = 0`. -/
noncomputable def allenCahnPhi (x : ℝ) : ℝ :=
  (1 / 2) * (Real.log (1 + x) - Real.log (1 - x))

/-- Definitional unfolding of `allenCahnPhi`. -/
theorem allenCahnPhi_def :
    allenCahnPhi = fun x ↦ (1 / 2) * (Real.log (1 + x) - Real.log (1 - x)) := rfl

/-- Evaluation of `allenCahnPhi`. -/
theorem allenCahnPhi_apply (x : ℝ) :
    allenCahnPhi x = (1 / 2) * (Real.log (1 + x) - Real.log (1 - x)) := rfl

/-- The inverse Lamperti transform `Φ⁻¹` for the Allen–Cahn SDE anchored at `w₀ = 0`. -/
noncomputable def allenCahnPhiInv (y : ℝ) : ℝ :=
  (Real.exp (2 * y) - 1) / (Real.exp (2 * y) + 1)

/-- Definitional unfolding of `allenCahnPhiInv`. -/
theorem allenCahnPhiInv_def :
    allenCahnPhiInv = fun y ↦ (Real.exp (2 * y) - 1) / (Real.exp (2 * y) + 1) := rfl

/-- Evaluation of `allenCahnPhiInv`. -/
theorem allenCahnPhiInv_apply (y : ℝ) :
    allenCahnPhiInv y = (Real.exp (2 * y) - 1) / (Real.exp (2 * y) + 1) := rfl

/-- Exact ODE solution `y(t)` for the Allen–Cahn splitting subproblem
`y'(t) = (1 + λ²) Φ⁻¹(y(t))`. -/
noncomputable def allenCahnODE (lam y_m t_m t : ℝ) : ℝ :=
  Real.log
    ((1 / 2) *
      (Real.sqrt
          (Real.exp (2 * (1 + lam ^ 2) * (t - t_m)) * (Real.exp (-y_m) - Real.exp y_m) ^ 2 + 4) -
        Real.exp ((1 + lam ^ 2) * (t - t_m)) * (Real.exp (-y_m) - Real.exp y_m)))

/-- Functional definitional unfolding of `allenCahnODE`. -/
theorem allenCahnODE_def (lam y_m t_m : ℝ) :
    allenCahnODE lam y_m t_m = fun t ↦
      Real.log ((1 / 2) *
        (Real.sqrt (Real.exp (2 * (1 + lam ^ 2) * (t - t_m)) *
            (Real.exp (-y_m) - Real.exp y_m) ^ 2 + 4) -
          Real.exp ((1 + lam ^ 2) * (t - t_m)) * (Real.exp (-y_m) - Real.exp y_m))) := rfl

/-- Evaluation of `allenCahnODE`. -/
theorem allenCahnODE_apply (lam y_m t_m t : ℝ) :
    allenCahnODE lam y_m t_m t =
      Real.log ((1 / 2) *
        (Real.sqrt (Real.exp (2 * (1 + lam ^ 2) * (t - t_m)) *
            (Real.exp (-y_m) - Real.exp y_m) ^ 2 + 4) -
          Real.exp ((1 + lam ^ 2) * (t - t_m)) * (Real.exp (-y_m) - Real.exp y_m))) := rfl

/-- Auxiliary quantity `V(t)` appearing in the Allen–Cahn one-step update formula. -/
noncomputable def allenCahnV (lam x_m t_m t : ℝ) : ℝ :=
  (Real.sqrt (x_m ^ 2 * Real.exp (2 * (1 + lam ^ 2) * (t - t_m)) + (1 - x_m) * (1 + x_m)) +
      x_m * Real.exp ((1 + lam ^ 2) * (t - t_m))) ^ 2

/-- Functional definitional unfolding of `allenCahnV`. -/
theorem allenCahnV_def (lam x_m t_m : ℝ) :
    allenCahnV lam x_m t_m = fun t ↦
      (Real.sqrt (x_m ^ 2 * Real.exp (2 * (1 + lam ^ 2) * (t - t_m)) + (1 - x_m) * (1 + x_m)) +
          x_m * Real.exp ((1 + lam ^ 2) * (t - t_m))) ^ 2 := rfl

/-- Evaluation of `allenCahnV`. -/
theorem allenCahnV_apply (lam x_m t_m t : ℝ) :
    allenCahnV lam x_m t_m t =
      (Real.sqrt (x_m ^ 2 * Real.exp (2 * (1 + lam ^ 2) * (t - t_m)) + (1 - x_m) * (1 + x_m)) +
          x_m * Real.exp ((1 + lam ^ 2) * (t - t_m))) ^ 2 := rfl

/-- The Allen–Cahn inverse Lamperti transform maps all of `ℝ` into `(-1, 1)`. -/
theorem allenCahnPhiInv_mem_Ioo (y : ℝ) : allenCahnPhiInv y ∈ Set.Ioo (-1) 1 := by
  have he : 0 < Real.exp (2 * y) := Real.exp_pos _
  have hden : 0 < Real.exp (2 * y) + 1 := by linarith
  rw [allenCahnPhiInv_apply, Set.mem_Ioo]
  exact ⟨(lt_div_iff₀ hden).mpr (by linarith), (div_lt_one hden).mpr (by linarith)⟩

/-- Right-inverse identity for the Allen–Cahn Lamperti transform. -/
theorem allenCahnPhi_allenCahnPhiInv (y : ℝ) : allenCahnPhi (allenCahnPhiInv y) = y := by
  have hx : allenCahnPhiInv y ∈ Set.Ioo (-1) 1 := allenCahnPhiInv_mem_Ioo y
  have hx1 : 0 < 1 + allenCahnPhiInv y := by linarith [hx.1]
  have hx2 : 0 < 1 - allenCahnPhiInv y := by linarith [hx.2]
  have he : 0 < Real.exp (2 * y) := Real.exp_pos _
  have hratio : (1 + allenCahnPhiInv y) / (1 - allenCahnPhiInv y) = Real.exp (2 * y) := by
    rw [allenCahnPhiInv_apply]
    field_simp [(by linarith : Real.exp (2 * y) + 1 ≠ 0)]
    ring
  rw [allenCahnPhi_apply, ← Real.log_div hx1.ne' hx2.ne', hratio, Real.log_exp]
  ring

/-- Left-inverse identity for the Allen–Cahn Lamperti transform on `(-1, 1)`. -/
theorem allenCahnPhiInv_allenCahnPhi {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    allenCahnPhiInv (allenCahnPhi x) = x := by
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hx2 : 0 < 1 - x := by linarith [hx.2]
  have hexp : Real.exp (2 * allenCahnPhi x) = (1 + x) / (1 - x) := by
    rw [allenCahnPhi_apply, show 2 * ((1 / 2) * (Real.log (1 + x) - Real.log (1 - x))) =
      Real.log (1 + x) - Real.log (1 - x) by ring, ← Real.log_div hx1.ne' hx2.ne',
      Real.exp_log (div_pos hx1 hx2)]
  rw [allenCahnPhiInv_apply, hexp]
  field_simp [hx2.ne']
  ring

/-- Transformed drift identity for the Allen–Cahn SDE on `(-1, 1)`:
`f(x) / g(x) - (λ ^ 2 / 2) * g'(x) = (1 + λ ^ 2) * x` for `f(x) = x - x ^ 3`,
`g(x) = 1 - x ^ 2`. -/
theorem allenCahnDrift_identity (lam : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    (x - x ^ 3) / (1 - x ^ 2) - (lam ^ 2 / 2) * deriv (fun z : ℝ ↦ 1 - z ^ 2) x =
      (1 + lam ^ 2) * x := by
  have hx_sq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have hderiv : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-2 * x) x := by
    have h : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (0 - (2 : ℕ) * x ^ (2 - 1) * 1) x :=
      (hasDerivAt_const x 1).sub ((hasDerivAt_id x).pow 2)
    convert h using 1
    ring
  rw [hderiv.deriv]
  field_simp [hx_sq]
  ring

private theorem allenCahnQ_pos (s : ℝ) : 0 < (1 / 2) * (Real.sqrt (s ^ 2 + 4) - s) := by
  have hlt : s < Real.sqrt (s ^ 2 + 4) := by
    rcases le_total s 0 with hs | hs
    · exact hs.trans_lt (Real.sqrt_pos.mpr (by positivity))
    · conv_lhs => rw [← Real.sqrt_sq hs]
      exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
  linarith

private theorem allenCahn_deriv_algebra {α s R : ℝ} (hR_pos : 0 < R)
    (hR_sq : R ^ 2 = s ^ 2 + 4) :
    (1 / 2) * (2 * s * (α * s) / (2 * R) - α * s) / ((1 / 2) * (R - s)) =
      α * ((((1 / 2) * (R - s)) ^ 2 - 1) / (((1 / 2) * (R - s)) ^ 2 + 1)) := by
  have hRs_ne : R - s ≠ 0 := fun h ↦ by
    have hEq : R = s := sub_eq_zero.mp h
    nlinarith
  have hlhs : (1 / 2) * (2 * s * (α * s) / (2 * R) - α * s) / ((1 / 2) * (R - s)) =
      -(α * s) / R := by
    field_simp [hR_pos.ne', hRs_ne]
    ring
  have hrhs : (((1 / 2) * (R - s)) ^ 2 - 1) / (((1 / 2) * (R - s)) ^ 2 + 1) = -s / R := by
    have hden : ((1 / 2) * (R - s)) ^ 2 + 1 ≠ 0 := by positivity
    rw [div_eq_div_iff hden hR_pos.ne']
    linear_combination ((R - s) / 4) * hR_sq
  rw [hlhs, hrhs]
  ring

/-- Initial condition for the Allen–Cahn ODE formula: `allenCahnODE lam y_m t_m t_m = y_m`. -/
theorem allenCahnODE_init (lam y_m t_m : ℝ) : allenCahnODE lam y_m t_m t_m = y_m := by
  have hprod : Real.exp (-y_m) * Real.exp y_m = 1 := by
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos y_m).ne']
  have hsq : (Real.exp (-y_m) - Real.exp y_m) ^ 2 + 4 = (Real.exp (-y_m) + Real.exp y_m) ^ 2 := by
    linear_combination -4 * hprod
  rw [allenCahnODE_apply, sub_self, mul_zero, mul_zero, Real.exp_zero, one_mul, one_mul,
    hsq, Real.sqrt_sq (by positivity)]
  have hin : (1 / 2) * (Real.exp (-y_m) + Real.exp y_m - (Real.exp (-y_m) - Real.exp y_m)) =
      Real.exp y_m := by ring
  rw [hin, Real.log_exp]

/-- Differential equation satisfied by `allenCahnODE`:
`y'(t) = (1 + λ ^ 2) * allenCahnPhiInv (y(t))`. -/
theorem hasDerivAt_allenCahnODE (lam y_m t_m t : ℝ) :
    HasDerivAt (allenCahnODE lam y_m t_m)
      ((1 + lam ^ 2) * allenCahnPhiInv (allenCahnODE lam y_m t_m t)) t := by
  let α : ℝ := 1 + lam ^ 2
  let b : ℝ := Real.exp (-y_m) - Real.exp y_m
  let s : ℝ → ℝ := fun r ↦ Real.exp (α * (r - t_m)) * b
  let Q : ℝ → ℝ := fun r ↦ (1 / 2) * (Real.sqrt ((s r) ^ 2 + 4) - s r)
  have hfun : allenCahnODE lam y_m t_m = fun r ↦ Real.log (Q r) := by
    ext r
    have hsq_exp : Real.exp (2 * α * (r - t_m)) * b ^ 2 = (s r) ^ 2 := by
      dsimp only [s]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    rw [allenCahnODE_apply]; dsimp only [Q]; rw [hsq_exp]
  have hs_deriv : HasDerivAt s (α * s t) t := by
    have h1 : HasDerivAt (fun r ↦ α * (r - t_m)) α t := by
      simpa using ((hasDerivAt_id t).sub_const t_m).const_mul α
    convert (h1.exp.mul_const b) using 1; dsimp only [s]; ring
  have hr_deriv : HasDerivAt (fun r ↦ Real.sqrt ((s r) ^ 2 + 4))
      (2 * s t * (α * s t) / (2 * Real.sqrt ((s t) ^ 2 + 4))) t := by
    have hrad : HasDerivAt (fun r ↦ (s r) ^ 2 + 4) (2 * s t * (α * s t)) t := by
      simpa using ((hs_deriv.pow 2).add_const 4)
    exact hrad.sqrt (by positivity)
  have hQ_deriv : HasDerivAt Q
      ((1 / 2) * (2 * s t * (α * s t) / (2 * Real.sqrt ((s t) ^ 2 + 4)) - α * s t)) t :=
    (hr_deriv.sub hs_deriv).const_mul (1 / 2)
  have hQ_pos : 0 < Q t := allenCahnQ_pos (s t)
  rw [hfun]
  convert hQ_deriv.log hQ_pos.ne' using 1
  set R : ℝ := Real.sqrt ((s t) ^ 2 + 4)
  have hexp2 : Real.exp (2 * Real.log (Q t)) = (Q t) ^ 2 := by
    rw [show 2 * Real.log (Q t) = (2 : ℕ) * Real.log (Q t) by norm_num,
      Real.exp_nat_mul, Real.exp_log hQ_pos]
  rw [allenCahnPhiInv_apply, hexp2]
  exact (allenCahn_deriv_algebra (Real.sqrt_pos.mpr (by positivity))
    (Real.sq_sqrt (by positivity))).symm

/-- Exact one-step Lamperti-splitting update formula for the Allen–Cahn SDE. -/
theorem allenCahnPhiInv_oneStep_eq {x_m : ℝ} (hx_m : x_m ∈ Set.Ioo (-1) 1)
    (lam t_m t_next dB : ℝ) :
    allenCahnPhiInv (allenCahnODE lam (allenCahnPhi x_m) t_m t_next + lam * dB) =
      (allenCahnV lam x_m t_m t_next * Real.exp (2 * lam * dB) - (1 - x_m) * (1 + x_m)) /
        (allenCahnV lam x_m t_m t_next * Real.exp (2 * lam * dB) + (1 - x_m) * (1 + x_m)) := by
  set y_m : ℝ := allenCahnPhi x_m
  set a : ℝ := Real.exp ((1 + lam ^ 2) * (t_next - t_m))
  set p : ℝ := (1 - x_m) * (1 + x_m)
  have hx1 : 0 < 1 + x_m := by linarith [hx_m.1]
  have hx2 : 0 < 1 - x_m := by linarith [hx_m.2]
  have hp_pos : 0 < p := mul_pos hx2 hx1
  have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hexp2y : Real.exp (2 * y_m) = (1 + x_m) / (1 - x_m) := by
    rw [show y_m = allenCahnPhi x_m from rfl, allenCahnPhi_apply,
      show 2 * ((1 / 2) * (Real.log (1 + x_m) - Real.log (1 - x_m))) =
        Real.log (1 + x_m) - Real.log (1 - x_m) by ring,
      ← Real.log_div hx1.ne' hx2.ne', Real.exp_log (div_pos hx1 hx2)]
  have hsp_exp : Real.sqrt p * Real.exp y_m = 1 + x_m := by
    have hsq : (Real.sqrt p * Real.exp y_m) ^ 2 = (1 + x_m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp_pos.le, ← Real.exp_nat_mul,
        show (2 : ℕ) * y_m = 2 * y_m by norm_num, hexp2y]
      dsimp only [p]; field_simp [hx2.ne']
    nlinarith [mul_pos hsp_pos (Real.exp_pos y_m), hx1]
  have hsp_exp_neg : Real.sqrt p * Real.exp (-y_m) = 1 - x_m := by
    have hprod : (Real.sqrt p * Real.exp y_m) * (Real.sqrt p * Real.exp (-y_m)) = p := by
      calc (Real.sqrt p * Real.exp y_m) * (Real.sqrt p * Real.exp (-y_m))
          = (Real.sqrt p) ^ 2 * (Real.exp y_m * Real.exp (-y_m)) := by ring
        _ = p := by rw [Real.sq_sqrt hp_pos.le, Real.exp_neg,
            mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    rw [hsp_exp] at hprod; dsimp only [p] at hprod
    exact mul_left_cancel₀ hx1.ne' (by linarith)
  have hsp_diff : Real.sqrt p * (Real.exp (-y_m) - Real.exp y_m) = -2 * x_m := by linarith
  have ha_sq : Real.exp (2 * (1 + lam ^ 2) * (t_next - t_m)) = a ^ 2 := by
    dsimp only [a]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hrad_eq : Real.sqrt p * Real.sqrt (a ^ 2 * (Real.exp (-y_m) - Real.exp y_m) ^ 2 + 4) =
      2 * Real.sqrt (x_m ^ 2 * a ^ 2 + p) := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← Real.sqrt_mul hp_pos.le, h2, ← Real.sqrt_mul (by norm_num)]
    congr 1
    have hdiff_sq : p * (Real.exp (-y_m) - Real.exp y_m) ^ 2 = 4 * x_m ^ 2 := by
      calc p * (Real.exp (-y_m) - Real.exp y_m) ^ 2
          = (Real.sqrt p * (Real.exp (-y_m) - Real.exp y_m)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hp_pos.le]
        _ = 4 * x_m ^ 2 := by rw [hsp_diff]; ring
    linear_combination a ^ 2 * hdiff_sq
  set Q : ℝ := (1 / 2) * (Real.sqrt (a ^ 2 * (Real.exp (-y_m) - Real.exp y_m) ^ 2 + 4) -
    a * (Real.exp (-y_m) - Real.exp y_m))
  have hQ_pos : 0 < Q := by
    dsimp only [Q]; rw [← mul_pow]; exact allenCahnQ_pos (a * (Real.exp (-y_m) - Real.exp y_m))
  have hQ_rel : Real.sqrt p * Q = Real.sqrt (x_m ^ 2 * a ^ 2 + p) + x_m * a := by
    dsimp only [Q]
    calc Real.sqrt p * ((1 / 2) *
          (Real.sqrt (a ^ 2 * (Real.exp (-y_m) - Real.exp y_m) ^ 2 + 4) -
            a * (Real.exp (-y_m) - Real.exp y_m)))
        = (1 / 2) * (Real.sqrt p * Real.sqrt (a ^ 2 * (Real.exp (-y_m) - Real.exp y_m) ^ 2 + 4) -
            a * (Real.sqrt p * (Real.exp (-y_m) - Real.exp y_m))) := by ring
      _ = Real.sqrt (x_m ^ 2 * a ^ 2 + p) + x_m * a := by rw [hrad_eq, hsp_diff]; ring
  have hpQ_sq : p * Q ^ 2 = allenCahnV lam x_m t_m t_next := by
    calc p * Q ^ 2 = (Real.sqrt p) ^ 2 * Q ^ 2 := by rw [Real.sq_sqrt hp_pos.le]
      _ = (Real.sqrt p * Q) ^ 2 := by ring
      _ = allenCahnV lam x_m t_m t_next := by rw [hQ_rel, allenCahnV_apply, ha_sq]
  have hexp_step : Real.exp (2 * (allenCahnODE lam y_m t_m t_next + lam * dB)) =
      allenCahnV lam x_m t_m t_next * Real.exp (2 * lam * dB) / p := by
    rw [mul_add, Real.exp_add, show allenCahnODE lam y_m t_m t_next = Real.log Q by
        rw [allenCahnODE_apply, ha_sq],
      show 2 * Real.log Q = (2 : ℕ) * Real.log Q by norm_num, Real.exp_nat_mul,
      Real.exp_log hQ_pos, ← hpQ_sq]
    field_simp [hp_pos.ne']
  have hden_pos : 0 < allenCahnV lam x_m t_m t_next * Real.exp (2 * lam * dB) + p := by
    have hV_nn : 0 ≤ allenCahnV lam x_m t_m t_next := by rw [allenCahnV_apply]; exact sq_nonneg _
    linarith [mul_nonneg hV_nn (Real.exp_pos (2 * lam * dB)).le]
  rw [allenCahnPhiInv_apply, hexp_step]
  dsimp only [p] at *
  field_simp [hp_pos.ne', hden_pos.ne']

end Papers.arxiv_2308_04075
