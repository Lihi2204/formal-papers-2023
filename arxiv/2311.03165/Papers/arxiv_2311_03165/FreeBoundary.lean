module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical model of thermal phenomena of closure
   electrical contact with Joule heat source and nonlinear thermal coefficients",
   arXiv:2311.03165, https://arxiv.org/abs/2311.03165, DOI:
   https://doi.org/10.1016/j.ijnonlinmec.2023.104568. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03165.LiquidFixedPoint
public import Papers.arxiv_2311_03165.SolidFixedPoint

/-!
# Free-Boundary Existence and Full Integral and PDE Solutions

Existence of the liquid–solid melting interface $\xi^* \in (\alpha_0, \hat{\xi})$ solving the
coupled Stefan boundary equation $\mathcal{Z}(\xi) = M \xi^3$, together with existence of
solutions to the coupled integral system and the full three-phase moving-boundary Joule-heated
Stefan PDE problem, for Section 3 of Julieta Bollati, Adriana C. Briozzo, Stanislav N. Kharin,
and Targyn A. Nauryz, *Mathematical model of thermal phenomena of closure electrical contact with
Joule heat source and nonlinear thermal coefficients* (`arXiv:2311.03165`,
`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`, lines 845–923).

## Main declarations

* **Contraction interval and free-boundary functional**: `StefanJoule.xiHatRep`,
  `StefanJoule.freeBoundaryZ` (`_def`, `_le_left`, `_le_right`, `_gt`, `_congr`).
* **Envelope bounds**: `StefanJoule.upperBoundZ1Rep`, `StefanJoule.lowerBoundZ2Rep` (`_def`,
  `_self`, continuity, monotonicity, `StefanJoule.lowerBoundZ2Rep_le_freeBoundaryZ`,
  `StefanJoule.freeBoundaryZ_le_upperBoundZ1Rep_sub`,
  `StefanJoule.freeBoundaryZ_lt_upperBoundZ1Rep`).
* **Parametric continuity and existence of the free boundary**: `StefanJoule.solidSolBranch`,
  `StefanJoule.continuousOn_freeBoundaryZ_sol`, `StefanJoule.exists_xi_freeBoundaryZ`.
* **Full integral and PDE existence theorems**:
  `StefanJoule.exists_integralSystemSolution_of_bounds`,
  `StefanJoule.exists_integralSystemSolution`, `StefanJoule.exists_stefanPDESolution`.

## Source correspondence

`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`:
* Lines 846–854: `StefanJoule.xiHatRep`, `StefanJoule.freeBoundaryZ`.
* `\label{existencia-xi}` (lines 856–902):
  `StefanJoule.upperBoundZ1Rep`, `StefanJoule.lowerBoundZ2Rep`,
  `StefanJoule.lowerBoundZ2Rep_le_freeBoundaryZ`,
  `StefanJoule.freeBoundaryZ_le_upperBoundZ1Rep_sub`,
  `StefanJoule.continuousOn_freeBoundaryZ_sol`, `StefanJoule.exists_xi_freeBoundaryZ`.
* Lines 904–912: `StefanJoule.exists_integralSystemSolution_of_bounds`,
  `StefanJoule.exists_integralSystemSolution`.
* Lines 915–922: `StefanJoule.exists_stefanPDESolution`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2311_03165
namespace StefanJoule

private lemma lip_nonneg {f : ℝ → ℝ} {C : ℝ} (hf : ∀ x y, |f x - f y| ≤ C * |x - y|) : 0 ≤ C := by
  simpa using (abs_nonneg (f 1 - f 0)).trans (hf 1 0)

/-! ### Contraction interval and free-boundary functional -/

/-- Joint contraction upper endpoint $\hat{\xi}^{\mathrm{rep}} = \min(\bar{\xi}_1^{\mathrm{rep}},
\bar{\xi}_2^{\mathrm{rep}})$. -/
def xiHatRep (a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂
    α₀ : ℝ) : ℝ :=
  min (xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀)
    (xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀)

/-- Defining formula for `StefanJoule.xiHatRep`. -/
theorem xiHatRep_def (a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂
    α₀ : ℝ) :
    xiHatRep a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀ =
      min (xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀)
        (xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀) := rfl

/-- `StefanJoule.xiHatRep` is at most the liquid contraction threshold `StefanJoule.xiBar1Rep`. -/
theorem xiHatRep_le_left (a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂
    Ktilde₂ α₀ : ℝ) :
    xiHatRep a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀ ≤
      xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ :=
  min_le_left _ _

/-- `StefanJoule.xiHatRep` is at most the solid contraction threshold `StefanJoule.xiBar2Rep`. -/
theorem xiHatRep_le_right (a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂
    Ktilde₂ α₀ : ℝ) :
    xiHatRep a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀ ≤
      xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ :=
  min_le_right _ _

/-- Under the positive parameter assumptions and initial contraction condition at `α₀`,
`α₀ < StefanJoule.xiHatRep`. -/
theorem xiHatRep_gt {a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂
    α₀ : ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hKM : 0 ≤ K_M) (hLM : 0 < L_M) (hLm : 0 < L_m)
    (hNM : 0 < N_M) (hNm : 0 < N_m) (hNt₁ : 0 ≤ Ntilde₁) (hLt₁ : 0 < Ltilde₁)
    (hKt₁ : 0 ≤ Ktilde₁) (hLt₂ : 0 ≤ Ltilde₂) (hpos₂ : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hα₀ : 0 < α₀)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1) :
    α₀ < xiHatRep a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂
      α₀ :=
  lt_min (xiBar1Rep_gt ha hP hLm hNM hKM hNt₁ hLt₁ hKt₁ hα₀)
    (xiBar2Rep_gt ha hα₀ hKM hLM hLm hNM hNm hLt₂ hpos₂ hε)

/-- Free-boundary functional $\mathcal{Z}(\xi)$ coupling the solid and liquid fluxes at `ξ`. -/
def freeBoundaryZ (a k Pstar : ℝ) (N₁ N₂ L₁ L₂ K₁ K₂ : ℝ → ℝ) (α₀ ξ : ℝ)
    (u₁ u₂ : ℝ → ℝ) : ℝ :=
  (-1 + phi2Inf a k N₂ L₂ K₂ ξ u₂) / chi2Inf a N₂ L₂ ξ u₂ +
    fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ * integE1 a N₁ L₁ α₀ u₁ ξ

/-- Defining formula for `StefanJoule.freeBoundaryZ`. -/
theorem freeBoundaryZ_def (a k Pstar : ℝ) (N₁ N₂ L₁ L₂ K₁ K₂ : ℝ → ℝ) (α₀ ξ : ℝ)
    (u₁ u₂ : ℝ → ℝ) :
    freeBoundaryZ a k Pstar N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ u₁ u₂ =
      (-1 + phi2Inf a k N₂ L₂ K₂ ξ u₂) / chi2Inf a N₂ L₂ ξ u₂ +
        fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ * integE1 a N₁ L₁ α₀ u₁ ξ := rfl

/-- Congruence of `StefanJoule.freeBoundaryZ` on `[α₀, ξ]` for `u₁` and `[ξ, ∞)` for `u₂`. -/
theorem freeBoundaryZ_congr {a k Pstar : ℝ} {N₁ N₂ L₁ L₂ K₁ K₂ : ℝ → ℝ} {α₀ ξ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → ℝ} (hαξ : α₀ ≤ ξ)
    (hu₁ : ∀ x ∈ Set.Icc α₀ ξ, u₁ x = v₁ x) (hu₂ : ∀ x ∈ Set.Ici ξ, u₂ x = v₂ x) :
    freeBoundaryZ a k Pstar N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ u₁ u₂ =
      freeBoundaryZ a k Pstar N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ v₁ v₂ := by
  rw [freeBoundaryZ_def, freeBoundaryZ_def, fluxQ_def, fluxQ_def,
    phi2Inf_congr hu₂, chi2Inf_congr hu₂,
    auxI_congr hu₁ ⟨hαξ, le_rfl⟩, integE1_congr hu₁ ⟨hαξ, le_rfl⟩]

/-! ### Envelope functions `upperBoundZ1Rep` and `lowerBoundZ2Rep` -/

/-- Repaired upper envelope $\mathcal{Z}_1^{\mathrm{rep}}(\xi)$ for `StefanJoule.freeBoundaryZ`,
retaining `1 / L_m` solely on the solid-phase second term. -/
def upperBoundZ1Rep (a k Pstar K_M L_M L_m N_M α₀ xiHat ξ : ℝ) : ℝ :=
  α₀ ^ 2 * Pstar + (k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2)) *
    (1 / α₀ + L_M / (L_m * ξ * (1 - gaussianRatio (a * xiHat * √(N_M / L_m)))))

/-- Defining formula for `StefanJoule.upperBoundZ1Rep`. -/
theorem upperBoundZ1Rep_def (a k Pstar K_M L_M L_m N_M α₀ xiHat ξ : ℝ) :
    upperBoundZ1Rep a k Pstar K_M L_M L_m N_M α₀ xiHat ξ =
      α₀ ^ 2 * Pstar + (k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2)) *
        (1 / α₀ + L_M / (L_m * ξ * (1 - gaussianRatio (a * xiHat * √(N_M / L_m))))) := rfl

/-- Continuity of `StefanJoule.upperBoundZ1Rep` in `ξ` on `[α₀, ∞)` for `α₀ > 0`. -/
theorem continuousOn_upperBoundZ1Rep (a k Pstar K_M L_M L_m N_M : ℝ) {α₀ : ℝ}
    (xiHat : ℝ) (hα₀ : 0 < α₀) :
    ContinuousOn (upperBoundZ1Rep a k Pstar K_M L_M L_m N_M α₀ xiHat) (Set.Ici α₀) := by
  have heq : upperBoundZ1Rep a k Pstar K_M L_M L_m N_M α₀ xiHat = fun ξ ↦
      α₀ ^ 2 * Pstar + (k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2)) *
        (1 / α₀ + (L_M / (L_m * (1 - gaussianRatio (a * xiHat * √(N_M / L_m))))) / ξ) := by
    ext ξ
    rw [upperBoundZ1Rep_def]
    congr 3
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [heq]
  exact continuousOn_const.add (continuousOn_const.mul
    (continuousOn_const.add (continuousOn_const.div continuousOn_id
      fun ξ hξ ↦ (hα₀.trans_le hξ).ne')))

/-- Antitonicity of `StefanJoule.upperBoundZ1Rep` on `[α₀, ∞)`. -/
theorem antitoneOn_upperBoundZ1Rep {a k Pstar K_M L_M L_m N_M α₀ : ℝ} (xiHat : ℝ)
    (hKM : 0 ≤ K_M) (hLm : 0 < L_m) (hLM : 0 ≤ L_M) (hα₀ : 0 < α₀) :
    AntitoneOn (upperBoundZ1Rep a k Pstar K_M L_M L_m N_M α₀ xiHat) (Set.Ici α₀) := by
  intro ξ₁ hξ₁ ξ₂ _ hle
  have h1 : 0 < ξ₁ := hα₀.trans_le hξ₁
  have hg : 0 < 1 - gaussianRatio (a * xiHat * √(N_M / L_m)) := one_sub_gaussianRatio_pos _
  have hc : 0 ≤ k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2) := by positivity
  rw [upperBoundZ1Rep_def, upperBoundZ1Rep_def]
  gcongr

/-- Repaired lower envelope $\mathcal{Z}_2^{\mathrm{rep}}(\xi)$ for `StefanJoule.freeBoundaryZ`. -/
def lowerBoundZ2Rep (a Pstar L_M L_m N_M α₀ ξ : ℝ) : ℝ :=
  α₀ ^ 2 * Pstar * Real.exp (-a ^ 2 * (N_M / L_m) * (ξ ^ 2 - α₀ ^ 2)) -
    L_M * ξ / (1 - gaussianRatio (a * ξ * √(N_M / L_m)))

/-- Defining formula for `StefanJoule.lowerBoundZ2Rep`. -/
theorem lowerBoundZ2Rep_def (a Pstar L_M L_m N_M α₀ ξ : ℝ) :
    lowerBoundZ2Rep a Pstar L_M L_m N_M α₀ ξ =
      α₀ ^ 2 * Pstar * Real.exp (-a ^ 2 * (N_M / L_m) * (ξ ^ 2 - α₀ ^ 2)) -
        L_M * ξ / (1 - gaussianRatio (a * ξ * √(N_M / L_m))) := rfl

/-- Evaluation of `StefanJoule.lowerBoundZ2Rep` at `ξ = α₀`. -/
theorem lowerBoundZ2Rep_self (a Pstar L_M L_m N_M α₀ : ℝ) :
    lowerBoundZ2Rep a Pstar L_M L_m N_M α₀ α₀ =
      α₀ ^ 2 * Pstar - L_M * α₀ / (1 - gaussianRatio (a * α₀ * √(N_M / L_m))) := by
  simp [lowerBoundZ2Rep_def]

/-- Continuity of `StefanJoule.lowerBoundZ2Rep` in `ξ` on `[α₀, ∞)`. -/
theorem continuousOn_lowerBoundZ2Rep (a Pstar L_M L_m N_M α₀ : ℝ) :
    ContinuousOn (lowerBoundZ2Rep a Pstar L_M L_m N_M α₀) (Set.Ici α₀) := by
  rw [funext (lowerBoundZ2Rep_def a Pstar L_M L_m N_M α₀)]
  refine Continuous.continuousOn ?_
  have hden : ∀ ξ : ℝ, 1 - gaussianRatio (a * ξ * √(N_M / L_m)) ≠ 0 :=
    fun ξ ↦ (one_sub_gaussianRatio_pos _).ne'
  fun_prop (disch := assumption)

/-- Strict antitonicity of `StefanJoule.lowerBoundZ2Rep` on `[α₀, ∞)`. -/
theorem strictAntiOn_lowerBoundZ2Rep {a Pstar L_M L_m N_M α₀ : ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLM : 0 < L_M) (hLm : 0 < L_m)
    (hNM : 0 < N_M) (hα₀ : 0 < α₀) :
    StrictAntiOn (lowerBoundZ2Rep a Pstar L_M L_m N_M α₀) (Set.Ici α₀) := by
  intro ξ₁ hξ₁ ξ₂ _ hlt
  have h1 : 0 < ξ₁ := hα₀.trans_le hξ₁
  have h2 : 0 < ξ₂ := h1.trans hlt
  have hsq : ξ₁ ^ 2 < ξ₂ ^ 2 := sq_lt_sq' (by linarith) hlt
  have hexp_arg : -a ^ 2 * (N_M / L_m) * (ξ₂ ^ 2 - α₀ ^ 2) <
      -a ^ 2 * (N_M / L_m) * (ξ₁ ^ 2 - α₀ ^ 2) := by
    have hcoeff : 0 < a ^ 2 * (N_M / L_m) := by positivity
    nlinarith
  have hterm1 : α₀ ^ 2 * Pstar * Real.exp (-a ^ 2 * (N_M / L_m) * (ξ₂ ^ 2 - α₀ ^ 2)) <
      α₀ ^ 2 * Pstar * Real.exp (-a ^ 2 * (N_M / L_m) * (ξ₁ ^ 2 - α₀ ^ 2)) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp_arg) (by positivity)
  have hc : 0 < a * √(N_M / L_m) := mul_pos ha (Real.sqrt_pos.mpr (div_pos hNM hLm))
  have hg_lt : gaussianRatio (a * ξ₁ * √(N_M / L_m)) <
      gaussianRatio (a * ξ₂ * √(N_M / L_m)) := by
    refine strictMono_gaussianRatio ?_
    rw [show a * ξ₁ * √(N_M / L_m) = (a * √(N_M / L_m)) * ξ₁ by ring,
      show a * ξ₂ * √(N_M / L_m) = (a * √(N_M / L_m)) * ξ₂ by ring]
    exact mul_lt_mul_of_pos_left hlt hc
  have hden2 : 0 < 1 - gaussianRatio (a * ξ₂ * √(N_M / L_m)) := one_sub_gaussianRatio_pos _
  have hden_lt : 1 - gaussianRatio (a * ξ₂ * √(N_M / L_m)) <
      1 - gaussianRatio (a * ξ₁ * √(N_M / L_m)) := by linarith
  have hterm2 : L_M * ξ₁ / (1 - gaussianRatio (a * ξ₁ * √(N_M / L_m))) <
      L_M * ξ₂ / (1 - gaussianRatio (a * ξ₂ * √(N_M / L_m))) := by
    calc L_M * ξ₁ / (1 - gaussianRatio (a * ξ₁ * √(N_M / L_m)))
        < L_M * ξ₂ / (1 - gaussianRatio (a * ξ₁ * √(N_M / L_m))) :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hLM) (hden2.trans hden_lt)
      _ < L_M * ξ₂ / (1 - gaussianRatio (a * ξ₂ * √(N_M / L_m))) :=
          div_lt_div_of_pos_left (mul_pos hLM h2) hden2 hden_lt
  rw [lowerBoundZ2Rep_def, lowerBoundZ2Rep_def]
  exact sub_lt_sub hterm1 hterm2

/-! ### Pointwise envelope bounds on `freeBoundaryZ` -/

private lemma intervalIntegral_id_eq {a b : ℝ} : ∫ v in a..b, v = (b ^ 2 - a ^ 2) / 2 := by
  have hd : ∀ v ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) v v := fun v _ ↦
    ((hasDerivAt_pow 2 v).div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable a b)]
  ring

private lemma exp_neg_le_integE1' {a N_M L_m α₀ η : ℝ} {N₁ L₁ u₁ : ℝ → ℝ}
    (hα₀ : 0 ≤ α₀) (hαη : α₀ ≤ η) (hLm : 0 < L_m) (hNM : 0 ≤ N_M)
    (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, N₁ x ≤ N_M)
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hu₁ : ContinuousOn u₁ (Set.Icc α₀ η)) :
    Real.exp (-a ^ 2 * (N_M / L_m) * (η ^ 2 - α₀ ^ 2)) ≤ integE1 a N₁ L₁ α₀ u₁ η := by
  have hLpos : ∀ x, 0 < L₁ x := fun x ↦ hLm.trans_le (hL₁ x)
  have hi : IntervalIntegrable (fun v ↦ v * (N₁ (u₁ v) / L₁ (u₁ v))) volume α₀ η :=
    (continuousOn_id.mul ((hcN₁.comp_continuousOn hu₁).div (hcL₁.comp_continuousOn hu₁)
      fun _ _ ↦ (hLpos _).ne')).intervalIntegrable_of_Icc hαη
  have hle : ∫ v in α₀..η, v * (N₁ (u₁ v) / L₁ (u₁ v)) ≤ ∫ v in α₀..η, (N_M / L_m) * v := by
    refine intervalIntegral.integral_mono_on hαη hi
      ((continuous_id.const_mul (N_M / L_m)).intervalIntegrable _ _) fun v hv ↦ ?_
    calc v * (N₁ (u₁ v) / L₁ (u₁ v)) ≤ v * (N_M / L_m) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ hNM (hN₁ _) hLm (hL₁ _)) (hα₀.trans hv.1)
      _ = (N_M / L_m) * v := by ring
  rw [intervalIntegral.integral_const_mul, intervalIntegral_id_eq] at hle
  rw [integE1_def, Real.exp_le_exp]
  have hmul := mul_le_mul_of_nonpos_left hle (show -2 * a ^ 2 ≤ 0 by nlinarith [sq_nonneg a])
  linarith

private lemma integE1_le_one' {a α₀ η : ℝ} {N₁ L₁ u₁ : ℝ → ℝ}
    (hα₀ : 0 ≤ α₀) (hαη : α₀ ≤ η) (hLpos : ∀ x, 0 < L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x) :
    integE1 a N₁ L₁ α₀ u₁ η ≤ 1 := by
  rw [integE1_def, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg a])
    (intervalIntegral.integral_nonneg hαη fun v hv ↦
      mul_nonneg (hα₀.trans hv.1) (div_nonneg (hN₁ _) (hLpos _).le))

private lemma integE1_div_le_one' {a α₀ s ξ : ℝ} {N₁ L₁ u₁ : ℝ → ℝ}
    (hα₀ : 0 ≤ α₀) (hαs : α₀ ≤ s) (hsξ : s ≤ ξ) (hLpos : ∀ x, 0 < L₁ x)
    (hN₁ : ∀ x, 0 ≤ N₁ x) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁)
    (hu₁ : ContinuousOn u₁ (Set.Icc α₀ ξ)) :
    integE1 a N₁ L₁ α₀ u₁ ξ / integE1 a N₁ L₁ α₀ u₁ s ≤ 1 := by
  have hf : ContinuousOn (fun v ↦ v * (N₁ (u₁ v) / L₁ (u₁ v))) (Set.Icc α₀ ξ) :=
    continuousOn_id.mul ((hcN₁.comp_continuousOn hu₁).div (hcL₁.comp_continuousOn hu₁)
      fun _ _ ↦ (hLpos _).ne')
  have h1 : IntervalIntegrable (fun v ↦ v * (N₁ (u₁ v) / L₁ (u₁ v))) volume α₀ s :=
    (hf.mono (Set.Icc_subset_Icc_right hsξ)).intervalIntegrable_of_Icc hαs
  have h2 : IntervalIntegrable (fun v ↦ v * (N₁ (u₁ v) / L₁ (u₁ v))) volume s ξ :=
    (hf.mono (Set.Icc_subset_Icc_left hαs)).intervalIntegrable_of_Icc hsξ
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [integE1_def, integE1_def, ← Real.exp_sub, Real.exp_le_one_iff]
  have hdiff : (∫ v in α₀..ξ, v * (N₁ (u₁ v) / L₁ (u₁ v))) -
      (∫ v in α₀..s, v * (N₁ (u₁ v) / L₁ (u₁ v))) =
      ∫ v in s..ξ, v * (N₁ (u₁ v) / L₁ (u₁ v)) := by linarith
  rw [show -2 * a ^ 2 * (∫ v in α₀..ξ, v * (N₁ (u₁ v) / L₁ (u₁ v))) -
      -2 * a ^ 2 * (∫ v in α₀..s, v * (N₁ (u₁ v) / L₁ (u₁ v))) =
      (-2 * a ^ 2) * ((∫ v in α₀..ξ, v * (N₁ (u₁ v) / L₁ (u₁ v))) -
        (∫ v in α₀..s, v * (N₁ (u₁ v) / L₁ (u₁ v)))) by ring, hdiff]
  have hint : 0 ≤ ∫ v in s..ξ, v * (N₁ (u₁ v) / L₁ (u₁ v)) :=
    intervalIntegral.integral_nonneg hsξ fun v hv ↦
      mul_nonneg ((hα₀.trans hαs).trans hv.1) (div_nonneg (hN₁ _) (hLpos _).le)
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg a]) hint

private lemma auxI_mul_integE1_le {a K_M L_m α₀ ξ : ℝ} {N₁ L₁ K₁ u₁ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hLm : 0 < L_m)
    (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x) (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M)
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hcK₁ : Continuous K₁)
    (hu₁ : ContinuousOn u₁ (Set.Icc α₀ ξ)) :
    auxI a N₁ L₁ K₁ α₀ ξ u₁ * integE1 a N₁ L₁ α₀ u₁ ξ ≤ K_M / α₀ := by
  have hLpos : ∀ x, 0 < L₁ x := fun x ↦ hLm.trans_le (hL₁ x)
  have hKM : 0 ≤ K_M := (hK₁ 0).1.trans (hK₁ 0).2
  let uExt := Set.IccExtend hαξ ((Set.Icc α₀ ξ).domRestrict u₁)
  have hc_uExt : Continuous uExt := (continuousOn_iff_continuous_domRestrict.mp hu₁).Icc_extend'
  have heq : ∀ x ∈ Set.Icc α₀ ξ, uExt x = u₁ x := fun x hx ↦
    Set.IccExtend_of_mem hαξ ((Set.Icc α₀ ξ).domRestrict u₁) hx
  rw [auxI_congr (fun x hx ↦ (heq x hx).symm) ⟨hαξ, le_rfl⟩,
    integE1_congr (fun x hx ↦ (heq x hx).symm) ⟨hαξ, le_rfl⟩]
  have hcE := continuous_integE1_of_continuous a α₀ hc_uExt hcN₁ hcL₁ hLpos
  have hint_l : IntervalIntegrable
      (fun s ↦ K₁ (uExt s) * (integE1 a N₁ L₁ α₀ uExt ξ / integE1 a N₁ L₁ α₀ uExt s) *
        (s ^ 2)⁻¹) volume α₀ ξ := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hαξ]
    exact (((hcK₁.comp hc_uExt).continuousOn.mul (continuousOn_const.div hcE.continuousOn
      fun _ _ ↦ (integE1_pos _ _ _ _ _ _).ne')).mul
      ((continuousOn_pow 2).inv₀ fun s hs ↦ pow_ne_zero 2 (hα₀.trans_le hs.1).ne'))
  have hint_r : IntervalIntegrable (fun s : ℝ ↦ K_M * (s ^ 2)⁻¹) volume α₀ ξ := by
    refine (ContinuousOn.intervalIntegrable ?_).const_mul _; rw [Set.uIcc_of_le hαξ]
    exact (continuousOn_pow 2).inv₀ fun s hs ↦ pow_ne_zero 2 (hα₀.trans_le hs.1).ne'
  have hrew : auxI a N₁ L₁ K₁ α₀ ξ uExt * integE1 a N₁ L₁ α₀ uExt ξ =
      ∫ s in α₀..ξ, K₁ (uExt s) *
        (integE1 a N₁ L₁ α₀ uExt ξ / integE1 a N₁ L₁ α₀ uExt s) * (s ^ 2)⁻¹ := by
    rw [auxI_def, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    field_simp [(integE1_pos a N₁ L₁ α₀ uExt s).ne']
  have hmono : ∫ s in α₀..ξ, K₁ (uExt s) *
        (integE1 a N₁ L₁ α₀ uExt ξ / integE1 a N₁ L₁ α₀ uExt s) * (s ^ 2)⁻¹ ≤
      ∫ s in α₀..ξ, K_M * (s ^ 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on hαξ hint_l hint_r fun s hs ↦ ?_
    have hdiv := integE1_div_le_one' hα₀.le hs.1 hs.2 hLpos hN₁ hcN₁ hcL₁ hc_uExt.continuousOn
      (a := a)
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (hK₁ _).1 hdiv).trans (hK₁ _).2) (inv_nonneg.mpr (sq_nonneg s))
  have hrhs : ∫ s in α₀..ξ, K_M * (s ^ 2)⁻¹ ≤ K_M / α₀ := by
    rw [intervalIntegral.integral_const_mul, integral_inv_sq hα₀ (hα₀.trans_le hαξ)]
    have hsub : 1 / α₀ - 1 / ξ ≤ 1 / α₀ := by linarith [one_div_pos.mpr (hα₀.trans_le hαξ)]
    exact (mul_le_mul_of_nonneg_left hsub hKM).trans_eq (by ring)
  rw [hrew]; exact hmono.trans hrhs

private lemma chi2Inf_ge_of_nonneg {a L_M L_m N_M : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ : ℝ} {u₂ : ℝ → ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hLm : 0 < L_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, 0 ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hu₂ : ContinuousOn u₂ (Set.Ici ξ)) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    (1 - gaussianRatio (a * ξ * √(N_M / L_m))) / (L_M * ξ) ≤ chi2Inf a N₂ L₂ ξ u₂ := by
  by_cases hNM : 0 < N_M
  · exact chi2Inf_ge ha hξ hLm hNM hL₂ hN₂ hu₂ hcN₂ hcL₂
  · have hNM0 : N_M = 0 := le_antisymm (not_lt.mp hNM) ((hN₂ 0).1.trans (hN₂ 0).2)
    have hN₂0 : ∀ x, N₂ x = 0 := fun x ↦ le_antisymm ((hN₂ x).2.trans_eq hNM0) (hN₂ x).1
    have hLM : 0 < L_M := hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)
    have hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x).1
    rw [hNM0, zero_div, Real.sqrt_zero, mul_zero, gaussianRatio_zero, sub_zero]
    have hlim_lo : Filter.Tendsto (fun η : ℝ ↦ (1 / L_M) * (1 / ξ - 1 / η)) Filter.atTop
        (𝓝 (1 / (L_M * ξ))) := by
      have hinv : Filter.Tendsto (fun η : ℝ ↦ 1 / η) Filter.atTop (𝓝 0) := by
        simpa [one_div] using
          (tendsto_inv_atTop_zero : Filter.Tendsto Inv.inv Filter.atTop (𝓝 (0 : ℝ)))
      have hlim := ((tendsto_const_nhds (x := 1 / ξ)).sub hinv).const_mul (1 / L_M)
      rwa [show (1 / L_M) * (1 / ξ - 0) = 1 / (L_M * ξ) by ring] at hlim
    refine le_of_tendsto_of_tendsto hlim_lo
      (tendsto_chi2_atTop hξ hLm (fun x ↦ (hL₂ x).1) (fun x ↦ (hN₂ x).1) hu₂ hcN₂ hcL₂
        (a := a)) ?_
    filter_upwards [Filter.eventually_ge_atTop ξ] with η hξη
    have hint_inv : IntervalIntegrable (fun v : ℝ ↦ (1 / L_M) * (v ^ 2)⁻¹) volume ξ η := by
      refine (ContinuousOn.intervalIntegrable ?_).const_mul _
      rw [Set.uIcc_of_le hξη]
      exact (continuousOn_pow 2).inv₀ fun v hv ↦ pow_ne_zero 2 (hξ.trans_le hv.1).ne'
    have hu_cc : ContinuousOn u₂ (Set.Icc ξ η) := hu₂.mono Set.Icc_subset_Ici_self
    let uExt := Set.IccExtend hξη ((Set.Icc ξ η).domRestrict u₂)
    have hc_uExt : Continuous uExt := (continuousOn_iff_continuous_domRestrict.mp hu_cc).Icc_extend'
    have heq : ∀ x ∈ Set.Icc ξ η, uExt x = u₂ x := fun x hx ↦
      Set.IccExtend_of_mem hξη ((Set.Icc ξ η).domRestrict u₂) hx
    have hE_eq : ∀ v ∈ Set.Icc ξ η, integE2 a N₂ L₂ ξ u₂ v = 1 := fun v _ ↦ by
      simp [integE2_def, hN₂0]
    have hint_chi : IntervalIntegrable (fun v ↦ integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v)))
        volume ξ η := by
      have hc_ext : ContinuousOn (fun v ↦ integE2 a N₂ L₂ ξ uExt v / (v ^ 2 * L₂ (uExt v)))
          (Set.Icc ξ η) :=
        ((continuousOn_integE2_of_continuous hξ hc_uExt hcN₂ hcL₂ hLpos).mono
          fun _ (hv : _ ∈ Set.Icc ξ η) ↦ hξ.trans_le hv.1).div
          ((continuousOn_pow 2).mul (hcL₂.comp hc_uExt).continuousOn)
          fun v hv ↦ mul_ne_zero (pow_ne_zero 2 (hξ.trans_le hv.1).ne') (hLpos _).ne'
      refine (hc_ext.intervalIntegrable_of_Icc hξη).congr fun v hv ↦ ?_
      rw [Set.uIoc_of_le hξη] at hv
      have hvm : v ∈ Set.Icc ξ η := ⟨hv.1.le, hv.2⟩
      have hE_eq' : integE2 a N₂ L₂ ξ uExt v = integE2 a N₂ L₂ ξ u₂ v := by
        rw [integE2_def, integE2_def]
        congr 2
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le hvm.1] at hτ
        rw [heq τ ⟨hτ.1, hτ.2.trans hvm.2⟩]
      change integE2 a N₂ L₂ ξ uExt v / (v ^ 2 * L₂ (uExt v)) = _
      rw [heq v hvm, hE_eq']
    rw [← integral_inv_sq hξ (hξ.trans_le hξη), ← intervalIntegral.integral_const_mul, chi2_def]
    refine intervalIntegral.integral_mono_on hξη hint_inv hint_chi fun v hv ↦ ?_
    rw [hE_eq v hv]
    calc (1 / L_M) * (v ^ 2)⁻¹ = 1 / (v ^ 2 * L_M) := by ring
      _ ≤ 1 / (v ^ 2 * L₂ (u₂ v)) :=
          div_le_div_of_nonneg_left zero_le_one (mul_pos (sq_pos_of_pos (hξ.trans_le hv.1))
            (hLpos _)) (mul_le_mul_of_nonneg_left (hL₂ _).2 (sq_nonneg v))

/-- Pointwise lower envelope bound `StefanJoule.lowerBoundZ2Rep ≤ StefanJoule.freeBoundaryZ`. -/
theorem lowerBoundZ2Rep_le_freeBoundaryZ {a k Pstar L_M L_m N_M N_m K_M α₀ ξ : ℝ}
    {N₁ N₂ L₁ L₂ K₁ K₂ u₁ u₂ : ℝ → ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ)
    (hLm : 0 < L_m) (hNm : 0 ≤ N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x) (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁)
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂)
    (hu₁ : ContinuousOn u₁ (Set.Icc α₀ ξ)) (hu₂ : ContinuousOn u₂ (Set.Ici ξ)) :
    lowerBoundZ2Rep a Pstar L_M L_m N_M α₀ ξ ≤
      freeBoundaryZ a k Pstar N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ u₁ u₂ := by
  have hξ : 0 < ξ := hα₀.trans_le hαξ
  have hLM : 0 < L_M := hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)
  have hNM : 0 ≤ N_M := (hN₁ 0).1.trans (hN₁ 0).2
  have hN₂' : ∀ x, 0 ≤ N₂ x ∧ N₂ x ≤ N_M := fun x ↦ ⟨hNm.trans (hN₂ x).1, (hN₂ x).2⟩
  have hchi_pos : 0 < chi2Inf a N₂ L₂ ξ u₂ :=
    chi2Inf_pos hξ hLm (fun x ↦ (hL₂ x).1) (fun x ↦ (hN₂' x).1) hu₂ hcN₂ hcL₂
  have hphi_nn : 0 ≤ phi2Inf a k N₂ L₂ K₂ ξ u₂ :=
    phi2Inf_nonneg hξ hLm (fun x ↦ (hL₂ x).1) (fun x ↦ (hN₂' x).1) hK₂ hu₂ hcN₂ hcL₂ hcK₂
  have hchi_ge : (1 - gaussianRatio (a * ξ * √(N_M / L_m))) / (L_M * ξ) ≤
      chi2Inf a N₂ L₂ ξ u₂ :=
    chi2Inf_ge_of_nonneg ha hξ hLm hL₂ hN₂' hu₂ hcN₂ hcL₂
  have hg_pos : 0 < 1 - gaussianRatio (a * ξ * √(N_M / L_m)) := one_sub_gaussianRatio_pos _
  have hden_pos : 0 < (1 - gaussianRatio (a * ξ * √(N_M / L_m))) / (L_M * ξ) :=
    div_pos hg_pos (mul_pos hLM hξ)
  have hterm2 : -(L_M * ξ / (1 - gaussianRatio (a * ξ * √(N_M / L_m)))) ≤
      (-1 + phi2Inf a k N₂ L₂ K₂ ξ u₂) / chi2Inf a N₂ L₂ ξ u₂ := by
    have hinv : (chi2Inf a N₂ L₂ ξ u₂)⁻¹ ≤ L_M * ξ / (1 - gaussianRatio (a * ξ * √(N_M / L_m))) :=
      (inv_anti₀ hden_pos hchi_ge).trans_eq (inv_div _ _)
    calc -(L_M * ξ / (1 - gaussianRatio (a * ξ * √(N_M / L_m))))
        ≤ -(chi2Inf a N₂ L₂ ξ u₂)⁻¹ := by linarith
      _ = -1 / chi2Inf a N₂ L₂ ξ u₂ := by ring
      _ ≤ (-1 + phi2Inf a k N₂ L₂ K₂ ξ u₂) / chi2Inf a N₂ L₂ ξ u₂ :=
          div_le_div_of_nonneg_right (by linarith) hchi_pos.le
  have hI_nn : 0 ≤ auxI a N₁ L₁ K₁ α₀ ξ u₁ :=
    intervalIntegral.integral_nonneg hαξ fun s _ ↦
      div_nonneg (hK₁ _) (mul_nonneg (sq_nonneg s) (integE1_pos _ _ _ _ _ _).le)
  have hQ_ge : α₀ ^ 2 * Pstar ≤ fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ := by
    rw [fluxQ_def]
    have hk : 0 ≤ k ^ 2 * auxI a N₁ L₁ K₁ α₀ ξ u₁ / (16 * a ^ 2 * Real.pi ^ 2) := by positivity
    linarith
  have hE_ge : Real.exp (-a ^ 2 * (N_M / L_m) * (ξ ^ 2 - α₀ ^ 2)) ≤ integE1 a N₁ L₁ α₀ u₁ ξ :=
    exp_neg_le_integE1' hα₀.le hαξ hLm hNM hL₁ (fun x ↦ (hN₁ x).2) hcN₁ hcL₁ hu₁
  have hterm1 : α₀ ^ 2 * Pstar * Real.exp (-a ^ 2 * (N_M / L_m) * (ξ ^ 2 - α₀ ^ 2)) ≤
      fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ * integE1 a N₁ L₁ α₀ u₁ ξ :=
    mul_le_mul hQ_ge hE_ge (Real.exp_pos _).le (by linarith [show 0 ≤ α₀ ^ 2 * Pstar by positivity])
  rw [lowerBoundZ2Rep_def, freeBoundaryZ_def]
  linarith

/-- Sharpened pointwise upper bound `freeBoundaryZ ≤ upperBoundZ1Rep ... - L_m * ξ`. -/
theorem freeBoundaryZ_le_upperBoundZ1Rep_sub
    {a k Pstar K_M L_M L_m N_M α₀ xiHat ξ : ℝ} {N₁ N₂ L₁ L₂ K₁ K₂ u₁ u₂ : ℝ → ℝ}
    (ha : 0 < a) (hP : 0 ≤ Pstar) (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hξhat : ξ ≤ xiHat)
    (hLm : 0 < L_m) (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, 0 ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hcK₁ : Continuous K₁)
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂)
    (hu₁ : ContinuousOn u₁ (Set.Icc α₀ ξ)) (hu₂ : ContinuousOn u₂ (Set.Ici ξ)) :
    freeBoundaryZ a k Pstar N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ u₁ u₂ ≤
      upperBoundZ1Rep a k Pstar K_M L_M L_m N_M α₀ xiHat ξ - L_m * ξ := by
  have hξ : 0 < ξ := hα₀.trans_le hαξ
  have hLM : 0 < L_M := hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)
  have hNM : 0 ≤ N_M := (hN₂ 0).1.trans (hN₂ 0).2
  have hKM : 0 ≤ K_M := (hK₁ 0).1.trans (hK₁ 0).2
  have hL₁pos : ∀ x, 0 < L₁ x := fun x ↦ hLm.trans_le (hL₁ x)
  have hchi_pos : 0 < chi2Inf a N₂ L₂ ξ u₂ :=
    chi2Inf_pos hξ hLm (fun x ↦ (hL₂ x).1) (fun x ↦ (hN₂ x).1) hu₂ hcN₂ hcL₂
  have hchi_inv : chi2Inf a N₂ L₂ ξ u₂ ≤ 1 / (L_m * ξ) :=
    chi2Inf_le_inv hξ hLm (fun x ↦ (hL₂ x).1) (fun x ↦ (hN₂ x).1) hu₂ hcN₂ hcL₂
  have hneg_inv : -1 / chi2Inf a N₂ L₂ ξ u₂ ≤ -(L_m * ξ) := by
    have h1 : L_m * ξ ≤ (chi2Inf a N₂ L₂ ξ u₂)⁻¹ := by
      have h := inv_anti₀ hchi_pos hchi_inv
      rwa [one_div, inv_inv] at h
    linarith [show -1 / chi2Inf a N₂ L₂ ξ u₂ = -(chi2Inf a N₂ L₂ ξ u₂)⁻¹ by ring]
  have hchi_ge : (1 - gaussianRatio (a * ξ * √(N_M / L_m))) / (L_M * ξ) ≤
      chi2Inf a N₂ L₂ ξ u₂ :=
    chi2Inf_ge_of_nonneg ha hξ hLm hL₂ hN₂ hu₂ hcN₂ hcL₂
  have hg_mono : gaussianRatio (a * ξ * √(N_M / L_m)) ≤
      gaussianRatio (a * xiHat * √(N_M / L_m)) := by
    refine monotone_gaussianRatio ?_
    have hcoeff : 0 ≤ a * √(N_M / L_m) := by positivity
    rw [show a * ξ * √(N_M / L_m) = (a * √(N_M / L_m)) * ξ by ring,
      show a * xiHat * √(N_M / L_m) = (a * √(N_M / L_m)) * xiHat by ring]
    exact mul_le_mul_of_nonneg_left hξhat hcoeff
  have hg_hat_pos : 0 < 1 - gaussianRatio (a * xiHat * √(N_M / L_m)) :=
    one_sub_gaussianRatio_pos _
  have hchi_hat_ge : (1 - gaussianRatio (a * xiHat * √(N_M / L_m))) / (L_M * ξ) ≤
      chi2Inf a N₂ L₂ ξ u₂ :=
    (div_le_div_of_nonneg_right (by linarith) (mul_pos hLM hξ).le).trans hchi_ge
  have hphi_le : phi2Inf a k N₂ L₂ K₂ ξ u₂ ≤
      k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m * ξ ^ 2) :=
    phi2Inf_le hξ hLm (fun x ↦ (hL₂ x).1) (fun x ↦ (hN₂ x).1) hK₂ hu₂ hcN₂ hcL₂ hcK₂
  have hphi_div : phi2Inf a k N₂ L₂ K₂ ξ u₂ / chi2Inf a N₂ L₂ ξ u₂ ≤
      (k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2)) *
        (L_M / (L_m * ξ * (1 - gaussianRatio (a * xiHat * √(N_M / L_m))))) := by
    have hdiv := div_le_div₀ (by positivity) hphi_le
      (div_pos hg_hat_pos (mul_pos hLM hξ)) hchi_hat_ge
    refine hdiv.trans_eq ?_
    field_simp [ha.ne', Real.pi_ne_zero, hLm.ne', hξ.ne', hg_hat_pos.ne']
  have hE1_le : integE1 a N₁ L₁ α₀ u₁ ξ ≤ 1 :=
    integE1_le_one' hα₀.le hαξ hL₁pos hN₁
  have hIE_le : auxI a N₁ L₁ K₁ α₀ ξ u₁ * integE1 a N₁ L₁ α₀ u₁ ξ ≤ K_M / α₀ :=
    auxI_mul_integE1_le hα₀ hαξ hLm hL₁ hN₁ hK₁ hcN₁ hcL₁ hcK₁ hu₁
  have hQ_le : fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ u₁ * integE1 a N₁ L₁ α₀ u₁ ξ ≤
      α₀ ^ 2 * Pstar + (k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2)) * (1 / α₀) := by
    rw [fluxQ_def, add_mul]
    have h1 : α₀ ^ 2 * Pstar * integE1 a N₁ L₁ α₀ u₁ ξ ≤ α₀ ^ 2 * Pstar :=
      mul_le_of_le_one_right (by positivity) hE1_le
    have h2 : k ^ 2 * auxI a N₁ L₁ K₁ α₀ ξ u₁ / (16 * a ^ 2 * Real.pi ^ 2) *
          integE1 a N₁ L₁ α₀ u₁ ξ ≤
        (k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2)) * (1 / α₀) := by
      have hc : 0 ≤ k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) := by positivity
      calc k ^ 2 * auxI a N₁ L₁ K₁ α₀ ξ u₁ / (16 * a ^ 2 * Real.pi ^ 2) *
            integE1 a N₁ L₁ α₀ u₁ ξ
          = (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) *
              (auxI a N₁ L₁ K₁ α₀ ξ u₁ * integE1 a N₁ L₁ α₀ u₁ ξ) := by ring
        _ ≤ (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * (K_M / α₀) :=
            mul_le_mul_of_nonneg_left hIE_le hc
        _ = (k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2)) * (1 / α₀) := by ring
    exact add_le_add h1 h2
  rw [freeBoundaryZ_def, upperBoundZ1Rep_def, add_div]
  linarith

/-- Strict pointwise upper bound `freeBoundaryZ < upperBoundZ1Rep`. -/
theorem freeBoundaryZ_lt_upperBoundZ1Rep
    {a k Pstar K_M L_M L_m N_M α₀ xiHat ξ : ℝ} {N₁ N₂ L₁ L₂ K₁ K₂ u₁ u₂ : ℝ → ℝ}
    (ha : 0 < a) (hP : 0 ≤ Pstar) (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hξhat : ξ ≤ xiHat)
    (hLm : 0 < L_m) (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, 0 ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hcK₁ : Continuous K₁)
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂)
    (hu₁ : ContinuousOn u₁ (Set.Icc α₀ ξ)) (hu₂ : ContinuousOn u₂ (Set.Ici ξ)) :
    freeBoundaryZ a k Pstar N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ u₁ u₂ <
      upperBoundZ1Rep a k Pstar K_M L_M L_m N_M α₀ xiHat ξ := by
  have h1 := freeBoundaryZ_le_upperBoundZ1Rep_sub (k := k) ha hP hα₀ hαξ hξhat hLm hL₁ hN₁ hK₁
    hL₂ hN₂ hK₂ hcN₁ hcL₁ hcK₁ hcN₂ hcL₂ hcK₂ hu₁ hu₂
  have hLmξ : 0 < L_m * ξ := mul_pos hLm (hα₀.trans_le hαξ)
  linarith

/-! ### Branch continuity and existence of the free boundary -/

/-- Branch-defined family `ξ ↦ solidSol ... ξ` on `[α₀, xiBar2Rep)` matching
`StefanJoule.continuousOn_chi2Inf_solidSol` and `StefanJoule.continuousOn_phi2Inf_solidSol`. -/
def solidSolBranch {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (ha : 0 < a) (hα₀ : 0 < α₀) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hN₂lip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hL₂lip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hK₂lip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hpos₂ : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1)
    (ξ : ℝ) : ℝ → ℝ :=
  if h : α₀ ≤ ξ ∧ ξ < xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ then
    solidSol ha hα₀ h.1 hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip
      (epsilon2Rep_lt_one ha hα₀ ((hK₂ 0).1.trans (hK₂ 0).2)
        (hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)) hLm
        (hNm.trans_le ((hN₂ 0).1.trans (hN₂ 0).2)) hNm
        (by simpa only [sub_zero, abs_one, mul_one] using
          (abs_nonneg (L₂ 1 - L₂ 0)).trans (hL₂lip 1 0))
        hpos₂ hε h.1 h.2)
  else 0

/-- Defining formula for `StefanJoule.solidSolBranch`. -/
theorem solidSolBranch_def {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (ha : 0 < a) (hα₀ : 0 < α₀) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hN₂lip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hL₂lip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hK₂lip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hpos₂ : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1)
    (ξ : ℝ) :
    solidSolBranch ha hα₀ hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip hpos₂ hε ξ =
      if h : α₀ ≤ ξ ∧ ξ < xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ then
        solidSol ha hα₀ h.1 hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip
          (epsilon2Rep_lt_one ha hα₀ ((hK₂ 0).1.trans (hK₂ 0).2)
            (hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)) hLm
            (hNm.trans_le ((hN₂ 0).1.trans (hN₂ 0).2)) hNm
            (by simpa only [sub_zero, abs_one, mul_one] using
              (abs_nonneg (L₂ 1 - L₂ 0)).trans (hL₂lip 1 0))
            hpos₂ hε h.1 h.2)
      else 0 := rfl

/-- On `[α₀, xiBar2Rep)`, `StefanJoule.solidSolBranch` agrees with `StefanJoule.solidSol`. -/
theorem solidSolBranch_eq {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (ha : 0 < a) (hα₀ : 0 < α₀) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hN₂lip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hL₂lip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hK₂lip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hpos₂ : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1)
    (hαξ : α₀ ≤ ξ)
    (hzbar : ξ < xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀) :
    solidSolBranch ha hα₀ hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip hpos₂ hε ξ =
      solidSol ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip
        (epsilon2Rep_lt_one ha hα₀ ((hK₂ 0).1.trans (hK₂ 0).2)
          (hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)) hLm
          (hNm.trans_le ((hN₂ 0).1.trans (hN₂ 0).2)) hNm
          (by simpa only [sub_zero, abs_one, mul_one] using
            (abs_nonneg (L₂ 1 - L₂ 0)).trans (hL₂lip 1 0))
          hpos₂ hε hαξ hzbar) :=
  dite_eq_left ⟨hαξ, hzbar⟩

/-- Global spatial continuity of `StefanJoule.solidSolBranch ... ξ` for
`ξ ∈ [α₀, xiBar2Rep)`. -/
theorem solidSolBranch_continuous {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (ha : 0 < a) (hα₀ : 0 < α₀) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hN₂lip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hL₂lip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hK₂lip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hpos₂ : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1)
    (hαξ : α₀ ≤ ξ)
    (hzbar : ξ < xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀) :
    Continuous (solidSolBranch ha hα₀ hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip hpos₂ hε ξ) := by
  rw [solidSolBranch_eq ha hα₀ hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip hpos₂ hε hαξ hzbar]
  exact solidSol_continuous _ _ _ _ _ _ _ _ _ _ _ _

/-- Continuity of `ξ ↦ StefanJoule.freeBoundaryZ ... (liquidSol ... ξ) (solidSolBranch ... ξ)`
on `(α₀, xiHatRep ...)`. -/
theorem continuousOn_freeBoundaryZ_sol
    {a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ}
    {N₁ N₂ L₁ L₂ K₁ K₂ : ℝ → ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNm : 0 < N_m) (hLt₁ : 0 < Ltilde₁)
    (hα₀ : 0 < α₀) (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|)
    (hN₂lip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hL₂lip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hK₂lip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hpos₂ : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1) :
    ContinuousOn
      (fun ξ ↦ freeBoundaryZ a k Pstar N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ
        (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ)
        (solidSolBranch ha hα₀ hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip hpos₂ hε ξ))
      (Set.Ioo α₀ (xiHatRep a k Pstar K_M L_M L_m N_M N_m
        Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀)) := by
  have hNM : 0 < N_M := hNm.trans_le ((hN₂ 0).1.trans (hN₂ 0).2)
  have hcN₂ := continuous_of_abs_sub_le hN₂lip
  have hcL₂ := continuous_of_abs_sub_le hL₂lip
  set xiHat := xiHatRep a k Pstar K_M L_M L_m N_M N_m
    Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀
  set U := solidSolBranch ha hα₀ hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip hpos₂ hε
  have hsub1 : Set.Ioo α₀ xiHat ⊆
      Set.Ioo α₀ (xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀) :=
    fun _ hξ ↦ ⟨hξ.1, hξ.2.trans_le (xiHatRep_le_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)⟩
  have hsub2 : Set.Ioo α₀ xiHat ⊆
      Set.Ico α₀ (xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀) :=
    fun _ hξ ↦ ⟨hξ.1.le, hξ.2.trans_le (xiHatRep_le_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)⟩
  have hQ := (continuousOn_fluxQ_liquidSol ha hP hLm hNM hLt₁ hα₀ hL₁ hN₁ hK₁
    hN₁lip hL₁lip hK₁lip).mono hsub1
  have hE1 := (continuousOn_integE1_liquidSol ha hP hLm hNM hLt₁ hα₀ hL₁ hN₁ hK₁
    hN₁lip hL₁lip hK₁lip).mono hsub1
  have hU_eq : ∀ ξ (hαξ : α₀ ≤ ξ)
      (hzbar : ξ < xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀),
      ∀ η ∈ Set.Ici ξ, U ξ η = solidSol ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip
        (epsilon2Rep_lt_one ha hα₀ ((hK₂ 0).1.trans (hK₂ 0).2)
          (hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)) hLm hNM hNm (lip_nonneg hL₂lip)
          hpos₂ hε hαξ hzbar) η := by
    intro ξ hαξ hzbar η _
    dsimp only [U]
    rw [solidSolBranch_eq ha hα₀ hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip hpos₂ hε hαξ hzbar]
  have hchi2 := (continuousOn_chi2Inf_solidSol ha hα₀ hLm hNm hL₂ hN₂ hK₂
    hN₂lip hL₂lip hK₂lip hpos₂ hε hU_eq).mono hsub2
  have hphi2 := (continuousOn_phi2Inf_solidSol ha hα₀ hLm hNm hL₂ hN₂ hK₂
    hN₂lip hL₂lip hK₂lip hpos₂ hε hU_eq).mono hsub2
  have hchi2_ne : ∀ ξ ∈ Set.Ioo α₀ xiHat, chi2Inf a N₂ L₂ ξ (U ξ) ≠ 0 := fun ξ hξ ↦ by
    have hmem := hsub2 hξ
    have hcontU := solidSolBranch_continuous ha hα₀ hLm hNm hL₂ hN₂ hK₂
      hN₂lip hL₂lip hK₂lip hpos₂ hε hmem.1 hmem.2
    exact (chi2Inf_pos (hα₀.trans hξ.1) hLm (fun x ↦ (hL₂ x).1)
      (fun x ↦ hNm.le.trans (hN₂ x).1) hcontU.continuousOn hcN₂ hcL₂).ne'
  rw [funext fun ξ ↦ freeBoundaryZ_def a k Pstar N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ
    (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ) (U ξ)]
  exact ((continuousOn_const.add hphi2).div hchi2 hchi2_ne).add (hQ.mul hE1)

/-- Existence of a free boundary `ξstar ∈ (α₀, xiHatRep ...)` solving
`StefanJoule.freeBoundaryZ ... = M * ξstar ^ 3`. -/
theorem exists_xi_freeBoundaryZ
    {a k Pstar M K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ}
    {N₁ N₂ L₁ L₂ K₁ K₂ : ℝ → ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hα₀ : 0 < α₀)
    (hLm : 0 < L_m) (hNm : 0 < N_m) (hLt₁ : 0 < Ltilde₁)
    (hpos₂ : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|)
    (hN₂lip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hL₂lip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hK₂lip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1)
    (hZ1 : upperBoundZ1Rep a k Pstar K_M L_M L_m N_M α₀
        (xiHatRep a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀)
        (xiHatRep a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀)
      ≤ M * (xiHatRep a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂
        Ktilde₂ α₀) ^ 3)
    (hZ2 : M * α₀ ^ 3 < lowerBoundZ2Rep a Pstar L_M L_m N_M α₀ α₀) :
    ∃ ξstar, ∃ hξ : ξstar ∈ Set.Ioo α₀
        (xiHatRep a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂
          α₀),
      freeBoundaryZ a k Pstar N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξstar
        (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξstar)
        (solidSol ha hα₀ hξ.1.le hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip
          (epsilon2Rep_lt_one ha hα₀ ((hK₂ 0).1.trans (hK₂ 0).2)
            (hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)) hLm
            (hNm.trans_le ((hN₂ 0).1.trans (hN₂ 0).2)) hNm
            (by simpa only [sub_zero, abs_one, mul_one] using
              (abs_nonneg (L₂ 1 - L₂ 0)).trans (hL₂lip 1 0))
            hpos₂ hε hξ.1.le (hξ.2.trans_le (xiHatRep_le_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))))
        = M * ξstar ^ 3 := by
  have hKM : 0 ≤ K_M := (hK₁ 0).1.trans (hK₁ 0).2
  have hLM : 0 < L_M := hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)
  have hNM : 0 < N_M := hNm.trans_le ((hN₂ 0).1.trans (hN₂ 0).2)
  have hNt₁ : 0 ≤ Ntilde₁ := lip_nonneg hN₁lip
  have hKt₁ : 0 ≤ Ktilde₁ := lip_nonneg hK₁lip
  have hLt₂ : 0 ≤ Ltilde₂ := lip_nonneg hL₂lip
  have hcN₁ := continuous_of_abs_sub_le hN₁lip; have hcL₁ := continuous_of_abs_sub_le hL₁lip
  have hcK₁ := continuous_of_abs_sub_le hK₁lip; have hcN₂ := continuous_of_abs_sub_le hN₂lip
  have hcL₂ := continuous_of_abs_sub_le hL₂lip; have hcK₂ := continuous_of_abs_sub_le hK₂lip
  set xiHat := xiHatRep a k Pstar K_M L_M L_m N_M N_m
    Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀
  have hxiHat : α₀ < xiHat :=
    xiHatRep_gt ha hP hKM hLM hLm hNM hNm hNt₁ hLt₁ hKt₁ hLt₂ hpos₂ hα₀ hε
  set U := solidSolBranch ha hα₀ hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip hpos₂ hε
  set g : ℝ → ℝ := fun ξ ↦
    freeBoundaryZ a k Pstar N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξ (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ) (U ξ) -
      M * ξ ^ 3
  have hg_cont : ContinuousOn g (Set.Ioo α₀ xiHat) :=
    (continuousOn_freeBoundaryZ_sol ha hP hLm hNm hLt₁ hα₀ hL₁ hN₁ hK₁ hL₂ hN₂ hK₂
      hN₁lip hL₁lip hK₁lip hN₂lip hL₂lip hK₂lip hpos₂ hε).sub
      (continuous_const.mul (continuous_pow 3)).continuousOn
  let f₂ : ℝ → ℝ := fun ξ ↦ lowerBoundZ2Rep a Pstar L_M L_m N_M α₀ ξ - M * ξ ^ 3
  have hf₂_cont : ContinuousOn f₂ (Set.Ici α₀) :=
    (continuousOn_lowerBoundZ2Rep a Pstar L_M L_m N_M α₀).sub
      (continuous_const.mul (continuous_pow 3)).continuousOn
  have hf₂_pos : 0 < f₂ α₀ := sub_pos.mpr hZ2
  obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hf₂_cont α₀ Set.self_mem_Ici).tendsto (f₂ α₀) hf₂_pos
  set a₁ : ℝ := α₀ + min (δ₁ / 2) ((xiHat - α₀) / 3)
  have ha₁_Ioo : a₁ ∈ Set.Ioo α₀ xiHat := by
    have hmin_pos : 0 < min (δ₁ / 2) ((xiHat - α₀) / 3) := lt_min (half_pos hδ₁) (by linarith)
    have hmin_le : min (δ₁ / 2) ((xiHat - α₀) / 3) ≤ (xiHat - α₀) / 3 := min_le_right _ _
    exact ⟨by dsimp only [a₁]; linarith, by dsimp only [a₁]; linarith⟩
  have ha₁_pos : 0 < f₂ a₁ := by
    have hdist : dist a₁ α₀ < δ₁ := by
      rw [Real.dist_eq, show a₁ - α₀ = min (δ₁ / 2) ((xiHat - α₀) / 3) by dsimp only [a₁]; ring,
        abs_of_pos (lt_min (half_pos hδ₁) (by linarith))]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    have hball := hδ₁_ball ha₁_Ioo.1.le hdist
    rw [Real.dist_eq] at hball; linarith [abs_sub_lt_iff.mp hball |>.2]
  have hga₁_pos : 0 < g a₁ := by
    have ha₁_bar2 : a₁ < xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ :=
      ha₁_Ioo.2.trans_le (xiHatRep_le_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    have hcontU := solidSolBranch_continuous ha hα₀ hLm hNm hL₂ hN₂ hK₂
      hN₂lip hL₂lip hK₂lip hpos₂ hε ha₁_Ioo.1.le ha₁_bar2
    have hlb := lowerBoundZ2Rep_le_freeBoundaryZ (k := k) ha hP hα₀ ha₁_Ioo.1.le hLm hNm.le hL₂
      hN₂ hK₂ (fun x ↦ (hK₁ x).1) hL₁ hN₁ hcN₁ hcL₁ hcN₂ hcL₂ hcK₂
      (liquidSol_continuousOn a k Pstar N₁ L₁ K₁ α₀ a₁) hcontU.continuousOn
    dsimp only [g, f₂] at ha₁_pos ⊢; linarith
  let f₁ : ℝ → ℝ := fun ξ ↦
    (upperBoundZ1Rep a k Pstar K_M L_M L_m N_M α₀ xiHat ξ - L_m * ξ) - M * ξ ^ 3
  have hf₁_cont : ContinuousOn f₁ (Set.Ici α₀) :=
    ((continuousOn_upperBoundZ1Rep a k Pstar K_M L_M L_m N_M xiHat hα₀).sub
      (continuous_const.mul continuous_id).continuousOn).sub
      (continuous_const.mul (continuous_pow 3)).continuousOn
  have hf₁_neg : f₁ xiHat < 0 := by
    have hLmξ : 0 < L_m * xiHat := mul_pos hLm (hα₀.trans hxiHat)
    dsimp only [f₁]; linarith
  obtain ⟨δ₂, hδ₂, hδ₂_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hf₁_cont xiHat hxiHat.le).tendsto (-f₁ xiHat) (neg_pos.mpr hf₁_neg)
  set b₁ : ℝ := xiHat - min (δ₂ / 2) ((xiHat - a₁) / 2)
  have ha₁b₁ : a₁ < b₁ := by
    have hle : min (δ₂ / 2) ((xiHat - a₁) / 2) ≤ (xiHat - a₁) / 2 := min_le_right _ _
    dsimp only [b₁]; linarith [ha₁_Ioo.2]
  have hb₁_Ioo : b₁ ∈ Set.Ioo α₀ xiHat := by
    have hmin_pos : 0 < min (δ₂ / 2) ((xiHat - a₁) / 2) :=
      lt_min (half_pos hδ₂) (by linarith [ha₁_Ioo.2])
    exact ⟨ha₁_Ioo.1.trans ha₁b₁, by dsimp only [b₁]; linarith⟩
  have hb₁_neg : f₁ b₁ < 0 := by
    have hdist : dist b₁ xiHat < δ₂ := by
      rw [Real.dist_eq, show b₁ - xiHat = -min (δ₂ / 2) ((xiHat - a₁) / 2) by
        dsimp only [b₁]; ring, abs_neg,
        abs_of_pos (lt_min (half_pos hδ₂) (by linarith [ha₁_Ioo.2]))]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₂)
    have hball := hδ₂_ball hb₁_Ioo.1.le hdist
    rw [Real.dist_eq] at hball; linarith [abs_sub_lt_iff.mp hball |>.1]
  have hgb₁_neg : g b₁ < 0 := by
    have hb₁_bar2 : b₁ < xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ :=
      hb₁_Ioo.2.trans_le (xiHatRep_le_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    have hcontU := solidSolBranch_continuous ha hα₀ hLm hNm hL₂ hN₂ hK₂
      hN₂lip hL₂lip hK₂lip hpos₂ hε hb₁_Ioo.1.le hb₁_bar2
    have hub := freeBoundaryZ_le_upperBoundZ1Rep_sub (k := k) ha hP.le hα₀ hb₁_Ioo.1.le
      hb₁_Ioo.2.le hLm hL₁ (fun x ↦ (hN₁ x).1) hK₁ hL₂
      (fun x ↦ ⟨hNm.le.trans (hN₂ x).1, (hN₂ x).2⟩) hK₂ hcN₁ hcL₁ hcK₁ hcN₂ hcL₂ hcK₂
      (liquidSol_continuousOn a k Pstar N₁ L₁ K₁ α₀ b₁) hcontU.continuousOn
    dsimp only [g, f₁] at hb₁_neg ⊢; linarith
  have hIcc_sub : Set.Icc a₁ b₁ ⊆ Set.Ioo α₀ xiHat := fun x hx ↦
    ⟨ha₁_Ioo.1.trans_le hx.1, hx.2.trans_lt hb₁_Ioo.2⟩
  obtain ⟨ξstar, hξ_Icc, hξ_eq⟩ := intermediate_value_Icc' ha₁b₁.le (hg_cont.mono hIcc_sub)
    ⟨hgb₁_neg.le, hga₁_pos.le⟩
  have hξ_Ioo : ξstar ∈ Set.Ioo α₀ xiHat := hIcc_sub hξ_Icc
  refine ⟨ξstar, hξ_Ioo, ?_⟩
  have hU_eq := solidSolBranch_eq ha hα₀ hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip hpos₂ hε
    hξ_Ioo.1.le (hξ_Ioo.2.trans_le (xiHatRep_le_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
  dsimp only [g] at hξ_eq
  rw [← hU_eq]; exact sub_eq_zero.mp hξ_eq

/-! ### Full integral system and Stefan PDE existence theorems -/

/-- Dimensionless existence of a full integral-system solution `(ξstar, u₁, u₂)` with
`ξstar ∈ (α₀, xiHatRep ...)`. -/
theorem exists_integralSystemSolution_of_bounds
    {a k Pstar M K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ}
    {N₁ N₂ L₁ L₂ K₁ K₂ : ℝ → ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hα₀ : 0 < α₀)
    (hLm : 0 < L_m) (hNm : 0 < N_m) (hLt₁ : 0 < Ltilde₁)
    (hpos₂ : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|)
    (hN₂lip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hL₂lip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hK₂lip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1)
    (hZ1 : upperBoundZ1Rep a k Pstar K_M L_M L_m N_M α₀
        (xiHatRep a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀)
        (xiHatRep a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ α₀)
      ≤ M * (xiHatRep a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂
        Ktilde₂ α₀) ^ 3)
    (hZ2 : M * α₀ ^ 3 < lowerBoundZ2Rep a Pstar L_M L_m N_M α₀ α₀) :
    ∃ ξstar ∈ Set.Ioo α₀
        (xiHatRep a k Pstar K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂
          α₀),
      ∃ u₁ u₂ : ℝ → ℝ,
        IsIntegralSystemSolution a k Pstar M N₁ N₂ L₁ L₂ K₁ K₂ α₀ ξstar u₁ u₂ := by
  have hNM : 0 < N_M := hNm.trans_le ((hN₂ 0).1.trans (hN₂ 0).2)
  obtain ⟨ξstar, hξ, hfb⟩ := exists_xi_freeBoundaryZ ha hP hα₀ hLm hNm hLt₁ hpos₂
    hL₁ hN₁ hK₁ hL₂ hN₂ hK₂ hN₁lip hL₁lip hK₁lip hN₂lip hL₂lip hK₂lip hε hZ1 hZ2
  have hεξ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξstar < 1 :=
    epsilon2Rep_lt_one ha hα₀ ((hK₂ 0).1.trans (hK₂ 0).2)
      (hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)) hLm hNM hNm (lip_nonneg hL₂lip)
      hpos₂ hε hξ.1.le (hξ.2.trans_le (xiHatRep_le_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
  refine ⟨ξstar, hξ, liquidSol a k Pstar N₁ L₁ K₁ α₀ ξstar,
    solidSol ha hα₀ hξ.1.le hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip hεξ, ?_⟩
  refine ⟨hξ.1, liquidSol_continuousOn a k Pstar N₁ L₁ K₁ α₀ ξstar,
    (solidSol_continuous ha hα₀ hξ.1.le hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip
      hεξ).continuousOn,
    solidSol_tendsto_atTop ha hα₀ hξ.1.le hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip hεξ,
    fun η hη ↦ liquidSol_eq ha hP hLm hNM hLt₁ hα₀ hL₁ hN₁ hK₁ hN₁lip hL₁lip hK₁lip hξ.1
      (hξ.2.trans_le (xiHatRep_le_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) hη,
    solidSol_eq ha hα₀ hξ.1.le hLm hNm hL₂ hN₂ hK₂ hN₂lip hL₂lip hK₂lip hεξ, ?_⟩
  simpa only [freeBoundaryZ_def] using hfb

/-- Physical-parameter existence of a solution `(ξstar, u₁, u₂)` to the coupled integral system.
-/
theorem exists_integralSystemSolution
    {a θm θb θion lamB Lb γb P k lm γm K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁
      Ntilde₂ Ltilde₂ Ktilde₂ : ℝ}
    {c₁ c₂ γ₁ γ₂ lam₁ lam₂ ρ₁ ρ₂ : ℝ → ℝ}
    (ha : 0 < a) (hθm : 0 < θm) (hLb : 0 < Lb) (hγb : 0 < γb) (hlamB : 0 < lamB)
    (hθb : θb < θion) (hP : criticalPower a θb θion lamB Lb γb ≤ P)
    (hLm : 0 < L_m) (hNm : 0 < N_m) (hLt₁ : 0 < Ltilde₁)
    (hpos₂ : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hL₁ : ∀ x, L_m ≤ dimlessL lam₁ θm x)
    (hN₁ : ∀ x, 0 ≤ dimlessN c₁ γ₁ θm x ∧ dimlessN c₁ γ₁ θm x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ dimlessK ρ₁ θm x ∧ dimlessK ρ₁ θm x ≤ K_M)
    (hL₂ : ∀ x, L_m ≤ dimlessL lam₂ θm x ∧ dimlessL lam₂ θm x ≤ L_M)
    (hN₂ : ∀ x, N_m ≤ dimlessN c₂ γ₂ θm x ∧ dimlessN c₂ γ₂ θm x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ dimlessK ρ₂ θm x ∧ dimlessK ρ₂ θm x ≤ K_M)
    (hN₁lip : ∀ x y, |dimlessN c₁ γ₁ θm x - dimlessN c₁ γ₁ θm y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |dimlessL lam₁ θm x - dimlessL lam₁ θm y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |dimlessK ρ₁ θm x - dimlessK ρ₁ θm y| ≤ Ktilde₁ * |x - y|)
    (hN₂lip : ∀ x y, |dimlessN c₂ γ₂ θm x - dimlessN c₂ γ₂ θm y| ≤ Ntilde₂ * |x - y|)
    (hL₂lip : ∀ x y, |dimlessL lam₂ θm x - dimlessL lam₂ θm y| ≤ Ltilde₂ * |x - y|)
    (hK₂lip : ∀ x y, |dimlessK ρ₂ θm x - dimlessK ρ₂ θm y| ≤ Ktilde₂ * |x - y|)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂
      (alpha0 a θb θion lamB Lb γb P) (alpha0 a θb θion lamB Lb γb P) < 1)
    (hZ1 : upperBoundZ1Rep a k (pStar a θm θb θion lamB Lb γb P) K_M L_M L_m N_M
        (alpha0 a θb θion lamB Lb γb P)
        (xiHatRep a k (pStar a θm θb θion lamB Lb γb P) K_M L_M L_m N_M N_m
          Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ (alpha0 a θb θion lamB Lb γb P))
        (xiHatRep a k (pStar a θm θb θion lamB Lb γb P) K_M L_M L_m N_M N_m
          Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ (alpha0 a θb θion lamB Lb γb P))
      ≤ stefanM a θm lm γm * (xiHatRep a k (pStar a θm θb θion lamB Lb γb P) K_M L_M L_m N_M N_m
        Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ (alpha0 a θb θion lamB Lb γb P)) ^ 3)
    (hZ2 : stefanM a θm lm γm * (alpha0 a θb θion lamB Lb γb P) ^ 3 <
      lowerBoundZ2Rep a (pStar a θm θb θion lamB Lb γb P) L_M L_m N_M
        (alpha0 a θb θion lamB Lb γb P) (alpha0 a θb θion lamB Lb γb P)) :
    ∃ ξstar ∈ Set.Ioo (alpha0 a θb θion lamB Lb γb P)
        (xiHatRep a k (pStar a θm θb θion lamB Lb γb P) K_M L_M L_m N_M N_m
          Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ (alpha0 a θb θion lamB Lb γb P)),
      ∃ u₁ u₂ : ℝ → ℝ,
        IsIntegralSystemSolution a k (pStar a θm θb θion lamB Lb γb P) (stefanM a θm lm γm)
          (dimlessN c₁ γ₁ θm) (dimlessN c₂ γ₂ θm) (dimlessL lam₁ θm) (dimlessL lam₂ θm)
          (dimlessK ρ₁ θm) (dimlessK ρ₂ θm) (alpha0 a θb θion lamB Lb γb P) ξstar u₁ u₂ := by
  have hα₀ : 0 < alpha0 a θb θion lamB Lb γb P := alpha0_pos ha hLb hγb hlamB hθb hP
  have hθ0 : 0 < θion - θb := sub_pos.mpr hθb
  have hcrit : 0 < criticalPower a θb θion lamB Lb γb := by
    rw [criticalPower_def]
    have hpi := Real.pi_pos
    positivity
  have hPstar : 0 < pStar a θm θb θion lamB Lb γb P := pStar_pos (hcrit.trans_le hP) hθm
  exact exists_integralSystemSolution_of_bounds ha hPstar hα₀ hLm hNm hLt₁ hpos₂
    hL₁ hN₁ hK₁ hL₂ hN₂ hK₂ hN₁lip hL₁lip hK₁lip hN₂lip hL₂lip hK₂lip hε hZ1 hZ2

/-- Physical-parameter existence of a solution `(ξstar, u₁, u₂)` to the coupled integral system
whose similarity lift solves the full three-phase moving-boundary Joule-heated Stefan PDE problem.
-/
theorem exists_stefanPDESolution
    {a θm θb θion lamB Lb γb P k lm γm K_M L_M L_m N_M N_m Ntilde₁ Ltilde₁ Ktilde₁
      Ntilde₂ Ltilde₂ Ktilde₂ : ℝ}
    {c₁ c₂ γ₁ γ₂ lam₁ lam₂ ρ₁ ρ₂ : ℝ → ℝ}
    (ha : 0 < a) (hθm : 0 < θm) (hLb : 0 < Lb) (hγb : 0 < γb) (hlamB : 0 < lamB)
    (hθb : θb < θion) (hP : criticalPower a θb θion lamB Lb γb ≤ P)
    (hLm : 0 < L_m) (hNm : 0 < N_m) (hLt₁ : 0 < Ltilde₁)
    (hpos₂ : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hL₁ : ∀ x, L_m ≤ dimlessL lam₁ θm x)
    (hN₁ : ∀ x, 0 ≤ dimlessN c₁ γ₁ θm x ∧ dimlessN c₁ γ₁ θm x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ dimlessK ρ₁ θm x ∧ dimlessK ρ₁ θm x ≤ K_M)
    (hL₂ : ∀ x, L_m ≤ dimlessL lam₂ θm x ∧ dimlessL lam₂ θm x ≤ L_M)
    (hN₂ : ∀ x, N_m ≤ dimlessN c₂ γ₂ θm x ∧ dimlessN c₂ γ₂ θm x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ dimlessK ρ₂ θm x ∧ dimlessK ρ₂ θm x ≤ K_M)
    (hN₁lip : ∀ x y, |dimlessN c₁ γ₁ θm x - dimlessN c₁ γ₁ θm y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |dimlessL lam₁ θm x - dimlessL lam₁ θm y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |dimlessK ρ₁ θm x - dimlessK ρ₁ θm y| ≤ Ktilde₁ * |x - y|)
    (hN₂lip : ∀ x y, |dimlessN c₂ γ₂ θm x - dimlessN c₂ γ₂ θm y| ≤ Ntilde₂ * |x - y|)
    (hL₂lip : ∀ x y, |dimlessL lam₂ θm x - dimlessL lam₂ θm y| ≤ Ltilde₂ * |x - y|)
    (hK₂lip : ∀ x y, |dimlessK ρ₂ θm x - dimlessK ρ₂ θm y| ≤ Ktilde₂ * |x - y|)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂
      (alpha0 a θb θion lamB Lb γb P) (alpha0 a θb θion lamB Lb γb P) < 1)
    (hZ1 : upperBoundZ1Rep a k (pStar a θm θb θion lamB Lb γb P) K_M L_M L_m N_M
        (alpha0 a θb θion lamB Lb γb P)
        (xiHatRep a k (pStar a θm θb θion lamB Lb γb P) K_M L_M L_m N_M N_m
          Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ (alpha0 a θb θion lamB Lb γb P))
        (xiHatRep a k (pStar a θm θb θion lamB Lb γb P) K_M L_M L_m N_M N_m
          Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ (alpha0 a θb θion lamB Lb γb P))
      ≤ stefanM a θm lm γm * (xiHatRep a k (pStar a θm θb θion lamB Lb γb P) K_M L_M L_m N_M N_m
        Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ (alpha0 a θb θion lamB Lb γb P)) ^ 3)
    (hZ2 : stefanM a θm lm γm * (alpha0 a θb θion lamB Lb γb P) ^ 3 <
      lowerBoundZ2Rep a (pStar a θm θb θion lamB Lb γb P) L_M L_m N_M
        (alpha0 a θb θion lamB Lb γb P) (alpha0 a θb θion lamB Lb γb P)) :
    ∃ ξstar ∈ Set.Ioo (alpha0 a θb θion lamB Lb γb P)
        (xiHatRep a k (pStar a θm θb θion lamB Lb γb P) K_M L_M L_m N_M N_m
          Ntilde₁ Ltilde₁ Ktilde₁ Ntilde₂ Ltilde₂ Ktilde₂ (alpha0 a θb θion lamB Lb γb P)),
      ∃ u₁ u₂ : ℝ → ℝ,
        IsIntegralSystemSolution a k (pStar a θm θb θion lamB Lb γb P) (stefanM a θm lm γm)
          (dimlessN c₁ γ₁ θm) (dimlessN c₂ γ₂ θm) (dimlessL lam₁ θm) (dimlessL lam₂ θm)
          (dimlessK ρ₁ θm) (dimlessK ρ₂ θm) (alpha0 a θb θion lamB Lb γb P) ξstar u₁ u₂ ∧
        IsStefanPDESolution a θm θb θion lamB Lb γb P k lm γm c₁ c₂ γ₁ γ₂ lam₁ lam₂ ρ₁ ρ₂
          (fun r t ↦ θm * u₁ (r / (2 * a * √t)) + θm)
          (fun r t ↦ θm * u₂ (r / (2 * a * √t)) + θm)
          (boilingBoundary a (alpha0 a θb θion lamB Lb γb P)) (boilingBoundary a ξstar) := by
  obtain ⟨ξstar, hξ, u₁, u₂, hInt⟩ := exists_integralSystemSolution ha hθm hLb hγb hlamB hθb hP
    hLm hNm hLt₁ hpos₂ hL₁ hN₁ hK₁ hL₂ hN₂ hK₂ hN₁lip hL₁lip hK₁lip hN₂lip hL₂lip hK₂lip
    hε hZ1 hZ2
  have hα₀ : 0 < alpha0 a θb θion lamB Lb γb P := alpha0_pos ha hLb hγb hlamB hθb hP
  have hODE := (isIntegralSystemSolution_iff_isSimilarityODESolution hα₀ hLm hL₁
    (fun x ↦ (hL₂ x).1) (fun x ↦ hNm.le.trans (hN₂ x).1) hK₂
    (continuous_of_abs_sub_le hN₁lip) (continuous_of_abs_sub_le hN₂lip)
    (continuous_of_abs_sub_le hL₁lip) (continuous_of_abs_sub_le hL₂lip)
    (continuous_of_abs_sub_le hK₁lip) (continuous_of_abs_sub_le hK₂lip)).mp hInt
  exact ⟨ξstar, hξ, u₁, u₂, hInt,
    isStefanPDESolution_of_isSimilarityODESolution ha hθm.ne' hLb hγb hlamB hθb hP hODE⟩

end StefanJoule
end Papers.arxiv_2311_03165

end
