module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Ancourt, Jacques Peter, Olivier
   Atinault, "Adjoint and direct characteristic equations for two-dimensional compressible Euler
   flows", arXiv:2305.03499 (v1), https://arxiv.org/abs/2305.03499v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03499.Defs
public import Papers.arxiv_2305_03499.CharacteristicEquations
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Prandtl–Meyer ODE, Riemann Invariants & Potential-Flow Linear System

Prandtl–Meyer function derivative (`esim`), constant Riemann invariants `k⁺` and `k⁻` (`eint`,
§3.1), end-to-end integration from Euler Cauchy compatibility, and the `3 × 3` irrotational
potential-flow linear system (§3.1 eqs. 564–574) for `arXiv:2305.03499v1`.

## Main declarations

- Prandtl–Meyer ODE & Riemann invariants (§3.1, `esim`, `eint`):
  `hasDerivAt_prandtlMeyer`, `riemannInvariantPlus_const_of_charEq`,
  `riemannInvariantMinus_const_of_charEq`,
  `riemannInvariantPlus_const_of_eulerCauchy`,
  `riemannInvariantMinus_const_of_eulerCauchy`.
- Potential-flow `3 × 3` linear system (§3.1, eqs. 564–574):
  `potentialFlowMatrix`, `potentialFlowMatrix_det`, `potentialFlowMatrix_det_eq_zero_iff`,
  `potentialFlowMatrix_compat`, `potentialFlowMatrix_char_relation_plus`,
  `potentialFlowMatrix_char_relation_minus`.

## Source correspondence

- `article_arxiv_v3.tex` §3.1 (lines 540–574, eqs. `esim`, `eint`): Prandtl–Meyer ODE, constancy of
  `k⁺`/`k⁻`, and the `3 × 3` potential-flow linear system.
-/

public section

namespace Papers.arxiv_2305_03499

open Matrix

noncomputable section

/-! ### 1. Prandtl–Meyer Function (`esim`) & Constant Riemann Invariants (`eint`, §3.1) -/

/-- Exact derivative of the Prandtl–Meyer function `ν(M)` (§3.1, lines 541–545):
`dν / dM = √(M² - 1) / (M (1 + ((γ - 1) / 2) M²))` for `γ > 1` and `M > 1`. -/
theorem hasDerivAt_prandtlMeyer {γ M : ℝ} (hγ : 1 < γ) (hM : 1 < M) :
    HasDerivAt (prandtlMeyer γ)
      (Real.sqrt (M ^ 2 - 1) / (M * (1 + (γ - 1) / 2 * M ^ 2))) M := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have hM_pos : 0 < M := lt_trans zero_lt_one hM
  have hM2_sub : 0 < M ^ 2 - 1 := by nlinarith
  have hs_ne : Real.sqrt (M ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hM2_sub).ne'
  have hsq : Real.sqrt (M ^ 2 - 1) ^ 2 = M ^ 2 - 1 := Real.sq_sqrt hM2_sub.le
  have harg1_pos : 0 < (γ - 1) / (γ + 1) * (M ^ 2 - 1) :=
    mul_pos (div_pos hγ1 hγp) hM2_sub
  have hg : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * M) M := by
    simpa using (hasDerivAt_pow 2 M).sub_const 1
  have hsqrt2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 - 1))
      ((2 * M) / (2 * Real.sqrt (M ^ 2 - 1))) M :=
    HasDerivAt.sqrt hg hM2_sub.ne'
  have hatan2 : HasDerivAt (fun x : ℝ ↦ Real.arctan (Real.sqrt (x ^ 2 - 1)))
      (1 / (1 + Real.sqrt (M ^ 2 - 1) ^ 2) * ((2 * M) / (2 * Real.sqrt (M ^ 2 - 1)))) M :=
    HasDerivAt.arctan hsqrt2
  have hg1 : HasDerivAt (fun x : ℝ ↦ (γ - 1) / (γ + 1) * (x ^ 2 - 1))
      ((γ - 1) / (γ + 1) * (2 * M)) M :=
    HasDerivAt.const_mul ((γ - 1) / (γ + 1)) hg
  have hsqrt1 : HasDerivAt (fun x : ℝ ↦ Real.sqrt ((γ - 1) / (γ + 1) * (x ^ 2 - 1)))
      (((γ - 1) / (γ + 1) * (2 * M)) /
        (2 * Real.sqrt ((γ - 1) / (γ + 1) * (M ^ 2 - 1)))) M :=
    HasDerivAt.sqrt hg1 harg1_pos.ne'
  have hatan1 : HasDerivAt
      (fun x ↦ Real.arctan (Real.sqrt ((γ - 1) / (γ + 1) * (x ^ 2 - 1))))
      (1 / (1 + Real.sqrt ((γ - 1) / (γ + 1) * (M ^ 2 - 1)) ^ 2) *
        (((γ - 1) / (γ + 1) * (2 * M)) /
          (2 * Real.sqrt ((γ - 1) / (γ + 1) * (M ^ 2 - 1))))) M :=
    HasDerivAt.arctan hsqrt1
  have hfull : HasDerivAt (prandtlMeyer γ)
      (Real.sqrt ((γ + 1) / (γ - 1)) *
        (1 / (1 + Real.sqrt ((γ - 1) / (γ + 1) * (M ^ 2 - 1)) ^ 2) *
          (((γ - 1) / (γ + 1) * (2 * M)) /
            (2 * Real.sqrt ((γ - 1) / (γ + 1) * (M ^ 2 - 1))))) -
        (1 / (1 + Real.sqrt (M ^ 2 - 1) ^ 2) * ((2 * M) / (2 * Real.sqrt (M ^ 2 - 1))))) M := by
    have hdiff := (hatan1.const_mul (Real.sqrt ((γ + 1) / (γ - 1)))).sub hatan2
    refine hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    exact prandtlMeyer_def γ x
  refine hfull.congr_deriv ?_
  have hsq1 : Real.sqrt ((γ - 1) / (γ + 1) * (M ^ 2 - 1)) ^ 2 =
      (γ - 1) / (γ + 1) * (M ^ 2 - 1) := Real.sq_sqrt harg1_pos.le
  have hsqrt_prod :
      Real.sqrt ((γ - 1) / (γ + 1) * (M ^ 2 - 1)) =
        Real.sqrt ((γ - 1) / (γ + 1)) * Real.sqrt (M ^ 2 - 1) :=
    Real.sqrt_mul (div_nonneg hγ1.le hγp.le) (M ^ 2 - 1)
  have hden_a : 1 + (γ - 1) / (γ + 1) * (M ^ 2 - 1) ≠ 0 := by positivity
  have hden_b : 1 + (M ^ 2 - 1) ≠ 0 := by positivity
  have hden_c : 1 + (γ - 1) / 2 * M ^ 2 ≠ 0 := by positivity
  have hsqrt_a_ne : Real.sqrt ((γ - 1) / (γ + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hγ1 hγp)).ne'
  rw [hsq1, hsq, hsqrt_prod]
  have hcancel : Real.sqrt ((γ + 1) / (γ - 1)) / Real.sqrt ((γ - 1) / (γ + 1)) =
      (γ + 1) / (γ - 1) := by
    have hmul : Real.sqrt ((γ + 1) / (γ - 1)) =
        ((γ + 1) / (γ - 1)) * Real.sqrt ((γ - 1) / (γ + 1)) := by
      calc
        Real.sqrt ((γ + 1) / (γ - 1))
          = Real.sqrt (((γ + 1) / (γ - 1)) ^ 2 * ((γ - 1) / (γ + 1))) := by
              congr 1; field_simp [hγ1.ne', hγp.ne']
        _ = ((γ + 1) / (γ - 1)) * Real.sqrt ((γ - 1) / (γ + 1)) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hγp.le hγ1.le)]
    rw [hmul, mul_div_cancel_right₀ _ hsqrt_a_ne]
  calc
    Real.sqrt ((γ + 1) / (γ - 1)) *
        (1 / (1 + (γ - 1) / (γ + 1) * (M ^ 2 - 1)) *
          (((γ - 1) / (γ + 1) * (2 * M)) /
            (2 * (Real.sqrt ((γ - 1) / (γ + 1)) * Real.sqrt (M ^ 2 - 1))))) -
      (1 / (1 + (M ^ 2 - 1)) * ((2 * M) / (2 * Real.sqrt (M ^ 2 - 1))))
      = (Real.sqrt ((γ + 1) / (γ - 1)) / Real.sqrt ((γ - 1) / (γ + 1))) *
          (1 / (1 + (γ - 1) / (γ + 1) * (M ^ 2 - 1)) *
            (((γ - 1) / (γ + 1) * (2 * M)) / (2 * Real.sqrt (M ^ 2 - 1)))) -
        (1 / (1 + (M ^ 2 - 1)) * ((2 * M) / (2 * Real.sqrt (M ^ 2 - 1)))) := by ring
    _ = ((γ + 1) / (γ - 1)) *
          (1 / (1 + (γ - 1) / (γ + 1) * (M ^ 2 - 1)) *
            (((γ - 1) / (γ + 1) * (2 * M)) / (2 * Real.sqrt (M ^ 2 - 1)))) -
        (1 / (1 + (M ^ 2 - 1)) * ((2 * M) / (2 * Real.sqrt (M ^ 2 - 1)))) := by rw [hcancel]
    _ = (M ^ 2 - 1) / (Real.sqrt (M ^ 2 - 1) * (M * (1 + (γ - 1) / 2 * M ^ 2))) := by
        field_simp [hγ1.ne', hγp.ne', hM_pos.ne', hs_ne, hden_a, hden_b, hden_c]
        ring
    _ = Real.sqrt (M ^ 2 - 1) ^ 2 /
          (Real.sqrt (M ^ 2 - 1) * (M * (1 + (γ - 1) / 2 * M ^ 2))) := by
        congr 1; exact hsq.symm
    _ = Real.sqrt (M ^ 2 - 1) / (M * (1 + (γ - 1) / 2 * M ^ 2)) := by
        field_simp [hs_ne, hM_pos.ne', hden_c]

private lemma is_constOn_of_hasDerivAt_zero {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : ∀ s ∈ I, HasDerivAt f 0 s) : ∀ s₁ ∈ I, ∀ s₂ ∈ I, f s₁ = f s₂ := fun s₁ hs₁ s₂ hs₂ ↦ by
  have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := (0 : ℝ))
    (fun x hx ↦ (hf x hx).hasDerivWithinAt) (fun _ _ ↦ by simp) hs₁ hs₂
  simpa [sub_eq_zero, eq_comm] using h

/-- Integration of the isentropic/isoenergetic `C⁺` characteristic equation (`esim`, `ε = +1`) on a
convex interval `I`: the left-running Riemann invariant `k⁺ = φ - ν(M)` is constant (`eint`). -/
theorem riemannInvariantPlus_const_of_charEq {γ : ℝ} (hγ : 1 < γ)
    {I : Set ℝ} (hI : Convex ℝ I) {φ M φ' M' : ℝ → ℝ}
    (hM : ∀ s ∈ I, 1 < M s)
    (hφ_deriv : ∀ s ∈ I, HasDerivAt φ (φ' s) s)
    (hM_deriv : ∀ s ∈ I, HasDerivAt M (M' s) s)
    (hchar : ∀ s ∈ I,
      φ' s - Real.sqrt (M s ^ 2 - 1) / (M s * (1 + (γ - 1) / 2 * M s ^ 2)) * M' s = 0) :
    ∀ s₁ ∈ I, ∀ s₂ ∈ I,
      riemannInvariantPlus γ (φ s₁) (M s₁) = riemannInvariantPlus γ (φ s₂) (M s₂) := by
  simp only [riemannInvariantPlus_def]
  refine is_constOn_of_hasDerivAt_zero hI fun s hs ↦ ?_
  have hd := (hφ_deriv s hs).sub ((hasDerivAt_prandtlMeyer hγ (hM s hs)).comp s (hM_deriv s hs))
  exact hd.congr_deriv (hchar s hs)

/-- Integration of the isentropic/isoenergetic `C⁻` characteristic equation (`esim`, `ε = -1`) on a
convex interval `I`: the right-running Riemann invariant `k⁻ = φ + ν(M)` is constant (`eint`). -/
theorem riemannInvariantMinus_const_of_charEq {γ : ℝ} (hγ : 1 < γ)
    {I : Set ℝ} (hI : Convex ℝ I) {φ M φ' M' : ℝ → ℝ}
    (hM : ∀ s ∈ I, 1 < M s)
    (hφ_deriv : ∀ s ∈ I, HasDerivAt φ (φ' s) s)
    (hM_deriv : ∀ s ∈ I, HasDerivAt M (M' s) s)
    (hchar : ∀ s ∈ I,
      -φ' s - Real.sqrt (M s ^ 2 - 1) / (M s * (1 + (γ - 1) / 2 * M s ^ 2)) * M' s = 0) :
    ∀ s₁ ∈ I, ∀ s₂ ∈ I,
      riemannInvariantMinus γ (φ s₁) (M s₁) = riemannInvariantMinus γ (φ s₂) (M s₂) := by
  simp only [riemannInvariantMinus_def]
  refine is_constOn_of_hasDerivAt_zero hI fun s hs ↦ ?_
  have hd := (hφ_deriv s hs).add ((hasDerivAt_prandtlMeyer hγ (hM s hs)).comp s (hM_deriv s hs))
  exact hd.congr_deriv (by linear_combination -(hchar s hs))

/-- End-to-end `C⁺` invariant (`eint`): along a supersonic isoenergetic isentropic Euler Cauchy
trajectory with slope `t⁺`, the Riemann invariant `k⁺ = φ - ν(M)` is constant. -/
theorem riemannInvariantPlus_const_of_eulerCauchy {γ cv : ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {W : ℝ → Fin 4 → ℝ} {dW : ℝ → Fin 4 → ℝ} {dx : ℝ → ℝ} {sol : ℝ → Fin 4 ⊕ Fin 4 → ℝ}
    (hcv : cv ≠ 0)
    (hsup : ∀ s ∈ I, IsSupersonicState2D γ (W s))
    (hu : ∀ s ∈ I, velocityX (W s) ≠ 0)
    (huc : ∀ s ∈ I, velocityX (W s) ^ 2 ≠ soundSpeed γ (W s) ^ 2)
    (hdx : ∀ s ∈ I, dx s ≠ 0)
    (hderiv : ∀ s ∈ I, ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW s i) s)
    (hH' : ∀ s ∈ I, deriv (fun s' ↦ totalEnthalpy γ (W s')) s = 0)
    (hS' : ∀ s ∈ I, deriv (fun s' ↦ entropy γ cv (W s')) s = 0)
    (hsol : ∀ s ∈ I,
      (cauchyMatrix (dx s)
        (charSlopePlus (velocityX (W s)) (velocityY (W s)) (soundSpeed γ (W s)) * dx s)
        (eulerFluxJacX γ (velocityX (W s)) (velocityY (W s)) (totalEnthalpy γ (W s)))
        (eulerFluxJacY γ (velocityX (W s)) (velocityY (W s)) (totalEnthalpy γ (W s)))) *ᵥ
        sol s = Sum.elim (dW s) 0) :
    ∀ s₁ ∈ I, ∀ s₂ ∈ I,
      riemannInvariantPlus γ (flowAngle (velocityX (W s₁)) (velocityY (W s₁)))
        (machNumber γ (W s₁)) =
      riemannInvariantPlus γ (flowAngle (velocityX (W s₂)) (velocityY (W s₂)))
        (machNumber γ (W s₂)) := by
  by_cases hIne : I.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hIne
    have hγ : 1 < γ := (isPhysicalState2D_iff.mp (isSupersonicState2D_iff.mp (hsup s₀ hs₀)).1).1
    refine riemannInvariantPlus_const_of_charEq hγ hI
      (fun s hs ↦ one_lt_machNumber_of_isSupersonicState2D (hsup s hs))
      (fun s hs ↦ hasDerivAt_flowAngle (hderiv s hs)
        (isPhysicalState2D_iff.mp (isSupersonicState2D_iff.mp (hsup s hs)).1).2.1.ne' (hu s hs))
      (fun s hs ↦ hasDerivAt_machNumber (hderiv s hs)
        (isSupersonicState2D_iff.mp (hsup s hs)).1 (Or.inl (hu s hs)))
      (fun s hs ↦ ?_)
    have hsup_s := hsup s hs
    have hphys := (isSupersonicState2D_iff.mp hsup_s).1
    have hvel := (isSupersonicState2D_iff.mp hsup_s).2
    have hc_pos := soundSpeed_pos hphys
    have hc2 := soundSpeed_sq_eq hphys
    have hprim := primitiveCharForm_plus_eq_zero_of_compat (hdx s hs) hc_pos hc2 hvel
      (huc s hs) (dW s) (sol s) (hsol s hs)
    have hesim := ebase_isentropic_isoenergetic_eq (1 : ℝ) (hderiv s hs) hphys hcv (hu s hs)
      (hH' s hs) (hS' s hs)
    change 1 * _ - _ = primitiveCharForm γ _ _ (machNumber γ (W s)) 1 (dW s) / _ at hesim
    have hM_eq : machNumber γ (W s) =
        Real.sqrt (velocityX (W s) ^ 2 + velocityY (W s) ^ 2) / soundSpeed γ (W s) :=
      machNumber_def γ (W s)
    rw [← hM_eq] at hprim
    rw [hprim, zero_div, one_mul] at hesim
    have hφ_der : deriv (fun s' ↦ flowAngle (velocityX (W s')) (velocityY (W s'))) s =
        (velocityX (W s) * dW s 2 - velocityY (W s) * dW s 1) /
          (density (W s) * (velocityX (W s) ^ 2 + velocityY (W s) ^ 2)) :=
      (hasDerivAt_flowAngle (hderiv s hs)
        (isPhysicalState2D_iff.mp hphys).2.1.ne' (hu s hs)).deriv
    have hM_der : deriv (fun s' ↦ machNumber γ (W s')) s = _ :=
      (hasDerivAt_machNumber (hderiv s hs) hphys (Or.inl (hu s hs))).deriv
    rw [hφ_der, hM_der] at hesim
    rw [div_mul_div_comm, mul_comm (1 + (γ - 1) / 2 * machNumber γ (W s) ^ 2)
      (machNumber γ (W s)), ← div_mul_eq_mul_div] at hesim
    exact hesim
  · intro s₁ hs₁
    exact absurd ⟨s₁, hs₁⟩ hIne

/-- End-to-end `C⁻` invariant (`eint`): along a supersonic isoenergetic isentropic Euler Cauchy
trajectory with slope `t⁻`, the Riemann invariant `k⁻ = φ + ν(M)` is constant. -/
theorem riemannInvariantMinus_const_of_eulerCauchy {γ cv : ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {W : ℝ → Fin 4 → ℝ} {dW : ℝ → Fin 4 → ℝ} {dx : ℝ → ℝ} {sol : ℝ → Fin 4 ⊕ Fin 4 → ℝ}
    (hcv : cv ≠ 0)
    (hsup : ∀ s ∈ I, IsSupersonicState2D γ (W s))
    (hu : ∀ s ∈ I, velocityX (W s) ≠ 0)
    (huc : ∀ s ∈ I, velocityX (W s) ^ 2 ≠ soundSpeed γ (W s) ^ 2)
    (hdx : ∀ s ∈ I, dx s ≠ 0)
    (hderiv : ∀ s ∈ I, ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW s i) s)
    (hH' : ∀ s ∈ I, deriv (fun s' ↦ totalEnthalpy γ (W s')) s = 0)
    (hS' : ∀ s ∈ I, deriv (fun s' ↦ entropy γ cv (W s')) s = 0)
    (hsol : ∀ s ∈ I,
      (cauchyMatrix (dx s)
        (charSlopeMinus (velocityX (W s)) (velocityY (W s)) (soundSpeed γ (W s)) * dx s)
        (eulerFluxJacX γ (velocityX (W s)) (velocityY (W s)) (totalEnthalpy γ (W s)))
        (eulerFluxJacY γ (velocityX (W s)) (velocityY (W s)) (totalEnthalpy γ (W s)))) *ᵥ
        sol s = Sum.elim (dW s) 0) :
    ∀ s₁ ∈ I, ∀ s₂ ∈ I,
      riemannInvariantMinus γ (flowAngle (velocityX (W s₁)) (velocityY (W s₁)))
        (machNumber γ (W s₁)) =
      riemannInvariantMinus γ (flowAngle (velocityX (W s₂)) (velocityY (W s₂)))
        (machNumber γ (W s₂)) := by
  by_cases hIne : I.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hIne
    have hγ : 1 < γ := (isPhysicalState2D_iff.mp (isSupersonicState2D_iff.mp (hsup s₀ hs₀)).1).1
    refine riemannInvariantMinus_const_of_charEq hγ hI
      (fun s hs ↦ one_lt_machNumber_of_isSupersonicState2D (hsup s hs))
      (fun s hs ↦ hasDerivAt_flowAngle (hderiv s hs)
        (isPhysicalState2D_iff.mp (isSupersonicState2D_iff.mp (hsup s hs)).1).2.1.ne' (hu s hs))
      (fun s hs ↦ hasDerivAt_machNumber (hderiv s hs)
        (isSupersonicState2D_iff.mp (hsup s hs)).1 (Or.inl (hu s hs)))
      (fun s hs ↦ ?_)
    have hsup_s := hsup s hs
    have hphys := (isSupersonicState2D_iff.mp hsup_s).1
    have hvel := (isSupersonicState2D_iff.mp hsup_s).2
    have hc_pos := soundSpeed_pos hphys
    have hc2 := soundSpeed_sq_eq hphys
    have hprim := primitiveCharForm_minus_eq_zero_of_compat (hdx s hs) hc_pos hc2 hvel
      (huc s hs) (dW s) (sol s) (hsol s hs)
    have hesim := ebase_isentropic_isoenergetic_eq (-1 : ℝ) (hderiv s hs) hphys hcv (hu s hs)
      (hH' s hs) (hS' s hs)
    change -1 * _ - _ = primitiveCharForm γ _ _ (machNumber γ (W s)) (-1) (dW s) / _ at hesim
    have hM_eq : machNumber γ (W s) =
        Real.sqrt (velocityX (W s) ^ 2 + velocityY (W s) ^ 2) / soundSpeed γ (W s) :=
      machNumber_def γ (W s)
    rw [← hM_eq] at hprim
    rw [hprim, zero_div, neg_one_mul] at hesim
    have hφ_der : deriv (fun s' ↦ flowAngle (velocityX (W s')) (velocityY (W s'))) s =
        (velocityX (W s) * dW s 2 - velocityY (W s) * dW s 1) /
          (density (W s) * (velocityX (W s) ^ 2 + velocityY (W s) ^ 2)) :=
      (hasDerivAt_flowAngle (hderiv s hs)
        (isPhysicalState2D_iff.mp hphys).2.1.ne' (hu s hs)).deriv
    have hM_der : deriv (fun s' ↦ machNumber γ (W s')) s = _ :=
      (hasDerivAt_machNumber (hderiv s hs) hphys (Or.inl (hu s hs))).deriv
    rw [hφ_der, hM_der] at hesim
    rw [div_mul_div_comm, mul_comm (1 + (γ - 1) / 2 * machNumber γ (W s) ^ 2)
      (machNumber γ (W s)), ← div_mul_eq_mul_div] at hesim
    exact hesim
  · intro s₁ hs₁
    exact absurd ⟨s₁, hs₁⟩ hIne

/-! ### 2. Potential-Flow `3 × 3` Linear System (§3.1, eqs. 564–574) -/

/-- Coefficient `3 × 3` matrix of the steady 2D irrotational potential-flow linear system for
unknowns `(∂u/∂x, ∂u/∂y, ∂v/∂y)` (where `∂v/∂x = ∂u/∂y`) (§3.1, eqs. 564–574). -/
def potentialFlowMatrix (u v c dx dy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![dx, dy, 0;
     0, dx, dy;
     1 - u ^ 2 / c ^ 2, -(2 * u * v / c ^ 2), 1 - v ^ 2 / c ^ 2]

theorem potentialFlowMatrix_def (u v c dx dy : ℝ) :
    potentialFlowMatrix u v c dx dy =
      !![dx, dy, 0;
         0, dx, dy;
         1 - u ^ 2 / c ^ 2, -(2 * u * v / c ^ 2), 1 - v ^ 2 / c ^ 2] := by
  unfold potentialFlowMatrix; rfl

@[simp]
theorem potentialFlowMatrix_apply (u v c dx dy : ℝ) (i j : Fin 3) :
    potentialFlowMatrix u v c dx dy i j =
      (!![dx, dy, 0;
          0, dx, dy;
          1 - u ^ 2 / c ^ 2, -(2 * u * v / c ^ 2), 1 - v ^ 2 / c ^ 2] :
        Matrix (Fin 3) (Fin 3) ℝ) i j := by
  unfold potentialFlowMatrix; rfl

/-- Exact determinant of the `3 × 3` potential-flow linear system (§3.1, eqs. 564–574):
`det(potentialFlowMatrix u v c dx dy) = ((dx² + dy²) c² - (u dy - v dx)²) / c²`. -/
theorem potentialFlowMatrix_det {u v c dx dy : ℝ} (hc : c ≠ 0) :
    (potentialFlowMatrix u v c dx dy).det =
      ((dx ^ 2 + dy ^ 2) * c ^ 2 - (u * dy - v * dx) ^ 2) / c ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [potentialFlowMatrix_apply, Matrix.of_apply, Fin.isValue]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
  field_simp [hc]
  ring

/-- The `3 × 3` potential-flow system is singular if and only if `(dx, dy)` lies along an
acoustic `C⁺` or `C⁻` characteristic (`-v dx + u dy ± c dl = 0`) (§3.1, eqs. 564–574). -/
theorem potentialFlowMatrix_det_eq_zero_iff {u v c dx dy dl : ℝ}
    (hc : c ≠ 0) (hdl : dl = Real.sqrt (dx ^ 2 + dy ^ 2)) :
    (potentialFlowMatrix u v c dx dy).det = 0 ↔
      -v * dx + u * dy + c * dl = 0 ∨ -v * dx + u * dy - c * dl = 0 := by
  rw [potentialFlowMatrix_det hc, div_eq_zero_iff]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hdl2 : dl ^ 2 = dx ^ 2 + dy ^ 2 := by rw [hdl, Real.sq_sqrt (by positivity)]
  have hfac : (dx ^ 2 + dy ^ 2) * c ^ 2 - (u * dy - v * dx) ^ 2 =
      -((-v * dx + u * dy + c * dl) * (-v * dx + u * dy - c * dl)) := by
    rw [← hdl2]; ring
  rw [hfac, or_iff_left hc2, neg_eq_zero, mul_eq_zero]

/-- Compatibility condition of the `3 × 3` potential-flow system along any singular acoustic
characteristic direction (§3.1, eqs. 564–574): `(1 - u² / c²) dy du + (1 - v² / c²) dx dv = 0`.
-/
theorem potentialFlowMatrix_compat {u v c dx dy du dv : ℝ}
    (hc : c ≠ 0) (sol : Fin 3 → ℝ)
    (hsol : potentialFlowMatrix u v c dx dy *ᵥ sol = ![du, dv, 0])
    (hdet : (potentialFlowMatrix u v c dx dy).det = 0) :
    (1 - u ^ 2 / c ^ 2) * dy * du + (1 - v ^ 2 / c ^ 2) * dx * dv = 0 := by
  have h0 := congrFun hsol 0
  have h1 := congrFun hsol 1
  have h2 := congrFun hsol 2
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  simp only [potentialFlowMatrix_apply, Matrix.of_apply, Fin.isValue] at h0 h1 h2
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val'] at h0 h1 h2
  have hdet_eq := potentialFlowMatrix_det (u := u) (v := v) (dx := dx) (dy := dy) hc
  rw [hdet] at hdet_eq
  have hid : (1 - u ^ 2 / c ^ 2) * dy * du + (1 - v ^ 2 / c ^ 2) * dx * dv =
      (((dx ^ 2 + dy ^ 2) * c ^ 2 - (u * dy - v * dx) ^ 2) / c ^ 2) * sol 1 := by
    rw [← h0, ← h1]
    field_simp [hc] at h2 ⊢
    linear_combination dx * dy * h2
  rw [hid, ← hdet_eq, zero_mul]

private lemma potentialFlowMatrix_char_relation {u v c ε du dv : ℝ}
    (hc : 0 < c) (hsup : c ^ 2 < u ^ 2 + v ^ 2) (huc : u ^ 2 ≠ c ^ 2) :
    let s := Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)
    let t := (u * v + ε * c * s) / (u ^ 2 - c ^ 2)
    let M := Real.sqrt (u ^ 2 + v ^ 2) / c
    (ε ^ 2 = 1) →
    (ε * c * v + u * s) * ((1 - u ^ 2 / c ^ 2) * t * du + (1 - v ^ 2 / c ^ 2) * dv) =
      ((u * v + ε * c * s) / c) * (u ^ 2 + v ^ 2) *
        (ε * ((u * dv - v * du) / (u ^ 2 + v ^ 2)) -
          Real.sqrt (M ^ 2 - 1) * ((u * du + v * dv) / (u ^ 2 + v ^ 2))) := by
  intro s t M hε
  have huv_ne : u ^ 2 + v ^ 2 ≠ 0 := (lt_trans (sq_pos_of_pos hc) hsup).ne'
  have hden : u ^ 2 - c ^ 2 ≠ 0 := sub_ne_zero.mpr huc
  have hsq : s ^ 2 = u ^ 2 + v ^ 2 - c ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsup.le)
  have hsqrtM : Real.sqrt (M ^ 2 - 1) = s / c := sqrt_mach_sub_one_eq hc hsup.le
  rw [hsqrtM]
  dsimp only [t]
  field_simp [hc.ne', hden, huv_ne]
  have hcoeff : (ε * c * v + u * s) * (c ^ 2 - v ^ 2) =
      (u * v + ε * c * s) * (ε * c * u - v * s) := by
    linear_combination ε * c * v * hsq - c ^ 2 * u * s * hε
  linear_combination (u ^ 2 - c ^ 2) * dv * hcoeff

/-- Derivation of the `C⁺` irrotational Prandtl–Meyer differential relation `esim` (`ε = +1`)
directly from the `3 × 3` potential-flow compatibility relation (§3.1, lines 572–574). -/
theorem potentialFlowMatrix_char_relation_plus {u v c du dv : ℝ}
    (hc : 0 < c) (hsup : c ^ 2 < u ^ 2 + v ^ 2) (huc : u ^ 2 ≠ c ^ 2) :
    let s := Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)
    let t := charSlopePlus u v c
    let M := Real.sqrt (u ^ 2 + v ^ 2) / c
    (c * v + u * s) * ((1 - u ^ 2 / c ^ 2) * t * du + (1 - v ^ 2 / c ^ 2) * dv) =
      ((u * v + c * s) / c) * (u ^ 2 + v ^ 2) *
        ((u * dv - v * du) / (u ^ 2 + v ^ 2) -
          Real.sqrt (M ^ 2 - 1) * ((u * du + v * dv) / (u ^ 2 + v ^ 2))) := by
  have h := potentialFlowMatrix_char_relation (u := u) (v := v) (c := c) (ε := 1)
    (du := du) (dv := dv) hc hsup huc (by norm_num)
  simpa only [one_mul, charSlopePlus_def] using h

/-- Derivation of the `C⁻` irrotational Prandtl–Meyer differential relation `esim` (`ε = -1`)
directly from the `3 × 3` potential-flow compatibility relation (§3.1, lines 572–574). -/
theorem potentialFlowMatrix_char_relation_minus {u v c du dv : ℝ}
    (hc : 0 < c) (hsup : c ^ 2 < u ^ 2 + v ^ 2) (huc : u ^ 2 ≠ c ^ 2) :
    let s := Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)
    let t := charSlopeMinus u v c
    let M := Real.sqrt (u ^ 2 + v ^ 2) / c
    (-c * v + u * s) * ((1 - u ^ 2 / c ^ 2) * t * du + (1 - v ^ 2 / c ^ 2) * dv) =
      ((u * v - c * s) / c) * (u ^ 2 + v ^ 2) *
        (-((u * dv - v * du) / (u ^ 2 + v ^ 2)) -
          Real.sqrt (M ^ 2 - 1) * ((u * du + v * dv) / (u ^ 2 + v ^ 2))) := by
  have h := potentialFlowMatrix_char_relation (u := u) (v := v) (c := c) (ε := -1)
    (du := du) (dv := dv) hc hsup huc (by norm_num)
  dsimp only
  rw [charSlopeMinus_def]
  calc
    (-c * v + u * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)) *
        ((1 - u ^ 2 / c ^ 2) *
          ((u * v - c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)) / (u ^ 2 - c ^ 2)) * du +
          (1 - v ^ 2 / c ^ 2) * dv)
      = (-1 * c * v + u * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)) *
          ((1 - u ^ 2 / c ^ 2) *
            ((u * v + -1 * c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)) / (u ^ 2 - c ^ 2)) * du +
            (1 - v ^ 2 / c ^ 2) * dv) := by ring
    _ = ((u * v + -1 * c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)) / c) * (u ^ 2 + v ^ 2) *
          (-1 * ((u * dv - v * du) / (u ^ 2 + v ^ 2)) -
            Real.sqrt ((Real.sqrt (u ^ 2 + v ^ 2) / c) ^ 2 - 1) *
              ((u * du + v * dv) / (u ^ 2 + v ^ 2))) := h
    _ = ((u * v - c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)) / c) * (u ^ 2 + v ^ 2) *
          (-((u * dv - v * du) / (u ^ 2 + v ^ 2)) -
            Real.sqrt ((Real.sqrt (u ^ 2 + v ^ 2) / c) ^ 2 - 1) *
              ((u * du + v * dv) / (u ^ 2 + v ^ 2))) := by ring

end

end Papers.arxiv_2305_03499
