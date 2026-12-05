module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roshan Maharana, Kabir Ramola, "Stress
   correlations in near-crystalline packings", arXiv:2312.09555 (v1),
   https://arxiv.org/abs/2312.09555. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Papers.arxiv_2312_09555.ContinuumRealSpace
public import Papers.arxiv_2312_09555.Defs
public import Papers.arxiv_2312_09555.TwoDimAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuum Voigt PDE and 2D Real-Space Point-Force Green's Functions (`arXiv:2312.09555v1`)

Completes the continuum and real-space analysis of Maharana and Ramola,
*"Stress correlations in near-crystalline packings"* (`arXiv:2312.09555v1`):
- **Section 6.4 (Eqs. 742–766)**: Continuum Voigt differential operator
  `δσ_i = (Φ_{i1} ∂_y² + Φ_{i2} ∂_x² - Φ_{i3} ∂_x ∂_y) Ψ`, its Fourier sign relation to Eq. (701),
  and the marginally jammed amorphous Airy stress tensor
  `δσ'_{ij} = ε_{ia} ε_{jb} ∂_a ∂_b Ψ'` satisfying exact continuum force balance
  `∂_x δσ'_{xx} + ∂_y δσ'_{yx} = 0` and `∂_x δσ'_{xy} + ∂_y δσ'_{yy} = 0`.
- **Section 7 (Eqs. 867–872, 880–881)**: Exact 2D real-space point-force stress Green's functions
  `𝒮^μ_{αβ}(r)` via `m = 1` Schwinger parameterization and `regInvFourier_odd_neg_phase`,
  together with the Eq. (869) sign refutation and sharp repair ensuring `𝒮^x_{xx} + 𝒮^x_{yy}`
  carries no `cos(3θ)` harmonic.
-/

public section

namespace Papers.arxiv_2312_09555

open Complex Filter MeasureTheory Real Topology
open scoped Topology

/-! ### 1. Continuum Voigt Differential Operator and Amorphous Airy Stress (Section 6.4) -/

/-- Partial derivative along basis direction `μ : Fin 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def partial2D (μ : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ f r (EuclideanSpace.single μ 1)

/-- Definitional expansion of `partial2D`. -/
theorem partial2D_def (μ : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    partial2D μ f r = fderiv ℝ f r (EuclideanSpace.single μ 1) := by rfl

/-- Continuum `3 × 3` Voigt differential operator mapping a scalar potential `Ψ` on `ℝ²` to
the three coarse-grained stress components `(δσ_{xx}, δσ_{yy}, δσ_{xy})` (Eq. 742). -/
noncomputable def voigtContinuumStress (R₀ a₀ K : ℝ) (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  let Φ := voigtPhiMatrix R₀ a₀ K
  let dyy := partial2D 1 (partial2D 1 Ψ) r
  let dxx := partial2D 0 (partial2D 0 Ψ) r
  let dxy := partial2D 0 (partial2D 1 Ψ) r
  fun i ↦ Φ i 0 * dyy + Φ i 1 * dxx - Φ i 2 * dxy

/-- Definitional expansion of `voigtContinuumStress`. -/
theorem voigtContinuumStress_def (R₀ a₀ K : ℝ) (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    voigtContinuumStress R₀ a₀ K Ψ r =
      let Φ := voigtPhiMatrix R₀ a₀ K
      let dyy := partial2D 1 (partial2D 1 Ψ) r
      let dxx := partial2D 0 (partial2D 0 Ψ) r
      let dxy := partial2D 0 (partial2D 1 Ψ) r
      fun i ↦ Φ i 0 * dyy + Φ i 1 * dxx - Φ i 2 * dxy := by rfl

/-- Amorphous Airy stress tensor `δσ'_{ij}(r) = ε_{ia} ε_{jb} ∂_a ∂_b Ψ'(r)` in 2D
(Eqs. 757, 764): `δσ'_{xx} = ∂_y² Ψ'`, `δσ'_{yy} = ∂_x² Ψ'`, `δσ'_{xy} = δσ'_{yx} = -∂_x ∂_y Ψ'`. -/
noncomputable def airyStressTensor (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![partial2D 1 (partial2D 1 Ψ) r, -partial2D 0 (partial2D 1 Ψ) r;
     -partial2D 1 (partial2D 0 Ψ) r, partial2D 0 (partial2D 0 Ψ) r]

/-- Definitional expansion of `airyStressTensor`. -/
theorem airyStressTensor_def (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    airyStressTensor Ψ r =
      !![partial2D 1 (partial2D 1 Ψ) r, -partial2D 0 (partial2D 1 Ψ) r;
         -partial2D 1 (partial2D 0 Ψ) r, partial2D 0 (partial2D 0 Ψ) r] := by rfl

private lemma partial2D_comm {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    partial2D 0 (partial2D 1 Ψ) r = partial2D 1 (partial2D 0 Ψ) r := by
  have hsymm := (hΨ.contDiffAt (x := r)).isSymmSndFDerivAt
    (by simp [minSmoothness_of_isRCLikeNormedField])
  have hdiff : Differentiable ℝ (fderiv ℝ Ψ) :=
    (hΨ.fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiable (by norm_num)
  have h1 : partial2D 1 Ψ = fun x ↦ fderiv ℝ Ψ x (EuclideanSpace.single 1 1) := rfl
  have h0 : partial2D 0 Ψ = fun x ↦ fderiv ℝ Ψ x (EuclideanSpace.single 0 1) := rfl
  rw [partial2D_def, partial2D_def, h1, h0,
    fderiv_clm_apply hdiff.differentiableAt (differentiableAt_const _),
    fderiv_clm_apply hdiff.differentiableAt (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hsymm.eq (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)

private lemma partial2D_neg {f : EuclideanSpace ℝ (Fin 2) → ℝ} (_hf : Differentiable ℝ f)
    (μ : Fin 2) (r : EuclideanSpace ℝ (Fin 2)) :
    partial2D μ (fun x ↦ -f x) r = -partial2D μ f r := by
  change (fderiv ℝ (-f) r) (EuclideanSpace.single μ 1) =
    -(fderiv ℝ f r) (EuclideanSpace.single μ 1)
  rw [fderiv_neg, neg_apply]

private lemma partial2D_comm_third {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hΨ : ContDiff ℝ 3 Ψ)
    (μ ν : Fin 2) (r : EuclideanSpace ℝ (Fin 2)) :
    partial2D μ (partial2D ν (partial2D ν Ψ)) r =
      partial2D ν (partial2D ν (partial2D μ Ψ)) r := by
  have h2 : ContDiff ℝ 2 Ψ := hΨ.of_le (by norm_num)
  have h1 : ContDiff ℝ 2 (partial2D ν Ψ) :=
    (hΨ.fderiv_right (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ 3)).clm_apply contDiff_const
  have hstep1 : partial2D μ (partial2D ν (partial2D ν Ψ)) r =
      partial2D ν (partial2D μ (partial2D ν Ψ)) r := by
    by_cases hμν : μ = ν
    · subst hμν; rfl
    · fin_cases μ <;> fin_cases ν <;> simp at hμν
      · exact partial2D_comm h1 r
      · exact (partial2D_comm h1 r).symm
  have hfun : partial2D μ (partial2D ν Ψ) = partial2D ν (partial2D μ Ψ) := by
    ext x
    by_cases hμν : μ = ν
    · subst hμν; rfl
    · fin_cases μ <;> fin_cases ν <;> simp at hμν
      · exact partial2D_comm h2 x
      · exact (partial2D_comm h2 x).symm
  rw [hstep1, hfun]

/-- Exact continuum force balance `∂_x δσ'_{xx} + ∂_y δσ'_{yx} = 0` and
`∂_x δσ'_{xy} + ∂_y δσ'_{yy} = 0` for the amorphous Airy stress tensor of any `C³` potential `Ψ`
(Eqs. 750, 757). -/
theorem airyStressTensor_force_balance {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hΨ : ContDiff ℝ 3 Ψ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    partial2D 0 (fun x ↦ airyStressTensor Ψ x 0 0) r +
      partial2D 1 (fun x ↦ airyStressTensor Ψ x 1 0) r = 0 ∧
    partial2D 0 (fun x ↦ airyStressTensor Ψ x 0 1) r +
      partial2D 1 (fun x ↦ airyStressTensor Ψ x 1 1) r = 0 := by
  have h2 : ContDiff ℝ 2 Ψ := hΨ.of_le (by norm_num)
  have hd10 : Differentiable ℝ (partial2D 0 Ψ) :=
    ((h2.fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).clm_apply
      contDiff_const).differentiable (by norm_num)
  have hd01 : Differentiable ℝ (partial2D 1 Ψ) :=
    ((h2.fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).clm_apply
      contDiff_const).differentiable (by norm_num)
  have hd110 : Differentiable ℝ (partial2D 1 (partial2D 0 Ψ)) := by
    have hc : ContDiff ℝ 1 (partial2D 1 (partial2D 0 Ψ)) :=
      (((hΨ.fderiv_right (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ 3)).clm_apply
        contDiff_const).fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).clm_apply
        contDiff_const
    exact hc.differentiable (by norm_num)
  have hd001 : Differentiable ℝ (partial2D 0 (partial2D 1 Ψ)) := by
    have hc : ContDiff ℝ 1 (partial2D 0 (partial2D 1 Ψ)) :=
      (((hΨ.fderiv_right (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ 3)).clm_apply
        contDiff_const).fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).clm_apply
        contDiff_const
    exact hc.differentiable (by norm_num)
  refine ⟨?_, ?_⟩
  · have hrow0 :
        (fun x ↦ airyStressTensor Ψ x 0 0) = partial2D 1 (partial2D 1 Ψ) ∧
        (fun x ↦ airyStressTensor Ψ x 1 0) = fun x ↦ -partial2D 1 (partial2D 0 Ψ) x := by
      refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩ <;> simp [airyStressTensor_def]
    rw [hrow0.1, hrow0.2, partial2D_neg hd110, partial2D_comm_third hΨ 0 1 r, add_neg_cancel]
  · have hrow1 :
        (fun x ↦ airyStressTensor Ψ x 0 1) = (fun x ↦ -partial2D 0 (partial2D 1 Ψ) x) ∧
        (fun x ↦ airyStressTensor Ψ x 1 1) = partial2D 0 (partial2D 0 Ψ) := by
      refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩ <;> simp [airyStressTensor_def]
    rw [hrow1.1, hrow1.2, partial2D_neg hd001, partial2D_comm_third hΨ 1 0 r, neg_add_cancel]

/-- At the marginally jammed limit `R₀ = 2 a₀`, the Voigt continuum stress operator
`voigtContinuumStress (2 * a₀) a₀ K Ψ` equals `𝒞(2 a₀, K)` times the Voigt components
`(δσ'_{xx}, δσ'_{yy}, δσ'_{xy})` of the amorphous Airy stress tensor (Eqs. 764–766). -/
theorem voigtContinuumStress_at_two_a0 {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (K : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    voigtContinuumStress (2 * a₀) a₀ K Ψ r =
      ![triangularC (2 * a₀) K a₀ * airyStressTensor Ψ r 0 0,
        triangularC (2 * a₀) K a₀ * airyStressTensor Ψ r 1 1,
        triangularC (2 * a₀) K a₀ * airyStressTensor Ψ r 0 1] := by
  ext i
  rw [voigtContinuumStress_def, voigtPhiMatrix_at_two_a0 ha₀ K, airyStressTensor_def,
    triangularC_at_two_a0 ha₀]
  fin_cases i <;>
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    norm_num

private lemma partial2D_eq_deriv {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Differentiable ℝ g)
    (μ : Fin 2) (r : EuclideanSpace ℝ (Fin 2)) :
    partial2D μ g r = deriv (fun s : ℝ ↦ g (r + s • EuclideanSpace.single μ 1)) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ r + s • EuclideanSpace.single μ 1)
      (EuclideanSpace.single μ 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single μ 1)).const_add r
  rw [partial2D_def]
  have hdiff : HasFDerivAt g (fderiv ℝ g r) (r + (0 : ℝ) • EuclideanSpace.single μ 1) := by
    rw [zero_smul, add_zero]
    exact hg.differentiableAt.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ g (r + s • EuclideanSpace.single μ 1))
      (fderiv ℝ g r (EuclideanSpace.single μ 1)) 0 :=
    hdiff.comp_hasDerivAt (0 : ℝ) hline
  exact hcomp.deriv.symm

private lemma partial2D_planeWave_cos (kx ky : ℝ) :
    (partial2D 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (kx * y 0 + ky * y 1)) =
      fun x ↦ -kx * Real.sin (kx * x 0 + ky * x 1)) ∧
    (partial2D 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (kx * y 0 + ky * y 1)) =
      fun x ↦ -ky * Real.sin (kx * x 0 + ky * x 1)) := by
  have hd_cos : Differentiable ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (kx * y 0 + ky * y 1)) := by
    refine Real.differentiable_cos.comp (Differentiable.add ?_ ?_)
    · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).differentiable.const_mul kx
    · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).differentiable.const_mul ky
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · rw [partial2D_eq_deriv hd_cos 0 x]
    have hfun : (fun s : ℝ ↦
        Real.cos (kx * (x + s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 0 +
          ky * (x + s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 1)) =
        fun s : ℝ ↦ Real.cos (kx * (x 0 + s) + ky * x 1) := by
      ext s; simp
    rw [hfun]
    have ha : HasDerivAt (fun s : ℝ ↦ kx * (x 0 + s) + ky * x 1) kx 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x 0)).const_mul kx).add_const (ky * x 1)
    have hd : HasDerivAt (fun s : ℝ ↦ Real.cos (kx * (x 0 + s) + ky * x 1))
        (-kx * Real.sin (kx * x 0 + ky * x 1)) 0 := by
      simpa only [Function.comp_def, add_zero, neg_mul, mul_neg, mul_comm, mul_left_comm] using
        (Real.hasDerivAt_cos (kx * (x 0 + 0) + ky * x 1)).comp (0 : ℝ) ha
    exact hd.deriv
  · rw [partial2D_eq_deriv hd_cos 1 x]
    have hfun : (fun s : ℝ ↦
        Real.cos (kx * (x + s • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))) 0 +
          ky * (x + s • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))) 1)) =
        fun s : ℝ ↦ Real.cos (kx * x 0 + ky * (x 1 + s)) := by
      ext s; simp
    rw [hfun]
    have ha : HasDerivAt (fun s : ℝ ↦ kx * x 0 + ky * (x 1 + s)) ky 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x 1)).const_mul ky).const_add (kx * x 0)
    have hd : HasDerivAt (fun s : ℝ ↦ Real.cos (kx * x 0 + ky * (x 1 + s)))
        (-ky * Real.sin (kx * x 0 + ky * x 1)) 0 := by
      simpa only [Function.comp_def, add_zero, neg_mul, mul_neg, mul_comm, mul_left_comm] using
        (Real.hasDerivAt_cos (kx * x 0 + ky * (x 1 + 0))).comp (0 : ℝ) ha
    exact hd.deriv

private lemma partial2D_planeWave_sin_step (c kx ky : ℝ) (μ : Fin 2)
    (r : EuclideanSpace ℝ (Fin 2)) :
    partial2D μ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * Real.sin (kx * y 0 + ky * y 1)) r =
      c * (if μ = 0 then kx else ky) * Real.cos (kx * r 0 + ky * r 1) := by
  have hd_sin : Differentiable ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * Real.sin (kx * y 0 + ky * y 1)) := by
    refine (Real.differentiable_sin.comp (Differentiable.add ?_ ?_)).const_mul c
    · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).differentiable.const_mul kx
    · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).differentiable.const_mul ky
  rw [partial2D_eq_deriv hd_sin μ r]
  fin_cases μ
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    have hfun : (fun s : ℝ ↦
        c * Real.sin (kx * (r + s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 0 +
          ky * (r + s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 1)) =
        fun s : ℝ ↦ c * Real.sin (kx * (r 0 + s) + ky * r 1) := by
      ext s; simp
    rw [hfun]
    have ha : HasDerivAt (fun s : ℝ ↦ kx * (r 0 + s) + ky * r 1) kx 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (r 0)).const_mul kx).add_const (ky * r 1)
    have hd : HasDerivAt (fun s : ℝ ↦ c * Real.sin (kx * (r 0 + s) + ky * r 1))
        (c * kx * Real.cos (kx * r 0 + ky * r 1)) 0 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((Real.hasDerivAt_sin (kx * (r 0 + 0) + ky * r 1)).comp (0 : ℝ) ha).const_mul c
    exact hd.deriv
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hfun : (fun s : ℝ ↦
        c * Real.sin (kx * (r + s • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))) 0 +
          ky * (r + s • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))) 1)) =
        fun s : ℝ ↦ c * Real.sin (kx * r 0 + ky * (r 1 + s)) := by
      ext s; simp
    rw [hfun]
    have ha : HasDerivAt (fun s : ℝ ↦ kx * r 0 + ky * (r 1 + s)) ky 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (r 1)).const_mul ky).const_add (kx * r 0)
    have hd : HasDerivAt (fun s : ℝ ↦ c * Real.sin (kx * r 0 + ky * (r 1 + s)))
        (c * ky * Real.cos (kx * r 0 + ky * r 1)) 0 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((Real.hasDerivAt_sin (kx * r 0 + ky * (r 1 + 0))).comp (0 : ℝ) ha).const_mul c
    exact hd.deriv

/-- Counterexample witness for Eq. (742): on a plane wave `Ψ(r) = cos(k · r)`, second partial
derivatives produce `-k_μ k_ν cos(k · r)`, so `voigtContinuumStress` equals `-cos(k · r)` times
`Φ̂ ![k_y², k_x², -k_x k_y]` (opposite overall sign to Eq. 742's `+` sign relative to Eq. 724). -/
theorem errata_voigtContinuumStress_planeWave_sign (R₀ a₀ K kx ky : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.cos (kx * x 0 + ky * x 1)
    let Φ := voigtPhiMatrix R₀ a₀ K
    voigtContinuumStress R₀ a₀ K Ψ r =
      fun i ↦ -Real.cos (kx * r 0 + ky * r 1) *
        (Φ i 0 * ky ^ 2 + Φ i 1 * kx ^ 2 - Φ i 2 * (kx * ky)) := by
  dsimp only
  obtain ⟨hp0, hp1⟩ := partial2D_planeWave_cos kx ky
  have h00 : partial2D 0 (partial2D 0
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (kx * y 0 + ky * y 1))) r =
      -kx ^ 2 * Real.cos (kx * r 0 + ky * r 1) := by
    rw [hp0, partial2D_planeWave_sin_step (-kx) kx ky 0 r]
    simp only [↓reduceIte]; ring
  have h11 : partial2D 1 (partial2D 1
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (kx * y 0 + ky * y 1))) r =
      -ky ^ 2 * Real.cos (kx * r 0 + ky * r 1) := by
    rw [hp1, partial2D_planeWave_sin_step (-ky) kx ky 1 r]
    simp only [Fin.reduceEq, ↓reduceIte]; ring
  have h01 : partial2D 0 (partial2D 1
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (kx * y 0 + ky * y 1))) r =
      -(kx * ky) * Real.cos (kx * r 0 + ky * r 1) := by
    rw [hp1, partial2D_planeWave_sin_step (-ky) kx ky 0 r]
    simp only [↓reduceIte]; ring
  ext i
  rw [voigtContinuumStress_def]
  dsimp only
  rw [h00, h11, h01]
  ring

/-! ### 2. 2D Real-Space Point-Force Stress Green's Functions (Section 7, Eqs. 867–872) -/

private lemma integrableOn_inv_pow_mul_exp_Ioi' (m : ℕ) (hm : 2 ≤ m) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(m : ℤ)) * Real.exp (-c / t)) (Set.Ioi ε) := by
  have ha : (-(m : ℝ)) < -1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  refine (integrableOn_Ioi_rpow_of_lt ha hε).mono'
    (by fun_prop (disch := intro t ht; exact (lt_trans hε ht).ne')) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : ε < t)
  have ht0 : 0 < t := lt_trans hε ht
  have hexp : Real.exp (-c / t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht0.le)
  rw [Real.norm_of_nonneg (mul_nonneg (zpow_nonneg ht0.le _) (Real.exp_pos _).le),
    ← Real.rpow_intCast t (-(m : ℤ)), Int.cast_neg, Int.cast_natCast]
  exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) hexp

private lemma regInvFourier_2d_deg3_formula (a b : ℕ) (hab : a + b = 3)
    {ε : ℝ} (hε : 0 < ε) (x y : ℝ) (hxy : 0 < x ^ 2 + y ^ 2) :
    let c : ℝ := (x ^ 2 + y ^ 2) / 4
    let p2 : ℝ :=
      if a = 3 then 3 * x / 4 else if b = 3 then 3 * y / 4 else if a = 2 then y / 4 else x / 4
    let p3 : ℝ :=
      if a = 3 then -(x ^ 3 / 8)
      else if b = 3 then -(y ^ 3 / 8)
      else if a = 2 then -(x ^ 2 * y / 8)
      else -(x * y ^ 2 / 8)
    regInvFourier 2
      (fun k : EuclideanSpace ℝ (Fin 2) ↦
        ((k 0 : ℂ) ^ a * (k 1 : ℂ) ^ b) / (‖k‖ ^ 4 : ℂ))
      ε !₂[x, y] =
      Complex.I * (((4 * Real.pi)⁻¹ *
        (p2 * (∫ t : ℝ in Set.Ioi ε, t ^ (-2 : ℤ) * Real.exp (-c / t)) +
         p3 * (∫ t : ℝ in Set.Ioi ε, t ^ (-3 : ℤ) * Real.exp (-c / t)) -
         p2 * (ε * ∫ t : ℝ in Set.Ioi ε, t ^ (-3 : ℤ) * Real.exp (-c / t)) -
         p3 * (ε * ∫ t : ℝ in Set.Ioi ε, t ^ (-4 : ℤ) * Real.exp (-c / t))) : ℝ) : ℂ) := by
  dsimp only
  have hm := regInvFourier_2d_monomial_div_normPow 1 a b (le_refl 1) hab hε x y
  simp only [pow_one, Nat.reduceAdd] at hm
  rw [hm]
  set c : ℝ := (x ^ 2 + y ^ 2) / 4
  have hc : 0 < c := by positivity
  set p2 : ℝ :=
    if a = 3 then 3 * x / 4 else if b = 3 then 3 * y / 4 else if a = 2 then y / 4 else x / 4
  set p3 : ℝ :=
    if a = 3 then -(x ^ 3 / 8)
    else if b = 3 then -(y ^ 3 / 8)
    else if a = 2 then -(x ^ 2 * y / 8)
    else -(x * y ^ 2 / 8)
  have hi2 : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℤ) * Real.exp (-c / t)) (Set.Ioi ε) :=
    integrableOn_inv_pow_mul_exp_Ioi' 2 (by omega) hc hε
  have hi3 : IntegrableOn (fun t : ℝ ↦ t ^ (-3 : ℤ) * Real.exp (-c / t)) (Set.Ioi ε) :=
    integrableOn_inv_pow_mul_exp_Ioi' 3 (by omega) hc hε
  have hi4 : IntegrableOn (fun t : ℝ ↦ t ^ (-4 : ℤ) * Real.exp (-c / t)) (Set.Ioi ε) :=
    integrableOn_inv_pow_mul_exp_Ioi' 4 (by omega) hc hε
  have h1d : ∀ t ∈ Set.Ioi ε,
      ((t - ε : ℝ) : ℂ) *
        (∫ u : ℝ, (u : ℂ) ^ a *
          Complex.exp (Complex.I * (u : ℂ) * (x : ℂ) - (t : ℂ) * (u : ℂ) ^ 2)) *
        (∫ v : ℝ, (v : ℂ) ^ b *
          Complex.exp (Complex.I * (v : ℂ) * (y : ℂ) - (t : ℂ) * (v : ℂ) ^ 2)) =
      (Complex.I * (Real.pi : ℂ)) *
        (((p2 * (t ^ (-2 : ℤ) * Real.exp (-c / t)) +
           p3 * (t ^ (-3 : ℤ) * Real.exp (-c / t)) -
           (ε * p2) * (t ^ (-3 : ℤ) * Real.exp (-c / t)) -
           (ε * p3) * (t ^ (-4 : ℤ) * Real.exp (-c / t))) : ℝ) : ℂ) := by
    intro t (ht : ε < t)
    have ht_pos : 0 < t := lt_trans hε ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hsqrt_mul : (Real.sqrt (Real.pi / t) : ℂ) * (Real.sqrt (Real.pi / t) : ℂ) =
        (Real.pi : ℂ) / (t : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_pos Real.pi_pos ht_pos).le,
        Complex.ofReal_div]
    have hexp_mul : Complex.exp (-((x : ℂ) ^ 2) / (4 * (t : ℂ))) *
        Complex.exp (-((y : ℂ) ^ 2) / (4 * (t : ℂ))) = ((Real.exp (-c / t) : ℝ) : ℂ) := by
      rw [← Complex.exp_add, Complex.ofReal_exp]
      congr 1; dsimp only [c]; push_cast; field_simp [ht0]; ring
    have hfactor : ∀ (p q : ℂ),
        ((t - ε : ℝ) : ℂ) *
          (p * (Real.sqrt (Real.pi / t) : ℂ) * Complex.exp (-((x : ℂ) ^ 2) / (4 * (t : ℂ)))) *
          (q * (Real.sqrt (Real.pi / t) : ℂ) * Complex.exp (-((y : ℂ) ^ 2) / (4 * (t : ℂ)))) =
        (Real.pi : ℂ) * (((t : ℂ) - (ε : ℂ)) * (p * q / (t : ℂ))) *
          ((Real.exp (-c / t) : ℝ) : ℂ) := by
      intro p q
      calc
        _ = ((t : ℂ) - (ε : ℂ)) * (p * q) *
              ((Real.sqrt (Real.pi / t) : ℂ) * (Real.sqrt (Real.pi / t) : ℂ)) *
              (Complex.exp (-((x : ℂ) ^ 2) / (4 * (t : ℂ))) *
                Complex.exp (-((y : ℂ) ^ 2) / (4 * (t : ℂ)))) := by push_cast; ring
        _ = (Real.pi : ℂ) * (((t : ℂ) - (ε : ℂ)) * (p * q / (t : ℂ))) *
              ((Real.exp (-c / t) : ℝ) : ℂ) := by rw [hsqrt_mul, hexp_mul]; ring
    rcases (by omega :
        (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [integral_pow_cexp_three ht_pos x, integral_pow_cexp_zero ht_pos y]
      have h1 := hfactor (Complex.I * ((6 * (x : ℂ) * (t : ℂ) - (x : ℂ) ^ 3) / (8 * (t : ℂ) ^ 3))) 1
      simp only [one_mul] at h1
      rw [h1]; dsimp only [p2, p3]
      simp only [↓reduceIte]
      push_cast; field_simp [ht0]; ring
    · rw [integral_pow_cexp_zero ht_pos x, integral_pow_cexp_three ht_pos y]
      have h1 := hfactor 1 (Complex.I * ((6 * (y : ℂ) * (t : ℂ) - (y : ℂ) ^ 3) / (8 * (t : ℂ) ^ 3)))
      simp only [one_mul] at h1
      rw [h1]; dsimp only [p2, p3]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      push_cast; field_simp [ht0]; ring
    · rw [integral_pow_cexp_two ht_pos x, integral_pow_cexp_one ht_pos y, hfactor]
      dsimp only [p2, p3]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      push_cast; field_simp [ht0]; ring
    · rw [integral_pow_cexp_one ht_pos x, integral_pow_cexp_two ht_pos y, hfactor]
      dsimp only [p2, p3]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      push_cast; field_simp [ht0]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1d, integral_const_mul]
  have hof : ∫ t : ℝ in Set.Ioi ε,
      (((p2 * (t ^ (-2 : ℤ) * Real.exp (-c / t)) +
         p3 * (t ^ (-3 : ℤ) * Real.exp (-c / t)) -
         (ε * p2) * (t ^ (-3 : ℤ) * Real.exp (-c / t)) -
         (ε * p3) * (t ^ (-4 : ℤ) * Real.exp (-c / t))) : ℝ) : ℂ) =
      ((∫ t : ℝ in Set.Ioi ε,
        (p2 * (t ^ (-2 : ℤ) * Real.exp (-c / t)) +
         p3 * (t ^ (-3 : ℤ) * Real.exp (-c / t)) -
         (ε * p2) * (t ^ (-3 : ℤ) * Real.exp (-c / t)) -
         (ε * p3) * (t ^ (-4 : ℤ) * Real.exp (-c / t))) : ℝ) : ℂ) := integral_ofReal
  have hint_split : ∫ t : ℝ in Set.Ioi ε,
      (p2 * (t ^ (-2 : ℤ) * Real.exp (-c / t)) +
       p3 * (t ^ (-3 : ℤ) * Real.exp (-c / t)) -
       (ε * p2) * (t ^ (-3 : ℤ) * Real.exp (-c / t)) -
       (ε * p3) * (t ^ (-4 : ℤ) * Real.exp (-c / t))) =
      p2 * (∫ t : ℝ in Set.Ioi ε, t ^ (-2 : ℤ) * Real.exp (-c / t)) +
      p3 * (∫ t : ℝ in Set.Ioi ε, t ^ (-3 : ℤ) * Real.exp (-c / t)) -
      p2 * (ε * ∫ t : ℝ in Set.Ioi ε, t ^ (-3 : ℤ) * Real.exp (-c / t)) -
      p3 * (ε * ∫ t : ℝ in Set.Ioi ε, t ^ (-4 : ℤ) * Real.exp (-c / t)) := by
    have h12 : IntegrableOn (fun t : ℝ ↦
        p2 * (t ^ (-2 : ℤ) * Real.exp (-c / t)) + p3 * (t ^ (-3 : ℤ) * Real.exp (-c / t)))
        (Set.Ioi ε) := (hi2.const_mul p2).add (hi3.const_mul p3)
    have h123 : IntegrableOn (fun t : ℝ ↦
        p2 * (t ^ (-2 : ℤ) * Real.exp (-c / t)) + p3 * (t ^ (-3 : ℤ) * Real.exp (-c / t)) -
          (ε * p2) * (t ^ (-3 : ℤ) * Real.exp (-c / t))) (Set.Ioi ε) :=
      h12.sub (hi3.const_mul (ε * p2))
    rw [integral_sub h123 (hi4.const_mul (ε * p3)), integral_sub h12 (hi3.const_mul (ε * p2)),
      integral_add (hi2.const_mul p2) (hi3.const_mul p3), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
    ring
  rw [hof, hint_split]
  generalize ∫ t : ℝ in Set.Ioi ε, t ^ (-2 : ℤ) * Real.exp (-c / t) = J2
  generalize ∫ t : ℝ in Set.Ioi ε, t ^ (-3 : ℤ) * Real.exp (-c / t) = J3
  generalize ∫ t : ℝ in Set.Ioi ε, t ^ (-4 : ℤ) * Real.exp (-c / t) = J4
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]; ring

private lemma tendsto_2d_deg3_monomial (a b : ℕ) (hab : a + b = 3) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    let x := R * Real.cos θ
    let y := R * Real.sin θ
    let p2 : ℝ :=
      if a = 3 then 3 * x / 4 else if b = 3 then 3 * y / 4 else if a = 2 then y / 4 else x / 4
    let p3 : ℝ :=
      if a = 3 then -(x ^ 3 / 8)
      else if b = 3 then -(y ^ 3 / 8)
      else if a = 2 then -(x ^ 2 * y / 8)
      else -(x * y ^ 2 / 8)
    Tendsto
      (fun ε : ℝ ↦
        regInvFourier 2
          (fun k : EuclideanSpace ℝ (Fin 2) ↦
            ((k 0 : ℂ) ^ a * (k 1 : ℂ) ^ b) / (‖k‖ ^ 4 : ℂ))
          ε !₂[x, y])
      (𝓝[>] 0)
      (𝓝 (Complex.I * (((4 * Real.pi)⁻¹ *
        (p2 * (R ^ 2 / 4)⁻¹ + p3 * ((R ^ 2 / 4) ^ (-2 : ℤ))) : ℝ) : ℂ))) := by
  dsimp only
  set x := R * Real.cos θ
  set y := R * Real.sin θ
  have hR2 : x ^ 2 + y ^ 2 = R ^ 2 := by
    dsimp only [x, y]; linear_combination R ^ 2 * Real.cos_sq_add_sin_sq θ
  have hxy : 0 < x ^ 2 + y ^ 2 := by rw [hR2]; positivity
  set c : ℝ := R ^ 2 / 4
  have hc : 0 < c := by positivity
  set p2 : ℝ :=
    if a = 3 then 3 * x / 4 else if b = 3 then 3 * y / 4 else if a = 2 then y / 4 else x / 4
  set p3 : ℝ :=
    if a = 3 then -(x ^ 3 / 8)
    else if b = 3 then -(y ^ 3 / 8)
    else if a = 2 then -(x ^ 2 * y / 8)
    else -(x * y ^ 2 / 8)
  have hreal : Tendsto (fun ε : ℝ ↦
      (4 * Real.pi)⁻¹ *
        (p2 * (∫ t : ℝ in Set.Ioi ε, t ^ (-2 : ℤ) * Real.exp (-c / t)) +
         p3 * (∫ t : ℝ in Set.Ioi ε, t ^ (-3 : ℤ) * Real.exp (-c / t)) -
         p2 * (ε * ∫ t : ℝ in Set.Ioi ε, t ^ (-3 : ℤ) * Real.exp (-c / t)) -
         p3 * (ε * ∫ t : ℝ in Set.Ioi ε, t ^ (-4 : ℤ) * Real.exp (-c / t))))
      (𝓝[>] 0)
      (𝓝 ((4 * Real.pi)⁻¹ * (p2 * c⁻¹ + p3 * c ^ (-2 : ℤ)))) := by
    simpa only [mul_zero, sub_zero] using
      (((((tendsto_integral_Ioi_inv_sq_mul_exp hc).const_mul p2).add
        ((tendsto_integral_Ioi_inv_cube_mul_exp hc).const_mul p3)).sub
        ((tendsto_mul_integral_Ioi_inv_cube_mul_exp hc).const_mul p2)).sub
        ((tendsto_mul_integral_Ioi_inv_fourth_mul_exp hc).const_mul p3)).const_mul
        (4 * Real.pi)⁻¹
  refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).const_mul
    Complex.I).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [Function.comp_apply]
  rw [regInvFourier_2d_deg3_formula a b hab hε x y hxy]
  dsimp only [c]; rw [hR2]

private lemma tendsto_2d_deg3_monomial_pow {R : ℝ} (hR : 0 < R) (θ : ℝ)
    (a b : ℕ) (hab : a + b = 3) (rhs : ℝ)
    (hrhs :
      (4 * Real.pi)⁻¹ *
        ((if a = 3 then 3 * (R * Real.cos θ) / 4
          else if b = 3 then 3 * (R * Real.sin θ) / 4
          else if a = 2 then R * Real.sin θ / 4
          else R * Real.cos θ / 4) * (R ^ 2 / 4)⁻¹ +
        (if a = 3 then -((R * Real.cos θ) ^ 3 / 8)
          else if b = 3 then -((R * Real.sin θ) ^ 3 / 8)
          else if a = 2 then -((R * Real.cos θ) ^ 2 * (R * Real.sin θ) / 8)
          else -(R * Real.cos θ * (R * Real.sin θ) ^ 2 / 8)) * (16 / R ^ 4)) = rhs) :
    Tendsto
      (fun ε : ℝ ↦
        regInvFourier 2
          (fun k : EuclideanSpace ℝ (Fin 2) ↦ ((k 0 ^ a * k 1 ^ b / ‖k‖ ^ 4 : ℝ) : ℂ))
          ε !₂[R * Real.cos θ, R * Real.sin θ])
      (𝓝[>] 0)
      (𝓝 (Complex.I * (rhs : ℂ))) := by
  have h := tendsto_2d_deg3_monomial a b hab hR θ
  dsimp only at h
  have hc2 : (R ^ 2 / 4) ^ (-2 : ℤ) = 16 / R ^ 4 := by
    rw [show (R ^ 2 / 4) ^ (-2 : ℤ) = ((R ^ 2 / 4) ^ 2)⁻¹ from rfl]
    field_simp [hR.ne']; ring
  rw [hc2, hrhs] at h
  convert h using 3
  ext k; push_cast; ring

/-- Exact `ε → 0⁺` limit of `regInvFourier 2 (k ↦ k_x³ / ‖k‖⁴)` in polar coordinates. -/
theorem regInvFourier_2d_kxCube_div_normFourth {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        regInvFourier 2 (fun k : EuclideanSpace ℝ (Fin 2) ↦ ((k 0 ^ 3 / ‖k‖ ^ 4 : ℝ) : ℂ))
          ε !₂[R * Real.cos θ, R * Real.sin θ])
      (𝓝[>] 0)
      (𝓝 (Complex.I * (((3 * Real.cos θ - 2 * Real.cos θ ^ 3) / (4 * Real.pi * R) : ℝ) : ℂ))) := by
  simpa only [pow_zero, pow_one, one_mul, mul_one] using
    tendsto_2d_deg3_monomial_pow hR θ 3 0 (by omega)
      ((3 * Real.cos θ - 2 * Real.cos θ ^ 3) / (4 * Real.pi * R))
      (by simp only [↓reduceIte]; field_simp [Real.pi_ne_zero, hR.ne']; ring)

/-- Exact `ε → 0⁺` limit of `regInvFourier 2 (k ↦ k_y³ / ‖k‖⁴)` in polar coordinates. -/
theorem regInvFourier_2d_kyCube_div_normFourth {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        regInvFourier 2 (fun k : EuclideanSpace ℝ (Fin 2) ↦ ((k 1 ^ 3 / ‖k‖ ^ 4 : ℝ) : ℂ))
          ε !₂[R * Real.cos θ, R * Real.sin θ])
      (𝓝[>] 0)
      (𝓝 (Complex.I * (((3 * Real.sin θ - 2 * Real.sin θ ^ 3) / (4 * Real.pi * R) : ℝ) : ℂ))) := by
  simpa only [pow_zero, pow_one, one_mul, mul_one] using
    tendsto_2d_deg3_monomial_pow hR θ 0 3 (by omega)
      ((3 * Real.sin θ - 2 * Real.sin θ ^ 3) / (4 * Real.pi * R))
      (by simp only [Nat.reduceEqDiff, ↓reduceIte]; field_simp [Real.pi_ne_zero, hR.ne']; ring)

/-- Exact `ε → 0⁺` limit of `regInvFourier 2 (k ↦ k_x² k_y / ‖k‖⁴)` in polar coordinates. -/
theorem regInvFourier_2d_kxSqKy_div_normFourth {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        regInvFourier 2 (fun k : EuclideanSpace ℝ (Fin 2) ↦ ((k 0 ^ 2 * k 1 / ‖k‖ ^ 4 : ℝ) : ℂ))
          ε !₂[R * Real.cos θ, R * Real.sin θ])
      (𝓝[>] 0)
      (𝓝 (Complex.I *
        (((Real.sin θ - 2 * Real.cos θ ^ 2 * Real.sin θ) / (4 * Real.pi * R) : ℝ) : ℂ))) := by
  simpa only [pow_zero, pow_one, one_mul, mul_one] using
    tendsto_2d_deg3_monomial_pow hR θ 2 1 (by omega)
      ((Real.sin θ - 2 * Real.cos θ ^ 2 * Real.sin θ) / (4 * Real.pi * R))
      (by simp only [Nat.reduceEqDiff, ↓reduceIte]; field_simp [Real.pi_ne_zero, hR.ne']; ring)

/-- Exact `ε → 0⁺` limit of `regInvFourier 2 (k ↦ k_x k_y² / ‖k‖⁴)` in polar coordinates. -/
theorem regInvFourier_2d_kxKySq_div_normFourth {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        regInvFourier 2 (fun k : EuclideanSpace ℝ (Fin 2) ↦ ((k 0 * k 1 ^ 2 / ‖k‖ ^ 4 : ℝ) : ℂ))
          ε !₂[R * Real.cos θ, R * Real.sin θ])
      (𝓝[>] 0)
      (𝓝 (Complex.I *
        (((Real.cos θ - 2 * Real.cos θ * Real.sin θ ^ 2) / (4 * Real.pi * R) : ℝ) : ℂ))) := by
  simpa only [pow_zero, pow_one, one_mul, mul_one] using
    tendsto_2d_deg3_monomial_pow hR θ 1 2 (by omega)
      ((Real.cos θ - 2 * Real.cos θ * Real.sin θ ^ 2) / (4 * Real.pi * R))
      (by simp only [Nat.reduceEqDiff, ↓reduceIte]; field_simp [Real.pi_ne_zero, hR.ne']; ring)

/-- Exact 2D real-space point-force stress Green's functions `𝒮^μ_{αβ}(r)` for a unit point force
in the `x` or `y` direction (Eqs. 867–872 with the `1/π` Fourier normalization and the repaired
sign on `𝒮^x_{yy}(r)`). -/
noncomputable def triangularForceGreenReal (R₀ a₀ R θ : ℝ) (μ α β : Fin 2) : ℝ :=
  let den := Real.pi * (2 * R₀ - a₀) * R
  match μ, α, β with
  | 0, 0, 0 => (4 * (R₀ - a₀) * Real.cos θ + a₀ * Real.cos (3 * θ)) / den
  | 0, 0, 1 | 0, 1, 0 => (2 * R₀ - a₀ + 2 * a₀ * Real.cos (2 * θ)) * Real.sin θ / den
  | 0, 1, 1 => -(a₀ * Real.cos (3 * θ)) / den
  | 1, 0, 0 => a₀ * Real.sin (3 * θ) / den
  | 1, 0, 1 | 1, 1, 0 => (2 * R₀ - a₀ - 2 * a₀ * Real.cos (2 * θ)) * Real.cos θ / den
  | 1, 1, 1 => (4 * (R₀ - a₀) * Real.sin θ - a₀ * Real.sin (3 * θ)) / den

/-- Definitional expansion of `triangularForceGreenReal`. -/
theorem triangularForceGreenReal_def (R₀ a₀ R θ : ℝ) (μ α β : Fin 2) :
    triangularForceGreenReal R₀ a₀ R θ μ α β =
      let den := Real.pi * (2 * R₀ - a₀) * R
      match μ, α, β with
      | 0, 0, 0 => (4 * (R₀ - a₀) * Real.cos θ + a₀ * Real.cos (3 * θ)) / den
      | 0, 0, 1 | 0, 1, 0 => (2 * R₀ - a₀ + 2 * a₀ * Real.cos (2 * θ)) * Real.sin θ / den
      | 0, 1, 1 => -(a₀ * Real.cos (3 * θ)) / den
      | 1, 0, 0 => a₀ * Real.sin (3 * θ) / den
      | 1, 0, 1 | 1, 1, 0 => (2 * R₀ - a₀ - 2 * a₀ * Real.cos (2 * θ)) * Real.cos θ / den
      | 1, 1, 1 => (4 * (R₀ - a₀) * Real.sin θ - a₀ * Real.sin (3 * θ)) / den := by rfl

private lemma trig_three_cos (θ : ℝ) : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
  have h1 : 3 * θ = 2 * θ + θ := by ring
  rw [h1, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)
  linear_combination -2 * Real.cos θ * hs2

private lemma trig_three_sin (θ : ℝ) : Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := by
  have h1 : 3 * θ = 2 * θ + θ := by ring
  rw [h1, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := eq_sub_of_add_eq (Real.cos_sq_add_sin_sq θ)
  linear_combination 4 * Real.sin θ * hc2

/-- Exact `ε → 0⁺` negative-phase regularized inverse Fourier transforms of all six 2D
small-`k` point-force stress Green's functions (Eqs. 1071–1073 → Eqs. 867–872). -/
theorem regInvFourier_2d_pointForce_real_asympt {R₀ a₀ : ℝ} (h2R1 : 2 * R₀ - a₀ ≠ 0)
    {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    let invF := fun (H : EuclideanSpace ℝ (Fin 2) → ℂ) (ε : ℝ) ↦
      ((2 * Real.pi) ^ 2 : ℂ)⁻¹ *
        ∫ k : EuclideanSpace ℝ (Fin 2),
          Complex.exp (-Complex.I * (inner ℝ k !₂[R * Real.cos θ, R * Real.sin θ] : ℂ) -
            (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * H k
    let Hx_xx : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦
      -2 * Complex.I *
        (((k 0 * (k 1 ^ 2 * (4 * R₀ - a₀) + k 0 ^ 2 * (4 * R₀ - 5 * a₀))) /
          (‖k‖ ^ 4 * (2 * R₀ - a₀)) : ℝ) : ℂ)
    let Hx_yy : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦
      -2 * Complex.I *
        (((k 0 * (k 0 ^ 2 - 3 * k 1 ^ 2) * a₀) / (‖k‖ ^ 4 * (2 * R₀ - a₀)) : ℝ) : ℂ)
    let Hx_xy : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦
      -2 * Complex.I *
        (((k 1 * (k 0 ^ 2 * (2 * R₀ - 5 * a₀) + k 1 ^ 2 * (2 * R₀ - a₀))) /
          (‖k‖ ^ 4 * (2 * R₀ - a₀)) : ℝ) : ℂ)
    let Hy_yy : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦
      -2 * Complex.I *
        (((k 1 * (k 0 ^ 2 * (4 * R₀ - a₀) + k 1 ^ 2 * (4 * R₀ - 5 * a₀))) /
          (‖k‖ ^ 4 * (2 * R₀ - a₀)) : ℝ) : ℂ)
    let Hy_xx : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦
      -2 * Complex.I *
        (((k 1 * (k 1 ^ 2 - 3 * k 0 ^ 2) * a₀) / (‖k‖ ^ 4 * (2 * R₀ - a₀)) : ℝ) : ℂ)
    let Hy_yx : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦
      -2 * Complex.I *
        (((k 0 * (k 1 ^ 2 * (2 * R₀ - 5 * a₀) + k 0 ^ 2 * (2 * R₀ - a₀))) /
          (‖k‖ ^ 4 * (2 * R₀ - a₀)) : ℝ) : ℂ)
    Tendsto (invF Hx_xx) (𝓝[>] 0) (𝓝 ((-triangularForceGreenReal R₀ a₀ R θ 0 0 0 : ℝ) : ℂ)) ∧
      Tendsto (invF Hx_xy) (𝓝[>] 0) (𝓝 ((-triangularForceGreenReal R₀ a₀ R θ 0 0 1 : ℝ) : ℂ)) ∧
      Tendsto (invF Hx_yy) (𝓝[>] 0) (𝓝 ((-triangularForceGreenReal R₀ a₀ R θ 0 1 1 : ℝ) : ℂ)) ∧
      Tendsto (invF Hy_xx) (𝓝[>] 0) (𝓝 ((-triangularForceGreenReal R₀ a₀ R θ 1 0 0 : ℝ) : ℂ)) ∧
      Tendsto (invF Hy_yx) (𝓝[>] 0) (𝓝 ((-triangularForceGreenReal R₀ a₀ R θ 1 0 1 : ℝ) : ℂ)) ∧
      Tendsto (invF Hy_yy) (𝓝[>] 0) (𝓝 ((-triangularForceGreenReal R₀ a₀ R θ 1 1 1 : ℝ) : ℂ)) := by
  dsimp only
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hR0 : R ≠ 0 := hR.ne'
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h_even_norm : ∀ k : EuclideanSpace ℝ (Fin 2), (‖-k‖ ^ 4 : ℝ) = ‖k‖ ^ 4 := fun k ↦ by
    rw [norm_neg]
  have h_integrable_mon : ∀ (a b : ℕ), a + b = 3 → ∀ {ε : ℝ}, 0 < ε →
      Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (Complex.I * (inner ℝ k !₂[R * Real.cos θ, R * Real.sin θ] : ℂ) -
          (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) *
        (((k 0 ^ a * k 1 ^ b / ‖k‖ ^ 4 : ℝ) : ℂ))) := by
    intro a b hab ε hε
    refine (integrable_inv_norm_mul_exp_2d hε).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [Measure.ae_ne (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0] with k hk
    have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hk0 : |k 0| ≤ ‖k‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k 0
    have hk1 : |k 1| ≤ ‖k‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k 1
    have hnum : |k 0 ^ a * k 1 ^ b| ≤ ‖k‖ ^ 3 := by
      rw [abs_mul, abs_pow, abs_pow, ← hab, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hk0 a)
        (pow_le_pow_left₀ (abs_nonneg _) hk1 b) (pow_nonneg (abs_nonneg _) b)
        (pow_nonneg hk_pos.le a)
    have hdiv_le : |k 0 ^ a * k 1 ^ b / ‖k‖ ^ 4| ≤ ‖k‖⁻¹ := by
      rw [abs_div, abs_pow, abs_of_pos hk_pos, div_le_iff₀ (pow_pos hk_pos 4)]
      calc
        |k 0 ^ a * k 1 ^ b| ≤ ‖k‖ ^ 3 := hnum
        _ = ‖k‖⁻¹ * ‖k‖ ^ 4 := by field_simp [hk_pos.ne']
    have hnorm_exp :
        ‖Complex.exp (Complex.I * (inner ℝ k !₂[R * Real.cos θ, R * Real.sin θ] : ℂ) -
          (ε : ℂ) * (‖k‖ ^ 2 : ℂ))‖ = Real.exp (-ε * ‖k‖ ^ 2) := by
      rw [Complex.norm_exp, ← Complex.ofReal_pow]
      congr 1
      simp only [sub_re, mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_self, zero_sub]
      ring
    rw [norm_mul, hnorm_exp, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le
  have odd_neg_lim : ∀ (c1 c2 : ℝ) (f1 f2 : EuclideanSpace ℝ (Fin 2) → ℝ) (L1 L2 : ℝ),
      (∀ k, f1 (-k) = -f1 k) → (∀ k, f2 (-k) = -f2 k) →
      (∀ {ε : ℝ}, 0 < ε → Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (Complex.I * (inner ℝ k !₂[R * Real.cos θ, R * Real.sin θ] : ℂ) -
          (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * (f1 k : ℂ))) →
      (∀ {ε : ℝ}, 0 < ε → Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (Complex.I * (inner ℝ k !₂[R * Real.cos θ, R * Real.sin θ] : ℂ) -
          (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * (f2 k : ℂ))) →
      Tendsto (fun ε ↦ regInvFourier 2 (fun k ↦ (f1 k : ℂ)) ε !₂[R * Real.cos θ, R * Real.sin θ])
        (𝓝[>] 0) (𝓝 (Complex.I * (L1 : ℂ))) →
      Tendsto (fun ε ↦ regInvFourier 2 (fun k ↦ (f2 k : ℂ)) ε !₂[R * Real.cos θ, R * Real.sin θ])
        (𝓝[>] 0) (𝓝 (Complex.I * (L2 : ℂ))) →
      Tendsto
        (fun ε : ℝ ↦ ((2 * Real.pi) ^ 2 : ℂ)⁻¹ *
          ∫ k : EuclideanSpace ℝ (Fin 2),
            Complex.exp (-Complex.I * (inner ℝ k !₂[R * Real.cos θ, R * Real.sin θ] : ℂ) -
              (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) *
            (-2 * Complex.I * (((c1 * f1 k + c2 * f2 k : ℝ) : ℂ))))
        (𝓝[>] 0) (𝓝 (((-2 * (c1 * L1 + c2 * L2) : ℝ) : ℂ))) := by
    intro c1 c2 f1 f2 L1 L2 hf1 hf2 hi1_all hi2_all hL1 hL2
    let H : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦
      -2 * Complex.I * (((c1 * f1 k + c2 * f2 k : ℝ) : ℂ))
    have hodd : ∀ k, H (-k) = -H k := fun k ↦ by
      dsimp only [H]; rw [hf1 k, hf2 k]; push_cast; ring
    have hcomb : Tendsto (fun ε ↦ regInvFourier 2 H ε !₂[R * Real.cos θ, R * Real.sin θ])
        (𝓝[>] 0) (𝓝 (-2 * Complex.I * ((c1 : ℂ) * (Complex.I * (L1 : ℂ)) +
          (c2 : ℂ) * (Complex.I * (L2 : ℂ))))) := by
      have h1 := ((hL1.const_mul (c1 : ℂ)).add (hL2.const_mul (c2 : ℂ))).const_mul (-2 * Complex.I)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hi1 : Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (Complex.I * (inner ℝ k !₂[R * Real.cos θ, R * Real.sin θ] : ℂ) -
            (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * ((c1 : ℂ) * (f1 k : ℂ))) := by
        simpa only [mul_left_comm, mul_assoc] using (hi1_all hε).const_mul (c1 : ℂ)
      have hi2 : Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (Complex.I * (inner ℝ k !₂[R * Real.cos θ, R * Real.sin θ] : ℂ) -
            (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * ((c2 : ℂ) * (f2 k : ℂ))) := by
        simpa only [mul_left_comm, mul_assoc] using (hi2_all hε).const_mul (c2 : ℂ)
      have hsum := regInvFourier_add 2 hi1 hi2
      rw [regInvFourier_const_mul, regInvFourier_const_mul] at hsum
      have hconst := regInvFourier_const_mul 2 (-2 * Complex.I)
        (fun k ↦ (c1 : ℂ) * (f1 k : ℂ) + (c2 : ℂ) * (f2 k : ℂ)) ε !₂[R * Real.cos θ, R * Real.sin θ]
      rw [hsum] at hconst
      rw [← hconst]
      congr 2; ext k; dsimp only [H]; push_cast; ring
    have hneg := hcomb.neg
    have heq_lim : -(-2 * Complex.I * ((c1 : ℂ) * (Complex.I * (L1 : ℂ)) +
        (c2 : ℂ) * (Complex.I * (L2 : ℂ)))) = (((-2 * (c1 * L1 + c2 * L2) : ℝ) : ℂ)) := by
      push_cast
      calc
        -(-2 * Complex.I * ((c1 : ℂ) * (Complex.I * (L1 : ℂ)) +
            (c2 : ℂ) * (Complex.I * (L2 : ℂ))))
            = 2 * (Complex.I * Complex.I) * ((c1 : ℂ) * (L1 : ℂ) + (c2 : ℂ) * (L2 : ℂ)) := by ring
        _ = -2 * ((c1 : ℂ) * (L1 : ℂ) + (c2 : ℂ) * (L2 : ℂ)) := by
              rw [Complex.I_mul_I]; ring
    rw [heq_lim] at hneg
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    exact (regInvFourier_odd_neg_phase 2 hodd ε !₂[R * Real.cos θ, R * Real.sin θ]).symm
  have hodd_30 : ∀ k : EuclideanSpace ℝ (Fin 2),
      (-k) 0 ^ 3 / ‖-k‖ ^ 4 = -(k 0 ^ 3 / ‖k‖ ^ 4) := fun k ↦ by
    rw [h_even_norm]; simp; ring
  have hodd_03 : ∀ k : EuclideanSpace ℝ (Fin 2),
      (-k) 1 ^ 3 / ‖-k‖ ^ 4 = -(k 1 ^ 3 / ‖k‖ ^ 4) := fun k ↦ by
    rw [h_even_norm]; simp; ring
  have hodd_21 : ∀ k : EuclideanSpace ℝ (Fin 2),
      (-k) 0 ^ 2 * (-k) 1 / ‖-k‖ ^ 4 = -(k 0 ^ 2 * k 1 / ‖k‖ ^ 4) := fun k ↦ by
    rw [h_even_norm]; simp; ring
  have hodd_12 : ∀ k : EuclideanSpace ℝ (Fin 2),
      (-k) 0 * (-k) 1 ^ 2 / ‖-k‖ ^ 4 = -(k 0 * k 1 ^ 2 / ‖k‖ ^ 4) := fun k ↦ by
    rw [h_even_norm]; simp; ring
  have hi30 : ∀ {ε : ℝ}, 0 < ε → Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (inner ℝ k !₂[R * Real.cos θ, R * Real.sin θ] : ℂ) -
        (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * ((k 0 ^ 3 / ‖k‖ ^ 4 : ℝ) : ℂ)) := fun hε ↦ by
    simpa only [pow_zero, mul_one] using h_integrable_mon 3 0 (by omega) hε
  have hi03 : ∀ {ε : ℝ}, 0 < ε → Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (inner ℝ k !₂[R * Real.cos θ, R * Real.sin θ] : ℂ) -
        (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * ((k 1 ^ 3 / ‖k‖ ^ 4 : ℝ) : ℂ)) := fun hε ↦ by
    simpa only [pow_zero, one_mul] using h_integrable_mon 0 3 (by omega) hε
  have hi21 : ∀ {ε : ℝ}, 0 < ε → Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (inner ℝ k !₂[R * Real.cos θ, R * Real.sin θ] : ℂ) -
        (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * ((k 0 ^ 2 * k 1 / ‖k‖ ^ 4 : ℝ) : ℂ)) := fun hε ↦ by
    simpa only [pow_one] using h_integrable_mon 2 1 (by omega) hε
  have hi12 : ∀ {ε : ℝ}, 0 < ε → Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (inner ℝ k !₂[R * Real.cos θ, R * Real.sin θ] : ℂ) -
        (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * ((k 0 * k 1 ^ 2 / ‖k‖ ^ 4 : ℝ) : ℂ)) := fun hε ↦ by
    simpa only [pow_one] using h_integrable_mon 1 2 (by omega) hε
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 𝒮^x_{xx}
    have hlim := odd_neg_lim
      ((4 * R₀ - 5 * a₀) / (2 * R₀ - a₀)) ((4 * R₀ - a₀) / (2 * R₀ - a₀))
      (fun k ↦ k 0 ^ 3 / ‖k‖ ^ 4) (fun k ↦ k 0 * k 1 ^ 2 / ‖k‖ ^ 4)
      ((3 * Real.cos θ - 2 * Real.cos θ ^ 3) / (4 * Real.pi * R))
      ((Real.cos θ - 2 * Real.cos θ * Real.sin θ ^ 2) / (4 * Real.pi * R))
      hodd_30 hodd_12 hi30 hi12
      (regInvFourier_2d_kxCube_div_normFourth hR θ)
      (regInvFourier_2d_kxKySq_div_normFourth hR θ)
    have hval :
        -2 * (((4 * R₀ - 5 * a₀) / (2 * R₀ - a₀)) *
          ((3 * Real.cos θ - 2 * Real.cos θ ^ 3) / (4 * Real.pi * R)) +
         ((4 * R₀ - a₀) / (2 * R₀ - a₀)) *
          ((Real.cos θ - 2 * Real.cos θ * Real.sin θ ^ 2) / (4 * Real.pi * R))) =
        -triangularForceGreenReal R₀ a₀ R θ 0 0 0 := by
      rw [triangularForceGreenReal_def, trig_three_cos]
      dsimp only
      have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq hsc
      rw [hs2]; field_simp [hpi, h2R1, hR0]; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    congr 2; ext k; congr 2; push_cast; field_simp [h2R1]; ring
  · -- 𝒮^x_{xy}
    have hlim := odd_neg_lim
      ((2 * R₀ - 5 * a₀) / (2 * R₀ - a₀)) ((2 * R₀ - a₀) / (2 * R₀ - a₀))
      (fun k ↦ k 0 ^ 2 * k 1 / ‖k‖ ^ 4) (fun k ↦ k 1 ^ 3 / ‖k‖ ^ 4)
      ((Real.sin θ - 2 * Real.cos θ ^ 2 * Real.sin θ) / (4 * Real.pi * R))
      ((3 * Real.sin θ - 2 * Real.sin θ ^ 3) / (4 * Real.pi * R))
      hodd_21 hodd_03 hi21 hi03
      (regInvFourier_2d_kxSqKy_div_normFourth hR θ)
      (regInvFourier_2d_kyCube_div_normFourth hR θ)
    have hval :
        -2 * (((2 * R₀ - 5 * a₀) / (2 * R₀ - a₀)) *
          ((Real.sin θ - 2 * Real.cos θ ^ 2 * Real.sin θ) / (4 * Real.pi * R)) +
         ((2 * R₀ - a₀) / (2 * R₀ - a₀)) *
          ((3 * Real.sin θ - 2 * Real.sin θ ^ 3) / (4 * Real.pi * R))) =
        -triangularForceGreenReal R₀ a₀ R θ 0 0 1 := by
      rw [triangularForceGreenReal_def, Real.cos_two_mul']
      have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := eq_sub_of_add_eq (Real.cos_sq_add_sin_sq θ)
      rw [hc2]; field_simp [hpi, h2R1, hR0]; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    congr 2; ext k; congr 2; push_cast; field_simp [h2R1]
  · -- 𝒮^x_{yy}
    have hlim := odd_neg_lim
      (a₀ / (2 * R₀ - a₀)) (-3 * a₀ / (2 * R₀ - a₀))
      (fun k ↦ k 0 ^ 3 / ‖k‖ ^ 4) (fun k ↦ k 0 * k 1 ^ 2 / ‖k‖ ^ 4)
      ((3 * Real.cos θ - 2 * Real.cos θ ^ 3) / (4 * Real.pi * R))
      ((Real.cos θ - 2 * Real.cos θ * Real.sin θ ^ 2) / (4 * Real.pi * R))
      hodd_30 hodd_12 hi30 hi12
      (regInvFourier_2d_kxCube_div_normFourth hR θ)
      (regInvFourier_2d_kxKySq_div_normFourth hR θ)
    have hval :
        -2 * ((a₀ / (2 * R₀ - a₀)) *
          ((3 * Real.cos θ - 2 * Real.cos θ ^ 3) / (4 * Real.pi * R)) +
         (-3 * a₀ / (2 * R₀ - a₀)) *
          ((Real.cos θ - 2 * Real.cos θ * Real.sin θ ^ 2) / (4 * Real.pi * R))) =
        -triangularForceGreenReal R₀ a₀ R θ 0 1 1 := by
      rw [triangularForceGreenReal_def, trig_three_cos]
      dsimp only
      have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq hsc
      rw [hs2]; field_simp [hpi, h2R1, hR0]; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    congr 2; ext k; congr 2; push_cast; field_simp [h2R1]; ring
  · -- 𝒮^y_{xx}
    have hlim := odd_neg_lim
      (a₀ / (2 * R₀ - a₀)) (-3 * a₀ / (2 * R₀ - a₀))
      (fun k ↦ k 1 ^ 3 / ‖k‖ ^ 4) (fun k ↦ k 0 ^ 2 * k 1 / ‖k‖ ^ 4)
      ((3 * Real.sin θ - 2 * Real.sin θ ^ 3) / (4 * Real.pi * R))
      ((Real.sin θ - 2 * Real.cos θ ^ 2 * Real.sin θ) / (4 * Real.pi * R))
      hodd_03 hodd_21 hi03 hi21
      (regInvFourier_2d_kyCube_div_normFourth hR θ)
      (regInvFourier_2d_kxSqKy_div_normFourth hR θ)
    have hval :
        -2 * ((a₀ / (2 * R₀ - a₀)) *
          ((3 * Real.sin θ - 2 * Real.sin θ ^ 3) / (4 * Real.pi * R)) +
         (-3 * a₀ / (2 * R₀ - a₀)) *
          ((Real.sin θ - 2 * Real.cos θ ^ 2 * Real.sin θ) / (4 * Real.pi * R))) =
        -triangularForceGreenReal R₀ a₀ R θ 1 0 0 := by
      rw [triangularForceGreenReal_def, trig_three_sin]
      dsimp only
      have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := eq_sub_of_add_eq (Real.cos_sq_add_sin_sq θ)
      rw [hc2]; field_simp [hpi, h2R1, hR0]; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    congr 2; ext k; congr 2; push_cast; field_simp [h2R1]; ring
  · -- 𝒮^y_{yx}
    have hlim := odd_neg_lim
      ((2 * R₀ - 5 * a₀) / (2 * R₀ - a₀)) ((2 * R₀ - a₀) / (2 * R₀ - a₀))
      (fun k ↦ k 0 * k 1 ^ 2 / ‖k‖ ^ 4) (fun k ↦ k 0 ^ 3 / ‖k‖ ^ 4)
      ((Real.cos θ - 2 * Real.cos θ * Real.sin θ ^ 2) / (4 * Real.pi * R))
      ((3 * Real.cos θ - 2 * Real.cos θ ^ 3) / (4 * Real.pi * R))
      hodd_12 hodd_30 hi12 hi30
      (regInvFourier_2d_kxKySq_div_normFourth hR θ)
      (regInvFourier_2d_kxCube_div_normFourth hR θ)
    have hval :
        -2 * (((2 * R₀ - 5 * a₀) / (2 * R₀ - a₀)) *
          ((Real.cos θ - 2 * Real.cos θ * Real.sin θ ^ 2) / (4 * Real.pi * R)) +
         ((2 * R₀ - a₀) / (2 * R₀ - a₀)) *
          ((3 * Real.cos θ - 2 * Real.cos θ ^ 3) / (4 * Real.pi * R))) =
        -triangularForceGreenReal R₀ a₀ R θ 1 0 1 := by
      rw [triangularForceGreenReal_def, Real.cos_two_mul]
      have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq hsc
      rw [hs2]; field_simp [hpi, h2R1, hR0]; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    congr 2; ext k; congr 2; push_cast; field_simp [h2R1]
  · -- 𝒮^y_{yy}
    have hlim := odd_neg_lim
      ((4 * R₀ - 5 * a₀) / (2 * R₀ - a₀)) ((4 * R₀ - a₀) / (2 * R₀ - a₀))
      (fun k ↦ k 1 ^ 3 / ‖k‖ ^ 4) (fun k ↦ k 0 ^ 2 * k 1 / ‖k‖ ^ 4)
      ((3 * Real.sin θ - 2 * Real.sin θ ^ 3) / (4 * Real.pi * R))
      ((Real.sin θ - 2 * Real.cos θ ^ 2 * Real.sin θ) / (4 * Real.pi * R))
      hodd_03 hodd_21 hi03 hi21
      (regInvFourier_2d_kyCube_div_normFourth hR θ)
      (regInvFourier_2d_kxSqKy_div_normFourth hR θ)
    have hval :
        -2 * (((4 * R₀ - 5 * a₀) / (2 * R₀ - a₀)) *
          ((3 * Real.sin θ - 2 * Real.sin θ ^ 3) / (4 * Real.pi * R)) +
         ((4 * R₀ - a₀) / (2 * R₀ - a₀)) *
          ((Real.sin θ - 2 * Real.cos θ ^ 2 * Real.sin θ) / (4 * Real.pi * R))) =
        -triangularForceGreenReal R₀ a₀ R θ 1 1 1 := by
      rw [triangularForceGreenReal_def, trig_three_sin]
      dsimp only
      have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := eq_sub_of_add_eq (Real.cos_sq_add_sin_sq θ)
      rw [hc2]; field_simp [hpi, h2R1, hR0]; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    congr 2; ext k; congr 2; push_cast; field_simp [h2R1]; ring

/-- Trace identity `𝒮^x_{xx}(r) + 𝒮^x_{yy}(r) = 4 (R₀ - a₀) cos θ / (π (2 R₀ - a₀) R)`,
confirming the cancellation of the `cos(3θ)` harmonic in the trace of the repaired point-force
stress Green's function (Eqs. 867, 869). -/
theorem triangularForceGreenReal_trace_x (R₀ a₀ R θ : ℝ) :
    triangularForceGreenReal R₀ a₀ R θ 0 0 0 + triangularForceGreenReal R₀ a₀ R θ 0 1 1 =
      4 * (R₀ - a₀) * Real.cos θ / (Real.pi * (2 * R₀ - a₀) * R) := by
  rw [triangularForceGreenReal_def, triangularForceGreenReal_def]
  dsimp only; ring

/-- Errata witness for Eq. (869): Eq. (869) prints `+a₀ cos(3θ)` (the same sign as Eq. 867's
`+a₀ cos(3θ)` in `𝒮^x_{xx}`), which fails to cancel the `cos(3θ)` harmonic in
`𝒮^x_{xx} + 𝒮^x_{yy}` and differs from `-a₀ cos(3θ) / (π (2 R₀ - a₀) R)` at
`(R₀ = 2, a₀ = 1, R = 1, θ = 0)`. -/
theorem errata_2d_realspace_pointForce_eq869_sign :
    let R₀ : ℝ := 2
    let a₀ : ℝ := 1
    let R : ℝ := 1
    let θ : ℝ := 0
    let paper869 := a₀ * Real.cos (3 * θ) / ((2 * R₀ - a₀) * R)
    triangularForceGreenReal R₀ a₀ R θ 0 1 1 = -1 / (3 * Real.pi) ∧
      paper869 = 1 / 3 ∧
      triangularForceGreenReal R₀ a₀ R θ 0 1 1 < 0 ∧
      0 < paper869 ∧
      triangularForceGreenReal R₀ a₀ R θ 0 1 1 ≠ paper869 := by
  dsimp only
  rw [triangularForceGreenReal_def]
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : -(1 * Real.cos (3 * 0)) / (Real.pi * (2 * 2 - 1) * 1) = -1 / (3 * Real.pi) := by
    simp; ring
  have h2 : (1 : ℝ) * Real.cos (3 * 0) / ((2 * 2 - 1) * 1) = 1 / 3 := by
    simp; norm_num
  refine ⟨h1, h2, ?_, by linarith, ?_⟩
  · rw [h1]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  · rw [h1, h2]
    exact ne_of_lt (lt_trans (div_neg_of_neg_of_pos (by norm_num) (by positivity)) (by norm_num))

/-- Real-space stress profile `δσ_{αβ}(r) = f_a 𝒮^y_{αβ}(r)` for a point force `f_a ŷ` at the
origin (Eq. 881). -/
noncomputable def pointForceYStressProfile (fₐ R₀ a₀ R θ : ℝ) (α β : Fin 2) : ℝ :=
  fₐ * triangularForceGreenReal R₀ a₀ R θ 1 α β

/-- Definitional expansion of `pointForceYStressProfile`. -/
theorem pointForceYStressProfile_def (fₐ R₀ a₀ R θ : ℝ) (α β : Fin 2) :
    pointForceYStressProfile fₐ R₀ a₀ R θ α β =
      fₐ * triangularForceGreenReal R₀ a₀ R θ 1 α β := by rfl

/-- Symmetry of the point-force stress profile `δσ_{xy}(r) = δσ_{yx}(r)` (Eq. 881). -/
theorem pointForceYStressProfile_symm (fₐ R₀ a₀ R θ : ℝ) :
    pointForceYStressProfile fₐ R₀ a₀ R θ 0 1 =
      pointForceYStressProfile fₐ R₀ a₀ R θ 1 0 := by
  rw [pointForceYStressProfile_def, pointForceYStressProfile_def,
    triangularForceGreenReal_def, triangularForceGreenReal_def]

end Papers.arxiv_2312_09555

end
