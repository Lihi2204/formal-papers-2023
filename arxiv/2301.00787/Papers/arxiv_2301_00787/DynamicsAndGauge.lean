module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, J. Aldair
   Pantoja-Gonzalez, "The Hamilton-Jacobi analysis for higher-order modified gravity",
   arXiv:2301.00787 (v1), https://arxiv.org/abs/2301.00787. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00787/README.md.
-/

public import Papers.arxiv_2301_00787.SpacetimeSlicing

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Canonical Transformations, Linearized Diffeomorphism Gauge Invariance, and Non-Vacuity

Formalizes the remaining derivations in Section II and Section III of `arXiv:2301.00787v1`
(see `SourceErrata.lean` and `README.md#formalization-notes` for formal counterexamples to printed
source discrepancies):
1. Canonical transformations (`dt = 0`) from characteristic equations `\eqref{deltah00}`-
   `\eqref{deltahij}` and the second-order time-evolution equation for `h_{ij}`.
2. Full off-shell Gateaux variation of `action3Plus1` under the Hamilton-Jacobi canonical
   variations `hjGaugeVar ω1 ω2 ω7`, necessity and sufficiency of the parameter relation
   `ω2 i = -∂_0 ω7 i + ∂_i ξ` (`\eqref{RelationParameters1}`), and exact identification with
   4D linearized diffeomorphisms `δh_{μν} = ∂_μ ξ_ν + ∂_ν ξ_μ` (`\eqref{GT}`).
3. Joint non-vacuity on concrete non-zero Schwartz Gaussians (`realGaussian3`, `realGaussian4`)
   for both the full 3+1 Hamilton-Jacobi constraint/evolution system (`jointPhaseSolution`) and
   the 4D spacetime Euler-Lagrange equations (`jointSpacetimeSolution`).

## Main declarations

- `eq_zero_of_ip3_self_eq_zero`, `eq_zero_of_ip4_self_eq_zero`, `eq_zero_of_sd3_eq_zero`,
  `eq_zero_of_sd4_eq_zero`, `eq_zero_of_slap4Spatial_eq_zero`: `L²` positivity and Schwartz decay
  injectivity lemmas.
- `stage2_ce1_dt_zero`, `stage2_ce2_dt_zero`, `stage2_ce3_dt_zero`: `dt = 0` canonical transforms.
- `timeSlice_sd4_zero_sd4_zero_h_eq`, `hasDerivAt_secondOrderEom_h`: 2nd-order `h_{ij}` EOM.
- `hjGaugeVar`, `hjGaugeParamTo4Vec`, `hjGaugeVar_eq_gaugeShift4_iff`: HJ-to-4D gauge bridge.
- `variation_action3Plus1_hjGaugeVar`, `variation_action3Plus1_hjGaugeVar_iff_relationParameters`,
  `action3Plus1_add_hjGaugeVar`, `action4D_add_hjGaugeVar`: gauge invariance equivalence.
- `realGaussian3`, `realGaussian4`, `ttTensor3`, `jointPhaseSolution`, `jointSpacetimeSolution`,
  `joint_phase_solution_holds`, `joint_spacetime_solution_holds`: joint non-vacuity solutions.

## Source correspondence

`arXiv:2301.00787v1`, Section II, lines 324-394 (`\eqref{eqh}`-`\eqref{GT}`), and Section III.
-/

public section

namespace Papers.arxiv_2301_00787

noncomputable section

open scoped BigOperators ContDiff Laplacian LineDeriv Matrix RealInnerProductSpace SchwartzMap

section AnalyticPositivity

/-- Vanishing of `f : 𝓢(Space3, ℝ)` when its 3D `L²` self-pairing `ip3 f f` is zero. -/
theorem eq_zero_of_ip3_self_eq_zero {f : 𝓢(Space3, ℝ)} (h : ip3 f f = 0) : f = 0 := by
  have hae : (fun x : Space3 ↦ f x * f x) =ᵐ[MeasureTheory.volume] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg (f x))
      (integrable_schwartz3_mul f f)).mp (ip3_def f f ▸ h)
  have hfun : (fun x : Space3 ↦ f x * f x) = 0 :=
    (Continuous.ae_eq_iff_eq (μ := MeasureTheory.volume)
      (f.continuous.mul f.continuous) continuous_zero).mp hae
  ext x; exact mul_self_eq_zero.mp (congr_fun hfun x)

/-- Vanishing of `f : 𝓢(Spacetime4, ℝ)` when its 4D `L²` self-pairing `ip4 f f` is zero. -/
theorem eq_zero_of_ip4_self_eq_zero {f : 𝓢(Spacetime4, ℝ)} (h : ip4 f f = 0) : f = 0 := by
  have hae : (fun x : Spacetime4 ↦ f x * f x) =ᵐ[MeasureTheory.volume] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg (f x))
      (integrable_schwartz4_mul f f)).mp (ip4_def f f ▸ h)
  have hfun : (fun x : Spacetime4 ↦ f x * f x) = 0 :=
    (Continuous.ae_eq_iff_eq (μ := MeasureTheory.volume)
      (f.continuous.mul f.continuous) continuous_zero).mp hae
  ext x; exact mul_self_eq_zero.mp (congr_fun hfun x)

/-- Nonnegativity of the 3D `L²` self-pairing `ip3 f f`. -/
theorem ip3_self_nonneg (f : 𝓢(Space3, ℝ)) : 0 ≤ ip3 f f := by
  rw [ip3_def]
  exact MeasureTheory.integral_nonneg fun x ↦ mul_self_nonneg (f x)

/-- Nonnegativity of the 4D `L²` self-pairing `ip4 f f`. -/
theorem ip4_self_nonneg (f : 𝓢(Spacetime4, ℝ)) : 0 ≤ ip4 f f := by
  rw [ip4_def]
  exact MeasureTheory.integral_nonneg fun x ↦ mul_self_nonneg (f x)

/-- Injectivity of the spatial coordinate derivative `sd3 i` on `𝓢(Space3, ℝ)`. -/
theorem eq_zero_of_sd3_eq_zero (i : Fin 3) {f : 𝓢(Space3, ℝ)} (hf : sd3 i f = 0) :
    f = 0 := by
  ext x
  let e : Space3 := EuclideanSpace.single i (1 : ℝ)
  let g : ℝ → ℝ := fun t ↦ f (x + t • e)
  have hderiv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add x
    have hfdiff : HasFDerivAt (f : Space3 → ℝ)
        (fderiv ℝ (f : Space3 → ℝ) (x + t • e)) (x + t • e) :=
      ((schwartz_contDiff3 f (n := 1)).differentiable (by decide) _).hasFDerivAt
    have hd := hfdiff.comp_hasDerivAt t hline
    have hz : (fderiv ℝ (f : Space3 → ℝ) (x + t • e)) e = 0 := by
      have hsd := congr_arg (fun s : 𝓢(Space3, ℝ) ↦ s (x + t • e)) hf
      simpa only [coe_sd3_apply, PaperLib.Analysis.PDE.partialDeriv_apply, zero_apply] using hsd
    rwa [hz] at hd
  have hconst : ∀ t : ℝ, g t = f x := fun t ↦ by
    have heq := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0
    simpa [g] using heq
  by_contra hfx
  have hpos : 0 < |f x| := abs_pos.mpr hfx
  obtain ⟨C, _, hdec⟩ := f.decay 1 0
  let t : ℝ := C / |f x| + ‖x‖ + 1
  have he1 : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hbound : C < ‖x + t • e‖ * |f x| := by
    have htri : ‖t • e‖ ≤ ‖x + t • e‖ + ‖x‖ := by
      have h := norm_add_le (x + t • e) (-x)
      simpa [add_assoc, norm_neg] using h
    have ht_nonneg : 0 ≤ t := by
      have hC_nonneg : 0 ≤ C := by
        have h0 := hdec 0
        simp only [norm_zero, pow_one, zero_mul] at h0
        exact h0
      positivity
    have hnorm_te : ‖t • e‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_nonneg, he1, mul_one]
    have hnx : C / |f x| < ‖x + t • e‖ := by
      have ht_def : t = C / |f x| + ‖x‖ + 1 := rfl
      linarith [htri, hnorm_te, ht_def]
    calc
      C = (C / |f x|) * |f x| := by field_simp [hpos.ne']
      _ < ‖x + t • e‖ * |f x| := mul_lt_mul_of_pos_right hnx hpos
  have hdec_t := hdec (x + t • e)
  simp only [pow_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hdec_t
  change ‖x + t • e‖ * |g t| ≤ C at hdec_t
  rw [hconst t] at hdec_t
  linarith

/-- Injectivity of the spacetime coordinate derivative `sd4 μ` on `𝓢(Spacetime4, ℝ)`. -/
theorem eq_zero_of_sd4_eq_zero (μ : Fin 4) {f : 𝓢(Spacetime4, ℝ)} (hf : sd4 μ f = 0) :
    f = 0 := by
  ext x
  let e : Spacetime4 := EuclideanSpace.single μ (1 : ℝ)
  let g : ℝ → ℝ := fun t ↦ f (x + t • e)
  have hderiv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add x
    have hfdiff : HasFDerivAt (f : Spacetime4 → ℝ)
        (fderiv ℝ (f : Spacetime4 → ℝ) (x + t • e)) (x + t • e) :=
      ((schwartz_contDiff4 f (n := 1)).differentiable (by decide) _).hasFDerivAt
    have hd := hfdiff.comp_hasDerivAt t hline
    have hz : (fderiv ℝ (f : Spacetime4 → ℝ) (x + t • e)) e = 0 := by
      have hsd := congr_arg (fun s : 𝓢(Spacetime4, ℝ) ↦ s (x + t • e)) hf
      simpa only [coe_sd4_apply, PaperLib.Analysis.PDE.partialDeriv_apply, zero_apply] using hsd
    rwa [hz] at hd
  have hconst : ∀ t : ℝ, g t = f x := fun t ↦ by
    have heq := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0
    simpa [g] using heq
  by_contra hfx
  have hpos : 0 < |f x| := abs_pos.mpr hfx
  obtain ⟨C, _, hdec⟩ := f.decay 1 0
  let t : ℝ := C / |f x| + ‖x‖ + 1
  have he1 : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hbound : C < ‖x + t • e‖ * |f x| := by
    have htri : ‖t • e‖ ≤ ‖x + t • e‖ + ‖x‖ := by
      have h := norm_add_le (x + t • e) (-x)
      simpa [add_assoc, norm_neg] using h
    have ht_nonneg : 0 ≤ t := by
      have hC_nonneg : 0 ≤ C := by
        have h0 := hdec 0
        simp only [norm_zero, pow_one, zero_mul] at h0
        exact h0
      positivity
    have hnorm_te : ‖t • e‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_nonneg, he1, mul_one]
    have hnx : C / |f x| < ‖x + t • e‖ := by
      have ht_def : t = C / |f x| + ‖x‖ + 1 := rfl
      linarith [htri, hnorm_te, ht_def]
    calc
      C = (C / |f x|) * |f x| := by field_simp [hpos.ne']
      _ < ‖x + t • e‖ * |f x| := mul_lt_mul_of_pos_right hnx hpos
  have hdec_t := hdec (x + t • e)
  simp only [pow_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hdec_t
  change ‖x + t • e‖ * |g t| ≤ C at hdec_t
  rw [hconst t] at hdec_t
  linarith

/-- Injectivity of the spatial Laplacian `slap4Spatial` on `𝓢(Spacetime4, ℝ)`. -/
theorem eq_zero_of_slap4Spatial_eq_zero {f : 𝓢(Spacetime4, ℝ)}
    (hf : slap4Spatial f = 0) : f = 0 := by
  have hsum : ∑ k : Fin 3, ip4 (sd4 k.succ f) (sd4 k.succ f) = 0 := by
    have h := ip4_slap4Spatial_eq_neg_sum f f
    rw [hf, ip4_zero_right] at h
    linarith
  have hk0 : ip4 (sd4 (0 : Fin 3).succ f) (sd4 (0 : Fin 3).succ f) = 0 := by
    have hle : ip4 (sd4 (0 : Fin 3).succ f) (sd4 (0 : Fin 3).succ f) ≤
        ∑ k : Fin 3, ip4 (sd4 k.succ f) (sd4 k.succ f) :=
      Finset.single_le_sum (fun k _ ↦ ip4_self_nonneg (sd4 k.succ f)) (Finset.mem_univ (0 : Fin 3))
    have hge := ip4_self_nonneg (sd4 (0 : Fin 3).succ f)
    linarith
  exact eq_zero_of_sd4_eq_zero (0 : Fin 3).succ (eq_zero_of_ip4_self_eq_zero hk0)

end AnalyticPositivity

section CanonicalTransformsAndSecondOrderEOM

/-- Pure canonical transformation (`dt = 0`) for `h_{00}` (`\eqref{deltah00}`). -/
theorem stage2_ce1_dt_zero (μ : ℝ) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint)
    (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ)) :
    stage2FundDiff (gradSmearH00 φ) μ z 0 ω1 ω2 ω7 ω9 (ip3 φ ω1) :=
  stage2_ce1 μ φ z 0 ω1 ω2 ω7 ω9

/-- Pure canonical transformation (`dt = 0`) for `h_{0a}` (`\eqref{deltah0i}`). -/
theorem stage2_ce2_dt_zero (μ : ℝ) (a : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhasePoint)
    (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ)) :
    stage2FundDiff (gradSmearH0 a φ) μ z 0 ω1 ω2 ω7 ω9 ((1 / 2 : ℝ) * ip3 φ (ω2 a)) :=
  stage2_ce2 μ a φ z 0 ω1 ω2 ω7 ω9

/-- Pure canonical transformation (`dt = 0`) for `h_{ab}` on `H₈ = 0` (`\eqref{deltahij}`). -/
theorem stage2_ce3_dt_zero (μ : ℝ) (a b : Fin 3) (φ : 𝓢(Space3, ℝ)) {z : PhasePoint}
    (hz : IsSymmPhase z) (h8 : ∀ i j : Fin 3, z.pi i j = stage2BracketOp (-μ) z.K i j)
    (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ)) :
    stage2FundDiff (gradSmearH a b φ) μ z 0 ω1 ω2 ω7 ω9
      (-(1 / 2 : ℝ) * ip3 φ (sd3 b (ω7 a) + sd3 a (ω7 b))) := by
  simpa using stage2_ce3_on_shell μ a b φ hz h8 0 ω1 ω2 ω7 ω9

/-- Second-order spatial metric equation of motion on the `{x₀ = t}` slice obtained by combining
`\eqref{eqh}` (`∂_0 h_{ij} = 2 K_{ij} + ∂_i h_{0j} + ∂_j h_{0i}`) with `\dot{K}_{ij}` and
`H₆ = 0`. -/
theorem timeSlice_sd4_zero_sd4_zero_h_eq {μ : ℝ} (hμ : μ ≠ 0)
    {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)} (hsymm : ∀ α β, h α β = h β α)
    (heom : ∀ α β : Fin 4, eomTensor4D μ h α β = 0) (t : ℝ) (i j : Fin 3) :
    timeSlice t (sd4 0 (sd4 0 (h i.succ j.succ))) =
      -sd3 i (sd3 j (slicePhase t μ h).h00) - (2 : ℝ) • ricci3 (slicePhase t μ h).h i j +
        sd3 i (timeSlice t (sd4 0 (h 0 j.succ))) +
        sd3 j (timeSlice t (sd4 0 (h 0 i.succ))) := by
  obtain ⟨_, h6, _, _, _, _, hK⟩ := hjEquations_of_eomTensor4D hμ hsymm heom t
  have hKeq : timeSlice t (sd4 0 (extrinsicKExpr h i j)) = kEomRhs (slicePhase t μ h) i j := by
    ext y
    exact (hasDerivAt_slicePhase_K t μ h i j y).unique (hK i j y)
  have hid : sd4 0 (sd4 0 (h i.succ j.succ)) =
      (2 : ℝ) • sd4 0 (extrinsicKExpr h i j) + sd4 i.succ (sd4 0 (h 0 j.succ)) +
        sd4 j.succ (sd4 0 (h 0 i.succ)) := by
    ext x
    simp only [extrinsicKExpr_def, map_smul, map_sub, sd4_comm 0 i.succ, sd4_comm 0 j.succ,
      add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [hid, map_add, map_add, map_smul, hKeq, timeSlice_sd4_succ, timeSlice_sd4_succ,
    kEomRhs_def, h6]
  ext y
  simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, smul_zero, zero_apply]
  ring

/-- Pointwise time differentiation of `\eqref{eqh}` yielding the second-order equation for
`h_{ij}` (`\dot{h}_{ij} = 2 K_{ij} + ∂_i h_{0j} + ∂_j h_{0i}` differentiated along `t`). -/
theorem hasDerivAt_secondOrderEom_h {μ : ℝ} (hμ : μ ≠ 0)
    {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)} (hsymm : ∀ α β, h α β = h β α)
    (heom : ∀ α β : Fin 4, eomTensor4D μ h α β = 0) (t : ℝ) (i j : Fin 3) (y : Space3) :
    HasDerivAt (fun τ : ℝ ↦ ((2 : ℝ) • (slicePhase τ μ h).K i j +
        sd3 i ((slicePhase τ μ h).h0 j) + sd3 j ((slicePhase τ μ h).h0 i)) y)
      ((-sd3 i (sd3 j (slicePhase t μ h).h00) - (2 : ℝ) • ricci3 (slicePhase t μ h).h i j +
        sd3 i (timeSlice t (sd4 0 (h 0 j.succ))) +
        sd3 j (timeSlice t (sd4 0 (h 0 i.succ)))) y) t := by
  have hfun : (fun τ : ℝ ↦ ((2 : ℝ) • (slicePhase τ μ h).K i j +
      sd3 i ((slicePhase τ μ h).h0 j) + sd3 j ((slicePhase τ μ h).h0 i)) y) =
      fun τ ↦ timeSlice τ (sd4 0 (h i.succ j.succ)) y := by
    ext τ; rw [timeSlice_sd4_zero_h_eq τ μ h i j]
  rw [hfun, ← timeSlice_sd4_zero_sd4_zero_h_eq hμ hsymm heom t i j]
  exact hasDerivAt_timeSlice (sd4 0 (h i.succ j.succ)) t y

end CanonicalTransformsAndSecondOrderEOM

section GaugeVariationAndDiffeomorphism

/-- 4D symmetric metric variation `δh_{μν}` induced by the `dt = 0` Hamilton-Jacobi canonical
transformations `\eqref{deltah00}`-`\eqref{deltahij}` (`δh_{00} = ω₁`, `δh_{0i} = (1/2) ω₂ i`,
`δh_{ij} = -(1/2)(∂_j ω₇ i + ∂_i ω₇ j)`). -/
def hjGaugeVar (ω1 : 𝓢(Spacetime4, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Spacetime4, ℝ))
    (α β : Fin 4) : 𝓢(Spacetime4, ℝ) :=
  Fin.cases
    (Fin.cases ω1 (fun j ↦ (1 / 2 : ℝ) • ω2 j))
    (fun i ↦ Fin.cases ((1 / 2 : ℝ) • ω2 i)
      (fun j ↦ -(1 / 2 : ℝ) • (sd4 j.succ (ω7 i) + sd4 i.succ (ω7 j)))) α β

/-- Definitional expansion of `hjGaugeVar`. -/
theorem hjGaugeVar_def (ω1 : 𝓢(Spacetime4, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Spacetime4, ℝ))
    (α β : Fin 4) :
    hjGaugeVar ω1 ω2 ω7 α β =
      Fin.cases
        (Fin.cases ω1 (fun j ↦ (1 / 2 : ℝ) • ω2 j))
        (fun i ↦ Fin.cases ((1 / 2 : ℝ) • ω2 i)
          (fun j ↦ -(1 / 2 : ℝ) • (sd4 j.succ (ω7 i) + sd4 i.succ (ω7 j)))) α β := by
  rw [hjGaugeVar]

@[simp] theorem hjGaugeVar_zero_zero (ω1 : 𝓢(Spacetime4, ℝ))
    (ω2 ω7 : Fin 3 → 𝓢(Spacetime4, ℝ)) :
    hjGaugeVar ω1 ω2 ω7 0 0 = ω1 := by
  rw [hjGaugeVar_def]; simp

@[simp] theorem hjGaugeVar_zero_succ (ω1 : 𝓢(Spacetime4, ℝ))
    (ω2 ω7 : Fin 3 → 𝓢(Spacetime4, ℝ)) (j : Fin 3) :
    hjGaugeVar ω1 ω2 ω7 0 j.succ = (1 / 2 : ℝ) • ω2 j := by
  rw [hjGaugeVar_def]; simp

@[simp] theorem hjGaugeVar_succ_zero (ω1 : 𝓢(Spacetime4, ℝ))
    (ω2 ω7 : Fin 3 → 𝓢(Spacetime4, ℝ)) (i : Fin 3) :
    hjGaugeVar ω1 ω2 ω7 i.succ 0 = (1 / 2 : ℝ) • ω2 i := by
  rw [hjGaugeVar_def]; simp

@[simp] theorem hjGaugeVar_succ_succ (ω1 : 𝓢(Spacetime4, ℝ))
    (ω2 ω7 : Fin 3 → 𝓢(Spacetime4, ℝ)) (i j : Fin 3) :
    hjGaugeVar ω1 ω2 ω7 i.succ j.succ =
      -(1 / 2 : ℝ) • (sd4 j.succ (ω7 i) + sd4 i.succ (ω7 j)) := by
  rw [hjGaugeVar_def]; simp

/-- Symmetry of `hjGaugeVar ω1 ω2 ω7` in its 4D spacetime indices. -/
theorem hjGaugeVar_symm (ω1 : 𝓢(Spacetime4, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Spacetime4, ℝ))
    (α β : Fin 4) : hjGaugeVar ω1 ω2 ω7 α β = hjGaugeVar ω1 ω2 ω7 β α := by
  refine Fin.cases ?_ (fun i ↦ ?_) α <;> refine Fin.cases ?_ (fun j ↦ ?_) β
  · rfl
  · simp
  · simp
  · simp [add_comm]

/-- 4D diffeomorphism gauge parameter `ξ_μ = ((1/2) ξ, -(1/2) ω₇ i)` matching
`arXiv:2301.00787v1`, line 383 (`ξ = 2 ξ₀`, `δω^7_{0i} = -2 ξ_i`). -/
def hjGaugeParamTo4Vec (ξ : 𝓢(Spacetime4, ℝ)) (ω7 : Fin 3 → 𝓢(Spacetime4, ℝ))
    (α : Fin 4) : 𝓢(Spacetime4, ℝ) :=
  Fin.cases ((1 / 2 : ℝ) • ξ) (fun i ↦ -(1 / 2 : ℝ) • ω7 i) α

/-- Definitional expansion of `hjGaugeParamTo4Vec`. -/
theorem hjGaugeParamTo4Vec_def (ξ : 𝓢(Spacetime4, ℝ)) (ω7 : Fin 3 → 𝓢(Spacetime4, ℝ))
    (α : Fin 4) :
    hjGaugeParamTo4Vec ξ ω7 α =
      Fin.cases ((1 / 2 : ℝ) • ξ) (fun i ↦ -(1 / 2 : ℝ) • ω7 i) α := by
  rw [hjGaugeParamTo4Vec]

@[simp] theorem hjGaugeParamTo4Vec_zero (ξ : 𝓢(Spacetime4, ℝ))
    (ω7 : Fin 3 → 𝓢(Spacetime4, ℝ)) :
    hjGaugeParamTo4Vec ξ ω7 0 = (1 / 2 : ℝ) • ξ := by
  rw [hjGaugeParamTo4Vec_def]; simp

@[simp] theorem hjGaugeParamTo4Vec_succ (ξ : 𝓢(Spacetime4, ℝ))
    (ω7 : Fin 3 → 𝓢(Spacetime4, ℝ)) (i : Fin 3) :
    hjGaugeParamTo4Vec ξ ω7 i.succ = -(1 / 2 : ℝ) • ω7 i := by
  rw [hjGaugeParamTo4Vec_def]; simp

/-- Componentwise difference between the HJ variation `hjGaugeVar (∂_0 ξ) ω2 ω7` and the 4D
diffeomorphism `gaugeShift4 (hjGaugeParamTo4Vec ξ ω7)`. -/
theorem hjGaugeVar_sub_gaugeShift4 (ξ : 𝓢(Spacetime4, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Spacetime4, ℝ)) :
    (hjGaugeVar (sd4 0 ξ) ω2 ω7 0 0 - gaugeShift4 (hjGaugeParamTo4Vec ξ ω7) 0 0 = 0) ∧
    (∀ i : Fin 3,
      hjGaugeVar (sd4 0 ξ) ω2 ω7 0 i.succ - gaugeShift4 (hjGaugeParamTo4Vec ξ ω7) 0 i.succ =
        (1 / 2 : ℝ) • (ω2 i + sd4 0 (ω7 i) - sd4 i.succ ξ)) ∧
    (∀ i j : Fin 3,
      hjGaugeVar (sd4 0 ξ) ω2 ω7 i.succ j.succ -
        gaugeShift4 (hjGaugeParamTo4Vec ξ ω7) i.succ j.succ = 0) := by
  refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_⟩ <;> ext x <;>
    simp only [hjGaugeVar_zero_zero, hjGaugeVar_zero_succ, hjGaugeVar_succ_succ,
      gaugeShift4_apply, hjGaugeParamTo4Vec_zero, hjGaugeParamTo4Vec_succ, map_smul,
      sub_apply, add_apply, smul_apply, smul_eq_mul, zero_apply] <;> ring

/-- `hjGaugeVar (∂_0 ξ) ω2 ω7` coincides with the 4D linearized diffeomorphism
`δh_{μν} = ∂_μ ξ_ν + ∂_ν ξ_μ` (`\eqref{GT}`) iff `ω₂ i = -∂_0 ω₇ i + ∂_i ξ`
(`\eqref{RelationParameters1}`). -/
theorem hjGaugeVar_eq_gaugeShift4_iff (ξ : 𝓢(Spacetime4, ℝ))
    (ω2 ω7 : Fin 3 → 𝓢(Spacetime4, ℝ)) :
    hjGaugeVar (sd4 0 ξ) ω2 ω7 = gaugeShift4 (hjGaugeParamTo4Vec ξ ω7) ↔
      ∀ i : Fin 3, ω2 i = -sd4 0 (ω7 i) + sd4 i.succ ξ := by
  have hcomp := hjGaugeVar_sub_gaugeShift4 ξ ω2 ω7
  refine ⟨fun heq i ↦ ?_, fun hrel ↦ ?_⟩
  · have hi := congr_fun (congr_fun heq 0) i.succ
    rw [← sub_eq_zero, hcomp.2.1 i, smul_eq_zero] at hi
    rcases hi with hhalf | hr
    · norm_num at hhalf
    · ext x
      have hx := congr_arg (fun f : 𝓢(Spacetime4, ℝ) ↦ f x) hr
      simp only [add_apply, sub_apply, zero_apply] at hx
      simp only [add_apply, neg_apply]
      linarith
  · ext1 α; ext1 β
    refine Fin.cases ?_ (fun i ↦ ?_) α <;> refine Fin.cases ?_ (fun j ↦ ?_) β
    · exact sub_eq_zero.mp hcomp.1
    · rw [← sub_eq_zero, hcomp.2.1 j, hrel j]
      ext x; simp only [add_apply, neg_apply, sub_apply, smul_apply, zero_apply]; ring
    · rw [hjGaugeVar_symm, gaugeShift4_symm, ← sub_eq_zero, hcomp.2.1 i, hrel i]
      ext x; simp only [add_apply, neg_apply, sub_apply, smul_apply, zero_apply]; ring
    · exact sub_eq_zero.mp (hcomp.2.2 i j)

/-- Exact off-shell Gateaux variation of `action3Plus1 μ` under `hjGaugeVar ω1 ω2 ω7` before
substituting `ω1 = ∂_0 ξ` (`arXiv:2301.00787v1`, lines 363-371). -/
theorem variation_action3Plus1_hjGaugeVar_explicit (μ : ℝ) (hμ : μ ≠ 0)
    {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)} (hsymm : ∀ α β, h α β = h β α)
    (ω1 : 𝓢(Spacetime4, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Spacetime4, ℝ)) :
    HasDerivAt
      (fun ε : ℝ ↦ action3Plus1 μ (fun α β ↦ h α β + ε • hjGaugeVar ω1 ω2 ω7 α β))
      (-ip4 (eomTensor4D μ h 0 0) ω1 +
        ∑ i : Fin 3, ip4 (eomTensor4D μ h 0 i.succ) (ω2 i) +
        ∑ i : Fin 3, ∑ j : Fin 3, ip4 (eomTensor4D μ h i.succ j.succ) (sd4 j.succ (ω7 i))) 0 := by
  have hd := hasDerivAt_action3Plus1 μ hμ h (hjGaugeVar ω1 ω2 ω7) hsymm (hjGaugeVar_symm ω1 ω2 ω7)
  convert hd using 1
  have hfun : (fun x : Spacetime4 ↦ ∑ α : Fin 4, ∑ β : Fin 4,
      etaSign α * etaSign β * eomTensor4D μ h α β x * hjGaugeVar ω1 ω2 ω7 α β x) =
      fun x ↦ ∑ α : Fin 4, ∑ β : Fin 4,
        etaSign α * etaSign β * (eomTensor4D μ h α β) x * (hjGaugeVar ω1 ω2 ω7 α β) x := rfl
  rw [hfun, integral_pairing4_eq_ip4]
  rw [Fin.sum_univ_succ (n := 3)]
  have h0 : (∑ β : Fin 4, etaSign 0 * etaSign β *
      ip4 (eomTensor4D μ h 0 β) (hjGaugeVar ω1 ω2 ω7 0 β)) =
      ip4 (eomTensor4D μ h 0 0) ω1 -
        (1 / 2 : ℝ) * ∑ j : Fin 3, ip4 (eomTensor4D μ h 0 j.succ) (ω2 j) := by
    rw [Fin.sum_univ_succ (n := 3)]
    simp only [etaSign_zero, etaSign_succ, mul_neg, mul_one, neg_neg, one_mul,
      hjGaugeVar_zero_zero, hjGaugeVar_zero_succ, ip4_smul_right]
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum]
    ring
  have hs (i : Fin 3) : (∑ β : Fin 4, etaSign i.succ * etaSign β *
      ip4 (eomTensor4D μ h i.succ β) (hjGaugeVar ω1 ω2 ω7 i.succ β)) =
      -(1 / 2 : ℝ) * ip4 (eomTensor4D μ h 0 i.succ) (ω2 i) -
        (1 / 2 : ℝ) * ∑ j : Fin 3, ip4 (eomTensor4D μ h i.succ j.succ)
          (sd4 j.succ (ω7 i) + sd4 i.succ (ω7 j)) := by
    rw [Fin.sum_univ_succ (n := 3)]
    simp only [etaSign_zero, etaSign_succ, one_mul, mul_neg, mul_one, neg_one_mul,
      hjGaugeVar_succ_zero, hjGaugeVar_succ_succ, eomTensor4D_symm μ hsymm i.succ 0,
      ip4_smul_right]
    rw [← Finset.mul_sum]
    ring
  have hcross : ∑ i : Fin 3, ∑ j : Fin 3,
      ip4 (eomTensor4D μ h i.succ j.succ) (sd4 j.succ (ω7 i) + sd4 i.succ (ω7 j)) =
      2 * ∑ i : Fin 3, ∑ j : Fin 3, ip4 (eomTensor4D μ h i.succ j.succ) (sd4 j.succ (ω7 i)) := by
    simp_rw [ip4_add_right, Finset.sum_add_distrib]
    have hsw : ∑ i : Fin 3, ∑ j : Fin 3, ip4 (eomTensor4D μ h i.succ j.succ) (sd4 i.succ (ω7 j)) =
        ∑ i : Fin 3, ∑ j : Fin 3, ip4 (eomTensor4D μ h i.succ j.succ) (sd4 j.succ (ω7 i)) :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun i _ ↦ by rw [eomTensor4D_symm μ hsymm i.succ j.succ])
    rw [hsw, two_mul]
  rw [h0]
  simp_rw [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross]
  ring

/-- Simplified off-shell Gateaux variation of `action3Plus1 μ` after setting `ω₁ = ∂_0 ξ`:
`d/dε|_{ε=0} action3Plus1 μ (h + ε • hjGaugeVar (∂_0 ξ) ω2 ω7) =
 ∑ i, ip4 (eomTensor4D μ h 0 i.succ) (ω2 i + ∂_0 (ω7 i) - ∂_i ξ)` (`main.tex:372-377`). -/
theorem variation_action3Plus1_hjGaugeVar (μ : ℝ) (hμ : μ ≠ 0)
    {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)} (hsymm : ∀ α β, h α β = h β α)
    (ξ : 𝓢(Spacetime4, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Spacetime4, ℝ)) :
    HasDerivAt
      (fun ε : ℝ ↦ action3Plus1 μ (fun α β ↦ h α β + ε • hjGaugeVar (sd4 0 ξ) ω2 ω7 α β))
      (∑ i : Fin 3, ip4 (eomTensor4D μ h 0 i.succ) (ω2 i + sd4 0 (ω7 i) - sd4 i.succ ξ)) 0 := by
  have hd := variation_action3Plus1_hjGaugeVar_explicit μ hμ hsymm (sd4 0 ξ) ω2 ω7
  convert hd using 1
  have hb0 : sd4 0 (eomTensor4D μ h 0 0) = ∑ i : Fin 3, sd4 i.succ (eomTensor4D μ h 0 i.succ) := by
    have hdiv := div4S_eomTensor4D μ hsymm 0
    rw [div4S_zero (eomTensor4D_symm μ hsymm)] at hdiv
    exact eq_of_neg_add_eq_zero hdiv
  have hbi (i : Fin 3) : ∑ j : Fin 3, sd4 j.succ (eomTensor4D μ h i.succ j.succ) =
      sd4 0 (eomTensor4D μ h 0 i.succ) := by
    have hdiv := div4S_eomTensor4D μ hsymm i.succ
    rw [div4S_succ (eomTensor4D_symm μ hsymm) i] at hdiv
    exact (eq_of_neg_add_eq_zero hdiv).symm
  have hterm0 : -ip4 (eomTensor4D μ h 0 0) (sd4 0 ξ) =
      -∑ i : Fin 3, ip4 (eomTensor4D μ h 0 i.succ) (sd4 i.succ ξ) := by
    rw [ip4_sd4_right, neg_neg, hb0, ip4_sum_left, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ ip4_sd4_left i.succ _ _
  have htermi : ∑ i : Fin 3, ∑ j : Fin 3,
      ip4 (eomTensor4D μ h i.succ j.succ) (sd4 j.succ (ω7 i)) =
      ∑ i : Fin 3, ip4 (eomTensor4D μ h 0 i.succ) (sd4 0 (ω7 i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [ip4_sd4_right, Finset.sum_neg_distrib, ← ip4_sum_left, hbi i]
  rw [hterm0, htermi]
  simp_rw [ip4_sub_right, ip4_add_right, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Finite invariance of `action3Plus1 μ` under any 4D diffeomorphism `gaugeShift4 v`. -/
theorem action3Plus1_add_gaugeShift4 (μ : ℝ) (hμ : μ ≠ 0)
    {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)} (hsymm : ∀ α β, h α β = h β α)
    (v : Fin 4 → 𝓢(Spacetime4, ℝ)) :
    action3Plus1 μ (fun α β ↦ h α β + gaugeShift4 v α β) = action3Plus1 μ h := by
  have hhalf : μ / 2 ≠ 0 := div_ne_zero hμ two_ne_zero
  have hmu : muOf (μ / 2) = μ := by rw [muOf_apply]; ring
  have hsymm' : ∀ α β, (h α β + gaugeShift4 v α β) = (h β α + gaugeShift4 v β α) := fun α β ↦ by
    rw [hsymm α β, gaugeShift4_symm v α β]
  rw [← hmu, ← two_mul_action4D_eq_action3Plus1 (μ / 2) hhalf _ hsymm',
    action4D_add_gaugeShift4 (μ / 2) hsymm v,
    two_mul_action4D_eq_action3Plus1 (μ / 2) hhalf h hsymm]

/-- Finite invariance of `action3Plus1 μ` under `hjGaugeVar (∂_0 ξ) ω2 ω7` whenever
`ω2 i = -∂_0 (ω7 i) + ∂_i ξ`. -/
theorem action3Plus1_add_hjGaugeVar (μ : ℝ) (hμ : μ ≠ 0)
    {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)} (hsymm : ∀ α β, h α β = h β α)
    (ξ : 𝓢(Spacetime4, ℝ)) {ω2 ω7 : Fin 3 → 𝓢(Spacetime4, ℝ)}
    (hrel : ∀ i : Fin 3, ω2 i = -sd4 0 (ω7 i) + sd4 i.succ ξ) :
    action3Plus1 μ (fun α β ↦ h α β + hjGaugeVar (sd4 0 ξ) ω2 ω7 α β) = action3Plus1 μ h := by
  rw [(hjGaugeVar_eq_gaugeShift4_iff ξ ω2 ω7).mpr hrel]
  exact action3Plus1_add_gaugeShift4 μ hμ hsymm _

/-- Finite invariance of `action4D Ω` under `hjGaugeVar (∂_0 ξ) ω2 ω7` whenever
`ω2 i = -∂_0 (ω7 i) + ∂_i ξ`. -/
theorem action4D_add_hjGaugeVar (Ω : ℝ) {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ α β, h α β = h β α) (ξ : 𝓢(Spacetime4, ℝ)) {ω2 ω7 : Fin 3 → 𝓢(Spacetime4, ℝ)}
    (hrel : ∀ i : Fin 3, ω2 i = -sd4 0 (ω7 i) + sd4 i.succ ξ) :
    action4D Ω (fun α β ↦ h α β + hjGaugeVar (sd4 0 ξ) ω2 ω7 α β) = action4D Ω h := by
  rw [(hjGaugeVar_eq_gaugeShift4_iff ξ ω2 ω7).mpr hrel]
  exact action4D_add_gaugeShift4 Ω hsymm _

section GaugeNecessityHelpers

private def traceProbe4 (f : 𝓢(Spacetime4, ℝ)) : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ) :=
  Fin.cases 0 (fun i ↦ Fin.cases 0 (fun j ↦ eta3 i j • f))

private lemma traceProbe4_symm (f : 𝓢(Spacetime4, ℝ)) (α β : Fin 4) :
    traceProbe4 f α β = traceProbe4 f β α := by
  refine Fin.cases ?_ (fun i ↦ ?_) α <;> refine Fin.cases ?_ (fun j ↦ ?_) β <;>
    simp [traceProbe4, eta3_symm]

private lemma eomTensor4D_traceProbe4_zero_succ (μ : ℝ) (f : 𝓢(Spacetime4, ℝ)) (a : Fin 3) :
    eomTensor4D μ (traceProbe4 f) 0 a.succ = -(2 : ℝ) • sd4 a.succ (sd4 0 f) := by
  rw [← sub_eq_zero, ← forall_timeSlice_eq_zero_iff]
  intro t
  have hsymm := traceProbe4_symm f
  have hk (u v : Fin 3) :
      extrinsicKExpr (traceProbe4 f) u v = eta3 u v • ((1 / 2 : ℝ) • sd4 0 f) := by
    ext x
    simp only [extrinsicKExpr_apply, traceProbe4, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply,
      map_zero, map_smul, zero_apply, smul_apply, smul_eq_mul]
    ring
  let g : 𝓢(Space3, ℝ) := (1 / 2 : ℝ) • timeSlice t (sd4 0 f)
  have hk_slice (u v : Fin 3) :
      timeSlice t (extrinsicKExpr (traceProbe4 f) u v) = eta3 u v • g := by
    rw [hk u v, map_smul, map_smul]
  have hcurl (u v : Fin 3) : tensorCurlSym (fun p q ↦ eta3 p q • g) u v = 0 := by
    have h1 : ∑ k : Fin 3, ∑ m : Fin 3, eps3 u k m • sd3 m (eta3 k v • g) =
        ∑ m : Fin 3, eps3 u v m • sd3 m g := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single v (fun k _ hk ↦ by simp [eta3_of_ne hk])
        (fun hmem ↦ (hmem (Finset.mem_univ v)).elim), eta3_self, one_smul]
    have h2 : ∑ k : Fin 3, ∑ m : Fin 3, eps3 v k m • sd3 m (eta3 k u • g) =
        -∑ m : Fin 3, eps3 u v m • sd3 m g := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single u (fun k _ hk ↦ by simp [eta3_of_ne hk])
        (fun hmem ↦ (hmem (Finset.mem_univ u)).elim), eta3_self, one_smul,
        eps3_swap_fst_snd v u m, neg_smul]
    simp only [tensorCurlSym_def, Finset.sum_add_distrib, h1, h2, add_neg_cancel]
  have htr : symTensorTrace3 (fun p q ↦ eta3 p q • g) = (3 : ℝ) • g := by
    simp only [symTensorTrace3_def, ← Finset.sum_smul]; simp
  have hop (u v : Fin 3) : stage2BracketOp (-μ) (fun p q ↦ eta3 p q • g) u v =
      (-4 : ℝ) • (eta3 u v • g) := by
    rw [stage2BracketOp_def, tensorTracePart_def, htr, hcurl, smul_zero, smul_zero, add_zero]
    ext x; simp only [sub_apply, smul_apply, smul_eq_mul]; ring
  rw [map_sub, timeSlice_eomTensor4D_zero_succ t μ hsymm a, slicePhase_def]
  dsimp only
  simp_rw [hk_slice, hop]
  have hs : ∑ j : Fin 3, sd3 j ((-4 : ℝ) • (eta3 a j • g)) = (-4 : ℝ) • sd3 a g := by
    simp_rw [map_smul, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_eq_single a (fun j _ hj ↦ by simp [eta3_of_ne hj.symm])
      (fun hmem ↦ (hmem (Finset.mem_univ a)).elim), eta3_self, one_smul]
  rw [hs, map_smul (timeSlice t), timeSlice_sd4_succ]
  ext y
  simp only [g, map_smul, sub_apply, smul_apply, smul_eq_mul, zero_apply]
  ring

private def shiftProbe4 (w : Fin 3 → 𝓢(Spacetime4, ℝ)) :
    Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ) :=
  Fin.cases (Fin.cases 0 w) (fun i ↦ Fin.cases (w i) 0)

private lemma shiftProbe4_symm (w : Fin 3 → 𝓢(Spacetime4, ℝ)) (α β : Fin 4) :
    shiftProbe4 w α β = shiftProbe4 w β α := by
  refine Fin.cases ?_ (fun i ↦ ?_) α <;> refine Fin.cases ?_ (fun j ↦ ?_) β <;> rfl

private def div4_3 (r : Fin 3 → 𝓢(Spacetime4, ℝ)) : 𝓢(Spacetime4, ℝ) :=
  ∑ i : Fin 3, sd4 i.succ (r i)

private def curl4_3 (r : Fin 3 → 𝓢(Spacetime4, ℝ)) (a : Fin 3) : 𝓢(Spacetime4, ℝ) :=
  ∑ j : Fin 3, ∑ k : Fin 3, eps3 a j k • sd4 j.succ (r k)

private def shiftEomOp (μ : ℝ) (w : Fin 3 → 𝓢(Spacetime4, ℝ)) (a : Fin 3) : 𝓢(Spacetime4, ℝ) :=
  -slap4Spatial (w a) + sd4 a.succ (div4_3 w) - (1 / μ) • slap4Spatial (curl4_3 w a)

private lemma eomTensor4D_shiftProbe4_zero_succ (μ : ℝ) (w : Fin 3 → 𝓢(Spacetime4, ℝ))
    (a : Fin 3) :
    eomTensor4D μ (shiftProbe4 w) 0 a.succ = shiftEomOp μ w a := by
  have htr : trace4S (shiftProbe4 w) = 0 := by
    simp [trace4S_def, Fin.sum_univ_succ (n := 3), shiftProbe4]
  have hdiv0 : div4S (shiftProbe4 w) 0 = div4_3 w := by
    rw [div4S_zero (shiftProbe4_symm w)]; simp [shiftProbe4, div4_3]
  have hdivk (k : Fin 3) : div4S (shiftProbe4 w) k.succ = -sd4 0 (w k) := by
    rw [div4S_succ (shiftProbe4_symm w) k]; simp [shiftProbe4]
  have hc : eomCottonHalf (shiftProbe4 w) a.succ 0 =
      -slap4Spatial (curl4_3 w a) := by
    rw [eomCottonHalf_eq_neg_cottonHalf, cottonHalf_succ_left]
    have hterm (k : Fin 3) :
        sbox4 (shiftProbe4 w k.succ 0) - sd4 0 (div4S (shiftProbe4 w) k.succ) =
          slap4Spatial (w k) := by
      simp only [shiftProbe4, Fin.cases_succ, Fin.cases_zero, hdivk,
        sbox4_eq_neg_sd4_add_slap4Spatial, map_neg]
      abel
    simp_rw [hterm, sd4_slap4Spatial]
    rw [curl4_3, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]
  have hEH : -sbox4 (shiftProbe4 w 0 a.succ) + etaMat 0 a.succ • sbox4 (trace4S (shiftProbe4 w)) -
      etaMat 0 a.succ • (∑ ρ : Fin 4, ∑ σ : Fin 4,
        (etaSign ρ * etaSign σ) • sd4 ρ (sd4 σ (shiftProbe4 w ρ σ))) -
      sd4 0 (sd4 a.succ (trace4S (shiftProbe4 w))) +
      ∑ σ : Fin 4, etaSign σ • (sd4 0 (sd4 σ (shiftProbe4 w a.succ σ)) +
        sd4 a.succ (sd4 σ (shiftProbe4 w 0 σ))) =
      -slap4Spatial (w a) + sd4 a.succ (div4_3 w) := by
    have heta0 : etaMat 0 a.succ = 0 := by simp [etaMat_apply, (Fin.succ_ne_zero a).symm]
    rw [heta0, zero_smul, zero_smul, htr, map_zero, map_zero, Fin.sum_univ_succ (n := 3)]
    simp only [etaSign_zero, etaSign_succ, neg_one_smul, one_smul, shiftProbe4, Fin.cases_zero,
      Fin.cases_succ, Pi.zero_apply, map_zero, add_zero, sub_zero,
      sbox4_eq_neg_sd4_add_slap4Spatial, neg_add_rev, neg_neg, div4_3, map_sum]
    ext x; simp only [add_apply, neg_apply, sum_apply, zero_apply]; ring_nf
  rw [eomTensor4D_def, hEH, eomCottonHalf_eq_neg_cottonHalf, cottonHalf_zero_left, neg_zero,
    zero_add, hc, shiftEomOp, smul_neg, sub_eq_add_neg]

private lemma sum_ip4_shiftEomOp_symm (μ : ℝ) (w r : Fin 3 → 𝓢(Spacetime4, ℝ)) :
    (∑ i : Fin 3, ip4 (shiftEomOp μ w i) (r i)) =
      ∑ i : Fin 3, ip4 (w i) (shiftEomOp μ r i) := by
  have t1 : (∑ i : Fin 3, ip4 (-slap4Spatial (w i)) (r i)) =
      ∑ i : Fin 3, ip4 (w i) (-slap4Spatial (r i)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [ip4_neg_left, ip4_neg_right, ip4_slap4Spatial_right]
  have t2 : (∑ i : Fin 3, ip4 (sd4 i.succ (div4_3 w)) (r i)) =
      ∑ i : Fin 3, ip4 (w i) (sd4 i.succ (div4_3 r)) := by
    calc
      (∑ i : Fin 3, ip4 (sd4 i.succ (div4_3 w)) (r i))
          = -ip4 (div4_3 w) (div4_3 r) := by
              simp_rw [ip4_sd4_left, Finset.sum_neg_distrib, ← ip4_sum_right, div4_3]
      _ = ∑ i : Fin 3, ip4 (w i) (sd4 i.succ (div4_3 r)) := by
              simp_rw [div4_3, ip4_sum_left, ip4_sd4_left, Finset.sum_neg_distrib, neg_neg]
  have t3 : (∑ i : Fin 3, ip4 ((1 / μ) • slap4Spatial (curl4_3 w i)) (r i)) =
      ∑ i : Fin 3, ip4 (w i) ((1 / μ) • slap4Spatial (curl4_3 r i)) := by
    simp_rw [ip4_smul_left, ip4_smul_right, ← Finset.mul_sum]
    congr 1
    simp only [curl4_3, map_sum, map_smul, ip4_sum_left, ip4_smul_left, ip4_sum_right,
      ip4_smul_right]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext k
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sd4_slap4Spatial, ip4_sd4_left, ← ip4_slap4Spatial_right, ← sd4_slap4Spatial,
      eps3_swap_fst_trd i j k]
    ring
  simp only [shiftEomOp, ip4_sub_left, ip4_add_left, ip4_sub_right, ip4_add_right,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, t1, t2, t3]

private lemma curl4_3_curl4_3 (r : Fin 3 → 𝓢(Spacetime4, ℝ)) (a : Fin 3) :
    curl4_3 (curl4_3 r) a = sd4 a.succ (div4_3 r) - slap4Spatial (r a) := by
  simp only [curl4_3, map_sum, map_smul, Finset.smul_sum, smul_smul]
  have h1 : (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
      (eps3 a j k * eps3 k l m) • sd4 j.succ (sd4 l.succ (r m))) =
      ∑ j : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        (∑ k : Fin 3, eps3 k a j * eps3 k l m) • sd4 j.succ (sd4 l.succ (r m)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [eps3_cyclic a j k, eps3_cyclic j k a]
  rw [h1]
  simp_rw [sum_eps3_mul_eps3_fst, sub_smul, Finset.sum_sub_distrib]
  have ha : (∑ j : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
      ((if a = l then (1 : ℝ) else 0) * (if j = m then 1 else 0)) •
        sd4 j.succ (sd4 l.succ (r m))) = sd4 a.succ (div4_3 r) := by
    rw [Finset.sum_comm]
    have hre : (∑ l : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3,
        ((if a = l then (1 : ℝ) else 0) * (if j = m then 1 else 0)) •
          sd4 j.succ (sd4 l.succ (r m))) =
        ∑ j : Fin 3, ∑ m : Fin 3,
          (if j = m then (1 : ℝ) else 0) • sd4 j.succ (sd4 a.succ (r m)) := by
      rw [Finset.sum_eq_single a (fun l _ hl ↦ Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun m _ ↦ by simp [hl.symm])
        (fun hmem ↦ (hmem (Finset.mem_univ a)).elim)]
      simp
    rw [hre, div4_3, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm.symm])
      (fun hmem ↦ (hmem (Finset.mem_univ j)).elim)]
    simp [sd4_comm j.succ a.succ]
  have hb : (∑ j : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
      ((if a = m then (1 : ℝ) else 0) * (if j = l then 1 else 0)) •
        sd4 j.succ (sd4 l.succ (r m))) = slap4Spatial (r a) := by
    rw [Finset.sum_comm]
    have hre : (∑ l : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3,
        ((if a = m then (1 : ℝ) else 0) * (if j = l then 1 else 0)) •
          sd4 j.succ (sd4 l.succ (r m))) =
        ∑ l : Fin 3, ∑ j : Fin 3,
          (if j = l then (1 : ℝ) else 0) • sd4 j.succ (sd4 l.succ (r a)) := by
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single a (fun m _ hm ↦ by simp [hm.symm])
        (fun hmem ↦ (hmem (Finset.mem_univ a)).elim)]
      simp
    have hslap : slap4Spatial (r a) = ∑ l : Fin 3, sd4 l.succ (sd4 l.succ (r a)) := by
      ext x; simp [coe_slap4Spatial_apply]
    rw [hre, hslap]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single l (fun j _ hj ↦ by simp [hj])
      (fun hmem ↦ (hmem (Finset.mem_univ l)).elim)]
    simp
  rw [ha, hb]

end GaugeNecessityHelpers

/-- Necessary and sufficient condition for off-shell gauge invariance of `action3Plus1 μ` (`μ ≠ 0`)
under the `dt = 0` Hamilton-Jacobi canonical transformations `hjGaugeVar (∂_0 ξ) ω2 ω7`:
invariance holds for all symmetric 4D metric perturbations `h` iff
`ω₂ i = -∂_0 (ω₇ i) + ∂_i ξ` (`\eqref{RelationParameters1}`). -/
theorem variation_action3Plus1_hjGaugeVar_iff_relationParameters (μ : ℝ) (hμ : μ ≠ 0)
    (ξ : 𝓢(Spacetime4, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Spacetime4, ℝ)) :
    (∀ h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ), (∀ α β, h α β = h β α) →
      HasDerivAt
        (fun ε : ℝ ↦ action3Plus1 μ (fun α β ↦ h α β + ε • hjGaugeVar (sd4 0 ξ) ω2 ω7 α β))
        0 0) ↔
      ∀ i : Fin 3, ω2 i = -sd4 0 (ω7 i) + sd4 i.succ ξ := by
  refine ⟨fun hinv ↦ ?_, fun hrel h hsymm ↦ ?_⟩
  · let r : Fin 3 → 𝓢(Spacetime4, ℝ) := fun i ↦ ω2 i + sd4 0 (ω7 i) - sd4 i.succ ξ
    have hpair : ∀ h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ), (∀ α β, h α β = h β α) →
        ∑ i : Fin 3, ip4 (eomTensor4D μ h 0 i.succ) (r i) = 0 := fun h hsymm ↦
      (variation_action3Plus1_hjGaugeVar μ hμ hsymm ξ ω2 ω7).unique (hinv h hsymm)
    have hdiv0 : div4_3 r = 0 := by
      have hp := hpair (traceProbe4 (sd4 0 (div4_3 r))) (traceProbe4_symm _)
      simp_rw [eomTensor4D_traceProbe4_zero_succ, ip4_smul_left, ← Finset.mul_sum] at hp
      have hibp : ∑ i : Fin 3, ip4 (sd4 i.succ (sd4 0 (sd4 0 (div4_3 r)))) (r i) =
          ip4 (sd4 0 (div4_3 r)) (sd4 0 (div4_3 r)) := by
        calc
          ∑ i : Fin 3, ip4 (sd4 i.succ (sd4 0 (sd4 0 (div4_3 r)))) (r i)
              = ∑ i : Fin 3, -ip4 (sd4 0 (sd4 0 (div4_3 r))) (sd4 i.succ (r i)) :=
                  Finset.sum_congr rfl fun i _ ↦ ip4_sd4_left i.succ _ _
          _ = -ip4 (sd4 0 (sd4 0 (div4_3 r))) (div4_3 r) := by
                rw [Finset.sum_neg_distrib, ← ip4_sum_right]; rfl
          _ = ip4 (sd4 0 (div4_3 r)) (sd4 0 (div4_3 r)) := by
                rw [ip4_sd4_left, neg_neg]
      rw [hibp] at hp
      have hself : ip4 (sd4 0 (div4_3 r)) (sd4 0 (div4_3 r)) = 0 := by linarith
      exact eq_zero_of_sd4_eq_zero 0 (eq_zero_of_ip4_self_eq_zero hself)
    have hT0 : ∀ i : Fin 3, shiftEomOp μ r i = 0 := by
      have hp := hpair (shiftProbe4 (shiftEomOp μ r)) (shiftProbe4_symm _)
      simp_rw [eomTensor4D_shiftProbe4_zero_succ] at hp
      rw [sum_ip4_shiftEomOp_symm] at hp
      intro i
      have hle : ip4 (shiftEomOp μ r i) (shiftEomOp μ r i) ≤
          ∑ j : Fin 3, ip4 (shiftEomOp μ r j) (shiftEomOp μ r j) :=
        Finset.single_le_sum (fun j _ ↦ ip4_self_nonneg (shiftEomOp μ r j)) (Finset.mem_univ i)
      have hge := ip4_self_nonneg (shiftEomOp μ r i)
      exact eq_zero_of_ip4_self_eq_zero (by linarith)
    have hcurl (a : Fin 3) : curl4_3 r a = (-μ) • r a := by
      have hTa := hT0 a
      rw [shiftEomOp, hdiv0, map_zero, add_zero] at hTa
      have hslap : slap4Spatial (r a + (1 / μ) • curl4_3 r a) = 0 := by
        rw [map_add, map_smul, ← neg_eq_zero]
        have hTa_eq : -(slap4Spatial (r a) + (1 / μ) • slap4Spatial (curl4_3 r a)) = 0 := by
          convert hTa using 1
          ext x
          simp only [neg_apply, add_apply, sub_apply, smul_apply, smul_eq_mul]
          ring
        exact hTa_eq
      have hsum := eq_zero_of_slap4Spatial_eq_zero hslap
      ext x
      have hx := congr_arg (fun g : 𝓢(Spacetime4, ℝ) ↦ g x) hsum
      simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at hx ⊢
      field_simp [hμ] at hx ⊢
      linarith
    have hr0 (a : Fin 3) : r a = 0 := by
      have hcc := curl4_3_curl4_3 r a
      have hlin : curl4_3 (curl4_3 r) a = (μ ^ 2) • r a := by
        rw [curl4_3]
        simp_rw [hcurl, map_smul, smul_comm (eps3 a _ _) (-μ), ← Finset.smul_sum]
        change (-μ) • curl4_3 r a = _
        rw [hcurl a, smul_smul]; ring_nf
      rw [hdiv0, map_zero, zero_sub] at hcc
      have helm : slap4Spatial (r a) + (μ ^ 2) • r a = 0 := by
        rw [← neg_neg (slap4Spatial (r a)), ← hcc, hlin, neg_add_cancel]
      rw [← forall_timeSlice_eq_zero_iff]
      intro t
      have hxi : xiOp μ (timeSlice t (r a)) = 0 := by
        have hslice := congr_arg (timeSlice t) helm
        rw [map_add, map_smul, map_zero, timeSlice_slap4Spatial] at hslice
        have hfact : xiOp μ (timeSlice t (r a)) = (-μ ^ 2) •
            (slap3 (slap3 (timeSlice t (r a)) + (μ ^ 2) • timeSlice t (r a)) +
              (μ ^ 2 / 4) • (slap3 (timeSlice t (r a)) + (μ ^ 2) • timeSlice t (r a))) := by
          rw [xiOp_apply]
          simp only [map_add, map_smul]
          ext y; simp only [add_apply, smul_apply, smul_eq_mul]; ring
        rw [hfact, hslice, map_zero, smul_zero, add_zero, smul_zero]
      exact xiOp_injective hμ (hxi.trans (map_zero (xiOp μ)).symm)
    intro i
    ext x
    have hx := congr_arg (fun g : 𝓢(Spacetime4, ℝ) ↦ g x) (hr0 i)
    simp only [r, add_apply, sub_apply, zero_apply] at hx
    simp only [add_apply, neg_apply]
    linarith
  · have hzero : ∑ i : Fin 3,
        ip4 (eomTensor4D μ h 0 i.succ) (ω2 i + sd4 0 (ω7 i) - sd4 i.succ ξ) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hri : ω2 i + sd4 0 (ω7 i) - sd4 i.succ ξ = 0 := by
        rw [hrel i]; ext x; simp only [add_apply, neg_apply, sub_apply, zero_apply]; ring
      rw [hri, ip4_zero_right]
    simpa only [hzero] using variation_action3Plus1_hjGaugeVar μ hμ hsymm ξ ω2 ω7

end GaugeVariationAndDiffeomorphism

section JointNonVacuity

/-- Concrete real 3D spatial Schwartz Gaussian `x ↦ exp (-‖x‖²)` from `SchwartzMap.gaussian`. -/
def realGaussian3 : 𝓢(Space3, ℝ) :=
  (SchwartzMap.gaussian (V := Space3) (b := (1 : ℂ)) (by norm_num)).postcompCLM Complex.reCLM

/-- Concrete real 4D spacetime Schwartz Gaussian `x ↦ exp (-‖x‖²)` from
`SchwartzMap.gaussian`. -/
def realGaussian4 : 𝓢(Spacetime4, ℝ) :=
  (SchwartzMap.gaussian (V := Spacetime4) (b := (1 : ℂ)) (by norm_num)).postcompCLM Complex.reCLM

/-- Evaluation of `realGaussian3` at the origin equals `1`. -/
theorem realGaussian3_zero : realGaussian3 0 = 1 := by
  simp [realGaussian3, SchwartzMap.gaussian_apply]

/-- Evaluation of `realGaussian4` at the origin equals `1`. -/
theorem realGaussian4_zero : realGaussian4 0 = 1 := by
  simp [realGaussian4, SchwartzMap.gaussian_apply]

/-- Non-vanishing of `realGaussian3`. -/
theorem realGaussian3_ne_zero : realGaussian3 ≠ 0 :=
  fun h ↦ by simpa [h] using realGaussian3_zero

/-- Non-vanishing of `realGaussian4`. -/
theorem realGaussian4_ne_zero : realGaussian4 ≠ 0 :=
  fun h ↦ by simpa [h] using realGaussian4_zero

private def ttPotential3 (φ : 𝓢(Space3, ℝ)) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  match i.val, j.val with
  | 0, 0 => sd3 1 (sd3 1 φ)
  | 1, 1 => sd3 0 (sd3 0 φ)
  | 0, 1 => -sd3 0 (sd3 1 φ)
  | 1, 0 => -sd3 0 (sd3 1 φ)
  | _, _ => 0

private lemma ttPotential3_symm (φ : 𝓢(Space3, ℝ)) (i j : Fin 3) :
    ttPotential3 φ i j = ttPotential3 φ j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma ttPotential3_div_zero (φ : 𝓢(Space3, ℝ)) (i : Fin 3) :
    ∑ j : Fin 3, sd3 j (ttPotential3 φ i j) = 0 := by
  fin_cases i
  · rw [Fin.sum_univ_three]
    simp only [ttPotential3, Fin.val_zero, Fin.val_one, Fin.val_two, map_neg, map_zero, add_zero]
    rw [sd3_comm 1 0 (sd3 1 φ), add_neg_cancel]
  · rw [Fin.sum_univ_three]
    simp only [ttPotential3, Fin.val_zero, Fin.val_one, Fin.val_two, map_neg, map_zero, add_zero]
    rw [sd3_comm 0 1 φ, sd3_comm 1 0 (sd3 0 φ), neg_add_cancel]
  · simp [ttPotential3]

/-- Symmetric, traceless, divergence-free 3D spatial Schwartz tensor
`tensorCurlSym (ttPotential3 φ)`, used to build concrete non-degenerate joint solutions of
`H₁..H₉ = 0`. -/
def ttTensor3 (φ : 𝓢(Space3, ℝ)) : Fin 3 → Fin 3 → 𝓢(Space3, ℝ) :=
  tensorCurlSym (ttPotential3 φ)

/-- Symmetry of `ttTensor3 φ` in its spatial indices. -/
theorem ttTensor3_symm (φ : 𝓢(Space3, ℝ)) (i j : Fin 3) : ttTensor3 φ i j = ttTensor3 φ j i :=
  tensorCurlSym_symm (ttPotential3 φ) i j

private lemma symTensorTrace3_tensorCurlSym_of_symm {A : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hA : ∀ i j, A i j = A j i) : symTensorTrace3 (tensorCurlSym A) = 0 := by
  simp only [symTensorTrace3_def, tensorCurlSym_def, Finset.sum_add_distrib]
  have hz : (∑ i : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 m (A k i)) = 0 := by
    have hswap : (∑ i : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 m (A k i)) =
        -∑ i : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 m (A k i) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [eps3_swap_fst_snd k i m, hA k i, neg_smul, neg_neg]
    exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp
      (by rw [two_smul, eq_neg_iff_add_eq_zero.mp hswap])
  rw [hz, add_zero]

/-- Tracelessness of `ttTensor3 φ`. -/
theorem symTensorTrace3_ttTensor3 (φ : 𝓢(Space3, ℝ)) :
    symTensorTrace3 (ttTensor3 φ) = 0 :=
  symTensorTrace3_tensorCurlSym_of_symm (ttPotential3_symm φ)

private lemma div_tensorCurlSym_of_div_zero {A : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hA : ∀ k : Fin 3, ∑ j : Fin 3, sd3 j (A k j) = 0) (i : Fin 3) :
    ∑ j : Fin 3, sd3 j (tensorCurlSym A i j) = 0 := by
  simp only [tensorCurlSym_def, map_sum, map_add, map_smul, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 j (sd3 m (A k j))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp_rw [← Finset.smul_sum, sd3_comm _ m, ← map_sum, hA k, map_zero, smul_zero]
  have h2 : (∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, eps3 j k m • sd3 j (sd3 m (A k i))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hneg : (∑ j : Fin 3, ∑ m : Fin 3, eps3 j k m • sd3 j (sd3 m (A k i))) =
        -∑ j : Fin 3, ∑ m : Fin 3, eps3 j k m • sd3 j (sd3 m (A k i)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [eps3_swap_fst_trd m k j, sd3_comm m j, neg_smul, neg_neg]
    exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp
      (by rw [two_smul, eq_neg_iff_add_eq_zero.mp hneg])
  rw [h1, h2, add_zero]

/-- Divergence-free identity for `ttTensor3 φ`. -/
theorem div_ttTensor3 (φ : 𝓢(Space3, ℝ)) (i : Fin 3) :
    ∑ j : Fin 3, sd3 j (ttTensor3 φ i j) = 0 :=
  div_tensorCurlSym_of_div_zero (ttPotential3_div_zero φ) i

/-- Vanishing 3D spatial linearized scalar curvature `ricciScalar3 (ttTensor3 φ) = 0`. -/
theorem ricciScalar3_ttTensor3 (φ : 𝓢(Space3, ℝ)) :
    ricciScalar3 (ttTensor3 φ) = 0 := by
  have h1 : ∑ i : Fin 3, ∑ j : Fin 3, sd3 i (sd3 j (ttTensor3 φ i j)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ∑ j : Fin 3, sd3 i (sd3 j (ttTensor3 φ i j)) =
        sd3 i (∑ j : Fin 3, sd3 j (ttTensor3 φ i j)) := by rw [← map_sum]
    rw [hi, div_ttTensor3 φ i, map_zero]
  have h2 : ∑ i : Fin 3, slap3 (ttTensor3 φ i i) = 0 := by
    rw [← map_sum, ← symTensorTrace3_def, symTensorTrace3_ttTensor3 φ, map_zero]
  rw [ricciScalar3_def, h1, h2, sub_zero]

/-- Explicit formula for the `(0, 2)` component of `ttTensor3 φ`. -/
theorem ttTensor3_realGaussian3_zero_two_eq (φ : 𝓢(Space3, ℝ)) :
    ttTensor3 φ 0 2 = sd3 1 (sd3 1 (sd3 1 φ) + sd3 0 (sd3 0 φ)) := by
  simp only [ttTensor3, tensorCurlSym_def, Fin.sum_univ_three,
    eps3_self_fst_snd, eps3_self_fst_trd, eps3_self_snd_trd, eps3_201, eps3_210,
    eps3_012, eps3_021, one_smul, zero_smul, neg_smul, add_zero, zero_add]
  simp only [ttPotential3, Fin.val_zero, Fin.val_one, Fin.val_two, map_neg, map_zero,
    neg_zero, add_zero, neg_neg, map_add]
  rw [sd3_comm 0 1 φ, sd3_comm 0 1 (sd3 0 φ)]

/-- Non-vanishing of the `(0, 2)` component of `ttTensor3 realGaussian3`. -/
theorem ttTensor3_realGaussian3_ne_zero : ttTensor3 realGaussian3 0 2 ≠ 0 := by
  intro h0
  rw [ttTensor3_realGaussian3_zero_two_eq] at h0
  have hg := eq_zero_of_sd3_eq_zero 1 h0
  have hip : ip3 realGaussian3 (sd3 1 (sd3 1 realGaussian3) + sd3 0 (sd3 0 realGaussian3)) = 0 := by
    rw [hg, ip3_zero_right]
  rw [ip3_add_right, ip3_sd3_right 1 realGaussian3, ip3_sd3_right 0 realGaussian3] at hip
  have h1 : ip3 (sd3 0 realGaussian3) (sd3 0 realGaussian3) = 0 := by
    have ha := ip3_self_nonneg (sd3 1 realGaussian3)
    have hb := ip3_self_nonneg (sd3 0 realGaussian3)
    linarith
  have hsd0 := eq_zero_of_ip3_self_eq_zero h1
  exact realGaussian3_ne_zero (eq_zero_of_sd3_eq_zero 0 hsd0)

/-- Concrete non-degenerate phase point on `Space3` built from the transverse-traceless Gaussian
tensor `ttTensor3 realGaussian3` satisfying all constraints `H₁..H₉ = 0`, `H₀ = H₀'`, and the
Stage-II characteristic evolution equations `CE1..CE8` for every `μ ≠ 0`. -/
def jointPhaseSolution (μ : ℝ) : PhasePoint where
  h00 := 0
  h0 := 0
  h := ttTensor3 realGaussian3
  K := ttTensor3 realGaussian3
  psi := stage2BracketOp (-μ) (ttTensor3 realGaussian3)
  pi00 := 0
  pi0 := 0
  pi := stage2BracketOp (-μ) (ttTensor3 realGaussian3)
  P := 0
  Lambda := 0

private lemma div_stage2BracketOp_of_ttTensor3 (μ : ℝ) (φ : 𝓢(Space3, ℝ)) (i : Fin 3) :
    ∑ j : Fin 3, sd3 j (stage2BracketOp (-μ) (ttTensor3 φ) i j) = 0 := by
  simp only [stage2BracketOp_def, tensorTracePart_def, symTensorTrace3_ttTensor3 φ, smul_zero,
    sub_zero, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [div_ttTensor3 φ i, div_tensorCurlSym_of_div_zero (div_ttTensor3 φ) i, smul_zero, smul_zero,
    add_zero]

/-- Joint non-vacuity theorem for the 3+1 Hamilton-Jacobi phase-space theory: for every `μ ≠ 0`,
`jointPhaseSolution μ` has nonzero `h`, `K`, and `π`, satisfies `IsSymmPhase`, annihilates every
primary and secondary Hamiltonian (`H₁..H₉ = 0`), satisfies `canonicalHam μ = canonicalHamHealed μ`,
and satisfies all Stage-II characteristic equations `CE1..CE8`. -/
theorem joint_phase_solution_holds {μ : ℝ} (hμ : μ ≠ 0) (φ ζ : 𝓢(Space3, ℝ))
    (θ : Fin 3 → 𝓢(Space3, ℝ)) (M : Fin 3 → Fin 3 → 𝓢(Space3, ℝ))
    (dt : ℝ) (ω1 : 𝓢(Space3, ℝ)) (ω2 ω7 : Fin 3 → 𝓢(Space3, ℝ)) (ω9 : 𝓢(Space3, ℝ))
    (a b : Fin 3) :
    let z := jointPhaseSolution μ
    IsSymmPhase z ∧
      z.h 0 2 ≠ 0 ∧ z.K 0 2 ≠ 0 ∧ z.pi ≠ 0 ∧
      ham1 φ z = 0 ∧ ham2 θ z = 0 ∧ ham3 M z = 0 ∧ ham4 M z = 0 ∧ ham5 M z = 0 ∧
      ham6 φ z = 0 ∧ ham7 θ z = 0 ∧ ham8 μ M z = 0 ∧ ham9Full ζ z = 0 ∧ ham9 ζ z = 0 ∧
      canonicalHam μ z = canonicalHamHealed μ z ∧
      stage2FundDiff (gradSmearH00 φ) μ z dt ω1 ω2 ω7 ω9 (ip3 φ ω1) ∧
      stage2FundDiff (gradSmearH0 a φ) μ z dt ω1 ω2 ω7 ω9 ((1 / 2 : ℝ) * ip3 φ (ω2 a)) ∧
      stage2FundDiff (gradSmearH a b φ) μ z dt ω1 ω2 ω7 ω9
        (ip3 φ ((2 : ℝ) • z.K a b + sd3 a (z.h0 b) + sd3 b (z.h0 a)) * dt -
          (1 / 2 : ℝ) * ip3 φ (sd3 b (ω7 a) + sd3 a (ω7 b))) ∧
      stage2FundDiff (gradSmearPi00 φ) μ z dt ω1 ω2 ω7 ω9 (ip3 φ (-ricciScalar3 z.h) * dt) ∧
      stage2FundDiff (gradSmearPi0 a φ) μ z dt ω1 ω2 ω7 ω9
        (ip3 φ (∑ j : Fin 3, sd3 j (z.pi a j)) * dt) ∧
      stage2FundDiff (gradSmearPi a b φ) μ z dt ω1 ω2 ω7 ω9
        (ip3 φ (piEomRhs μ z a b) * dt + ip3 φ (sd3 a (sd3 b ω9) - eta3 a b • slap3 ω9)) ∧
      stage2FundDiff (gradSmearK a b φ) μ z dt ω1 ω2 ω7 ω9
        (ip3 φ (kEomRhs z a b) * dt + (1 / 2 : ℝ) * ip3 φ (sd3 a (sd3 b ω9))) ∧
      stage2FundDiff (gradSmearP a b φ) μ z dt ω1 ω2 ω7 ω9 0 := by
  intro z
  have hz : IsSymmPhase z := by
    rw [isSymmPhase_iff]
    exact ⟨ttTensor3_symm realGaussian3, ttTensor3_symm realGaussian3,
      fun i j ↦ stage2BracketOp_symm (-μ) (ttTensor3_symm realGaussian3) i j,
      fun i j ↦ stage2BracketOp_symm (-μ) (ttTensor3_symm realGaussian3) i j,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hpi_ne : z.pi ≠ 0 := by
    intro hpi0
    have hz_eq := stage2BracketOp_eq_zero (neg_ne_zero.mpr hμ) (ttTensor3_symm realGaussian3)
      (fun i j ↦ congr_fun (congr_fun hpi0 i) j) 0 2
    exact ttTensor3_realGaussian3_ne_zero hz_eq
  have h6 : ricciScalar3 z.h = 0 := ricciScalar3_ttTensor3 realGaussian3
  have h7 : ∀ i : Fin 3, ∑ j : Fin 3, sd3 j (z.pi i j) = 0 :=
    div_stage2BracketOp_of_ttTensor3 μ realGaussian3
  have h7_rev : ∀ j : Fin 3, ∑ i : Fin 3, sd3 i (z.pi i j) = 0 := fun j ↦ by
    have hsym := (isSymmPhase_iff z).mp hz
    simp_rw [hsym.2.2.2.1 _ j]; exact h7 j
  have h8 : ∀ i j : Fin 3, z.pi i j = stage2BracketOp (-μ) z.K i j := fun _ _ ↦ rfl
  refine ⟨hz, ttTensor3_realGaussian3_ne_zero, ttTensor3_realGaussian3_ne_zero, hpi_ne,
    by simp [ham1_def, z, jointPhaseSolution],
    by simp [ham2_def, z, jointPhaseSolution],
    by simp [ham3_def, z, jointPhaseSolution],
    by simp [ham4_def, z, jointPhaseSolution],
    by simp [ham5_def, z, jointPhaseSolution],
    by simp [ham6_def, h6],
    by simp [ham7_def, h7],
    by simp [ham8_def, z, jointPhaseSolution],
    by rw [ham9Full_def, ham6_def, ham4_def, h6]; simp [z, jointPhaseSolution],
    by simp [ham9_def, ham6_def, h6],
    canonicalHam_eq_canonicalHamHealed hμ hz h6 h7_rev h8,
    stage2_ce1 μ φ z dt ω1 ω2 ω7 ω9,
    stage2_ce2 μ a φ z dt ω1 ω2 ω7 ω9,
    stage2_ce3_on_shell μ a b φ hz h8 dt ω1 ω2 ω7 ω9,
    stage2_ce4 μ φ z dt ω1 ω2 ω7 ω9,
    stage2_ce5 μ a φ hz dt ω1 ω2 ω7 ω9,
    stage2_ce6 μ a b φ hz dt ω1 ω2 ω7 ω9,
    stage2_ce7 μ a b φ hz dt ω1 ω2 ω7 ω9,
    stage2_ce8 μ a b φ z dt ω1 ω2 ω7 ω9⟩

/-- Concrete nonzero symmetric 4D gauge-mode Schwartz metric perturbation
`gaugeShift4 (Fin.cases realGaussian4 0)` satisfying `eomTensor4D μ = 0` and all Cauchy-sliced
Hamilton-Jacobi equations for every `t : ℝ`, `μ ≠ 0`. -/
def jointSpacetimeSolution : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ) :=
  gaugeShift4 (Fin.cases realGaussian4 0)

/-- Symmetry of `jointSpacetimeSolution`. -/
theorem jointSpacetimeSolution_symm (α β : Fin 4) :
    jointSpacetimeSolution α β = jointSpacetimeSolution β α :=
  gaugeShift4_symm _ α β

/-- Non-vanishing of the `(0, 0)` component of `jointSpacetimeSolution`. -/
theorem jointSpacetimeSolution_zero_zero_ne_zero : jointSpacetimeSolution 0 0 ≠ 0 := by
  intro hz
  have h2 : (2 : ℝ) • sd4 0 realGaussian4 = 0 := by
    simpa [jointSpacetimeSolution, gaugeShift4_def, two_smul] using hz
  have hsd : sd4 0 realGaussian4 = 0 :=
    (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp h2
  exact realGaussian4_ne_zero (eq_zero_of_sd4_eq_zero 0 hsd)

/-- Joint non-vacuity theorem for the 4D Euler-Lagrange and 3+1 Cauchy-slicing correspondence. -/
theorem joint_spacetime_solution_holds {μ : ℝ} (hμ : μ ≠ 0) (t : ℝ) :
    (∀ α β, jointSpacetimeSolution α β = jointSpacetimeSolution β α) ∧
      jointSpacetimeSolution 0 0 ≠ 0 ∧
      (∀ α β : Fin 4, eomTensor4D μ jointSpacetimeSolution α β = 0) ∧
      ricciScalar3 (slicePhase t μ jointSpacetimeSolution).h = 0 ∧
      (∀ a : Fin 3, ∑ j : Fin 3, sd3 j ((slicePhase t μ jointSpacetimeSolution).pi a j) = 0) ∧
      (∀ a b : Fin 3, ∀ y : Space3,
        HasDerivAt (fun τ ↦ (slicePhase τ μ jointSpacetimeSolution).pi a b y)
          (piEomRhs μ (slicePhase t μ jointSpacetimeSolution) a b y) t) := by
  have heom : ∀ α β : Fin 4, eomTensor4D μ jointSpacetimeSolution α β = 0 :=
    fun α β ↦ eomTensor4D_gaugeShift4 μ _ α β
  have hhj := (eomTensor4D_eq_zero_iff_hj hμ jointSpacetimeSolution_symm).mp heom t
  exact ⟨jointSpacetimeSolution_symm, jointSpacetimeSolution_zero_zero_ne_zero, heom,
    hhj.1, hhj.2.1, hhj.2.2⟩

end JointNonVacuity

end

end Papers.arxiv_2301_00787

end
