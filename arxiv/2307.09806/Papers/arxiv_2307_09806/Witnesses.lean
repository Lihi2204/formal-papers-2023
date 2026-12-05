module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Rezaee, Ludovic Renson, "Noninvasive
   Adaptive Control of a Class of Nonlinear Systems With Unknown Parameters", arXiv:2307.09806,
   https://arxiv.org/abs/2307.09806, DOI: https://doi.org/10.1137/23m1587774. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09806.Benchmarks
public import Papers.arxiv_2307_09806.PartTwo

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Non-PE, Input-Gain, and Persistent-Mismatch Witnesses (arXiv:2307.09806)

This module formalizes non-vacuity and sharpness witnesses complementing the Duffing witness in
`DuffingWitness.lean` for Rezaee–Renson (arXiv:2307.09806):

1. **Non-PE tracking witness (Remark 2)**: explicit closed-form `1 / Real.cosh t` witness with
   `d = 1, p = 1, m = 2`, constant regressor `F _ = [[1, 0]]`, true parameter `θ = [0, 1]ᵀ`,
   `σ = 0`, `xr = 0`, `θhat ≡ 0`, and `φ t = sinh t / cosh t - 1 / 2`, demonstrating asymptotic
   tracking and noninvasiveness even though persistent excitation fails (`θhat` never converges
   to `θ`).
2. **Cantilever input-gain extension witness**: instantiates
   `Papers.arxiv_2307_09806.exists_adaptiveInput_of_isUnit_inputGain` and
   `Papers.arxiv_2307_09806.isClosedLoop_of_inputGain` on the invertible `2 × 2` cantilever input
   gain matrix `Papers.arxiv_2307_09806.cantileverInputMatrix`, yielding unique plant-input
   inversion and closed-loop tracking plus vanishing controller effort `B⁻¹ u'(t) → 0`.
3. **Persistent nonvanishing-mismatch witness**: constructs a `d = 0, p = 1, m = 1` closed-loop
   trajectory with bounded `σ`, bounded `C¹` reference `xr ≡ 0`, and mismatch bounded below by
   `1 / 2` everywhere on `[0, ∞)`, instantiating
   `Papers.arxiv_2307_09806.IsClosedLoop.theoremmain_part2` and proving
   `¬ Tendsto u' atTop (𝓝 0)`.

## Main declarations

* `Papers.arxiv_2307_09806.exists_closedLoop_tracking_without_pe`
* `Papers.arxiv_2307_09806.cantilever_exists_adaptiveInput`
* `Papers.arxiv_2307_09806.exists_nonvanishing_mismatch_part2_witness`

## Source correspondence

- Specification file: `docsiamonline.tex`.
- Remark 2 (lines 511–513): `Papers.arxiv_2307_09806.exists_closedLoop_tracking_without_pe`.
- Section 5.3 (`\label{Swansea}`, lines 664–737):
  `Papers.arxiv_2307_09806.cantilever_exists_adaptiveInput`.
- Proof Part 2 (`\label{systemopenloop2}`–`\label{ztilde52}`, lines 475–506):
  `Papers.arxiv_2307_09806.exists_nonvanishing_mismatch_part2_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set Topology
open scoped Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2307_09806

/-! ### 1. Shared 1D Euclidean and Scalar Closed-Loop Helpers -/

section Helpers

private noncomputable def eUnit : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(1 : ℝ)]

private lemma norm_eUnit : ‖eUnit‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [eUnit]

private lemma norm_smul_eUnit (c : ℝ) : ‖c • eUnit‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, norm_eUnit, mul_one]

private lemma smul_eUnit_ne_zero {c : ℝ} (hc : c ≠ 0) : c • eUnit ≠ 0 := by
  refine smul_ne_zero hc ?_
  intro h
  have hnorm : ‖eUnit‖ = 0 := by rw [h, norm_zero]
  rw [norm_eUnit] at hnorm
  norm_num at hnorm

private lemma satVec_smul_eUnit (ε c : ℝ) :
    satVec ε (c • eUnit) = satScalar ε c • eUnit := by
  ext i
  fin_cases i
  simp [satVec_apply, eUnit]

private lemma norm_stateVec_zero_eq (x : ℕ → ℝ → EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    ‖stateVec 0 x t‖ = ‖x 0 t‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_stateVec, Fin.sum_univ_one]
  rfl

private lemma posDef_one_fin {m : ℕ} : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef := by
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * (1 : Matrix (Fin m) (Fin m) ℝ) i j * xj) = ∑ i : Fin m, (x i) ^ 2 := by
    simp [Finsupp.sum_fintype, sq, Matrix.one_apply]
  rw [hsum]
  have hne : ∃ i : Fin m, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (Finsupp.ext h)
  obtain ⟨i, hi⟩ := hne
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_iff.mpr hi⟩

private lemma hurwitz_singleton_one :
    ∀ z : ℂ, Polynomial.aeval z (Polynomial.monicFromCoeffs (![1] : Fin 1 → ℝ)) = 0 → z.re < 0 :=
  fun z hz ↦ by
    rw [Polynomial.monicFromCoeffs_def, Fin.sum_univ_one, pow_one, Fin.val_zero, pow_zero,
      mul_one] at hz
    simp only [Matrix.cons_val_zero, map_add, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, one_smul] at hz
    have hz_eq : z = -1 := eq_neg_of_add_eq_zero_left hz
    rw [hz_eq]
    norm_num

private lemma isClosedLoop_zero_scalar {γ : ℝ} (hγ : 0 < γ)
    (σf : ℝ → EuclideanSpace ℝ (Fin 1)) (xr x : ℕ → ℝ → EuclideanSpace ℝ (Fin 1)) (φ : ℝ → ℝ)
    (x_sc xr_sc σ_sc η_sc z_sc : ℝ → ℝ)
    (hx_eq : ∀ t : ℝ, x 0 t = x_sc t • eUnit)
    (hxr_eq : ∀ t : ℝ, xr 0 t = xr_sc t • eUnit)
    (hσ_eq : ∀ t : ℝ, σf t = σ_sc t • eUnit)
    (hxr0 : xr 0 0 = 0)
    (hη_def : ∀ t : ℝ, η_sc t = -(φ t * (x_sc t - xr_sc t) + satScalar 1 (x_sc t - xr_sc t)))
    (hint_eq : ∀ t ≥ (0 : ℝ),
      x_sc t - ∫ τ in (0 : ℝ)..t, (σ_sc τ + η_sc τ) = z_sc t)
    (hx_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt x_sc (σ_sc t + (-z_sc t + η_sc t)) (Ici 0) t)
    (hφ_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt φ (γ * (x_sc t - xr_sc t) ^ 2) (Ici 0) t) :
    let F : EuclideanSpace ℝ (Fin 1 × Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      Function.const (EuclideanSpace ℝ (Fin 1 × Fin 1)) 0
    let θ : EuclideanSpace ℝ (Fin 1) := 0
    let lam : Fin 0 → ℝ := Fin.elim0
    let θhat : ℝ → EuclideanSpace ℝ (Fin 1) := Function.const ℝ 0
    IsClosedLoop 0 F θ σf xr lam 1 1 1 γ 1 x θhat φ ∧
      (∀ t : ℝ, slidingOutput lam x xr t = (x_sc t - xr_sc t) • eUnit) ∧
      (∀ t : ℝ, adaptiveFeedback F xr lam 1 1 x θhat φ t = η_sc t • eUnit) ∧
      (∀ t ≥ (0 : ℝ), adaptiveAux 0 F σf xr lam 1 1 x θhat φ t = z_sc t • eUnit) ∧
      (∀ t ≥ (0 : ℝ),
        adaptiveControl 0 F σf xr lam 1 1 1 x θhat φ t = (-z_sc t + η_sc t) • eUnit) := by
  intro F θ lam θhat
  have hy_eq : ∀ t : ℝ, slidingOutput lam x xr t = (x_sc t - xr_sc t) • eUnit := fun t ↦ by
    rw [slidingOutput_eq, Fin.sum_univ_zero, add_zero, trackingError_def, hx_eq t, hxr_eq t,
      sub_smul]
  have hg_eq : ∀ t : ℝ, adaptiveGain F (stateVec 0 x) (stateVec 0 xr) θhat 1 t = 1 := fun t ↦ by
    rw [adaptiveGain_def]
    simp [F, θhat]
  have hη_eq : ∀ t : ℝ, adaptiveFeedback F xr lam 1 1 x θhat φ t = η_sc t • eUnit := fun t ↦ by
    rw [adaptiveFeedback_def, Fin.sum_univ_zero, neg_zero, zero_sub, hy_eq t, hg_eq t, one_smul,
      satVec_smul_eUnit, hη_def t, smul_smul, sub_eq_add_neg]
    simp_rw [← neg_smul]
    rw [← add_smul]
    congr 1
    ring
  have hz_eq : ∀ t ≥ (0 : ℝ),
      adaptiveAux 0 F σf xr lam 1 1 x θhat φ t = z_sc t • eUnit := fun t ht ↦ by
    rw [adaptiveAux_def, hx_eq t]
    have hcongr : ∫ τ in (0 : ℝ)..t,
        (WithLp.toLp 2 (F (stateVec 0 x τ) *ᵥ (θhat τ).ofLp) + σf τ +
          adaptiveFeedback F xr lam 1 1 x θhat φ τ) =
        ∫ τ in (0 : ℝ)..t, (σ_sc τ + η_sc τ) • eUnit := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have hzero : WithLp.toLp 2 (F (stateVec 0 x τ) *ᵥ (θhat τ).ofLp) = 0 := by
        simp [F, θhat]
      rw [hzero, zero_add, hσ_eq τ, hη_eq τ, add_smul]
    rw [hcongr, intervalIntegral.integral_smul_const, ← sub_smul, hint_eq t ht]
  have hu_eq : ∀ t ≥ (0 : ℝ),
      adaptiveControl 0 F σf xr lam 1 1 1 x θhat φ t = (-z_sc t + η_sc t) • eUnit := fun t ht ↦ by
    rw [adaptiveControl_def, hz_eq t ht, hxr0, sub_zero, hη_eq t, smul_smul, ← add_smul]
    congr 1
    ring
  have hcl : IsClosedLoop 0 F θ σf xr lam 1 1 1 γ 1 x θhat φ := by
    rw [isClosedLoop_iff]
    refine ⟨one_pos, one_pos, one_pos, hγ, posDef_one_fin, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [Polynomial.monicFromCoeffs_def, Fin.sum_univ_zero, pow_zero, add_zero, map_one] at hz
      exact absurd hz one_ne_zero
    · intro j hj
      exact absurd hj (Nat.not_lt_zero j)
    · intro t ht
      have hx_fun : x 0 = fun u ↦ x_sc u • eUnit := funext hx_eq
      rw [hx_fun]
      refine ((hx_deriv t ht).smul_const eUnit).congr_deriv ?_
      have hzero : WithLp.toLp 2 (F (stateVec 0 x t) *ᵥ θ.ofLp) = 0 := by simp [F, θ]
      rw [hzero, zero_add, hσ_eq t, hu_eq t ht, add_smul]
    · intro t ht
      have hzero : WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
          ((F (stateVec 0 x t))ᵀ *ᵥ (adaptiveAux 0 F σf xr lam 1 1 x θhat φ t - xr 0 0).ofLp)) =
          0 := by
        simp [F]
      rw [hzero]
      exact hasDerivWithinAt_const t (Ici 0) (0 : EuclideanSpace ℝ (Fin 1))
    · intro t ht
      rw [hy_eq t, norm_smul_eUnit, sq_abs]
      exact hφ_deriv t ht
  exact ⟨hcl, hy_eq, hη_eq, hz_eq, hu_eq⟩

end Helpers

/-! ### 2. Remark 2 Non-PE Tracking Witness -/

section NonPEWitness

private lemma nonpe_cosh_add_sinh (t : ℝ) : Real.cosh t + Real.sinh t = Real.exp t := by
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

private lemma nonpe_one_div_cosh_le_one (t : ℝ) :
    0 < 1 / Real.cosh t ∧ 1 / Real.cosh t ≤ 1 := by
  have h1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
  have hpos : 0 < Real.cosh t := zero_lt_one.trans_le h1
  exact ⟨div_pos one_pos hpos, (div_le_one hpos).mpr h1⟩

private noncomputable def nonpeXSc (t : ℝ) : ℝ :=
  Real.exp (-t) * (1 + t + Real.log (Real.cosh t))

private noncomputable def nonpeX1Sc (t : ℝ) : ℝ :=
  -nonpeXSc t + 1 / Real.cosh t

private noncomputable def nonpePhi (t : ℝ) : ℝ :=
  Real.sinh t / Real.cosh t - 1 / 2

private lemma nonpe_x_sc_deriv (t : ℝ) : HasDerivAt nonpeXSc (nonpeX1Sc t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hcosh_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 + s + Real.log (Real.cosh s))
      (1 + Real.sinh t / Real.cosh t) t :=
    ((hasDerivAt_id t).const_add 1).add (HasDerivAt.log (Real.hasDerivAt_cosh t) hcosh_ne)
  refine (h1.mul h2).congr_deriv ?_
  have hexp_mul : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hcomb : Real.exp (-t) * (1 + Real.sinh t / Real.cosh t) = 1 / Real.cosh t := by
    calc Real.exp (-t) * (1 + Real.sinh t / Real.cosh t)
      _ = Real.exp (-t) * ((Real.cosh t + Real.sinh t) / Real.cosh t) := by
          congr 1; field_simp [hcosh_ne]
      _ = Real.exp (-t) * (Real.exp t / Real.cosh t) := by rw [nonpe_cosh_add_sinh]
      _ = (Real.exp (-t) * Real.exp t) / Real.cosh t := by ring
      _ = 1 / Real.cosh t := by rw [hexp_mul]
  dsimp only [nonpeX1Sc, nonpeXSc]
  linarith

private lemma nonpe_x1_sc_deriv (t : ℝ) :
    HasDerivAt nonpeX1Sc (-nonpeX1Sc t - Real.sinh t / (Real.cosh t) ^ 2) t := by
  have hcosh_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hdiv : HasDerivAt (fun s : ℝ ↦ 1 / Real.cosh s)
      (-Real.sinh t / (Real.cosh t) ^ 2) t :=
    ((hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_cosh t) hcosh_ne).congr_deriv (by ring)
  refine ((nonpe_x_sc_deriv t).neg.add hdiv).congr_deriv ?_
  ring

private lemma nonpe_phi_deriv (t : ℝ) : HasDerivAt nonpePhi (1 / (Real.cosh t) ^ 2) t := by
  have hcosh_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hd := ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hcosh_ne).sub_const
    (1 / 2 : ℝ)
  refine hd.congr_deriv ?_
  have hsq := Real.cosh_sq_sub_sinh_sq t
  field_simp [hcosh_ne]
  nlinarith

private lemma nonpe_not_pe
    {F : EuclideanSpace ℝ (Fin 2 × Fin 1) → Matrix (Fin 1) (Fin 2) ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin 1)}
    (hx : ∀ j ≤ 1, ContinuousOn (x j) (Ici 0))
    (hFθ_zero : ∀ ξ, WithLp.toLp 2 (F ξ *ᵥ θ.ofLp) = 0) (hθ_norm : ‖θ‖ ^ 2 = 1)
    (hFc : Continuous F) :
    ¬ ∃ s > (0 : ℝ), ∃ μ > (0 : ℝ), ∃ T₀ ≥ (0 : ℝ), ∀ t ≥ T₀,
      ∀ v : EuclideanSpace ℝ (Fin 2),
        μ * ‖v‖ ^ 2 ≤ ⟪v, WithLp.toLp 2 (peGramian 1 F x s t *ᵥ v.ofLp)⟫ := by
  rintro ⟨s, hs, μ, hμ, T₀, hT₀, hpe⟩
  have hpe_v := hpe T₀ le_rfl θ
  rw [peGramian_quadraticForm_eq hFc hx hT₀ (by linarith) θ] at hpe_v
  have hint_zero : ∫ τ in T₀..(T₀ + s),
      ‖WithLp.toLp 2 (F (stateVec 1 x τ) *ᵥ θ.ofLp)‖ ^ 2 = 0 := by
    simp_rw [hFθ_zero, norm_zero, zero_pow two_ne_zero]
    exact intervalIntegral.integral_zero
  rw [hint_zero, hθ_norm, mul_one] at hpe_v
  linarith

/-- **Non-PE tracking witness**: explicit closed-form `1 / Real.cosh t` witness with
`d = 1, p = 1, m = 2`, constant regressor `F _ = [[1, 0]]`, true parameter `θ = [0, 1]ᵀ`,
`σ = 0`, `xr = 0`, `θhat ≡ 0`, and `φ t = sinh t / cosh t - 1 / 2`, showing that closed-loop
tracking and noninvasiveness hold even though persistent excitation fails and `θhat` does not
converge to `θ`. -/
theorem exists_closedLoop_tracking_without_pe :
    ∃ (x : ℕ → ℝ → EuclideanSpace ℝ (Fin 1))
      (θhat : ℝ → EuclideanSpace ℝ (Fin 2)) (φ : ℝ → ℝ),
      IsClosedLoop 1 (fun (_ : EuclideanSpace ℝ (Fin 2 × Fin 1)) ↦
          Matrix.of fun _ j ↦ ![(1 : ℝ), 0] j)
        (WithLp.toLp 2 ![(0 : ℝ), 1]) (fun _ ↦ 0) (fun _ _ ↦ 0) ![1] 1 (1 / 2) 1 1 1
        x θhat φ ∧
      x 0 0 ≠ 0 ∧
      Tendsto (fun t ↦ stateVec 1 x t - stateVec 1 (fun _ _ ↦ 0) t) atTop (𝓝 0) ∧
      Tendsto (adaptiveControl 1
          (fun (_ : EuclideanSpace ℝ (Fin 2 × Fin 1)) ↦ Matrix.of fun _ j ↦ ![(1 : ℝ), 0] j)
          (fun _ ↦ 0) (fun _ _ ↦ 0) ![1] 1 (1 / 2) 1 x θhat φ)
        atTop (𝓝 0) ∧
      (¬ ∃ s > (0 : ℝ), ∃ μ > (0 : ℝ), ∃ T₀ ≥ (0 : ℝ), ∀ t ≥ T₀,
        ∀ v : EuclideanSpace ℝ (Fin 2),
          μ * ‖v‖ ^ 2 ≤
            ⟪v, WithLp.toLp 2 (peGramian 1
              (fun (_ : EuclideanSpace ℝ (Fin 2 × Fin 1)) ↦
                Matrix.of fun _ j ↦ ![(1 : ℝ), 0] j)
              x s t *ᵥ v.ofLp)⟫) ∧
      ¬ Tendsto θhat atTop (𝓝 (WithLp.toLp 2 ![(0 : ℝ), 1])) := by
  let F : EuclideanSpace ℝ (Fin 2 × Fin 1) → Matrix (Fin 1) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun _ j ↦ ![(1 : ℝ), 0] j
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  let σ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let xr : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let lam : Fin 1 → ℝ := ![1]
  let x_sc : ℝ → ℝ := nonpeXSc
  let x1_sc : ℝ → ℝ := nonpeX1Sc
  let x : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun j t ↦
    match j with
    | 0 => x_sc t • eUnit
    | 1 => x1_sc t • eUnit
    | _ => 0
  have hx0_eq : ∀ t : ℝ, x 0 t = x_sc t • eUnit := fun _ ↦ rfl
  have hx1_eq : ∀ t : ℝ, x 1 t = x1_sc t • eUnit := fun _ ↦ rfl
  let θhat : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let φ : ℝ → ℝ := nonpePhi
  have hx_sc_deriv : ∀ t : ℝ, HasDerivAt x_sc (x1_sc t) t := nonpe_x_sc_deriv
  have hx1_sc_deriv : ∀ t : ℝ,
      HasDerivAt x1_sc (-x1_sc t - Real.sinh t / (Real.cosh t) ^ 2) t := nonpe_x1_sc_deriv
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (1 / (Real.cosh t) ^ 2) t := nonpe_phi_deriv
  have hy_eq : ∀ t : ℝ, slidingOutput lam x xr t = (1 / Real.cosh t) • eUnit := fun t ↦ by
    rw [slidingOutput_eq, Fin.sum_univ_one]
    simp only [trackingError_def, xr, sub_zero, Fin.val_zero, lam, Matrix.cons_val_zero, one_smul]
    rw [hx1_eq t, hx0_eq t, ← add_smul]
    congr 1
    dsimp [x1_sc, nonpeX1Sc]
    ring
  have hg_eq : ∀ t : ℝ, adaptiveGain F (stateVec 1 x) (stateVec 1 xr) θhat (1 / 2) t = 1 / 2 :=
    fun t ↦ by
      rw [adaptiveGain_def]
      simp [F, θhat]
  have hη_eq : ∀ t : ℝ,
      adaptiveFeedback F xr lam (1 / 2) 1 x θhat φ t =
      (-x1_sc t - Real.sinh t / (Real.cosh t) ^ 2) • eUnit := fun t ↦ by
    have hbd := nonpe_one_div_cosh_le_one t
    have hsat : satScalar 1 (1 / Real.cosh t) = 1 / Real.cosh t := by
      rw [satScalar_eq_div_of_abs_le one_pos, div_one]
      rw [abs_of_pos hbd.1]
      exact hbd.2
    rw [adaptiveFeedback_def, Fin.sum_univ_one, hy_eq t, hg_eq t, satVec_smul_eUnit, hsat]
    simp only [trackingError_def, xr, Fin.val_zero, zero_add, lam, Matrix.cons_val_zero, one_smul,
      smul_smul, sub_eq_add_neg]
    rw [hx1_eq t, neg_zero, add_zero]
    simp_rw [← neg_smul]
    rw [← add_smul, ← add_smul]
    congr 1
    dsimp [φ, nonpePhi]
    ring
  have hz_eq : ∀ t : ℝ, adaptiveAux 1 F σ xr lam (1 / 2) 1 x θhat φ t = 0 := fun t ↦ by
    rw [adaptiveAux_def]
    have hx1_fun : (fun τ ↦ (WithLp.toLp 2 (F (stateVec 1 x τ) *ᵥ (θhat τ).ofLp) + σ τ +
        adaptiveFeedback F xr lam (1 / 2) 1 x θhat φ τ)) =
        fun τ ↦ (-x1_sc τ - Real.sinh τ / (Real.cosh τ) ^ 2) • eUnit := by
      ext τ i
      have hzero : WithLp.toLp 2 (F (stateVec 1 x τ) *ᵥ (θhat τ).ofLp) = 0 := by
        simp [F, θhat]
      rw [hzero, zero_add, show σ τ = 0 from rfl, zero_add, hη_eq τ]
    rw [hx1_fun]
    have hcont : Continuous (fun τ : ℝ ↦ -x1_sc τ - Real.sinh τ / (Real.cosh τ) ^ 2) := by
      have h1 : Continuous x1_sc := continuous_iff_continuousAt.mpr fun s ↦
        (hx1_sc_deriv s).continuousAt
      exact h1.neg.sub (Real.continuous_sinh.div (Real.continuous_cosh.pow 2) fun s ↦
        pow_ne_zero 2 (Real.cosh_pos s).ne')
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hx1_sc_deriv τ) (hcont.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_smul_const, hint]
    have hx1_0 : x1_sc 0 = 0 := by dsimp [x1_sc, nonpeX1Sc, nonpeXSc]; norm_num
    rw [hx1_0, sub_zero]
    change x1_sc t • eUnit - x1_sc t • eUnit = 0
    exact sub_self _
  have hFθ_zero : ∀ ξ, WithLp.toLp 2 (F ξ *ᵥ θ.ofLp) = 0 := fun ξ ↦ by
    ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, F, θ]
  have hcl : IsClosedLoop 1 F θ σ xr lam 1 (1 / 2) 1 1 1 x θhat φ := by
    rw [isClosedLoop_iff]
    refine ⟨one_pos, by norm_num, one_pos, one_pos, posDef_one_fin, hurwitz_singleton_one,
      ?_, ?_, ?_, ?_⟩
    · intro j hj t ht
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      rw [show x 0 = fun s ↦ x_sc s • eUnit from rfl]
      exact (hx_sc_deriv t).hasDerivWithinAt.smul_const eUnit
    · intro t ht
      rw [show x 1 = fun s ↦ x1_sc s • eUnit from rfl]
      refine (hx1_sc_deriv t).hasDerivWithinAt.smul_const eUnit |>.congr_deriv ?_
      rw [hFθ_zero (stateVec 1 x t), zero_add, show σ t = 0 from rfl, zero_add,
        adaptiveControl_def, hz_eq t, show xr 1 0 = 0 from rfl, sub_zero, smul_zero, zero_add,
        hη_eq t]
    · intro t ht
      rw [hz_eq t, show xr 1 0 = 0 from rfl, sub_zero]
      have hzero : WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          ((F (stateVec 1 x t))ᵀ *ᵥ (0 : EuclideanSpace ℝ (Fin 1)).ofLp)) = 0 := by simp [F]
      rw [hzero]
      exact hasDerivWithinAt_const t (Ici 0) (0 : EuclideanSpace ℝ (Fin 2))
    · intro t ht
      refine (hφ_deriv t).hasDerivWithinAt.congr_deriv ?_
      rw [hy_eq t, norm_smul_eUnit, sq_abs, one_mul]
      ring
  have hx00_ne : x 0 0 ≠ 0 := by
    have hval : x_sc 0 = 1 := by dsimp [x_sc, nonpeXSc]; norm_num
    change x_sc 0 • eUnit ≠ 0
    rw [hval]
    exact smul_eUnit_ne_zero one_ne_zero
  have hxr_smooth : IsSmoothRef 1 xr := by
    rw [isSmoothRef_iff]
    exact ⟨fun j hj t ht ↦ hasDerivWithinAt_const t (Ici 0) (0 : EuclideanSpace ℝ (Fin 1)),
      continuousOn_const⟩
  have hxr_nat : IsNaturalResponse 1 F θ σ xr := by
    rw [isNaturalResponse_iff]
    refine ⟨fun j hj t ht ↦ hasDerivWithinAt_const t (Ici 0) (0 : EuclideanSpace ℝ (Fin 1)),
      fun t ht ↦ ?_⟩
    rw [hFθ_zero (stateVec 1 xr t), zero_add, show σ t = 0 from rfl]
    exact hasDerivWithinAt_const t (Ici 0) (0 : EuclideanSpace ℝ (Fin 1))
  obtain ⟨hstate, _, _, hu_lim⟩ :=
    hcl.theoremmain_part1_of_isNaturalResponse (LocallyLipschitz.const _) continuousOn_const
      hxr_nat ⟨0, fun t _ ↦ by
        have hz : stateVec 1 xr t = 0 := by ext ⟨k, i⟩; simp [stateVec_apply, xr]
        rw [hz, norm_zero]⟩
      hxr_smooth (fun _ _ ↦ rfl)
  have hnot_pe : ¬ ∃ s > (0 : ℝ), ∃ μ > (0 : ℝ), ∃ T₀ ≥ (0 : ℝ), ∀ t ≥ T₀,
      ∀ v : EuclideanSpace ℝ (Fin 2),
        μ * ‖v‖ ^ 2 ≤ ⟪v, WithLp.toLp 2 (peGramian 1 F x s t *ᵥ v.ofLp)⟫ :=
    nonpe_not_pe (hcl.continuousOn_all hxr_smooth).1 hFθ_zero (by
      rw [EuclideanSpace.norm_sq_eq]; simp [θ, Fin.sum_univ_two]) continuous_const
  have hnot_lim : ¬ Tendsto θhat atTop (𝓝 θ) := fun hlim ↦ by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = θ :=
      tendsto_nhds_unique (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin 2)))) hlim
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp [θ] at hval
  exact ⟨x, θhat, φ, hcl, hx00_ne, hstate, hu_lim, hnot_pe, hnot_lim⟩

end NonPEWitness

/-! ### 3. Cantilever Input-Gain Extension Witness -/

section CantileverWitness

/-- **Cantilever input-gain realizability and tracking reduction**: for the cantilever beam model
`\eqref{Swansea}` with invertible `2 × 2` input gain matrix
`Papers.arxiv_2307_09806.cantileverInputMatrix`:
1. Every desired adaptive control signal `u'` and excitation `σ` admits a unique full plant input
   `u_full` satisfying `cantileverInputMatrix *ᵥ u_full(t) = σ(t) + u'(t)`;
2. Any closed-loop cantilever trajectory driven by `u_full` with `B u_full = σ + u'` reduces to
   `Papers.arxiv_2307_09806.IsClosedLoop`, tracks any bounded natural response `xstar`, and drives
   both `u'` and the physical control effort `B⁻¹ u'` to `0`. -/
theorem cantilever_exists_adaptiveInput
    (σ : ℝ → EuclideanSpace ℝ (Fin 2)) (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin 2))
    (lam : Fin 1 → ℝ) (k κ ε : ℝ)
    (x : ℕ → ℝ → EuclideanSpace ℝ (Fin 2))
    (θhat : ℝ → EuclideanSpace ℝ (Fin 6)) (φ : ℝ → ℝ) :
    (∃! u_full : ℝ → EuclideanSpace ℝ (Fin 2),
      ∀ t : ℝ, WithLp.toLp 2 (cantileverInputMatrix *ᵥ (u_full t).ofLp) =
        σ t + adaptiveControl 1 cantileverRegressor σ xr lam k κ ε x θhat φ t) ∧
    (∀ {γ : ℝ} {S : Matrix (Fin 6) (Fin 6) ℝ}
      {u_full : ℝ → EuclideanSpace ℝ (Fin 2)}
      {xstar : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)},
      ContinuousOn σ (Ici 0) →
      IsNaturalResponse 1 cantileverRegressor cantileverTheta σ xstar →
      (∃ Bs : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec 1 xstar t‖ ≤ Bs) →
      IsSmoothRef 1 xr →
      (∀ t ≥ (0 : ℝ), stateVec 1 xr t = stateVec 1 xstar t) →
      0 < k → 0 < κ → 0 < ε → 0 < γ → S.PosDef →
      (∀ z : ℂ, Polynomial.aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0) →
      (∀ j < (1 : ℕ), ∀ t ≥ (0 : ℝ), HasDerivWithinAt (x j) (x (j + 1) t) (Ici 0) t) →
      (∀ t ≥ (0 : ℝ),
        HasDerivWithinAt (x 1)
          (WithLp.toLp 2 (cantileverRegressor (stateVec 1 x t) *ᵥ cantileverTheta.ofLp) +
            WithLp.toLp 2 (cantileverInputMatrix *ᵥ (u_full t).ofLp)) (Ici 0) t) →
      (∀ t ≥ (0 : ℝ),
        HasDerivWithinAt θhat
          (WithLp.toLp 2 (S *ᵥ ((cantileverRegressor (stateVec 1 x t))ᵀ *ᵥ
            (adaptiveAux 1 cantileverRegressor σ xr lam κ ε x θhat φ t -
              xr 1 0).ofLp))) (Ici 0) t) →
      (∀ t ≥ (0 : ℝ),
        HasDerivWithinAt φ (γ * ‖slidingOutput lam x xr t‖ ^ 2) (Ici 0) t) →
      (∀ t ≥ (0 : ℝ),
        WithLp.toLp 2 (cantileverInputMatrix *ᵥ (u_full t).ofLp) =
          σ t + adaptiveControl 1 cantileverRegressor σ xr lam k κ ε x θhat φ t) →
      IsClosedLoop 1 cantileverRegressor cantileverTheta σ xr lam k κ ε γ S x θhat φ ∧
        Tendsto (fun t ↦ stateVec 1 x t - stateVec 1 xstar t) atTop (𝓝 0) ∧
        Tendsto (adaptiveControl 1 cantileverRegressor σ xr lam k κ ε x θhat φ) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ WithLp.toLp 2 (cantileverInputMatrix⁻¹ *ᵥ
          (adaptiveControl 1 cantileverRegressor σ xr lam k κ ε x θhat φ t).ofLp))
          atTop (𝓝 0)) := by
  refine ⟨(exists_adaptiveInput_of_isUnit_inputGain cantileverInputMatrix_isUnit
    cantileverRegressor σ xr lam k κ ε x θhat φ).1, ?_⟩
  intro γ S u_full xstar hσ hxstar hxstar_bd hxr href_eq hk hκ hε hγ hS hlam hx_lt hxd hth hph
    hu_full
  obtain ⟨hcl, _, hlim_ctrl, _⟩ := isClosedLoop_of_inputGain cantileverInputMatrix_isUnit
    hk hκ hε hγ hS hlam hx_lt hxd hth hph hu_full
  obtain ⟨hstate, _, _, hu_lim⟩ :=
    hcl.theoremmain_part1_of_isNaturalResponse locallyLipschitz_cantileverRegressor hσ
      hxstar hxstar_bd hxr href_eq
  exact ⟨hcl, hstate, hu_lim, hlim_ctrl hu_lim⟩

end CantileverWitness

/-! ### 4. Persistent Nonvanishing-Mismatch Witness -/

section PartTwoWitness

private lemma rpow_eight_neg_third : (8 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 2 := by
  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
    ← Real.rpow_mul (by norm_num), Nat.cast_ofNat]
  rw [show (3 : ℝ) * -(1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  norm_num

private lemma rpow_eight_neg_four_thirds : (8 : ℝ) ^ (-(4 / 3 : ℝ)) = 1 / 16 := by
  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
    ← Real.rpow_mul (by norm_num), Nat.cast_ofNat]
  rw [show (3 : ℝ) * -(4 / 3 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
    Real.rpow_natCast]
  norm_num

private lemma hasDerivAt_add_eight_rpow (p t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ ↦ (s + 8) ^ p) (p * (t + 8) ^ (p - 1)) t := by
  have hne : t + 8 ≠ 0 := by linarith
  have hd : HasDerivAt (fun s : ℝ ↦ s + 8) 1 t := (hasDerivAt_id t).add_const 8
  refine (hd.rpow_const (Or.inl hne)).congr_deriv ?_
  ring

private lemma part2_rpow_neg_third_bd {t : ℝ} (ht : 0 ≤ t) :
    0 < (t + 8) ^ (-(1 / 3 : ℝ)) ∧ (t + 8) ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 := by
  have hpos : 0 < t + 8 := by linarith
  refine ⟨Real.rpow_pos_of_pos hpos _, ?_⟩
  have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 8)
    (by linarith : 8 ≤ t + 8) (by norm_num : -(1 / 3 : ℝ) ≤ 0)
  linarith [rpow_eight_neg_third]

private lemma part2_rpow_neg_four_thirds_bd {t : ℝ} (ht : 0 ≤ t) :
    0 < (t + 8) ^ (-(4 / 3 : ℝ)) ∧ (t + 8) ^ (-(4 / 3 : ℝ)) ≤ 1 / 16 := by
  have hpos : 0 < t + 8 := by linarith
  refine ⟨Real.rpow_pos_of_pos hpos _, ?_⟩
  have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 8)
    (by linarith : 8 ≤ t + 8) (by norm_num : -(4 / 3 : ℝ) ≤ 0)
  linarith [rpow_eight_neg_four_thirds]

private noncomputable def part2XSc (t : ℝ) : ℝ := -((t + 8) ^ (-(1 / 3 : ℝ)))

private noncomputable def part2Phi (t : ℝ) : ℝ := (t + 8) ^ (1 / 3 : ℝ)

private noncomputable def part2SigmaSc (t : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (t + 8) ^ (-(4 / 3 : ℝ)) - (1 / 2 : ℝ) * Real.exp (-t) - 1 -
    (t + 8) ^ (-(1 / 3 : ℝ))

private noncomputable def part2EtaSc (t : ℝ) : ℝ :=
  -(part2Phi t * part2XSc t + satScalar 1 (part2XSc t))

private lemma part2_eta_eq {t : ℝ} (ht : 0 ≤ t) :
    part2EtaSc t = 1 + (t + 8) ^ (-(1 / 3 : ℝ)) := by
  have hpos : 0 < t + 8 := by linarith
  have hbd := part2_rpow_neg_third_bd ht
  have habs : |part2XSc t| ≤ 1 := by
    dsimp [part2XSc]
    rw [abs_neg, abs_of_pos hbd.1]
    linarith
  have hsat : satScalar 1 (part2XSc t) = part2XSc t := by
    rw [satScalar_eq_div_of_abs_le one_pos habs, div_one]
  have hmul : part2Phi t * part2XSc t = -1 := by
    dsimp [part2Phi, part2XSc]
    rw [mul_neg, ← Real.rpow_add hpos]
    norm_num
  dsimp [part2EtaSc]
  rw [hsat, hmul]
  dsimp [part2XSc]
  ring

private lemma part2_int_eq {t : ℝ} (ht : 0 ≤ t) :
    part2XSc t - ∫ τ in (0 : ℝ)..t, (part2SigmaSc τ + part2EtaSc τ) =
      -(1 / 2 : ℝ) * Real.exp (-t) := by
  let G : ℝ → ℝ := fun τ ↦ -((τ + 8) ^ (-(1 / 3 : ℝ))) + (1 / 2 : ℝ) * Real.exp (-τ)
  have hG_deriv : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt G (part2SigmaSc τ + part2EtaSc τ) τ :=
    fun τ hτ ↦ by
      rw [uIcc_of_le ht] at hτ
      have hτ0 : 0 ≤ τ := hτ.1
      have hr := hasDerivAt_add_eight_rpow (-(1 / 3 : ℝ)) τ hτ0
      have he : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-s))
          (-(1 / 2 : ℝ) * Real.exp (-τ)) τ :=
        (((hasDerivAt_neg τ).exp).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      refine (hr.neg.add he).congr_deriv ?_
      rw [part2_eta_eq hτ0]
      have hexp : -(1 / 3 : ℝ) - 1 = -(4 / 3 : ℝ) := by norm_num
      dsimp [part2SigmaSc]
      rw [hexp]
      ring
  have hcont_int : ContinuousOn (fun τ ↦ part2SigmaSc τ + part2EtaSc τ) (Icc 0 t) := by
    have hcongr : EqOn (fun τ ↦ part2SigmaSc τ + part2EtaSc τ)
        (fun τ ↦ (1 / 3 : ℝ) * (τ + 8) ^ (-(4 / 3 : ℝ)) - (1 / 2 : ℝ) * Real.exp (-τ))
        (Icc 0 t) := fun τ hτ ↦ by
      dsimp only; rw [part2_eta_eq hτ.1]; dsimp [part2SigmaSc]; ring
    refine ContinuousOn.congr ?_ hcongr
    have hc1 : ContinuousOn (fun τ : ℝ ↦ (1 / 3 : ℝ) * (τ + 8) ^ (-(4 / 3 : ℝ))) (Icc 0 t) :=
      continuousOn_const.mul (ContinuousOn.rpow_const
        (continuous_id.add continuous_const).continuousOn fun _ hτ ↦ Or.inl (by linarith [hτ.1]))
    have hc2 : ContinuousOn (fun τ : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-τ)) (Icc 0 t) :=
      continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn
    exact hc1.sub hc2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    (hcont_int.intervalIntegrable_of_Icc ht)
  have hG0 : G 0 = 0 := by
    dsimp [G]; rw [zero_add, neg_zero, Real.exp_zero, rpow_eight_neg_third]; norm_num
  rw [hftc, hG0, sub_zero]
  dsimp [G, part2XSc]
  ring

/-- **Persistent nonvanishing-mismatch witness**: there exist a locally Lipschitz regressor `F`,
continuous bounded excitation `σ`, bounded `C¹` reference `xr`, and closed-loop trajectory
`(x, θhat, φ)` with bounded mismatch `refMismatch` satisfying `1 / 2 < ‖refMismatch ... t‖` for all
`t ≥ 0` such that the closed-loop state stays bounded and the windowed control-mismatch residual
`∫_t^{t+s} (u' - Δ)` tends to `0`, while `adaptiveControl` remains genuinely invasive
(`¬ Tendsto (adaptiveControl ...) atTop (𝓝 0)`). -/
theorem exists_nonvanishing_mismatch_part2_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 1 × Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (θ : EuclideanSpace ℝ (Fin 1)) (σ : ℝ → EuclideanSpace ℝ (Fin 1))
      (xr x : ℕ → ℝ → EuclideanSpace ℝ (Fin 1)) (lam : Fin 0 → ℝ)
      (θhat : ℝ → EuclideanSpace ℝ (Fin 1)) (φ : ℝ → ℝ),
      LocallyLipschitz F ∧
      ContinuousOn σ (Ici 0) ∧
      (∃ Bσ : ℝ, ∀ t ≥ (0 : ℝ), ‖σ t‖ ≤ Bσ) ∧
      IsSmoothRef 0 xr ∧
      (∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec 0 xr t‖ ≤ Br) ∧
      (∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch 0 F θ σ xr t‖ ≤ BΔ) ∧
      (∀ t ≥ (0 : ℝ), 1 / 2 < ‖refMismatch 0 F θ σ xr t‖) ∧
      IsClosedLoop 0 F θ σ xr lam 1 1 1 (1 / 3) 1 x θhat φ ∧
      (∃ Bξ : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec 0 x t‖ ≤ Bξ) ∧
      (∀ s > (0 : ℝ),
        Tendsto (fun t ↦ ∫ τ in t..(t + s),
          (adaptiveControl 0 F σ xr lam 1 1 1 x θhat φ τ - refMismatch 0 F θ σ xr τ))
          atTop (𝓝 0)) ∧
      ¬ Tendsto (adaptiveControl 0 F σ xr lam 1 1 1 x θhat φ) atTop (𝓝 0) := by
  let F : EuclideanSpace ℝ (Fin 1 × Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    Function.const (EuclideanSpace ℝ (Fin 1 × Fin 1)) 0
  let θ : EuclideanSpace ℝ (Fin 1) := 0
  let lam : Fin 0 → ℝ := Fin.elim0
  let θhat : ℝ → EuclideanSpace ℝ (Fin 1) := Function.const ℝ 0
  let x_sc : ℝ → ℝ := part2XSc
  let xr_sc : ℝ → ℝ := fun _ ↦ 0
  let φ : ℝ → ℝ := part2Phi
  let σ_sc : ℝ → ℝ := part2SigmaSc
  let z_sc : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.exp (-t)
  let η_sc : ℝ → ℝ := fun t ↦ -(φ t * (x_sc t - xr_sc t) + satScalar 1 (x_sc t - xr_sc t))
  let σ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ σ_sc t • eUnit
  let xr : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let x : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun j t ↦
    match j with
    | 0 => x_sc t • eUnit
    | _ => 0
  have hη_eq : ∀ t ≥ (0 : ℝ), η_sc t = 1 + (t + 8) ^ (-(1 / 3 : ℝ)) := fun t ht ↦ by
    have heq : η_sc t = part2EtaSc t := by simp [η_sc, part2EtaSc, φ, x_sc, xr_sc]
    rw [heq, part2_eta_eq ht]
  have hint_eq : ∀ t ≥ (0 : ℝ),
      x_sc t - ∫ τ in (0 : ℝ)..t, (σ_sc τ + η_sc τ) = z_sc t := fun t ht ↦ by
    have hcongr : ∫ τ in (0 : ℝ)..t, (σ_sc τ + η_sc τ) =
        ∫ τ in (0 : ℝ)..t, (part2SigmaSc τ + part2EtaSc τ) :=
      intervalIntegral.integral_congr fun τ _ ↦ by
        simp [σ_sc, η_sc, part2EtaSc, φ, x_sc, xr_sc]
    rw [hcongr]
    exact part2_int_eq ht
  have hx_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt x_sc (σ_sc t + (-z_sc t + η_sc t)) (Ici 0) t := fun t ht ↦ by
    refine (hasDerivAt_add_eight_rpow (-(1 / 3 : ℝ)) t ht).neg.hasDerivWithinAt.congr_deriv ?_
    rw [hη_eq t ht, show -(1 / 3 : ℝ) - 1 = -(4 / 3 : ℝ) by norm_num]
    dsimp [σ_sc, part2SigmaSc, z_sc]
    ring
  have hφ_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt φ ((1 / 3 : ℝ) * (x_sc t - xr_sc t) ^ 2) (Ici 0) t := fun t ht ↦ by
    have hpos : 0 < t + 8 := by linarith
    refine (hasDerivAt_add_eight_rpow (1 / 3 : ℝ) t ht).hasDerivWithinAt.congr_deriv ?_
    have hsq : (x_sc t - xr_sc t) ^ 2 = (t + 8) ^ ((1 / 3 : ℝ) - 1) := by
      dsimp [x_sc, part2XSc, xr_sc]
      rw [sub_zero, neg_sq, ← Real.rpow_natCast ((t + 8) ^ (-(1 / 3 : ℝ))) 2,
        ← Real.rpow_mul hpos.le]
      norm_num
    rw [hsq]
  have hcl_pack := isClosedLoop_zero_scalar (by norm_num : (0 : ℝ) < 1 / 3) σ xr x φ
    x_sc xr_sc σ_sc η_sc z_sc (fun _ ↦ rfl) (fun _ ↦ by simp [xr, xr_sc])
    (fun _ ↦ rfl) rfl (fun _ ↦ rfl) hint_eq hx_deriv hφ_deriv
  have hσ_bd : ∀ t ≥ (0 : ℝ), 1 / 2 < |σ_sc t| ∧ |σ_sc t| ≤ 2 := fun t ht ↦ by
    have h1 := part2_rpow_neg_third_bd ht
    have h2 := part2_rpow_neg_four_thirds_bd ht
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hupper : σ_sc t ≤ -47 / 48 := by dsimp [σ_sc, part2SigmaSc]; linarith
    have hlower : -2 ≤ σ_sc t := by dsimp [σ_sc, part2SigmaSc]; linarith
    rw [abs_of_neg (by linarith)]
    constructor <;> linarith
  have hσ_cont : ContinuousOn σ (Ici 0) := by
    have hc1 : ContinuousOn (fun t : ℝ ↦ (1 / 3 : ℝ) * (t + 8) ^ (-(4 / 3 : ℝ))) (Ici 0) :=
      continuousOn_const.mul (ContinuousOn.rpow_const
        (continuous_id.add continuous_const).continuousOn
        fun _ (ht : 0 ≤ _) ↦ Or.inl (by linarith))
    have hc2 : ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-t)) (Ici 0) :=
      continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn
    have hc3 : ContinuousOn (fun t : ℝ ↦ (t + 8) ^ (-(1 / 3 : ℝ))) (Ici 0) :=
      ContinuousOn.rpow_const (continuous_id.add continuous_const).continuousOn
        fun _ (ht : 0 ≤ _) ↦ Or.inl (by linarith)
    have hsc_cont : ContinuousOn σ_sc (Ici 0) := ((hc1.sub hc2).sub continuousOn_const).sub hc3
    exact hsc_cont.smul continuousOn_const
  have hσ_unif : ∃ Bσ : ℝ, ∀ t ≥ (0 : ℝ), ‖σ t‖ ≤ Bσ := ⟨2, fun t ht ↦ by
    change ‖σ_sc t • eUnit‖ ≤ 2
    rw [norm_smul_eUnit]
    exact (hσ_bd t ht).2⟩
  have hxr_smooth : IsSmoothRef 0 xr := by
    rw [isSmoothRef_iff]
    refine ⟨fun j hj t _ ↦ ?_, continuousOn_const⟩
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    exact hasDerivWithinAt_const t (Ici 0) (0 : EuclideanSpace ℝ (Fin 1))
  have hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec 0 xr t‖ ≤ Br :=
    ⟨0, fun t _ ↦ by simp [norm_stateVec_zero_eq, xr]⟩
  have hΔ_eq : ∀ t : ℝ, refMismatch 0 F θ σ xr t = -(σ_sc t) • eUnit := fun t ↦ by
    have hzero : WithLp.toLp 2 (F (stateVec 0 xr t) *ᵥ θ.ofLp) = 0 := by simp [F, θ]
    have hxr1 : xr 1 t = 0 := rfl
    have hσt : σ t = σ_sc t • eUnit := rfl
    rw [refMismatch_def, hzero, hxr1, hσt, zero_add, zero_sub, neg_smul]
  have hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch 0 F θ σ xr t‖ ≤ BΔ := ⟨2, fun t ht ↦ by
    rw [hΔ_eq t, norm_smul_eUnit, abs_neg]
    exact (hσ_bd t ht).2⟩
  have hΔ_lb : ∀ t ≥ (0 : ℝ), 1 / 2 < ‖refMismatch 0 F θ σ xr t‖ := fun t ht ↦ by
    rw [hΔ_eq t, norm_smul_eUnit, abs_neg]
    exact (hσ_bd t ht).1
  obtain ⟨hstate_bd, hint_diff, _, _, _, _, _⟩ :=
    hcl_pack.1.theoremmain_part2 (LocallyLipschitz.const 0) hσ_cont hxr_smooth hxr_bd hΔ_bd
  have hu_lim_one :
      Tendsto (adaptiveControl 0 F σ xr lam 1 1 1 x θhat φ) atTop (𝓝 eUnit) := by
    have hev : ∀ᶠ t in atTop,
        adaptiveControl 0 F σ xr lam 1 1 1 x θhat φ t =
        ((1 / 2 : ℝ) * Real.exp (-t) + 1 + (t + 8) ^ (-(1 / 3 : ℝ))) • eUnit := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [hcl_pack.2.2.2.2 t ht, hη_eq t ht]
      congr 1
      dsimp [z_sc]
      ring
    have hexp_lim : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-t)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (1 / 2 : ℝ))
    have hrpow_lim : Tendsto (fun t : ℝ ↦ (t + 8) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        (tendsto_atTop_add_const_right atTop 8 tendsto_id)
    have hsc_lim :
        Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-t) + 1 + (t + 8) ^ (-(1 / 3 : ℝ)))
          atTop (𝓝 1) := by
      simpa only [zero_add, add_zero] using (hexp_lim.add tendsto_const_nhds).add hrpow_lim
    have hvec_lim :
        Tendsto (fun t : ℝ ↦
          ((1 / 2 : ℝ) * Real.exp (-t) + 1 + (t + 8) ^ (-(1 / 3 : ℝ))) • eUnit)
          atTop (𝓝 eUnit) := by
      simpa only [one_smul] using hsc_lim.smul_const eUnit
    exact hvec_lim.congr' (hev.mono fun _ h ↦ h.symm)
  have hu_not_zero : ¬ Tendsto (adaptiveControl 0 F σ xr lam 1 1 1 x θhat φ) atTop (𝓝 0) :=
    fun hlim0 ↦ smul_eUnit_ne_zero one_ne_zero (by
      simpa only [one_smul] using tendsto_nhds_unique hu_lim_one hlim0)
  exact ⟨F, θ, σ, xr, x, lam, θhat, φ, LocallyLipschitz.const 0, hσ_cont, hσ_unif,
    hxr_smooth, hxr_bd, hΔ_bd, hΔ_lb, hcl_pack.1, hstate_bd, hint_diff, hu_not_zero⟩

end PartTwoWitness


end Papers.arxiv_2307_09806
