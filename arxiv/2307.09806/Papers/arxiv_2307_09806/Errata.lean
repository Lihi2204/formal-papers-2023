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

public import Papers.arxiv_2307_09806.Controller

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Formalization Notes Counterexamples for Rezaee–Renson (arXiv:2307.09806)

This module formalizes explicit closed-form counterexamples under standard Lean axioms
for three literal claims in `docsiamonline.tex`:

1. **Invalid pointwise Hurwitz ISS bound (`\eqref{ineq2}`, lines 424–429)**:
   `Papers.arxiv_2307_09806.not_uniform_error_bound_of_hurwitz` shows that for the Hurwitz-stable
   polynomial
   `\mathrm{pol}([1], 1) = s + 1`, no vanishing function `h(t, e(0))` and constant `\ell_2` can
   satisfy `\|\xi(t) - \xi^r(t)\| \le h(t, e(0)) + \ell_2 \|y(t)\|` uniformly over all smooth
   error trajectories `e` (the valid ISS bound depends on the past history / supremum of `\|y\|`,
   not just its pointwise value at `t`).
2. **Asymptotic tracking of non-natural references with persistently nonvanishing mismatch
   (Theorem `\ref{theoremmain}` Part 2 / lines 506, 567, 752)**:
   `Papers.arxiv_2307_09806.exists_closedLoop_tracking_nonnatural_nonvanishing` constructs an
   explicit scalar
   (`d = 0, p = 1, m = 1`) closed-loop trajectory with bounded continuous `\sigma`, smooth bounded
   reference `x_r \equiv 0`, and uniformly bounded mismatch satisfying `1/2 < \|\Delta(t)\|` for
   all `t \ge 0` (so `x_r` is not a natural response), where `\xi(t) - \xi^r(t) \to 0` anyway via
   divergent adaptive gain `\phi(t) = (t + 8)^{1/3}`.
3. **Noninvasive tracking at an error-system equilibrium for a non-natural reference
   (Theorem `\ref{theoremmain}` Part 2 and lines 309, 502, 506, 567, 752)**:
   `Papers.arxiv_2307_09806.exists_closedLoop_noninvasive_nonnatural` constructs a smooth
   compactly-supported scalar
   (`d = 0, p = 1, m = 1`, `F = 0`, `\sigma = 0`) closed-loop trajectory with bounded smooth
   reference `x_r` and bounded mismatch `\Delta` nonzero at `t = 1/2` (so `x_r` is not a natural
   response), where `y(t) = 0`, `e(t) = 0`, `\tilde{z}(t) = 0`, and `u'(t) = 0` identically for
   all `t \ge 1`.

## Main declarations

* `Papers.arxiv_2307_09806.not_uniform_error_bound_of_hurwitz`
* `Papers.arxiv_2307_09806.exists_closedLoop_tracking_nonnatural_nonvanishing`
* `Papers.arxiv_2307_09806.exists_closedLoop_noninvasive_nonnatural`

## Source correspondence

- Specification file: `docsiamonline.tex`.
- Eq. `\eqref{ineq2}` (lines 424–429):
  `Papers.arxiv_2307_09806.not_uniform_error_bound_of_hurwitz`.
- Theorem `\ref{theoremmain}` Part 2, Eq. `\eqref{ztilde52}`, and Sections 4–6 claims
  (lines 309, 476–506, 567, 752):
  `Papers.arxiv_2307_09806.exists_closedLoop_tracking_nonnatural_nonvanishing`,
  `Papers.arxiv_2307_09806.exists_closedLoop_noninvasive_nonnatural`.

## Formalization Notes

All three declarations in this module are compiling counterexamples under standard Lean axioms
for the source claims listed above.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set Topology
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

open ODE

namespace Papers.arxiv_2307_09806

/-! ### 1. Shared 1D Euclidean Helpers -/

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

private lemma norm_stateVec_zero_sub_eq (x xr : ℕ → ℝ → EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    ‖stateVec 0 x t - stateVec 0 xr t‖ = ‖x 0 t - xr 0 t‖ := by
  rw [stateVec_sub, norm_stateVec_zero_eq]

private lemma refMismatch_eq_zero_of_isNaturalResponse {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    (hxr : IsSmoothRef d xr) (hnat : IsNaturalResponse d F θ σ xr)
    {t : ℝ} (ht : 0 ≤ t) :
    refMismatch d F θ σ xr t = 0 := by
  have h1 : HasDerivWithinAt (xr d) (xr (d + 1) t) (Ici 0) t :=
    ((isSmoothRef_iff).mp hxr).1 d le_rfl t ht
  have h2 : HasDerivWithinAt (xr d)
      (WithLp.toLp 2 (F (stateVec d xr t) *ᵥ θ.ofLp) + σ t) (Ici 0) t :=
    ((isNaturalResponse_iff).mp hnat).2 t ht
  have heq := (uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv _ h1 h2
  rw [refMismatch_def, heq, sub_self]

private lemma one_posDef_finOne : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (Finsupp.ext fun i ↦ by fin_cases i; exact h0)
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * (1 : Matrix (Fin 1) (Fin 1) ℝ) i j * xj) = (x 0) ^ 2 := by
    simp [Finsupp.sum_fintype, sq]
  rw [hsum]
  exact sq_pos_of_ne_zero hx0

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
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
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
    refine ⟨one_pos, one_pos, one_pos, hγ, one_posDef_finOne, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [Polynomial.monicFromCoeffs_def, Fin.sum_univ_zero, pow_zero, add_zero, map_one] at hz
      exact absurd hz one_ne_zero
    · intro j hj
      exact absurd hj (Nat.not_lt_zero j)
    · intro t ht
      have hx_fun : x 0 = fun u ↦ x_sc u • eUnit := funext hx_eq
      rw [hx_fun]
      have hderiv := (hx_deriv t ht).smul_const eUnit
      refine hderiv.congr_deriv ?_
      have hzero : WithLp.toLp 2 (F (stateVec 0 x t) *ᵥ θ.ofLp) = 0 := by
        simp [F, θ]
      rw [hzero, zero_add, hσ_eq t, hu_eq t ht, add_smul]
    · intro t ht
      have hzero : WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
          ((F (stateVec 0 x t))ᵀ *ᵥ (adaptiveAux 0 F σf xr lam 1 1 x θhat φ t - xr 0 0).ofLp)) =
          0 := by
        simp [F]
      rw [hzero]
      exact hasDerivWithinAt_const t (Ici 0) (0 : EuclideanSpace ℝ (Fin 1))
    · intro t ht
      have hnorm_sq : ‖slidingOutput lam x xr t‖ ^ 2 = (x_sc t - xr_sc t) ^ 2 := by
        rw [hy_eq t, norm_smul_eUnit, sq_abs]
      rw [hnorm_sq]
      exact hφ_deriv t ht
  exact ⟨hcl, hy_eq, hη_eq, hz_eq, hu_eq⟩

end Helpers

/-! ### 2. Refutation of Eq. `\eqref{ineq2}` -/

section Ineq2Erratum

/-- For the Hurwitz-stable polynomial `X + 1` (`lam = ![1]`), there is no vanishing function
`h : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ` (with `h t 0 → 0`) and constant `ℓ₂ : ℝ` satisfying the
pointwise bound `‖stateVec 1 e t‖ ≤ h t (e 0 0) + ℓ₂ * ‖companionOutput lam e t‖` uniformly over
smooth error signals `e`. -/
theorem not_uniform_error_bound_of_hurwitz :
    ∃ lam : Fin 1 → ℝ,
      (∀ z : ℂ, aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0) ∧
      ¬ ∃ (h : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (ℓ₂ : ℝ),
        Tendsto (fun t ↦ h t 0) atTop (𝓝 0) ∧
        ∀ e : ℕ → ℝ → EuclideanSpace ℝ (Fin 1),
          (∀ t : ℝ, HasDerivAt (e 0) (e 1 t) t) →
          (∀ t : ℝ, HasDerivAt (e 1) (e 2 t) t) →
          Continuous (e 2) →
          ∀ t ≥ (0 : ℝ),
            ‖stateVec 1 e t‖ ≤
              h t (e 0 0) + ℓ₂ * ‖companionOutput lam (fun k : Fin 2 ↦ e k.1) t‖ := by
  refine ⟨![1], ?_, ?_⟩
  · intro z hz
    rw [Polynomial.monicFromCoeffs_def, Fin.sum_univ_one, pow_one, Fin.val_zero, pow_zero,
      mul_one] at hz
    simp only [Matrix.cons_val_zero, map_add, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, one_smul] at hz
    have hz_eq : z = -1 := eq_neg_of_add_eq_zero_left hz
    rw [hz_eq]
    norm_num
  · rintro ⟨h, ℓ₂, hlim, hbd⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
    obtain ⟨tstar, htstar_ge1, h_lt⟩ : ∃ tstar ≥ (1 : ℝ), h tstar 0 < 1 / 2 := by
      refine ⟨max N 1, le_max_right N 1, ?_⟩
      have hdist : dist (h (max N 1) 0) 0 < 1 / 2 := hN (max N 1) (le_max_left N 1)
      rw [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans_lt hdist
    have htstar_pos : 0 < tstar := lt_of_lt_of_le one_pos htstar_ge1
    have htstar_ne : tstar ≠ 0 := htstar_pos.ne'
    let a : ℝ := (tstar + 2) / tstar
    let b : ℝ := (tstar + 1) / tstar ^ 2
    let f : ℝ → ℝ := fun t ↦ a * t - b * t ^ 2
    let f' : ℝ → ℝ := fun t ↦ a - 2 * b * t
    let f'' : ℝ → ℝ := fun t ↦ -2 * b
    let e : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun j t ↦
      if j = 0 then f t • eUnit else if j = 1 then f' t • eUnit else f'' t • eUnit
    have he0_eq : e 0 = fun t ↦ f t • eUnit := rfl
    have he1_eq : e 1 = fun t ↦ f' t • eUnit := funext fun t ↦ by simp [e]
    have he2_eq : e 2 = fun t ↦ f'' t • eUnit := funext fun t ↦ by simp [e]
    have he0 : ∀ t : ℝ, HasDerivAt (e 0) (e 1 t) t := fun t ↦ by
      have hf : HasDerivAt f (f' t) t := by
        have hd := ((hasDerivAt_id t).const_mul a).sub ((hasDerivAt_pow 2 t).const_mul b)
        refine hd.congr_deriv ?_
        dsimp [f']
        ring
      rw [he0_eq, he1_eq]
      exact hf.smul_const eUnit
    have he1 : ∀ t : ℝ, HasDerivAt (e 1) (e 2 t) t := fun t ↦ by
      have hf' : HasDerivAt f' (f'' t) t := by
        have hd := (hasDerivAt_const t a).sub ((hasDerivAt_id t).const_mul (2 * b))
        refine hd.congr_deriv ?_
        dsimp [f'']
        ring
      rw [he1_eq, he2_eq]
      exact hf'.smul_const eUnit
    have he2 : Continuous (e 2) := by
      rw [he2_eq]
      dsimp only [f'']
      exact continuous_const
    have he0_zero : e 0 0 = 0 := by
      rw [he0_eq]
      simp [f]
    have hf_tstar : f tstar = 1 := by
      dsimp [f, a, b]
      field_simp [htstar_ne]
      ring
    have hf'_tstar : f' tstar = -1 := by
      dsimp [f', a, b]
      field_simp [htstar_ne]
      ring
    have hy_tstar : companionOutput (![1] : Fin 1 → ℝ) (fun k : Fin 2 ↦ e k.1) tstar = 0 := by
      rw [companionOutput_def, Fin.sum_univ_one]
      change e 1 tstar + (1 : ℝ) • e 0 tstar = 0
      rw [he1_eq, he0_eq]
      dsimp only
      rw [hf_tstar, hf'_tstar, one_smul, one_smul, neg_one_smul, neg_add_cancel]
    have hnorm_ge : 1 ≤ ‖stateVec 1 e tstar‖ := by
      have h1 : ‖e 0 tstar‖ ≤ ‖stateVec 1 e tstar‖ := norm_le_stateVec e tstar (Nat.zero_le 1)
      have h2 : ‖e 0 tstar‖ = 1 := by
        rw [he0_eq]
        dsimp only
        rw [hf_tstar, one_smul, norm_eUnit]
      linarith
    have hbound := hbd e he0 he1 he2 tstar htstar_pos.le
    rw [he0_zero, hy_tstar, norm_zero, mul_zero, add_zero] at hbound
    linarith

end Ineq2Erratum

/-! ### 3. Refutation of Necessity of Natural Reference Under Persistent Mismatch -/

section TrackingNonNaturalErratum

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

/-- There exist a locally Lipschitz regressor `F`, continuous bounded excitation `\sigma`, bounded
smooth reference `x_r`, and closed-loop trajectory `(x, \hat{\theta}, \phi)` such that
`refMismatch` is bounded yet persistently bounded below by `1 / 2` (so `x_r` is not a natural
response to `\sigma`), while `stateVec 0 x t - stateVec 0 x_r t → 0` as `t → ∞`. -/
theorem exists_closedLoop_tracking_nonnatural_nonvanishing :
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
      ¬ IsNaturalResponse 0 F θ σ xr ∧
      IsClosedLoop 0 F θ σ xr lam 1 1 1 (1 / 3) 1 x θhat φ ∧
      Tendsto (fun t ↦ stateVec 0 x t - stateVec 0 xr t) atTop (𝓝 0) := by
  let F : EuclideanSpace ℝ (Fin 1 × Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    Function.const (EuclideanSpace ℝ (Fin 1 × Fin 1)) 0
  let θ : EuclideanSpace ℝ (Fin 1) := 0
  let lam : Fin 0 → ℝ := Fin.elim0
  let θhat : ℝ → EuclideanSpace ℝ (Fin 1) := Function.const ℝ 0
  let x_sc : ℝ → ℝ := fun t ↦ -((t + 8) ^ (-(1 / 3 : ℝ)))
  let xr_sc : ℝ → ℝ := fun t ↦ 0
  let φ : ℝ → ℝ := fun t ↦ (t + 8) ^ (1 / 3 : ℝ)
  let σ_sc : ℝ → ℝ := fun t ↦
    (1 / 3 : ℝ) * (t + 8) ^ (-(4 / 3 : ℝ)) - (1 / 2 : ℝ) * Real.exp (-t) - 1 -
      (t + 8) ^ (-(1 / 3 : ℝ))
  let z_sc : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.exp (-t)
  let η_sc : ℝ → ℝ := fun t ↦ -(φ t * (x_sc t - xr_sc t) + satScalar 1 (x_sc t - xr_sc t))
  let σ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ σ_sc t • eUnit
  let xr : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun j t ↦ 0
  let x : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun j t ↦
    match j with
    | 0 => x_sc t • eUnit
    | _ => 0
  have hrpow_neg_third_bd : ∀ t ≥ (0 : ℝ),
      0 < (t + 8) ^ (-(1 / 3 : ℝ)) ∧ (t + 8) ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 := fun t ht ↦ by
    have hpos : 0 < t + 8 := by linarith
    refine ⟨Real.rpow_pos_of_pos hpos _, ?_⟩
    have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 8)
      (by linarith : 8 ≤ t + 8) (by norm_num : -(1 / 3 : ℝ) ≤ 0)
    linarith [rpow_eight_neg_third]
  have hrpow_neg_four_thirds_bd : ∀ t ≥ (0 : ℝ),
      0 < (t + 8) ^ (-(4 / 3 : ℝ)) ∧ (t + 8) ^ (-(4 / 3 : ℝ)) ≤ 1 / 16 := fun t ht ↦ by
    have hpos : 0 < t + 8 := by linarith
    refine ⟨Real.rpow_pos_of_pos hpos _, ?_⟩
    have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 8)
      (by linarith : 8 ≤ t + 8) (by norm_num : -(4 / 3 : ℝ) ≤ 0)
    linarith [rpow_eight_neg_four_thirds]
  have hη_eq : ∀ t ≥ (0 : ℝ), η_sc t = 1 + (t + 8) ^ (-(1 / 3 : ℝ)) := fun t ht ↦ by
    have hpos : 0 < t + 8 := by linarith
    have hbd := hrpow_neg_third_bd t ht
    have habs : |x_sc t - xr_sc t| ≤ 1 := by
      dsimp [x_sc, xr_sc]
      rw [sub_zero, abs_neg, abs_of_pos hbd.1]
      linarith
    have hsat : satScalar 1 (x_sc t - xr_sc t) = x_sc t - xr_sc t := by
      rw [satScalar_eq_div_of_abs_le one_pos habs, div_one]
    have hmul : φ t * (x_sc t - xr_sc t) = -1 := by
      dsimp [φ, x_sc, xr_sc]
      rw [sub_zero, mul_neg, ← Real.rpow_add hpos]
      norm_num
    dsimp [η_sc]
    rw [hsat, hmul]
    dsimp [x_sc, xr_sc]
    ring
  have hint_eq : ∀ t ≥ (0 : ℝ),
      x_sc t - ∫ τ in (0 : ℝ)..t, (σ_sc τ + η_sc τ) = z_sc t := fun t ht ↦ by
    let G : ℝ → ℝ := fun τ ↦ -((τ + 8) ^ (-(1 / 3 : ℝ))) + (1 / 2 : ℝ) * Real.exp (-τ)
    have hG_deriv : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt G (σ_sc τ + η_sc τ) τ := fun τ hτ ↦ by
      rw [uIcc_of_le ht] at hτ
      have hτ0 : 0 ≤ τ := hτ.1
      have hr := hasDerivAt_add_eight_rpow (-(1 / 3 : ℝ)) τ hτ0
      have he : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-s))
          (-(1 / 2 : ℝ) * Real.exp (-τ)) τ := by
        have h1 := ((hasDerivAt_neg τ).exp).const_mul (1 / 2 : ℝ)
        refine h1.congr_deriv ?_
        ring
      refine (hr.neg.add he).congr_deriv ?_
      rw [hη_eq τ hτ0]
      have hexp : -(1 / 3 : ℝ) - 1 = -(4 / 3 : ℝ) := by norm_num
      dsimp [σ_sc]
      rw [hexp]
      ring
    have hcont_int : ContinuousOn (fun τ ↦ σ_sc τ + η_sc τ) (Icc 0 t) := by
      have hcongr : EqOn (fun τ ↦ σ_sc τ + η_sc τ)
          (fun τ ↦ (1 / 3 : ℝ) * (τ + 8) ^ (-(4 / 3 : ℝ)) - (1 / 2 : ℝ) * Real.exp (-τ))
          (Icc 0 t) := fun τ hτ ↦ by
        dsimp only
        rw [hη_eq τ hτ.1]
        dsimp [σ_sc]
        ring
      refine ContinuousOn.congr ?_ hcongr
      have hc1 : ContinuousOn (fun τ : ℝ ↦ (1 / 3 : ℝ) * (τ + 8) ^ (-(4 / 3 : ℝ))) (Icc 0 t) := by
        refine continuousOn_const.mul (ContinuousOn.rpow_const
          (continuous_id.add continuous_const).continuousOn fun τ hτ ↦ Or.inl ?_)
        linarith [hτ.1]
      have hc2 : ContinuousOn (fun τ : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-τ)) (Icc 0 t) :=
        continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn
      exact hc1.sub hc2
    have hi : IntervalIntegrable (fun τ ↦ σ_sc τ + η_sc τ) volume 0 t :=
      hcont_int.intervalIntegrable_of_Icc ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hi
    have hG0 : G 0 = 0 := by
      dsimp [G]
      rw [zero_add, neg_zero, Real.exp_zero, rpow_eight_neg_third]
      norm_num
    rw [hftc, hG0, sub_zero]
    dsimp [G, x_sc, z_sc]
    ring
  have hx_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt x_sc (σ_sc t + (-z_sc t + η_sc t)) (Ici 0) t := fun t ht ↦ by
    have hr := hasDerivAt_add_eight_rpow (-(1 / 3 : ℝ)) t ht
    refine hr.neg.hasDerivWithinAt.congr_deriv ?_
    rw [hη_eq t ht]
    have hexp : -(1 / 3 : ℝ) - 1 = -(4 / 3 : ℝ) := by norm_num
    dsimp [σ_sc, z_sc]
    rw [hexp]
    ring
  have hφ_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt φ ((1 / 3 : ℝ) * (x_sc t - xr_sc t) ^ 2) (Ici 0) t := fun t ht ↦ by
    have hpos : 0 < t + 8 := by linarith
    have hr : HasDerivAt φ ((1 / 3 : ℝ) * (t + 8) ^ ((1 / 3 : ℝ) - 1)) t :=
      hasDerivAt_add_eight_rpow (1 / 3 : ℝ) t ht
    refine hr.hasDerivWithinAt.congr_deriv ?_
    have hsq : (x_sc t - xr_sc t) ^ 2 = (t + 8) ^ ((1 / 3 : ℝ) - 1) := by
      dsimp [x_sc, xr_sc]
      rw [sub_zero, neg_sq, ← Real.rpow_natCast ((t + 8) ^ (-(1 / 3 : ℝ))) 2,
        ← Real.rpow_mul hpos.le]
      norm_num
    rw [hsq]
  have hcl_pack := isClosedLoop_zero_scalar (by norm_num : (0 : ℝ) < 1 / 3) σ xr x φ
    x_sc xr_sc σ_sc η_sc z_sc (fun t ↦ rfl) (fun t ↦ by simp [xr, xr_sc])
    (fun t ↦ rfl) rfl (fun t ↦ rfl) hint_eq hx_deriv hφ_deriv
  have hσ_bd : ∀ t ≥ (0 : ℝ), 1 / 2 < |σ_sc t| ∧ |σ_sc t| ≤ 2 := fun t ht ↦ by
    have h1 := hrpow_neg_third_bd t ht
    have h2 := hrpow_neg_four_thirds_bd t ht
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hupper : σ_sc t ≤ -47 / 48 := by
      dsimp [σ_sc]
      linarith
    have hlower : -2 ≤ σ_sc t := by
      dsimp [σ_sc]
      linarith
    rw [abs_of_neg (by linarith)]
    constructor <;> linarith
  have hσ_cont : ContinuousOn σ (Ici 0) := by
    have hc1 : ContinuousOn (fun t : ℝ ↦ (1 / 3 : ℝ) * (t + 8) ^ (-(4 / 3 : ℝ))) (Ici 0) :=
      continuousOn_const.mul (ContinuousOn.rpow_const
        (continuous_id.add continuous_const).continuousOn
        fun t (ht : 0 ≤ t) ↦ Or.inl (by linarith))
    have hc2 : ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-t)) (Ici 0) :=
      continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn
    have hc3 : ContinuousOn (fun t : ℝ ↦ (t + 8) ^ (-(1 / 3 : ℝ))) (Ici 0) :=
      ContinuousOn.rpow_const (continuous_id.add continuous_const).continuousOn
        fun t (ht : 0 ≤ t) ↦ Or.inl (by linarith)
    have hsc_cont : ContinuousOn σ_sc (Ici 0) :=
      (((hc1.sub hc2).sub continuousOn_const).sub hc3)
    exact hsc_cont.smul continuousOn_const
  have hxr_smooth : IsSmoothRef 0 xr := by
    rw [isSmoothRef_iff]
    refine ⟨fun j hj t ht ↦ ?_, continuousOn_const⟩
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    exact hasDerivWithinAt_const t (Ici 0) (0 : EuclideanSpace ℝ (Fin 1))
  have hΔ_eq : ∀ t : ℝ, refMismatch 0 F θ σ xr t = -(σ_sc t) • eUnit := fun t ↦ by
    have hzero : WithLp.toLp 2 (F (stateVec 0 xr t) *ᵥ θ.ofLp) = 0 := by simp [F, θ]
    have hxr1 : xr 1 t = 0 := rfl
    have hσt : σ t = σ_sc t • eUnit := rfl
    rw [refMismatch_def, hzero, hxr1, hσt, zero_add, zero_sub, neg_smul]
  have hΔ_bd : ∀ t ≥ (0 : ℝ), ‖refMismatch 0 F θ σ xr t‖ ≤ 2 := fun t ht ↦ by
    rw [hΔ_eq t, norm_smul_eUnit, abs_neg]
    exact (hσ_bd t ht).2
  have hΔ_lb : ∀ t ≥ (0 : ℝ), 1 / 2 < ‖refMismatch 0 F θ σ xr t‖ := fun t ht ↦ by
    rw [hΔ_eq t, norm_smul_eUnit, abs_neg]
    exact (hσ_bd t ht).1
  have hnot_nat : ¬ IsNaturalResponse 0 F θ σ xr := fun hnat ↦ by
    have h0 := refMismatch_eq_zero_of_isNaturalResponse hxr_smooth hnat le_rfl
    have hgt := hΔ_lb 0 le_rfl
    rw [h0, norm_zero] at hgt
    norm_num at hgt
  have hlim_state : Tendsto (fun t ↦ stateVec 0 x t - stateVec 0 xr t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : (fun t ↦ ‖stateVec 0 x t - stateVec 0 xr t‖) =
        fun t ↦ |(t + 8) ^ (-(1 / 3 : ℝ))| := by
      ext t
      rw [norm_stateVec_zero_sub_eq]
      simp only [x, xr, sub_zero, x_sc, norm_smul_eUnit, abs_neg]
    rw [hnorm_eq]
    have hadd : Tendsto (fun t : ℝ ↦ t + 8) atTop atTop :=
      tendsto_atTop_add_const_right atTop 8 tendsto_id
    have hrpow : Tendsto (fun t : ℝ ↦ (t + 8) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hadd
    simpa only [abs_zero] using hrpow.abs
  refine ⟨F, θ, σ, xr, x, lam, θhat, φ, LocallyLipschitz.const 0, hσ_cont, ?_, hxr_smooth,
    ⟨0, fun t ht ↦ by simp [norm_stateVec_zero_eq, xr]⟩, ⟨2, hΔ_bd⟩, hΔ_lb, hnot_nat,
    hcl_pack.1, hlim_state⟩
  refine ⟨2, fun t ht ↦ ?_⟩
  change ‖σ_sc t • eUnit‖ ≤ 2
  rw [norm_smul_eUnit]
  exact (hσ_bd t ht).2

end TrackingNonNaturalErratum

/-! ### 4. Refutation of Necessity of Natural Reference for Noninvasiveness -/

section NoninvasiveNonNaturalErratum

/-- There exist a locally Lipschitz regressor `F`, continuous bounded (in fact zero) excitation
`\sigma`, bounded smooth reference `x_r`, and closed-loop trajectory `(x, \hat{\theta}, \phi)`
with bounded mismatch `refMismatch` nonzero at `t = 1 / 2` (so `x_r` is not a natural response),
such that both tracking error `stateVec 0 x t - stateVec 0 x_r t` and control input
`adaptiveControl 0 F \sigma x_r lam 1 1 1 x \hat{\theta} \phi t` vanish identically for all
`t \ge 1` (and hence tend to `0` as `t \to \infty`). -/
theorem exists_closedLoop_noninvasive_nonnatural :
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
      (∃ t ≥ (0 : ℝ), refMismatch 0 F θ σ xr t ≠ 0) ∧
      ¬ IsNaturalResponse 0 F θ σ xr ∧
      IsClosedLoop 0 F θ σ xr lam 1 1 1 1 1 x θhat φ ∧
      Tendsto (fun t ↦ stateVec 0 x t - stateVec 0 xr t) atTop (𝓝 0) ∧
      Tendsto (adaptiveControl 0 F σ xr lam 1 1 1 x θhat φ) atTop (𝓝 0) ∧
      (∀ t ≥ (1 : ℝ),
        stateVec 0 x t - stateVec 0 xr t = 0 ∧
          adaptiveControl 0 F σ xr lam 1 1 1 x θhat φ t = 0) := by
  let F : EuclideanSpace ℝ (Fin 1 × Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    Function.const (EuclideanSpace ℝ (Fin 1 × Fin 1)) 0
  let θ : EuclideanSpace ℝ (Fin 1) := 0
  let σ : ℝ → EuclideanSpace ℝ (Fin 1) := Function.const ℝ 0
  let lam : Fin 0 → ℝ := Fin.elim0
  let θhat : ℝ → EuclideanSpace ℝ (Fin 1) := Function.const ℝ 0
  let y_sc' : ℝ → ℝ := fun t ↦
    if t ≤ 0 then 0 else if t ≤ 1 then 2 * t * (1 - t) * (1 - 2 * t) else 0
  let y_sc : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, y_sc' τ
  let φ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, (y_sc τ) ^ 2
  let η_sc : ℝ → ℝ := fun t ↦ -(φ t * y_sc t + satScalar 1 (y_sc t))
  let x_sc : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, η_sc τ
  let xr_sc : ℝ → ℝ := fun t ↦ x_sc t - y_sc t
  let x : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun j t ↦
    match j with
    | 0 => x_sc t • eUnit
    | _ => 0
  let xr : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun j t ↦
    match j with
    | 0 => xr_sc t • eUnit
    | 1 => (η_sc t - y_sc' t) • eUnit
    | _ => 0
  have hy'_cont : Continuous y_sc' := by
    have hp : ContinuousOn (fun t : ℝ ↦ 2 * t * (1 - t) * (1 - 2 * t)) {x | x ≤ 1} :=
      ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)).mul
        (continuous_const.sub (continuous_const.mul continuous_id)) |>.continuousOn
    have hinner : Continuous (fun t : ℝ ↦
        if t ≤ 1 then 2 * t * (1 - t) * (1 - 2 * t) else 0) := by
      refine continuous_if_le continuous_id continuous_const hp continuousOn_const
        fun t ht ↦ ?_
      rw [ht]
      norm_num
    refine continuous_if_le continuous_id continuous_const continuousOn_const hinner.continuousOn
      fun t ht ↦ ?_
    rw [ht]
    simp
  have hy_deriv : ∀ t : ℝ, HasDerivAt y_sc (y_sc' t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hy'_cont.intervalIntegrable 0 t)
      (hy'_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hy'_cont.continuousAt
  have hy_cont : Continuous y_sc := continuous_iff_continuousAt.mpr fun t ↦
    (hy_deriv t).continuousAt
  have hy_eq_Icc : ∀ t ∈ Icc (0 : ℝ) 1, y_sc t = (t * (1 - t)) ^ 2 := fun t ht ↦ by
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun s : ℝ ↦ (s * (1 - s)) ^ 2) (y_sc' τ) τ := fun τ hτ ↦ by
      rw [uIcc_of_le ht.1] at hτ
      have hτ0 : 0 ≤ τ := hτ.1
      have hτ1 : τ ≤ 1 := hτ.2.trans ht.2
      have h1 : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 - 2 * τ) τ := by
        have hp := (hasDerivAt_id τ).mul ((hasDerivAt_const τ 1).sub (hasDerivAt_id τ))
        refine hp.congr_deriv ?_
        simp only [Pi.sub_apply, id_eq]
        ring
      have h2 : HasDerivAt (fun s : ℝ ↦ (s * (1 - s)) ^ 2)
          (2 * τ * (1 - τ) * (1 - 2 * τ)) τ := by
        have hmul : HasDerivAt (fun s : ℝ ↦ (s * (1 - s)) * (s * (1 - s)))
            ((1 - 2 * τ) * (τ * (1 - τ)) + (τ * (1 - τ)) * (1 - 2 * τ)) τ := h1.mul h1
        refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ sq _)).congr_deriv ?_
        ring
      refine h2.congr_deriv ?_
      dsimp [y_sc']
      rcases eq_or_lt_of_le hτ0 with rfl | hpos
      · simp
      · rw [ite_eq_right (not_le.mpr hpos), ite_eq_left hτ1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hy'_cont.intervalIntegrable 0 t)
    simpa [y_sc] using hftc
  have hy_ge1 : ∀ t ≥ (1 : ℝ), y_sc t = 0 := fun t ht ↦ by
    have h1 : y_sc 1 = 0 := by
      rw [hy_eq_Icc 1 (right_mem_Icc.mpr zero_le_one)]
      norm_num
    have hsplit : y_sc t = y_sc 1 + ∫ τ in (1 : ℝ)..t, y_sc' τ := by
      dsimp [y_sc]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hy'_cont.intervalIntegrable 0 1) (hy'_cont.intervalIntegrable 1 t)).symm
    have hint0 : ∫ τ in (1 : ℝ)..t, y_sc' τ = 0 := by
      have h0 : ∫ τ in (1 : ℝ)..t, (0 : ℝ) = 0 := intervalIntegral.integral_zero
      refine (intervalIntegral.integral_congr fun τ hτ ↦ ?_).trans h0
      rw [uIcc_of_le ht] at hτ
      dsimp [y_sc']
      rcases eq_or_lt_of_le hτ.1 with rfl | hgt
      · simp
      · rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt)]
    rw [hsplit, h1, hint0, add_zero]
  have hy_half : y_sc (1 / 2) = 1 / 16 := by
    rw [hy_eq_Icc (1 / 2) ⟨by norm_num, by norm_num⟩]
    norm_num
  have hy_bd : ∀ t ≥ (0 : ℝ), 0 ≤ y_sc t ∧ y_sc t ≤ 1 / 16 := fun t ht ↦ by
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [hy_eq_Icc t ⟨ht, ht1⟩]
      refine ⟨sq_nonneg _, ?_⟩
      have hq : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have hnn : 0 ≤ t * (1 - t) := mul_nonneg ht (sub_nonneg.mpr ht1)
      nlinarith
    · rw [hy_ge1 t ht1.le]
      norm_num
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ((y_sc t) ^ 2) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right ((hy_cont.pow 2).intervalIntegrable 0 t)
      ((hy_cont.pow 2).stronglyMeasurableAtFilter volume (𝓝 t)) (hy_cont.pow 2).continuousAt
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦
    (hφ_deriv t).continuousAt
  have hφ_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ φ t := fun t ht ↦
    intervalIntegral.integral_nonneg ht fun τ hτ ↦ sq_nonneg _
  have hη_cont : Continuous η_sc := by
    have hsat_cont : Continuous (fun t ↦ satScalar 1 (y_sc t)) :=
      (continuous_satScalar 1).comp hy_cont
    exact ((hφ_cont.mul hy_cont).add hsat_cont).neg
  have hη_ge1 : ∀ t ≥ (1 : ℝ), η_sc t = 0 := fun t ht ↦ by
    dsimp [η_sc]
    rw [hy_ge1 t ht, mul_zero, zero_add, satScalar_zero, neg_zero]
  have hη_half : η_sc (1 / 2) ≤ -(1 / 16) := by
    have hsat : satScalar 1 (y_sc (1 / 2)) = 1 / 16 := by
      rw [hy_half, satScalar_eq_div_of_abs_le one_pos (by norm_num), div_one]
    have hφnn : 0 ≤ φ (1 / 2) := hφ_nonneg (1 / 2) (by norm_num)
    dsimp [η_sc]
    rw [hsat, hy_half]
    nlinarith
  have hx_deriv : ∀ t : ℝ, HasDerivAt x_sc (η_sc t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hη_cont.intervalIntegrable 0 t)
      (hη_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hη_cont.continuousAt
  have hx_cont : Continuous x_sc := continuous_iff_continuousAt.mpr fun t ↦
    (hx_deriv t).continuousAt
  have hint_eq : ∀ t ≥ (0 : ℝ), x_sc t - ∫ τ in (0 : ℝ)..t, ((0 : ℝ) + η_sc τ) = 0 :=
    fun t ht ↦ by simp [x_sc]
  have hx_deriv_cl : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt x_sc ((0 : ℝ) + (-(0 : ℝ) + η_sc t)) (Ici 0) t := fun t ht ↦ by
    simpa using (hx_deriv t).hasDerivWithinAt
  have hφ_deriv_cl : ∀ t ≥ (0 : ℝ), HasDerivWithinAt φ (1 * (x_sc t - xr_sc t) ^ 2) (Ici 0) t :=
    fun t ht ↦ by
      have heq : x_sc t - xr_sc t = y_sc t := by dsimp [xr_sc]; ring
      rw [heq, one_mul]
      exact (hφ_deriv t).hasDerivWithinAt
  have hxr0 : xr 0 0 = 0 := by
    have hx0 : x_sc 0 = 0 := by simp [x_sc]
    have hy0 : y_sc 0 = 0 := by simp [y_sc]
    simp [xr, xr_sc, hx0, hy0]
  have hcl_pack := isClosedLoop_zero_scalar one_pos σ xr x φ x_sc xr_sc (Function.const ℝ 0)
    η_sc (Function.const ℝ 0) (fun t ↦ rfl) (fun t ↦ rfl) (fun t ↦ by simp [σ]) hxr0
    (fun t ↦ by
      have heq : x_sc t - xr_sc t = y_sc t := by dsimp [xr_sc]; ring
      rw [heq])
    hint_eq hx_deriv_cl hφ_deriv_cl
  have hxr_smooth : IsSmoothRef 0 xr := by
    rw [isSmoothRef_iff]
    refine ⟨fun j hj t ht ↦ ?_, ?_⟩
    · have hj0 : j = 0 := Nat.le_zero.mp hj
      subst hj0
      have hxr_fun : xr 0 = fun s ↦ xr_sc s • eUnit := rfl
      rw [hxr_fun]
      have hd : HasDerivAt xr_sc (η_sc t - y_sc' t) t := (hx_deriv t).sub (hy_deriv t)
      exact hd.hasDerivWithinAt.smul_const eUnit
    · have hxr1 : xr 1 = fun s ↦ (η_sc s - y_sc' s) • eUnit := rfl
      rw [hxr1]
      exact (hη_cont.sub hy'_cont).continuousOn.smul continuousOn_const
  have hxr_ge1 : ∀ t ≥ (1 : ℝ), xr_sc t = x_sc 1 := fun t ht ↦ by
    have hx_split : x_sc t = x_sc 1 + ∫ τ in (1 : ℝ)..t, η_sc τ := by
      dsimp [x_sc]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hη_cont.intervalIntegrable 0 1) (hη_cont.intervalIntegrable 1 t)).symm
    have hint0 : ∫ τ in (1 : ℝ)..t, η_sc τ = 0 := by
      have h0 : ∫ τ in (1 : ℝ)..t, (0 : ℝ) = 0 := intervalIntegral.integral_zero
      refine (intervalIntegral.integral_congr fun τ hτ ↦ ?_).trans h0
      rw [uIcc_of_le ht] at hτ
      exact hη_ge1 τ hτ.1
    dsimp only [xr_sc]
    rw [hx_split, hint0, add_zero, hy_ge1 t ht, sub_zero]
  have hΔ_eq : ∀ t : ℝ, refMismatch 0 F θ σ xr t = (η_sc t - y_sc' t) • eUnit := fun t ↦ by
    have hzero : WithLp.toLp 2 (F (stateVec 0 xr t) *ᵥ θ.ofLp) = 0 := by simp [F, θ]
    have hσt : σ t = 0 := rfl
    have hxr1 : xr 1 t = (η_sc t - y_sc' t) • eUnit := rfl
    rw [refMismatch_def, hzero, hσt, hxr1, zero_add, sub_zero]
  have hΔ_ge1 : ∀ t ≥ (1 : ℝ), refMismatch 0 F θ σ xr t = 0 := fun t ht ↦ by
    rw [hΔ_eq t, hη_ge1 t ht]
    have hy'0 : y_sc' t = 0 := by
      dsimp [y_sc']
      rcases eq_or_lt_of_le ht with rfl | hgt
      · simp
      · rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt)]
    rw [hy'0, sub_zero, zero_smul]
  have hxr_bd : ∃ Br : ℝ, ∀ t ≥ (0 : ℝ), ‖stateVec 0 xr t‖ ≤ Br := by
    obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hx_cont.sub hy_cont).continuousOn (s := Icc 0 1))
    refine ⟨max B0 |x_sc 1|, fun t ht ↦ ?_⟩
    rw [norm_stateVec_zero_eq]
    change ‖xr_sc t • eUnit‖ ≤ max B0 |x_sc 1|
    rw [norm_smul_eUnit]
    rcases le_or_gt t 1 with ht1 | ht1
    · exact (hB0 t ⟨ht, ht1⟩).trans (le_max_left _ _)
    · rw [hxr_ge1 t ht1.le]
      exact le_max_right _ _
  have hΔ_bd : ∃ BΔ : ℝ, ∀ t ≥ (0 : ℝ), ‖refMismatch 0 F θ σ xr t‖ ≤ BΔ := by
    obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hη_cont.sub hy'_cont).continuousOn (s := Icc 0 1))
    refine ⟨max B1 0, fun t ht ↦ ?_⟩
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [hΔ_eq t, norm_smul_eUnit]
      exact (hB1 t ⟨ht, ht1⟩).trans (le_max_left _ _)
    · rw [hΔ_ge1 t ht1.le, norm_zero]
      exact le_max_right _ _
  have hΔ_half : refMismatch 0 F θ σ xr (1 / 2) ≠ 0 := by
    rw [hΔ_eq (1 / 2)]
    have hy'_half : y_sc' (1 / 2) = 0 := by
      dsimp [y_sc']
      norm_num
    rw [hy'_half, sub_zero]
    exact smul_eUnit_ne_zero (by linarith [hη_half])
  have hnot_nat : ¬ IsNaturalResponse 0 F θ σ xr := fun hnat ↦ by
    have h0 := refMismatch_eq_zero_of_isNaturalResponse hxr_smooth hnat
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact hΔ_half h0
  have heventually_zero : ∀ t ≥ (1 : ℝ),
      stateVec 0 x t - stateVec 0 xr t = 0 ∧
        adaptiveControl 0 F σ xr lam 1 1 1 x θhat φ t = 0 := fun t ht ↦ by
    have hx_sub : x 0 t - xr 0 t = 0 := by
      change x_sc t • eUnit - xr_sc t • eUnit = 0
      rw [← sub_smul, show x_sc t - xr_sc t = y_sc t by dsimp [xr_sc]; ring, hy_ge1 t ht,
        zero_smul]
    have hstate0 : stateVec 0 x t - stateVec 0 xr t = 0 := by
      rw [← norm_eq_zero, norm_stateVec_zero_sub_eq, hx_sub, norm_zero]
    have hu0 : adaptiveControl 0 F σ xr lam 1 1 1 x θhat φ t = 0 := by
      rw [hcl_pack.2.2.2.2 t (by linarith), Function.const_apply, neg_zero, zero_add, hη_ge1 t ht,
        zero_smul]
    exact ⟨hstate0, hu0⟩
  have hlim_state : Tendsto (fun t ↦ stateVec 0 x t - stateVec 0 xr t) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact (heventually_zero t ht).1.symm)
  have hlim_ctrl : Tendsto (adaptiveControl 0 F σ xr lam 1 1 1 x θhat φ) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact (heventually_zero t ht).2.symm)
  exact ⟨F, θ, σ, xr, x, lam, θhat, φ, LocallyLipschitz.const 0, continuousOn_const,
    ⟨0, fun t ht ↦ by simp [σ]⟩, hxr_smooth, hxr_bd, hΔ_bd, ⟨1 / 2, by norm_num, hΔ_half⟩,
    hnot_nat, hcl_pack.1, hlim_state, hlim_ctrl, heventually_zero⟩

end NoninvasiveNonNaturalErratum

end Papers.arxiv_2307_09806
