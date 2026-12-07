module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yang, "Theory of Compression Channels
   for Postselected Quantum Metrology", arXiv:2311.06679 (v3), https://arxiv.org/abs/2311.06679,
   DOI: https://doi.org/10.1103/PhysRevLett.132.250802. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06679.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quantum and Classical Fisher Information Bounds and SLD Identities

Derivative identities, symmetric logarithmic derivative (SLD) equations, single-outcome and total
Fisher information bounds, Table I saturation equivalences, null-POVM asymptotic limits, and
density-matrix derivative commutator identities for pure-state postselected quantum metrology.

## Main declarations

- Derivatives of normalized families, outcome probabilities, and post-measurement states:
  `hasDerivAt_inner_re_zero_of_norm_eq_one`, `hasDerivAt_outcomeProb`, `hasDerivAt_postState`,
  `pureQFI_postState_eq_postStateQFI`, `postStateQFI_eq_sub_sq`.
- Pure-state density-operator identities: `hasDerivAt_pureDensity`, `pureDensity_orthDeriv_eq`,
  `orthProj_eq_div_sq_sub`, `commutator_deriv_pureDensity`, `rankOne_orthDeriv_add`,
  `rankOne_orthDeriv_eq`.
- Finite-dimensional SLD Lyapunov equations: `pureStateSLD_lyapunov`, `pureStateSLD_qfi`,
  `jointStateSA`, `jointStateDerivSA`, `jointSLDSA`, `jointSLDSA_lyapunov`,
  `jointSLDSA_trace_sq`, `jointSLDSA_postState_re_trace_sq`.
- Outcome and summed Fisher bounds: `clOutcomeQFI_eq_orthDeriv`, `jointOutcomeQFI_eq_sub_im_sq`,
  `jointOutcomeQFI_le_outcomeQFI`, `sum_jointOutcomeQFI_le_pureQFI`,
  `outcomeProb_mul_postStateQFI_le_outcomeQFI`, `clOutcomeQFI_le_outcomeQFI`,
  `sum_clOutcomeQFI_le_pureQFI`.
- Saturation conditions (Table I) and trivial-outcome vanishing: `sat_jointOutcomeQFI_iff`,
  `postStateQFI_eq_zero_iff`, `clOutcomeQFI_eq_zero_iff`, `sat_avePostStateQFI_iff`,
  `sat_avePostStateQFI_iff_inner`, `sat_clOutcomeQFI_iff`.
- Null-POVM asymptotic limits and rank-1 postselected QFI vanishing:
  `tendsto_clOutcomeQFI_nullPOVM`, `tendsto_outcomeProb_mul_postStateQFI_nullPOVM`,
  `postStateQFI_eq_zero_of_rankOne`.

## Source correspondence

Formalizes `LCC-main-v3.tex` (`L112-L206`, `L538-L703`,
`L1053-L1103`), using the sharp probability-weighted form for the null-POVM post-measurement
quantum Fisher information limit.

## Formalization notes

See `Papers/arxiv-2311.06679/README.md` (`## Formalization Notes`) for the null-POVM unweighted QFI
discrepancy; the sharp probability-weighted limit `tendsto_outcomeProb_mul_postStateQFI_nullPOVM`
holds unconditionally.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_06679

open Complex InnerProductSpace Filter
open scoped ComplexOrder Topology

section DerivativeIdentities

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma hasDerivAt_inner_self_re {φ : ℝ → H} {φ' : H} {x : ℝ} (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (fun t ↦ (⟪φ t, φ t⟫_ℂ).re) (2 * (⟪φ', φ x⟫_ℂ).re) x := by
  have hinner := hφ.inner ℂ hφ
  have hre : HasDerivAt (fun t ↦ Complex.reCLM ⟪φ t, φ t⟫_ℂ)
      (Complex.reCLM (⟪φ x, φ'⟫_ℂ + ⟪φ', φ x⟫_ℂ)) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hinner
  refine hre.congr_deriv ?_
  simp only [Complex.reCLM_apply, Complex.add_re, ← inner_conj_symm φ' (φ x), Complex.conj_re]
  ring

private lemma hasDerivAt_clm_apply_const {ψ : ℝ → H} {ψ' : H} {x : ℝ} (hψ : HasDerivAt ψ ψ' x)
    (T : H →L[ℂ] H) : HasDerivAt (fun t ↦ T (ψ t)) (T ψ') x := by
  have h := (hasDerivAt_const x (T.restrictScalars ℝ)).clm_apply hψ
  simpa using h

/-- For a differentiable curve of unit vectors in a complex inner product space, the inner product
between the state and its derivative has vanishing real part. -/
theorem hasDerivAt_inner_re_zero_of_norm_eq_one {ψ : ℝ → H} {ψ' : H} {x : ℝ}
    (hψ : HasDerivAt ψ ψ' x) (hnorm : ∀ᶠ y in 𝓝 x, ‖ψ y‖ = 1) :
    (⟪ψ x, ψ'⟫_ℂ).re = 0 := by
  have hsq : HasDerivAt (fun t ↦ (⟪ψ t, ψ t⟫_ℂ).re) (2 * (⟪ψ', ψ x⟫_ℂ).re) x :=
    hasDerivAt_inner_self_re hψ
  have heq : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝 x] (fun t ↦ (⟪ψ t, ψ t⟫_ℂ).re) := by
    filter_upwards [hnorm] with y hy
    rw [inner_self_eq_norm_sq_to_K, hy]
    simp
  have hzero : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 x := hasDerivAt_const x 1
  have huniq := hzero.unique (hsq.congr_of_eventuallyEq heq)
  have hconj : (⟪ψ x, ψ'⟫_ℂ).re = (⟪ψ', ψ x⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  linarith

/-- Derivative of the Born-rule outcome probability `t ↦ outcomeProb (ψ t) E ω` for a symmetric
operator `E ω`. -/
theorem hasDerivAt_outcomeProb_of_isSymmetric {ψ : ℝ → H} {ψ' : H} {x : ℝ}
    (hψ : HasDerivAt ψ ψ' x) {E : Ω → (H →L[ℂ] H)} (ω : Ω)
    (hE : (E ω : H →ₗ[ℂ] H).IsSymmetric) :
    HasDerivAt (fun t ↦ outcomeProb (ψ t) E ω) (outcomeProbDeriv (ψ x) ψ' E ω) x := by
  have hEψ : HasDerivAt (fun t ↦ E ω (ψ t)) (E ω ψ') x := hasDerivAt_clm_apply_const hψ (E ω)
  have hinner := hψ.inner ℂ hEψ
  have hre : HasDerivAt (fun t ↦ Complex.reCLM ⟪ψ t, E ω (ψ t)⟫_ℂ)
      (Complex.reCLM (⟪ψ x, E ω ψ'⟫_ℂ + ⟪ψ', E ω (ψ x)⟫_ℂ)) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hinner
  have hfn : (fun t ↦ Complex.reCLM ⟪ψ t, E ω (ψ t)⟫_ℂ) = fun t ↦ outcomeProb (ψ t) E ω := by
    ext t; simp [outcomeProb_def]
  rw [hfn] at hre
  refine hre.congr_deriv ?_
  have hsym : ⟪ψ x, E ω ψ'⟫_ℂ = starRingEnd ℂ ⟪ψ', E ω (ψ x)⟫_ℂ := by
    have h1 : ⟪E ω (ψ x), ψ'⟫_ℂ = ⟪ψ x, E ω ψ'⟫_ℂ := hE (ψ x) ψ'
    rw [← h1, inner_conj_symm]
  simp only [Complex.reCLM_apply, Complex.add_re, hsym, Complex.conj_re, outcomeProbDeriv_def]
  ring

/-- Derivative of the Born-rule outcome probability `t ↦ outcomeProb (ψ t) E ω` for a
self-adjoint operator `E ω`. -/
theorem hasDerivAt_outcomeProb [CompleteSpace H] {ψ : ℝ → H} {ψ' : H} {x : ℝ}
    (hψ : HasDerivAt ψ ψ' x) {E : Ω → (H →L[ℂ] H)} (ω : Ω) (hE : IsSelfAdjoint (E ω)) :
    HasDerivAt (fun t ↦ outcomeProb (ψ t) E ω) (outcomeProbDeriv (ψ x) ψ' E ω) x :=
  hasDerivAt_outcomeProb_of_isSymmetric hψ ω hE.isSymmetric

/-- Derivative of the Born-rule outcome probability `t ↦ outcomeProb (ψ t) E ω` for a positive
operator `0 ≤ E ω`. -/
theorem hasDerivAt_outcomeProb_of_nonneg {ψ : ℝ → H} {ψ' : H} {x : ℝ}
    (hψ : HasDerivAt ψ ψ' x) {E : Ω → (H →L[ℂ] H)} (ω : Ω) (hE : 0 ≤ E ω) :
    HasDerivAt (fun t ↦ outcomeProb (ψ t) E ω) (outcomeProbDeriv (ψ x) ψ' E ω) x :=
  hasDerivAt_outcomeProb_of_isSymmetric hψ ω
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hE).isSymmetric

/-- Derivative of the normalized post-measurement state `t ↦ postState (ψ t) K ω` when
`K ω (ψ x) ≠ 0`. -/
theorem hasDerivAt_postState [CompleteSpace H] {ψ : ℝ → H} {ψ' : H} {x : ℝ}
    (hψ : HasDerivAt ψ ψ' x) {K : Ω → (H →L[ℂ] H)} {ω : Ω} (hK : K ω (ψ x) ≠ 0) :
    HasDerivAt (fun t ↦ postState (ψ t) K ω) (postStateDeriv (ψ x) ψ' K ω) x := by
  have hKψ : HasDerivAt (fun t ↦ K ω (ψ t)) (K ω ψ') x := hasDerivAt_clm_apply_const hψ (K ω)
  have hsq : HasDerivAt (fun t ↦ (⟪K ω (ψ t), K ω (ψ t)⟫_ℂ).re)
      (2 * (⟪K ω ψ', K ω (ψ x)⟫_ℂ).re) x := hasDerivAt_inner_self_re hKψ
  have hpos : (⟪K ω (ψ x), K ω (ψ x)⟫_ℂ).re ≠ 0 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hK)
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (⟪K ω (ψ t), K ω (ψ t)⟫_ℂ).re)
      ((2 * (⟪K ω ψ', K ω (ψ x)⟫_ℂ).re) /
        (2 * Real.sqrt (⟪K ω (ψ x), K ω (ψ x)⟫_ℂ).re)) x := hsq.sqrt hpos
  have hnorm_eq : (fun t ↦ Real.sqrt (⟪K ω (ψ t), K ω (ψ t)⟫_ℂ).re) =
      fun t ↦ ‖K ω (ψ t)‖ := by
    ext t
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hnorm_eq] at hsqrt
  have hsqrt' : HasDerivAt (fun t ↦ ‖K ω (ψ t)‖)
      ((⟪K ω ψ', K ω (ψ x)⟫_ℂ).re / ‖K ω (ψ x)‖) x := by
    refine hsqrt.congr_deriv ?_
    have hnx : ‖K ω (ψ x)‖ ≠ 0 := norm_ne_zero_iff.mpr hK
    have hre_sq : (⟪K ω (ψ x), K ω (ψ x)⟫_ℂ).re = ‖K ω (ψ x)‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hre_sq, Real.sqrt_sq (norm_nonneg _)]
    field_simp
  have hinv := hsqrt'.inv (norm_ne_zero_iff.mpr hK)
  have hinv_c : HasDerivAt (fun t ↦ ((‖K ω (ψ t)‖⁻¹ : ℝ) : ℂ))
      (((-((⟪K ω ψ', K ω (ψ x)⟫_ℂ).re / ‖K ω (ψ x)‖) / ‖K ω (ψ x)‖ ^ 2 : ℝ) : ℂ)) x :=
    hinv.ofReal_comp
  have hsmul := hinv_c.smul hKψ
  have hfn : ((fun t ↦ ((‖K ω (ψ t)‖⁻¹ : ℝ) : ℂ)) • fun t ↦ K ω (ψ t)) =
      fun t ↦ postState (ψ t) K ω := by
    ext t; simp [postState_def]
  rw [hfn] at hsmul
  refine hsmul.congr_deriv ?_
  have hnx : ‖K ω (ψ x)‖ ≠ 0 := norm_ne_zero_iff.mpr hK
  have hadj : ⟪K ω ψ', K ω (ψ x)⟫_ℂ = ⟪ψ', (K ω).adjoint (K ω (ψ x))⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_right (K ω) ψ' (K ω (ψ x))).symm
  have hcoeff :
      ((-((⟪K ω ψ', K ω (ψ x)⟫_ℂ).re / ‖K ω (ψ x)‖) / ‖K ω (ψ x)‖ ^ 2 : ℝ) : ℂ) =
        -((⟪ψ', (K ω).adjoint (K ω (ψ x))⟫_ℂ).re / ‖K ω (ψ x)‖ ^ 3 : ℂ) := by
    rw [hadj]
    push_cast
    field_simp
  rw [postStateDeriv_def, sub_eq_add_neg, hcoeff, neg_smul, Complex.ofReal_inv]

/-- Relation between the weighted post-measurement QFI and the outcome QFI for
`0 < outcomeProb ψ E ω`. -/
theorem postStateQFI_eq_sub_sq (ψ ψ' : H) {E : Ω → (H →L[ℂ] H)} {ω : Ω}
    (hp : 0 < outcomeProb ψ E ω) :
    outcomeProb ψ E ω * postStateQFI ψ ψ' E ω =
      outcomeQFI ψ ψ' E ω - 4 * ‖⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ‖ ^ 2 / outcomeProb ψ E ω := by
  have hp0 : outcomeProb ψ E ω ≠ 0 := hp.ne'
  rw [postStateQFI_def, outcomeQFI_def]
  field_simp

/-- Alternative expression for `postStateQFI` in terms of the unorthogonalized state derivative
`ψ'` when `0 ≤ E ω` and `0 < outcomeProb ψ E ω`. -/
theorem postStateQFI_eq_unorth (ψ ψ' : H) {E : Ω → (H →L[ℂ] H)} {ω : Ω} (hE : 0 ≤ E ω)
    (hp : 0 < outcomeProb ψ E ω) :
    postStateQFI ψ ψ' E ω =
      4 * (⟪ψ', E ω ψ'⟫_ℂ).re / outcomeProb ψ E ω -
        4 * ‖⟪ψ', E ω ψ⟫_ℂ‖ ^ 2 / outcomeProb ψ E ω ^ 2 := by
  let c : ℂ := ⟪ψ, ψ'⟫_ℂ
  let d : H := orthDeriv ψ ψ'
  let p : ℝ := outcomeProb ψ E ω
  have hp0 : p ≠ 0 := hp.ne'
  have hsym : (E ω : H →ₗ[ℂ] H).IsSymmetric :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hE).isSymmetric
  have hreal : ⟪ψ, E ω ψ⟫_ℂ = (p : ℂ) := by
    rw [show p = (⟪ψ, E ω ψ⟫_ℂ).re from outcomeProb_def ψ E ω]
    exact inner_self_apply_of_nonneg ψ hE
  have hdecomp : ψ' = d + c • ψ := by
    simp [d, c, orthDeriv_def]
  have hdEψ : ⟪ψ, E ω d⟫_ℂ = starRingEnd ℂ ⟪d, E ω ψ⟫_ℂ := by
    have hsym' : ⟪E ω ψ, d⟫_ℂ = ⟪ψ, E ω d⟫_ℂ := hsym ψ d
    rw [← hsym', inner_conj_symm]
  let z : ℂ := ⟪d, E ω ψ⟫_ℂ
  have hinner1 : ⟪ψ', E ω ψ'⟫_ℂ =
      ⟪d, E ω d⟫_ℂ + c * z + starRingEnd ℂ (c * z) + ((‖c‖ ^ 2 * p : ℝ) : ℂ) := by
    conv_lhs => rw [hdecomp]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hreal, hdEψ, z]
    have hcc : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [map_mul, Complex.ofReal_mul, mul_add, ← mul_assoc, hcc]
    ring
  have h1 : (⟪ψ', E ω ψ'⟫_ℂ).re = (⟪d, E ω d⟫_ℂ).re + 2 * (c * z).re + ‖c‖ ^ 2 * p := by
    rw [hinner1]
    simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]
    ring
  have hinner2 : ⟪ψ', E ω ψ⟫_ℂ = z + starRingEnd ℂ c * (p : ℂ) := by
    conv_lhs => rw [hdecomp]
    simp only [inner_add_left, inner_smul_left, hreal, z]
  have h2 : ‖⟪ψ', E ω ψ⟫_ℂ‖ ^ 2 = ‖z‖ ^ 2 + 2 * p * (c * z).re + ‖c‖ ^ 2 * p ^ 2 := by
    rw [hinner2, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq z,
      ← Complex.normSq_eq_norm_sq c, Complex.normSq_apply, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [postStateQFI_def]
  change 4 * (⟪d, E ω d⟫_ℂ).re / p - 4 * ‖z‖ ^ 2 / p ^ 2 =
    4 * (⟪ψ', E ω ψ'⟫_ℂ).re / p - 4 * ‖⟪ψ', E ω ψ⟫_ℂ‖ ^ 2 / p ^ 2
  rw [h1, h2]
  field_simp
  ring

/-- The pure-state QFI of the normalized post-measurement state `postState ψ K ω` equals
`postStateQFI ψ ψ' (krausPOVM K) ω` whenever `K ω ψ ≠ 0`. -/
theorem pureQFI_postState_eq_postStateQFI [CompleteSpace H] (ψ ψ' : H)
    {K : Ω → (H →L[ℂ] H)} {ω : Ω} (hK : K ω ψ ≠ 0) :
    pureQFI (postState ψ K ω) (postStateDeriv ψ ψ' K ω) =
      postStateQFI ψ ψ' (krausPOVM K) ω := by
  let u : H := K ω ψ
  let v : H := K ω ψ'
  let p : ℝ := outcomeProb ψ (krausPOVM K) ω
  have hp_eq : p = ‖u‖ ^ 2 := outcomeProb_krausPOVM ψ K ω
  have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hK
  have hp_pos : 0 < p := by
    rw [hp_eq]
    exact sq_pos_of_ne_zero hu0
  have hp0 : p ≠ 0 := hp_pos.ne'
  have hnorm_post : ‖postState ψ K ω‖ = 1 := norm_postState hK
  rw [pureQFI_def, fubiniStudyMetric_def, norm_orthDeriv_sq hnorm_post]
  have hadj : ⟪ψ', (K ω).adjoint (K ω ψ)⟫_ℂ = ⟪v, u⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right (K ω) ψ' u
  have hadj_v : ⟪ψ', krausPOVM K ω ψ'⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [krausPOVM_apply, ContinuousLinearMap.adjoint_inner_right]
  have hadj_u : ⟪ψ', krausPOVM K ω ψ⟫_ℂ = ⟪v, u⟫_ℂ := by
    rw [krausPOVM_apply, ContinuousLinearMap.adjoint_inner_right]
  let a : ℝ := ‖u‖⁻¹
  let r : ℝ := (⟪v, u⟫_ℂ).re / ‖u‖ ^ 3
  have hpost' : postStateDeriv ψ ψ' K ω = (a : ℂ) • v - (r : ℂ) • u := by
    rw [postStateDeriv_def, hadj]
    simp [a, r, u, v]
  have hvv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have huu : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hvu : ⟪u, v⟫_ℂ = starRingEnd ℂ ⟪v, u⟫_ℂ := (inner_conj_symm u v).symm
  have hnorm_deriv : ‖postStateDeriv ψ ψ' K ω‖ ^ 2 =
      ‖v‖ ^ 2 / p - (⟪v, u⟫_ℂ).re ^ 2 / p ^ 2 := by
    have hsq_re : ‖(a : ℂ) • v - (r : ℂ) • u‖ ^ 2 =
        (⟪(a : ℂ) • v - (r : ℂ) • u, (a : ℂ) • v - (r : ℂ) • u⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hpost', hsq_re]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hvv, huu, hvu, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.ofReal_re, Complex.conj_re]
    simp only [a, r, hp_eq]
    field_simp
    ring
  have hinner_deriv : ‖⟪postState ψ K ω, postStateDeriv ψ ψ' K ω⟫_ℂ‖ ^ 2 =
      (⟪v, u⟫_ℂ).im ^ 2 / p ^ 2 := by
    have hpost_eq : postState ψ K ω = (a : ℂ) • u := by
      rw [postState_def]
      simp [a, u]
    have hin : ⟪postState ψ K ω, postStateDeriv ψ ψ' K ω⟫_ℂ =
        ((-(⟪v, u⟫_ℂ).im : ℂ) * Complex.I) / (p : ℂ) := by
      rw [hpost_eq, hpost']
      simp only [inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, huu,
        hvu]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, Complex.conj_re, Complex.div_re, Complex.normSq_ofReal,
          Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_one,
          zero_mul, add_zero, zero_div]
        simp only [a, r]
        field_simp
        ring
      · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.conj_im, mul_neg, Complex.div_im, Complex.normSq_ofReal,
          Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero,
          sub_zero, mul_one]
        simp only [a, hp_eq]
        field_simp
        ring
    rw [hin, norm_div, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_real, div_pow, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
  rw [hnorm_deriv, hinner_deriv, postStateQFI_eq_unorth ψ ψ' (krausPOVM_nonneg K ω) hp_pos,
    hadj_v, hadj_u]
  have hvv_re : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hnorm_vu : ‖⟪v, u⟫_ℂ‖ ^ 2 = (⟪v, u⟫_ℂ).re ^ 2 + (⟪v, u⟫_ℂ).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hvv_re, hnorm_vu]
  change 4 * (‖v‖ ^ 2 / p - (⟪v, u⟫_ℂ).re ^ 2 / p ^ 2 - (⟪v, u⟫_ℂ).im ^ 2 / p ^ 2) =
    4 * ‖v‖ ^ 2 / p - 4 * ((⟪v, u⟫_ℂ).re ^ 2 + (⟪v, u⟫_ℂ).im ^ 2) / p ^ 2
  ring

end DerivativeIdentities

section DensityIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma isBoundedBilinearMap_rankOne :
    IsBoundedBilinearMap ℝ (fun p : H × H ↦ rankOne ℂ p.1 p.2) where
  add_left x₁ x₂ y := by rw [map_add, add_apply]
  smul_left r x y := by
    change rankOne ℂ ((r : ℂ) • x) y = r • rankOne ℂ x y
    rw [map_smul]
    rfl
  add_right x y₁ y₂ := map_add (rankOne ℂ x) y₁ y₂
  smul_right r x y := by
    change rankOne ℂ x ((r : ℂ) • y) = r • rankOne ℂ x y
    rw [map_smulₛₗ, Complex.conj_ofReal]
    rfl
  bound := ⟨1, zero_lt_one, fun x y ↦ by rw [one_mul, norm_rankOne]⟩

/-- Derivative of the pure-state density operator `t ↦ pureDensity (ψ t)`. -/
theorem hasDerivAt_pureDensity {ψ : ℝ → H} {ψ' : H} {x : ℝ} (hψ : HasDerivAt ψ ψ' x) :
    HasDerivAt (fun t ↦ pureDensity (ψ t))
      (rankOne ℂ ψ' (ψ x) + rankOne ℂ (ψ x) ψ') x := by
  have h := (((isBoundedBilinearMap_rankOne (H := H)).hasFDerivAt (ψ x, ψ x)).comp x
    (hψ.hasFDerivAt.prodMk hψ.hasFDerivAt)).hasDerivAt
  have hfn : (fun p : H × H ↦ rankOne ℂ p.1 p.2) ∘ (fun t ↦ (ψ t, ψ t)) =
      fun t ↦ pureDensity (ψ t) := by
    ext t v; simp [pureDensity_def]
  rw [hfn] at h
  refine h.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, IsBoundedBilinearMap.deriv_apply]
  exact add_comm _ _

/-- Expression of `pureDensity (orthDeriv ψ ψ')` in terms of `ρ = pureDensity ψ` and
`ρ' = rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ'`. -/
theorem pureDensity_orthDeriv_eq {ψ ψ' : H} (hψ : ‖ψ‖ = 1) (hre : (⟪ψ, ψ'⟫_ℂ).re = 0) :
    pureDensity (orthDeriv ψ ψ') =
      (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') * (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') -
        (fubiniStudyMetric ψ ψ' : ℂ) • pureDensity ψ := by
  let c : ℂ := ⟪ψ, ψ'⟫_ℂ
  have hconj : starRingEnd ℂ c = -c := by
    apply Complex.ext
    · simp only [c, Complex.conj_re, Complex.neg_re, hre, neg_zero]
    · simp
  have hmul : c * starRingEnd ℂ c = (‖c‖ ^ 2 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hnorm_sq : (‖ψ'‖ ^ 2 : ℂ) - (fubiniStudyMetric ψ ψ' : ℂ) = (‖c‖ ^ 2 : ℂ) := by
    rw [fubiniStudyMetric_def, norm_orthDeriv_sq hψ]
    push_cast
    ring
  have hlhs : pureDensity (orthDeriv ψ ψ') =
      rankOne ℂ ψ' ψ' - c • rankOne ℂ ψ ψ' + c • rankOne ℂ ψ' ψ +
        (‖c‖ ^ 2 : ℂ) • rankOne ℂ ψ ψ := by
    rw [pureDensity_def, orthDeriv_def]
    change rankOne ℂ (ψ' - c • ψ) (ψ' - c • ψ) = _
    rw [map_sub (rankOne ℂ), sub_apply, map_sub, map_sub, map_smul (rankOne ℂ), smul_apply,
      smul_apply, map_smulₛₗ, map_smulₛₗ, smul_smul, hmul, hconj, neg_smul, sub_neg_eq_add]
    abel
  have hrhs : (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') * (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') -
      (fubiniStudyMetric ψ ψ' : ℂ) • pureDensity ψ =
      rankOne ℂ ψ' ψ' - c • rankOne ℂ ψ ψ' + c • rankOne ℂ ψ' ψ +
        (‖c‖ ^ 2 : ℂ) • rankOne ℂ ψ ψ := by
    rw [add_mul, mul_add, mul_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, rankOne_comp_rankOne,
      rankOne_comp_rankOne, rankOne_comp_rankOne, rankOne_comp_rankOne,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hψ]
    have hψ'ψ : ⟪ψ', ψ⟫_ℂ = -c := by
      rw [← inner_conj_symm]
      exact hconj
    push_cast
    rw [one_pow, one_smul, hψ'ψ, pureDensity_def]
    change c • rankOne ℂ ψ' ψ + rankOne ℂ ψ' ψ' +
      ((‖ψ'‖ ^ 2 : ℂ) • rankOne ℂ ψ ψ + (-c) • rankOne ℂ ψ ψ') -
      (fubiniStudyMetric ψ ψ' : ℂ) • rankOne ℂ ψ ψ = _
    rw [neg_smul, ← hnorm_sq, sub_smul]
    abel
  rw [hlhs, hrhs]

/-- Expression of the orthogonal projector `orthProj ψ ψ'` in terms of `ρ = pureDensity ψ` and
`ρ' = rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ'` when `orthDeriv ψ ψ' ≠ 0`. -/
theorem orthProj_eq_div_sq_sub {ψ ψ' : H} (hψ : ‖ψ‖ = 1) (hre : (⟪ψ, ψ'⟫_ℂ).re = 0)
    (hne : orthDeriv ψ ψ' ≠ 0) :
    orthProj ψ ψ' =
      (fubiniStudyMetric ψ ψ' : ℂ)⁻¹ •
          ((rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') * (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ')) -
        pureDensity ψ := by
  have hg : (fubiniStudyMetric ψ ψ' : ℂ) ≠ 0 := by
    exact_mod_cast (fubiniStudyMetric_pos_iff ψ ψ').mpr hne |>.ne'
  rw [orthProj_eq_inv_metric_smul_rankOne hne, ← pureDensity_def, pureDensity_orthDeriv_eq hψ hre,
    smul_sub, smul_smul, inv_mul_cancel₀ hg, one_smul]

/-- Commutator `[ρ', ρ]` in terms of `orthDeriv ψ ψ'`. -/
theorem commutator_deriv_pureDensity {ψ ψ' : H} (hψ : ‖ψ‖ = 1) :
    (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') * pureDensity ψ -
        pureDensity ψ * (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') =
      rankOne ℂ (orthDeriv ψ ψ') ψ - rankOne ℂ ψ (orthDeriv ψ ψ') := by
  let c : ℂ := ⟪ψ, ψ'⟫_ℂ
  have h1 : (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') * pureDensity ψ =
      rankOne ℂ ψ' ψ + starRingEnd ℂ c • rankOne ℂ ψ ψ := by
    rw [pureDensity_def, add_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      rankOne_comp_rankOne, rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, hψ,
      ← inner_conj_symm (𝕜 := ℂ) ψ' ψ]
    simp [c]
  have h2 : pureDensity ψ * (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') =
      c • rankOne ℂ ψ ψ + rankOne ℂ ψ ψ' := by
    rw [pureDensity_def, mul_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      rankOne_comp_rankOne, rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, hψ]
    simp [c]
  have h3 : rankOne ℂ (orthDeriv ψ ψ') ψ - rankOne ℂ ψ (orthDeriv ψ ψ') =
      rankOne ℂ ψ' ψ - c • rankOne ℂ ψ ψ -
        (rankOne ℂ ψ ψ' - starRingEnd ℂ c • rankOne ℂ ψ ψ) := by
    rw [orthDeriv_def, map_sub, sub_apply, map_sub, map_smul, smul_apply, map_smulₛₗ]
  rw [h1, h2, h3]
  abel

/-- Symmetrized rank-1 identity `|∂_x^⊥ ψ⟩⟨ψ| + |ψ⟩⟨∂_x^⊥ ψ| = ρ'`. -/
theorem rankOne_orthDeriv_add {ψ ψ' : H} (hre : (⟪ψ, ψ'⟫_ℂ).re = 0) :
    rankOne ℂ (orthDeriv ψ ψ') ψ + rankOne ℂ ψ (orthDeriv ψ ψ') =
      rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ' := by
  let c : ℂ := ⟪ψ, ψ'⟫_ℂ
  have hsum : c + starRingEnd ℂ c = 0 := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.conj_re, hre, add_zero, Complex.zero_re]
    · rw [Complex.add_im, Complex.conj_im, add_neg_cancel, Complex.zero_im]
  rw [orthDeriv_def, map_sub, sub_apply, map_sub, map_smul, smul_apply, map_smulₛₗ]
  have hzero : (-c • rankOne ℂ ψ ψ) + (-starRingEnd ℂ c • rankOne ℂ ψ ψ) = 0 := by
    rw [← add_smul, ← neg_add, hsum, neg_zero, zero_smul]
  calc
    (rankOne ℂ ψ' ψ - c • rankOne ℂ ψ ψ) + (rankOne ℂ ψ ψ' - starRingEnd ℂ c • rankOne ℂ ψ ψ)
        = (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') +
            ((-c • rankOne ℂ ψ ψ) + (-starRingEnd ℂ c • rankOne ℂ ψ ψ)) := by
          simp only [sub_eq_add_neg, neg_smul]
          abel
    _ = rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ' := by rw [hzero, add_zero]

/-- Expression of `|∂_x^⊥ ψ⟩⟨ψ|` in terms of `ρ` and `ρ'`. -/
theorem rankOne_orthDeriv_eq {ψ ψ' : H} (hψ : ‖ψ‖ = 1) (hre : (⟪ψ, ψ'⟫_ℂ).re = 0) :
    rankOne ℂ (orthDeriv ψ ψ') ψ =
      (1 / 2 : ℂ) •
        (((rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') * pureDensity ψ -
            pureDensity ψ * (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ')) +
          (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ')) := by
  rw [commutator_deriv_pureDensity hψ, ← rankOne_orthDeriv_add hre]
  have h2 : (rankOne ℂ (orthDeriv ψ ψ') ψ - rankOne ℂ ψ (orthDeriv ψ ψ')) +
      (rankOne ℂ (orthDeriv ψ ψ') ψ + rankOne ℂ ψ (orthDeriv ψ ψ')) =
      (2 : ℂ) • rankOne ℂ (orthDeriv ψ ψ') ψ := by
    rw [two_smul]
    abel
  rw [h2, smul_smul]
  norm_num

end DensityIdentities

section SLDLyapunov

section PureSLD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Operator-level pure-state SLD Lyapunov equation `(1/2)(L ρ + ρ L) = ρ'` for `L = 2 ρ'`. -/
theorem pureStateSLD_lyapunov_op {ψ ψ' : H} (hψ : ‖ψ‖ = 1) (hre : (⟪ψ, ψ'⟫_ℂ).re = 0) :
    let ρ := pureDensity ψ
    let ρ' := rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ'
    let L := (2 : ℂ) • ρ'
    (1 / 2 : ℂ) • (L * ρ + ρ * L) = ρ' := by
  dsimp only
  let c : ℂ := ⟪ψ, ψ'⟫_ℂ
  have hsum : starRingEnd ℂ c + c = 0 := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.conj_re, hre, zero_add, Complex.zero_re]
    · rw [Complex.add_im, Complex.conj_im, neg_add_cancel, Complex.zero_im]
  have h1 : (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') * pureDensity ψ =
      rankOne ℂ ψ' ψ + starRingEnd ℂ c • rankOne ℂ ψ ψ := by
    rw [pureDensity_def, add_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      rankOne_comp_rankOne, rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, hψ,
      ← inner_conj_symm (𝕜 := ℂ) ψ' ψ]
    simp [c]
  have h2 : pureDensity ψ * (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') =
      c • rankOne ℂ ψ ψ + rankOne ℂ ψ ψ' := by
    rw [pureDensity_def, mul_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      rankOne_comp_rankOne, rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, hψ]
    simp [c]
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, smul_smul]
  norm_num
  rw [h1, h2]
  have hzero : starRingEnd ℂ c • rankOne ℂ ψ ψ + c • rankOne ℂ ψ ψ = 0 := by
    rw [← add_smul, hsum, zero_smul]
  calc
    rankOne ℂ ψ' ψ + starRingEnd ℂ c • rankOne ℂ ψ ψ + (c • rankOne ℂ ψ ψ + rankOne ℂ ψ ψ')
        = (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') +
            (starRingEnd ℂ c • rankOne ℂ ψ ψ + c • rankOne ℂ ψ ψ) := by abel
    _ = rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ' := by rw [hzero, add_zero]

/-- Operator-level pure-state SLD square identity `ρ L² = I(ρ) ρ` for `L = 2 ρ'`. -/
theorem pureStateSLD_sq_op {ψ ψ' : H} (hψ : ‖ψ‖ = 1) (hre : (⟪ψ, ψ'⟫_ℂ).re = 0) :
    let ρ := pureDensity ψ
    let ρ' := rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ'
    let L := (2 : ℂ) • ρ'
    ρ * L * L = (pureQFI ψ ψ' : ℂ) • ρ := by
  dsimp only
  have hsq : (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') * (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') =
      pureDensity (orthDeriv ψ ψ') + (fubiniStudyMetric ψ ψ' : ℂ) • pureDensity ψ :=
    eq_add_of_sub_eq (pureDensity_orthDeriv_eq hψ hre).symm
  rw [mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, hsq, mul_smul_comm, mul_add]
  have hzero : pureDensity ψ * pureDensity (orthDeriv ψ ψ') = 0 := by
    rw [pureDensity_mul_pureDensity, inner_left_orthDeriv hψ, zero_smul]
  rw [hzero, zero_add, mul_smul_comm, pureDensity_mul_self hψ, smul_smul, pureQFI_def]
  push_cast
  ring_nf

end PureSLD

section MatrixSLD

/-- Matrix pure-state SLD Lyapunov equation `(1/2)(L ρ + ρ L) = ρ'` on `Matrix m m ℂ`. -/
theorem pureStateSLD_lyapunov {m : Type*} [Fintype m] [DecidableEq m]
    {ψ ψ' : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1) (hre : (⟪ψ, ψ'⟫_ℂ).re = 0) :
    let ρ := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pureDensity ψ)
    let ρ' := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ')
    let L := (2 : ℂ) • ρ'
    (1 / 2 : ℂ) • (L * ρ + ρ * L) = ρ' := by
  dsimp only
  have h := congrArg (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ)).symm
    (pureStateSLD_lyapunov_op hψ hre)
  simpa only [map_smul, map_add, map_mul] using h

/-- Matrix pure-state SLD QFI identity `Re Tr(ρ L²) = pureQFI ψ ψ'`. -/
theorem pureStateSLD_qfi {m : Type*} [Fintype m] [DecidableEq m]
    {ψ ψ' : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1) (hre : (⟪ψ, ψ'⟫_ℂ).re = 0) :
    let ρ := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pureDensity ψ)
    let ρ' := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ')
    let L := (2 : ℂ) • ρ'
    RCLike.re (ρ * L * L).trace = pureQFI ψ ψ' := by
  dsimp only
  have h := congrArg (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ)).symm (pureStateSLD_sq_op hψ hre)
  have htr_op : ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pureDensity ψ)).trace = 1 := by
    have hr : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pureDensity ψ) =
        Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
      rw [pureDensity_def]
      exact InnerProductSpace.symm_toEuclideanLin_rankOne ψ ψ
    rw [hr, Matrix.trace_vecMulVec]
    have hdot : ψ.ofLp ⬝ᵥ star ψ.ofLp = ⟪ψ, ψ⟫_ℂ := by
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply]
      rfl
    rw [hdot, inner_self_eq_norm_sq_to_K, hψ]
    simp
  have hmat : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pureDensity ψ) *
      (2 : ℂ) • (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') *
      (2 : ℂ) • (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (rankOne ℂ ψ' ψ + rankOne ℂ ψ ψ') =
      (pureQFI ψ ψ' : ℂ) • (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pureDensity ψ) := by
    simpa only [map_smul, map_mul] using h
  rw [hmat, Matrix.trace_smul, htr_op, smul_eq_mul, mul_one]
  exact Complex.ofReal_re _

/-- Block-diagonal joint system-ancilla state `σ^{SA} = ∑_ω p(ω) σ_ω ⊗ |π_ω⟩⟨π_ω|` on `m × Ω`.
-/
def jointStateSA {m Ω : Type*} [DecidableEq Ω] (p : Ω → ℝ) (σ : Ω → Matrix m m ℂ) :
    Matrix (m × Ω) (m × Ω) ℂ :=
  Matrix.blockDiagonal fun ω ↦ (p ω : ℂ) • σ ω

/-- Definitional expansion of `jointStateSA`. -/
theorem jointStateSA_def {m Ω : Type*} [DecidableEq Ω] (p : Ω → ℝ) (σ : Ω → Matrix m m ℂ) :
    jointStateSA p σ = Matrix.blockDiagonal fun ω ↦ (p ω : ℂ) • σ ω := by rfl

/-- Entrywise evaluation of `jointStateSA`. -/
@[simp]
theorem jointStateSA_apply {m Ω : Type*} [DecidableEq Ω] (p : Ω → ℝ) (σ : Ω → Matrix m m ℂ)
    (a b : m × Ω) :
    jointStateSA p σ a b = if a.2 = b.2 then (p a.2 : ℂ) * σ a.2 a.1 b.1 else 0 := by
  rw [jointStateSA_def, Matrix.blockDiagonal_apply]
  split_ifs <;> simp

/-- Block-diagonal derivative `∂_x σ^{SA} = ∑_ω (p'(ω) σ_ω + p(ω) σ'_ω) ⊗ |π_ω⟩⟨π_ω|`
on `m × Ω`. -/
def jointStateDerivSA {m Ω : Type*} [DecidableEq Ω] (p p' : Ω → ℝ) (σ σ' : Ω → Matrix m m ℂ) :
    Matrix (m × Ω) (m × Ω) ℂ :=
  Matrix.blockDiagonal fun ω ↦ (p' ω : ℂ) • σ ω + (p ω : ℂ) • σ' ω

/-- Definitional expansion of `jointStateDerivSA`. -/
theorem jointStateDerivSA_def {m Ω : Type*} [DecidableEq Ω] (p p' : Ω → ℝ)
    (σ σ' : Ω → Matrix m m ℂ) :
    jointStateDerivSA p p' σ σ' =
      Matrix.blockDiagonal fun ω ↦ (p' ω : ℂ) • σ ω + (p ω : ℂ) • σ' ω := by rfl

/-- Entrywise evaluation of `jointStateDerivSA`. -/
@[simp]
theorem jointStateDerivSA_apply {m Ω : Type*} [DecidableEq Ω] (p p' : Ω → ℝ)
    (σ σ' : Ω → Matrix m m ℂ) (a b : m × Ω) :
    jointStateDerivSA p p' σ σ' a b =
      if a.2 = b.2 then (p' a.2 : ℂ) * σ a.2 a.1 b.1 + (p a.2 : ℂ) * σ' a.2 a.1 b.1
      else 0 := by
  rw [jointStateDerivSA_def, Matrix.blockDiagonal_apply]
  split_ifs <;> simp

/-- Block-diagonal joint system-ancilla SLD
`L^{SA} = ∑_ω ((p'(ω)/p(ω)) I + L_ω) ⊗ |π_ω⟩⟨π_ω|` on `m × Ω`. -/
def jointSLDSA {m Ω : Type*} [DecidableEq m] [DecidableEq Ω] (p p' : Ω → ℝ)
    (L : Ω → Matrix m m ℂ) : Matrix (m × Ω) (m × Ω) ℂ :=
  Matrix.blockDiagonal fun ω ↦ (p' ω / p ω : ℂ) • (1 : Matrix m m ℂ) + L ω

/-- Definitional expansion of `jointSLDSA`. -/
theorem jointSLDSA_def {m Ω : Type*} [DecidableEq m] [DecidableEq Ω] (p p' : Ω → ℝ)
    (L : Ω → Matrix m m ℂ) :
    jointSLDSA p p' L =
      Matrix.blockDiagonal fun ω ↦ (p' ω / p ω : ℂ) • (1 : Matrix m m ℂ) + L ω := by rfl

/-- Entrywise evaluation of `jointSLDSA`. -/
@[simp]
theorem jointSLDSA_apply {m Ω : Type*} [DecidableEq m] [DecidableEq Ω] (p p' : Ω → ℝ)
    (L : Ω → Matrix m m ℂ) (a b : m × Ω) :
    jointSLDSA p p' L a b =
      if a.2 = b.2 then
        (if a.1 = b.1 then (p' a.2 / p a.2 : ℂ) else 0) + L a.2 a.1 b.1
      else 0 := by
  rw [jointSLDSA_def, Matrix.blockDiagonal_apply]
  split_ifs with h1 h2
  · simp [h1, h2]
  · simp [h2]
  · simp

private lemma trace_blockDiagonal {m Ω : Type*} [Fintype m] [Fintype Ω] [DecidableEq Ω]
    (M : Ω → Matrix m m ℂ) : (Matrix.blockDiagonal M).trace = ∑ ω, (M ω).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply_eq]
  exact Finset.sum_comm

/-- Verification of the joint system-ancilla SLD Lyapunov equation
`(1/2)(L^{SA} σ^{SA} + σ^{SA} L^{SA}) = ∂_x σ^{SA}`. -/
theorem jointSLDSA_lyapunov {m Ω : Type*} [Fintype m] [DecidableEq m] [Fintype Ω] [DecidableEq Ω]
    {p p' : Ω → ℝ} {σ σ' L : Ω → Matrix m m ℂ} (hp : ∀ ω, 0 < p ω)
    (hsld : ∀ ω, (1 / 2 : ℂ) • (L ω * σ ω + σ ω * L ω) = σ' ω) :
    (1 / 2 : ℂ) • (jointSLDSA p p' L * jointStateSA p σ +
        jointStateSA p σ * jointSLDSA p p' L) =
      jointStateDerivSA p p' σ σ' := by
  rw [jointSLDSA_def, jointStateSA_def, jointStateDerivSA_def, ← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_add, ← Matrix.blockDiagonal_smul]
  refine congrArg Matrix.blockDiagonal (funext fun ω ↦ ?_)
  dsimp only [Pi.smul_apply, Pi.add_apply]
  have hp0 : (p ω : ℂ) ≠ 0 := by exact_mod_cast (hp ω).ne'
  have h1 : ((p' ω / p ω : ℂ) • (1 : Matrix m m ℂ) + L ω) * ((p ω : ℂ) • σ ω) =
      (p' ω : ℂ) • σ ω + (p ω : ℂ) • (L ω * σ ω) := by
    rw [add_mul, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_smul_comm]
    rw [div_mul_cancel₀ _ hp0]
  have h2 : ((p ω : ℂ) • σ ω) * ((p' ω / p ω : ℂ) • (1 : Matrix m m ℂ) + L ω) =
      (p' ω : ℂ) • σ ω + (p ω : ℂ) • (σ ω * L ω) := by
    rw [mul_add, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, smul_mul_assoc]
    rw [mul_div_cancel₀ _ hp0]
  rw [h1, h2]
  have hsum : ((p' ω : ℂ) • σ ω + (p ω : ℂ) • (L ω * σ ω)) +
      ((p' ω : ℂ) • σ ω + (p ω : ℂ) • (σ ω * L ω)) =
      (2 : ℂ) • ((p' ω : ℂ) • σ ω) + (p ω : ℂ) • (L ω * σ ω + σ ω * L ω) := by
    rw [two_smul, smul_add]
    abel
  have hhalf : (1 / 2 : ℂ) • (2 : ℂ) • ((p' ω : ℂ) • σ ω) = (p' ω : ℂ) • σ ω := by
    rw [smul_smul]
    norm_num
  rw [hsum, smul_add, hhalf, smul_comm (1 / 2 : ℂ) (p ω : ℂ), hsld ω]

/-- Trace formula `Tr(σ^{SA} (L^{SA})²) = ∑_ω (p'(ω)²/p(ω) + p(ω) Tr(σ_ω L_ω²))`. -/
theorem jointSLDSA_trace_sq {m Ω : Type*} [Fintype m] [DecidableEq m] [Fintype Ω] [DecidableEq Ω]
    {p p' : Ω → ℝ} {σ σ' L : Ω → Matrix m m ℂ} (hp : ∀ ω, 0 < p ω)
    (hsld : ∀ ω, (1 / 2 : ℂ) • (L ω * σ ω + σ ω * L ω) = σ' ω)
    (htr : ∀ ω, (σ ω).trace = 1) (htr' : ∀ ω, (σ' ω).trace = 0) :
    (jointStateSA p σ * jointSLDSA p p' L * jointSLDSA p p' L).trace =
      ∑ ω, ((p' ω ^ 2 / p ω : ℂ) + (p ω : ℂ) * (σ ω * L ω * L ω).trace) := by
  rw [jointStateSA_def, jointSLDSA_def, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul,
    trace_blockDiagonal]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hp0 : (p ω : ℂ) ≠ 0 := by exact_mod_cast (hp ω).ne'
  set r : ℂ := (p' ω / p ω : ℂ)
  have hexp : ((p ω : ℂ) • σ ω) * (r • (1 : Matrix m m ℂ) + L ω) *
      (r • (1 : Matrix m m ℂ) + L ω) =
      ((p ω : ℂ) * r ^ 2) • σ ω + ((2 : ℂ) * (p ω : ℂ) * r) • (σ ω * L ω) +
        (p ω : ℂ) • (σ ω * L ω * L ω) := by
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul,
      mul_assoc, smul_add, sq]
    module
  have htr_mid : (σ ω * L ω).trace = 0 := by
    have h2 : L ω * σ ω + σ ω * L ω = (2 : ℂ) • σ' ω := by
      have h := congrArg (fun M ↦ (2 : ℂ) • M) (hsld ω)
      rw [smul_smul] at h
      norm_num at h
      exact h
    have hsum_tr : (2 : ℂ) * (σ ω * L ω).trace = 0 := by
      calc
        (2 : ℂ) * (σ ω * L ω).trace
            = (L ω * σ ω).trace + (σ ω * L ω).trace := by
          rw [Matrix.trace_mul_comm (L ω) (σ ω), two_mul]
        _ = (L ω * σ ω + σ ω * L ω).trace := (Matrix.trace_add _ _).symm
        _ = ((2 : ℂ) • σ' ω).trace := by rw [h2]
        _ = 0 := by rw [Matrix.trace_smul, htr' ω, smul_zero]
    exact (mul_eq_zero.mp hsum_tr).resolve_left (by norm_num)
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, htr ω, htr_mid, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, mul_one]
  congr 1
  simp only [r]
  field_simp

/-- Real-part trace decomposition of `jointStateSA * jointSLDSA * jointSLDSA` into classical plus
average conditional quantum Fisher information for postselected pure states. -/
theorem jointSLDSA_postState_re_trace_sq {m Ω : Type*} [Fintype m] [DecidableEq m] [Fintype Ω]
    [DecidableEq Ω] {ψ : ℝ → EuclideanSpace ℂ m} {ψ' : EuclideanSpace ℂ m} {x : ℝ}
    (hψ : HasDerivAt ψ ψ' x) {K : Ω → (EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m)}
    (hK : ∀ ω, K ω (ψ x) ≠ 0) :
    let p := fun ω ↦ outcomeProb (ψ x) (krausPOVM K) ω
    let p' := fun ω ↦ outcomeProbDeriv (ψ x) ψ' (krausPOVM K) ω
    let φ := fun ω ↦ postState (ψ x) K ω
    let φ' := fun ω ↦ postStateDeriv (ψ x) ψ' K ω
    let σ := fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pureDensity (φ ω))
    let L := fun ω ↦ (2 : ℂ) • (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (rankOne ℂ (φ' ω) (φ ω) + rankOne ℂ (φ ω) (φ' ω))
    RCLike.re (jointStateSA p σ * jointSLDSA p p' L * jointSLDSA p p' L).trace =
      ∑ ω, jointOutcomeQFI (ψ x) ψ' (krausPOVM K) ω := by
  dsimp only
  let p := fun ω ↦ outcomeProb (ψ x) (krausPOVM K) ω
  let p' := fun ω ↦ outcomeProbDeriv (ψ x) ψ' (krausPOVM K) ω
  let φ := fun ω ↦ postState (ψ x) K ω
  let φ' := fun ω ↦ postStateDeriv (ψ x) ψ' K ω
  let σ := fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pureDensity (φ ω))
  let σ' := fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
    (rankOne ℂ (φ' ω) (φ ω) + rankOne ℂ (φ ω) (φ' ω))
  let L := fun ω ↦ (2 : ℂ) • σ' ω
  have hp_pos : ∀ ω, 0 < p ω := fun ω ↦ by
    change 0 < outcomeProb (ψ x) (krausPOVM K) ω
    rw [outcomeProb_krausPOVM]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hK ω))
  have hnorm_φ : ∀ ω, ‖φ ω‖ = 1 := fun ω ↦ norm_postState (hK ω)
  have hre_φ : ∀ ω, (⟪φ ω, φ' ω⟫_ℂ).re = 0 := fun ω ↦
    hasDerivAt_inner_re_zero_of_norm_eq_one (hasDerivAt_postState hψ (hK ω))
      (by
        have hcontK : ContinuousAt (fun y ↦ K ω (ψ y)) x :=
          (K ω).continuous.continuousAt.comp hψ.continuousAt
        filter_upwards [hcontK.eventually_ne (hK ω)] with y hy
        exact norm_postState hy)
  have hsld : ∀ ω, (1 / 2 : ℂ) • (L ω * σ ω + σ ω * L ω) = σ' ω :=
    fun ω ↦ pureStateSLD_lyapunov (hnorm_φ ω) (hre_φ ω)
  have htr : ∀ ω, (σ ω).trace = 1 := fun ω ↦ by
    have hr : σ ω = Matrix.vecMulVec (φ ω).ofLp (star (φ ω).ofLp) := by
      dsimp only [σ]
      rw [pureDensity_def]
      exact InnerProductSpace.symm_toEuclideanLin_rankOne (φ ω) (φ ω)
    rw [hr, Matrix.trace_vecMulVec]
    have hdot : (φ ω).ofLp ⬝ᵥ star (φ ω).ofLp = ⟪φ ω, φ ω⟫_ℂ := by
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply]
      rfl
    rw [hdot, inner_self_eq_norm_sq_to_K, hnorm_φ ω]
    simp
  have htr' : ∀ ω, (σ' ω).trace = 0 := fun ω ↦ by
    have hr1 : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (rankOne ℂ (φ' ω) (φ ω)) =
        Matrix.vecMulVec (φ' ω).ofLp (star (φ ω).ofLp) :=
      InnerProductSpace.symm_toEuclideanLin_rankOne (φ' ω) (φ ω)
    have hr2 : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (rankOne ℂ (φ ω) (φ' ω)) =
        Matrix.vecMulVec (φ ω).ofLp (star (φ' ω).ofLp) :=
      InnerProductSpace.symm_toEuclideanLin_rankOne (φ ω) (φ' ω)
    have hsum : σ' ω = Matrix.vecMulVec (φ' ω).ofLp (star (φ ω).ofLp) +
        Matrix.vecMulVec (φ ω).ofLp (star (φ' ω).ofLp) := by
      dsimp only [σ']
      rw [map_add, hr1, hr2]
    rw [hsum, Matrix.trace_add, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec]
    have hdot1 : (φ' ω).ofLp ⬝ᵥ star (φ ω).ofLp = ⟪φ ω, φ' ω⟫_ℂ := by
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply]
      rfl
    have hdot2 : (φ ω).ofLp ⬝ᵥ star (φ' ω).ofLp = ⟪φ' ω, φ ω⟫_ℂ := by
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply]
      rfl
    rw [hdot1, hdot2, ← inner_conj_symm (𝕜 := ℂ) (φ' ω) (φ ω)]
    apply Complex.ext
    · rw [Complex.add_re, Complex.conj_re, hre_φ ω, add_zero, Complex.zero_re]
    · rw [Complex.add_im, Complex.conj_im, add_neg_cancel, Complex.zero_im]
  change RCLike.re (jointStateSA p σ * jointSLDSA p p' L * jointSLDSA p p' L).trace = _
  rw [jointSLDSA_trace_sq hp_pos hsld htr htr']
  simp only [RCLike.re_to_complex, map_sum, Complex.add_re, Complex.mul_re]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hmat_eq : (σ ω * L ω * L ω).trace = (postStateQFI (ψ x) ψ' (krausPOVM K) ω : ℂ) := by
    have hsq := congrArg (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ)).symm
      (pureStateSLD_sq_op (hnorm_φ ω) (hre_φ ω))
    have hmat : σ ω * L ω * L ω = (pureQFI (φ ω) (φ' ω) : ℂ) • σ ω := by
      simpa only [σ, L, σ', map_smul, map_mul] using hsq
    rw [hmat, Matrix.trace_smul, htr ω, smul_eq_mul, mul_one,
      pureQFI_postState_eq_postStateQFI (ψ x) ψ' (hK ω)]
  rw [hmat_eq, jointOutcomeQFI_def, clOutcomeQFI_def, clOutcomeFI_def]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  rfl

end MatrixSLD

end SLDLyapunov

section FisherInequalities

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Classical outcome Fisher information expressed via `orthDeriv ψ ψ'` when
`(⟪ψ, ψ'⟫_ℂ).re = 0` and `0 ≤ E ω`. -/
theorem clOutcomeQFI_eq_orthDeriv {ψ ψ' : H} (hre : (⟪ψ, ψ'⟫_ℂ).re = 0)
    {E : Ω → (H →L[ℂ] H)} {ω : Ω} (hE : 0 ≤ E ω) :
    clOutcomeQFI ψ ψ' E ω =
      4 * (⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ).re ^ 2 / outcomeProb ψ E ω := by
  rw [clOutcomeQFI_def, clOutcomeFI_def, outcomeProbDeriv_eq_orthDeriv hre ω hE]
  ring

/-- Joint system-ancilla outcome QFI decomposition
`I_ω(σ^{SA}) = I_ω(ρ) - 4 (Im ⟨∂_x^⊥ ψ | E_ω | ψ⟩)² / p(ω|x)`. -/
theorem jointOutcomeQFI_eq_sub_im_sq {ψ ψ' : H} (hre : (⟪ψ, ψ'⟫_ℂ).re = 0)
    {E : Ω → (H →L[ℂ] H)} {ω : Ω} (hE : 0 ≤ E ω) (hp : 0 < outcomeProb ψ E ω) :
    jointOutcomeQFI ψ ψ' E ω =
      outcomeQFI ψ ψ' E ω - 4 * (⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ).im ^ 2 / outcomeProb ψ E ω := by
  rw [jointOutcomeQFI_def, clOutcomeQFI_eq_orthDeriv hre hE, postStateQFI_eq_sub_sq ψ ψ' hp]
  have hnorm : ‖⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ‖ ^ 2 =
      (⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ).re ^ 2 + (⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hnorm]
  ring

/-- Single-outcome joint system-ancilla QFI upper bound `I_ω(σ^{SA}) ≤ I_ω(ρ)`. -/
theorem jointOutcomeQFI_le_outcomeQFI [CompleteSpace H] {ψ ψ' : H}
    (hre : (⟪ψ, ψ'⟫_ℂ).re = 0) {E : Ω → (H →L[ℂ] H)} (ω : Ω) (hE : 0 ≤ E ω) :
    jointOutcomeQFI ψ ψ' E ω ≤ outcomeQFI ψ ψ' E ω := by
  by_cases hp : outcomeProb ψ E ω = 0
  · simp only [jointOutcomeQFI_def, clOutcomeQFI_def, clOutcomeFI_def, hp, div_zero, zero_mul,
      add_zero]
    exact outcomeQFI_nonneg ψ ψ' ω hE
  · have hp_pos : 0 < outcomeProb ψ E ω :=
      lt_of_le_of_ne (outcomeProb_nonneg ψ ω hE) (Ne.symm hp)
    rw [jointOutcomeQFI_eq_sub_im_sq hre hE hp_pos]
    exact sub_le_self _ (by positivity)

/-- Total joint system-ancilla QFI upper bound `∑ ω, I_ω(σ^{SA}) ≤ I(ρ)`. -/
theorem sum_jointOutcomeQFI_le_pureQFI [CompleteSpace H] [Fintype Ω] {ψ ψ' : H}
    (hre : (⟪ψ, ψ'⟫_ℂ).re = 0) {E : Ω → (H →L[ℂ] H)} (hE : IsOperatorPOVM E) :
    ∑ ω, jointOutcomeQFI ψ ψ' E ω ≤ pureQFI ψ ψ' := by
  calc
    ∑ ω, jointOutcomeQFI ψ ψ' E ω ≤ ∑ ω, outcomeQFI ψ ψ' E ω :=
      Finset.sum_le_sum fun ω _ ↦ jointOutcomeQFI_le_outcomeQFI hre ω (hE.nonneg ω)
    _ = pureQFI ψ ψ' := sum_outcomeQFI ψ ψ' hE

/-- If `I_ω(σ^{SA}) = I_ω(ρ)` holds for every outcome `ω`, then total joint QFI equals `I(ρ)`. -/
theorem sum_jointOutcomeQFI_eq_pureQFI_of_forall_eq [Fintype Ω] (ψ ψ' : H)
    {E : Ω → (H →L[ℂ] H)} (hE : IsOperatorPOVM E)
    (hsat : ∀ ω, jointOutcomeQFI ψ ψ' E ω = outcomeQFI ψ ψ' E ω) :
    ∑ ω, jointOutcomeQFI ψ ψ' E ω = pureQFI ψ ψ' := by
  rw [Finset.sum_congr rfl fun ω _ ↦ hsat ω]
  exact sum_outcomeQFI ψ ψ' hE

/-- Probability-weighted postselected QFI bound `p(ω|x) I(σ_{x|ω}) ≤ I_ω(ρ)`. -/
theorem outcomeProb_mul_postStateQFI_le_outcomeQFI [CompleteSpace H] (ψ ψ' : H)
    {E : Ω → (H →L[ℂ] H)} (ω : Ω) (hE : 0 ≤ E ω) :
    outcomeProb ψ E ω * postStateQFI ψ ψ' E ω ≤ outcomeQFI ψ ψ' E ω := by
  by_cases hp : outcomeProb ψ E ω = 0
  · rw [hp, zero_mul]
    exact outcomeQFI_nonneg ψ ψ' ω hE
  · have hp_pos : 0 < outcomeProb ψ E ω :=
      lt_of_le_of_ne (outcomeProb_nonneg ψ ω hE) (Ne.symm hp)
    rw [postStateQFI_eq_sub_sq ψ ψ' hp_pos]
    exact sub_le_self _ (by positivity)

/-- Classical single-outcome Fisher information bound `I_ω^{cl} ≤ I_ω(ρ)`. -/
theorem clOutcomeQFI_le_outcomeQFI [CompleteSpace H] {ψ ψ' : H}
    (hre : (⟪ψ, ψ'⟫_ℂ).re = 0) {E : Ω → (H →L[ℂ] H)} (ω : Ω) (hE : 0 ≤ E ω) :
    clOutcomeQFI ψ ψ' E ω ≤ outcomeQFI ψ ψ' E ω := by
  have h1 : 0 ≤ outcomeProb ψ E ω * postStateQFI ψ ψ' E ω :=
    mul_nonneg (outcomeProb_nonneg ψ ω hE) (postStateQFI_nonneg ψ ψ' ω hE)
  have h2 : jointOutcomeQFI ψ ψ' E ω ≤ outcomeQFI ψ ψ' E ω :=
    jointOutcomeQFI_le_outcomeQFI hre ω hE
  rw [jointOutcomeQFI_def] at h2
  linarith

/-- Total classical Fisher information bound `∑ ω, I_ω^{cl} ≤ I(ρ)`. -/
theorem sum_clOutcomeQFI_le_pureQFI [CompleteSpace H] [Fintype Ω] {ψ ψ' : H}
    (hre : (⟪ψ, ψ'⟫_ℂ).re = 0) {E : Ω → (H →L[ℂ] H)} (hE : IsOperatorPOVM E) :
    ∑ ω, clOutcomeQFI ψ ψ' E ω ≤ pureQFI ψ ψ' := by
  calc
    ∑ ω, clOutcomeQFI ψ ψ' E ω ≤ ∑ ω, outcomeQFI ψ ψ' E ω :=
      Finset.sum_le_sum fun ω _ ↦ clOutcomeQFI_le_outcomeQFI hre ω (hE.nonneg ω)
    _ = pureQFI ψ ψ' := sum_outcomeQFI ψ ψ' hE

end FisherInequalities

section SaturationConditions

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Table I (T1): For a regular POVM outcome, `I_ω(σ^{SA}) = I_ω(ρ)` iff
`Im ⟨∂_x^⊥ ψ | E_ω | ψ⟩ = 0`. -/
theorem sat_jointOutcomeQFI_iff {ψ ψ' : H} (hre : (⟪ψ, ψ'⟫_ℂ).re = 0)
    {E : Ω → (H →L[ℂ] H)} {ω : Ω} (hE : 0 ≤ E ω) (hp : 0 < outcomeProb ψ E ω) :
    jointOutcomeQFI ψ ψ' E ω = outcomeQFI ψ ψ' E ω ↔
      (⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ).im = 0 := by
  rw [jointOutcomeQFI_eq_sub_im_sq hre hE hp, sub_eq_self, div_eq_zero_iff, mul_eq_zero,
    sq_eq_zero_iff]
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have hp0 : outcomeProb ψ E ω ≠ 0 := hp.ne'
  simp [h4, hp0]

/-- Table I (T2): For a regular POVM outcome, `I(σ_{x|ω}) = 0` iff
`√E_ω |∂_x^⊥ ψ⟩ = c √E_ω |ψ⟩` for some `c : ℂ`. -/
theorem postStateQFI_eq_zero_iff [CompleteSpace H] (ψ ψ' : H) {E : Ω → (H →L[ℂ] H)} {ω : Ω}
    (hE : 0 ≤ E ω) (hp : 0 < outcomeProb ψ E ω) :
    postStateQFI ψ ψ' E ω = 0 ↔
      ∃ c : ℂ, CFC.sqrt (E ω) (orthDeriv ψ ψ') = c • CFC.sqrt (E ω) ψ := by
  let u : H := CFC.sqrt (E ω) (orthDeriv ψ ψ')
  let v : H := CFC.sqrt (E ω) ψ
  have hv : v ≠ 0 := (outcomeProb_pos_iff ψ ω hE).mp hp
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hp_eq : outcomeProb ψ E ω = ‖v‖ ^ 2 := outcomeProb_eq_norm_sqrt_sq ψ ω hE
  have hu_eq : (⟪orthDeriv ψ ψ', E ω (orthDeriv ψ ψ')⟫_ℂ).re = ‖u‖ ^ 2 := by
    rw [← outcomeProb_def, outcomeProb_eq_norm_sqrt_sq _ ω hE]
  have huv_eq : ⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ = ⟪u, v⟫_ℂ := (inner_sqrt_apply_eq hE _ _).symm
  have hqfi : postStateQFI ψ ψ' E ω =
      (4 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪u, v⟫_ℂ‖ ^ 2)) / ‖v‖ ^ 4 := by
    rw [postStateQFI_def, hp_eq, hu_eq, huv_eq]
    field_simp
  have htfae := (norm_inner_eq_norm_tfae ℂ v u).out 1 3
  have hcs_iff : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ ↔ ∃ c : ℂ, u = c • v := by
    have hnorm_sym : ‖⟪u, v⟫_ℂ‖ = ‖⟪v, u⟫_ℂ‖ := by
      rw [← inner_conj_symm v u, Complex.norm_conj]
    rw [hnorm_sym, mul_comm ‖u‖ ‖v‖, htfae]
    exact or_iff_right hv
  rw [hqfi, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, pow_eq_zero_iff (by norm_num : 4 ≠ 0)]
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  simp only [h4, hv_norm, false_or, or_false]
  have hsq : ‖u‖ ^ 2 * ‖v‖ ^ 2 = ‖⟪u, v⟫_ℂ‖ ^ 2 ↔ ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ := by
    rw [← mul_pow, eq_comm,
      sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact hsq.trans hcs_iff

/-- Table I (T3): For a regular POVM outcome, `I_ω^{cl} = 0` iff
`Re ⟨∂_x^⊥ ψ | E_ω | ψ⟩ = 0`. -/
theorem clOutcomeQFI_eq_zero_iff {ψ ψ' : H} (hre : (⟪ψ, ψ'⟫_ℂ).re = 0)
    {E : Ω → (H →L[ℂ] H)} {ω : Ω} (hE : 0 ≤ E ω) (hp : 0 < outcomeProb ψ E ω) :
    clOutcomeQFI ψ ψ' E ω = 0 ↔ (⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ).re = 0 := by
  rw [clOutcomeQFI_eq_orthDeriv hre hE, div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff]
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have hp0 : outcomeProb ψ E ω ≠ 0 := hp.ne'
  simp [h4, hp0]

/-- Table I (T4): For a regular POVM outcome, `p(ω|x) I(σ_{x|ω}) = I_ω(ρ)` iff
`⟨√E_ω ∂_x^⊥ ψ | √E_ω ψ⟩ = 0`. -/
theorem sat_avePostStateQFI_iff [CompleteSpace H] (ψ ψ' : H) {E : Ω → (H →L[ℂ] H)} {ω : Ω}
    (hE : 0 ≤ E ω) (hp : 0 < outcomeProb ψ E ω) :
    outcomeProb ψ E ω * postStateQFI ψ ψ' E ω = outcomeQFI ψ ψ' E ω ↔
      ⟪CFC.sqrt (E ω) (orthDeriv ψ ψ'), CFC.sqrt (E ω) ψ⟫_ℂ = 0 := by
  rw [postStateQFI_eq_sub_sq ψ ψ' hp, sub_eq_self, div_eq_zero_iff, mul_eq_zero,
    sq_eq_zero_iff, norm_eq_zero, inner_sqrt_apply_eq hE]
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have hp0 : outcomeProb ψ E ω ≠ 0 := hp.ne'
  simp [h4, hp0]

/-- Table I (T4) inner-product form: for a regular POVM outcome, `p(ω|x) I(σ_{x|ω}) = I_ω(ρ)` iff
`⟨∂_x^⊥ ψ | E_ω | ψ⟩ = 0`. -/
theorem sat_avePostStateQFI_iff_inner [CompleteSpace H] (ψ ψ' : H) {E : Ω → (H →L[ℂ] H)} {ω : Ω}
    (hE : 0 ≤ E ω) (hp : 0 < outcomeProb ψ E ω) :
    outcomeProb ψ E ω * postStateQFI ψ ψ' E ω = outcomeQFI ψ ψ' E ω ↔
      ⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ = 0 := by
  rw [sat_avePostStateQFI_iff ψ ψ' hE hp, inner_sqrt_apply_eq hE]

/-- Table I (T5): For a regular POVM outcome, `I_ω^{cl} = I_ω(ρ)` iff
`√E_ω |∂_x^⊥ ψ⟩ = c √E_ω |ψ⟩` for some real `c : ℝ`. -/
theorem sat_clOutcomeQFI_iff [CompleteSpace H] {ψ ψ' : H} (hre : (⟪ψ, ψ'⟫_ℂ).re = 0)
    {E : Ω → (H →L[ℂ] H)} {ω : Ω} (hE : 0 ≤ E ω) (hp : 0 < outcomeProb ψ E ω) :
    clOutcomeQFI ψ ψ' E ω = outcomeQFI ψ ψ' E ω ↔
      ∃ c : ℝ, CFC.sqrt (E ω) (orthDeriv ψ ψ') = (c : ℂ) • CFC.sqrt (E ω) ψ := by
  let u : H := CFC.sqrt (E ω) (orthDeriv ψ ψ')
  let v : H := CFC.sqrt (E ω) ψ
  have hv : v ≠ 0 := (outcomeProb_pos_iff ψ ω hE).mp hp
  have hp_eq : outcomeProb ψ E ω = ‖v‖ ^ 2 := outcomeProb_eq_norm_sqrt_sq ψ ω hE
  have hp_pos : 0 < ‖v‖ ^ 2 := by rwa [← hp_eq]
  have hqfi : outcomeQFI ψ ψ' E ω = 4 * ‖u‖ ^ 2 := outcomeQFI_eq_norm_sqrt_sq ψ ψ' ω hE
  have hcl : clOutcomeQFI ψ ψ' E ω = 4 * (⟪u, v⟫_ℂ).re ^ 2 / ‖v‖ ^ 2 := by
    rw [clOutcomeQFI_eq_orthDeriv hre hE, ← inner_sqrt_apply_eq hE, hp_eq]
  constructor
  · intro heq
    rw [hcl, hqfi] at heq
    have hre_sq : (⟪u, v⟫_ℂ).re ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
      have hp0 : ‖v‖ ^ 2 ≠ 0 := hp_pos.ne'
      field_simp at heq
      linarith
    have hnorm_le : ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) u v
      calc
        ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
        _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
    have hnorm_sq : ‖⟪u, v⟫_ℂ‖ ^ 2 = (⟪u, v⟫_ℂ).re ^ 2 + (⟪u, v⟫_ℂ).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have him0 : (⟪u, v⟫_ℂ).im = 0 := by
      have him_sq : (⟪u, v⟫_ℂ).im ^ 2 ≤ 0 := by linarith
      exact sq_eq_zero_iff.mp (le_antisymm him_sq (sq_nonneg _))
    have hcs_eq : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
        hnorm_sq, him0]
      simp [hre_sq]
    have hcs_exists : ∃ c : ℂ, u = c • v := by
      have htfae := (norm_inner_eq_norm_tfae ℂ v u).out 1 3
      have hnorm_sym : ‖⟪u, v⟫_ℂ‖ = ‖⟪v, u⟫_ℂ‖ := by
        rw [← inner_conj_symm v u, Complex.norm_conj]
      rw [hnorm_sym, mul_comm ‖u‖ ‖v‖, htfae] at hcs_eq
      exact hcs_eq.resolve_left hv
    obtain ⟨c, hc⟩ := hcs_exists
    have him_c : c.im = 0 := by
      have hin : ⟪u, v⟫_ℂ = starRingEnd ℂ c * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [hc, inner_smul_left, inner_self_eq_norm_sq_to_K]
        norm_cast
      have hin_im : (⟪u, v⟫_ℂ).im = -c.im * ‖v‖ ^ 2 := by
        rw [hin, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      rw [him0] at hin_im
      have hmul0 : -c.im * ‖v‖ ^ 2 = 0 := hin_im.symm
      rcases mul_eq_zero.mp hmul0 with h0 | h0
      · linarith
      · exact False.elim (hp_pos.ne' h0)
    refine ⟨c.re, ?_⟩
    have hcr : c = (c.re : ℂ) := Complex.ext rfl him_c
    rwa [← hcr]
  · rintro ⟨c, hc⟩
    change u = (c : ℂ) • v at hc
    have hre_val : (⟪u, v⟫_ℂ).re = c * ‖v‖ ^ 2 := by
      have hvv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [hc, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, hvv]
    have hnorm_u : ‖u‖ = |c| * ‖v‖ := by
      rw [hc, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [hcl, hqfi, hre_val, hnorm_u]
    simp only [mul_pow, sq_abs]
    have hp0 : ‖v‖ ^ 2 ≠ 0 := hp_pos.ne'
    field_simp

/-- Saturating `I_ω^{cl} = I_ω(ρ)` leaves zero QFI in the post-measurement state
(`I(σ_{x|ω}) = 0`). -/
theorem sat_clOutcomeQFI_implies_postStateQFI_eq_zero [CompleteSpace H] {ψ ψ' : H}
    (hre : (⟪ψ, ψ'⟫_ℂ).re = 0) {E : Ω → (H →L[ℂ] H)} {ω : Ω} (hE : 0 ≤ E ω)
    (hp : 0 < outcomeProb ψ E ω) (hsat : clOutcomeQFI ψ ψ' E ω = outcomeQFI ψ ψ' E ω) :
    postStateQFI ψ ψ' E ω = 0 := by
  obtain ⟨c, hc⟩ := (sat_clOutcomeQFI_iff hre hE hp).mp hsat
  exact (postStateQFI_eq_zero_iff ψ ψ' hE hp).mpr ⟨(c : ℂ), hc⟩

/-- Trivial outcome vanishing: if `√E_ω |∂_x^⊥ ψ⟩ = 0`, then `I_ω(ρ) = 0`. -/
theorem outcomeQFI_eq_zero_of_sqrt_apply_eq_zero [CompleteSpace H] (ψ ψ' : H)
    {E : Ω → (H →L[ℂ] H)} {ω : Ω} (hE : 0 ≤ E ω) (h0 : CFC.sqrt (E ω) (orthDeriv ψ ψ') = 0) :
    outcomeQFI ψ ψ' E ω = 0 := by
  rw [outcomeQFI_eq_norm_sqrt_sq ψ ψ' ω hE, h0]
  simp

/-- Trivial outcome vanishing: if `√E_ω |∂_x^⊥ ψ⟩ = 0`, then `I(σ_{x|ω}) = 0`. -/
theorem postStateQFI_eq_zero_of_sqrt_apply_eq_zero [CompleteSpace H] (ψ ψ' : H)
    {E : Ω → (H →L[ℂ] H)} {ω : Ω} (hE : 0 ≤ E ω) (h0 : CFC.sqrt (E ω) (orthDeriv ψ ψ') = 0) :
    postStateQFI ψ ψ' E ω = 0 := by
  rw [postStateQFI_def, ← outcomeProb_def, outcomeProb_eq_norm_sqrt_sq _ ω hE, h0,
    ← inner_sqrt_apply_eq hE, h0]
  simp

/-- Trivial outcome vanishing: if `√E_ω |∂_x^⊥ ψ⟩ = 0` and `(⟪ψ, ψ'⟫_ℂ).re = 0`, then
`I_ω^{cl} = 0`. -/
theorem clOutcomeQFI_eq_zero_of_sqrt_apply_eq_zero [CompleteSpace H] {ψ ψ' : H}
    (hre : (⟪ψ, ψ'⟫_ℂ).re = 0) {E : Ω → (H →L[ℂ] H)} {ω : Ω} (hE : 0 ≤ E ω)
    (h0 : CFC.sqrt (E ω) (orthDeriv ψ ψ') = 0) :
    clOutcomeQFI ψ ψ' E ω = 0 := by
  rw [clOutcomeQFI_eq_orthDeriv hre hE, ← inner_sqrt_apply_eq hE, h0]
  simp

end SaturationConditions

section NullPOVMAndRankOne

private lemma sqrt_apply_eq_zero_of_nonneg_apply_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : 0 ≤ T) {v : H}
    (hv : T v = 0) : CFC.sqrt T v = 0 := by
  have hsq : ‖CFC.sqrt T v‖ ^ 2 = (⟪v, T v⟫_ℂ).re := by
    have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)
    have hmul : CFC.sqrt T * CFC.sqrt T = T := CFC.sqrt_mul_sqrt_self T hT
    conv_rhs => rw [← hmul]
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ← hpos.inner_left_eq_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hv, inner_zero_right, Complex.zero_re, sq_eq_zero_iff, norm_eq_zero] at hsq
  exact hsq

private lemma sqrt_apply_ne_zero_of_nonneg_apply_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : 0 ≤ T) {v : H}
    (hv : T v ≠ 0) : CFC.sqrt T v ≠ 0 := by
  intro h0
  apply hv
  have hmul : CFC.sqrt T * CFC.sqrt T = T := CFC.sqrt_mul_sqrt_self T hT
  rw [← hmul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h0, map_zero]

/-- For a null positive operator `E ω ψ = 0` with `E ω (orthDeriv ψ ψ') ≠ 0`, the outcome QFI
is strictly positive (`0 < outcomeQFI ψ ψ' E ω`) and `E ω (orthDeriv ψ ψ') = E ω ψ'`. -/
theorem outcomeQFI_pos_of_nullPOVM {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ψ ψ' : H) {E : Ω → (H →L[ℂ] H)} (ω : Ω) (hE : 0 ≤ E ω)
    (hnull : E ω ψ = 0) (hnonzero : E ω (orthDeriv ψ ψ') ≠ 0) :
    0 < outcomeQFI ψ ψ' E ω ∧ E ω (orthDeriv ψ ψ') = E ω ψ' := by
  have heq : E ω (orthDeriv ψ ψ') = E ω ψ' := by
    rw [orthDeriv_def, map_sub, map_smul, hnull, smul_zero, sub_zero]
  have hpos : 0 < outcomeQFI ψ ψ' E ω := by
    rw [outcomeQFI_pos_iff ψ ψ' ω hE]
    exact sqrt_apply_ne_zero_of_nonneg_apply_ne_zero hE hnonzero
  exact ⟨hpos, heq⟩

/-- Asymptotic classical Fisher information at a null POVM operator (`E_ω |ψ_x⟩ = 0` and
`E_ω |∂_x^⊥ ψ_x⟩ ≠ 0`): `lim_{y → x} I_ω^{cl}(p(ω | y)) = I_ω(ρ_x)`. -/
theorem tendsto_clOutcomeQFI_nullPOVM {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ψ ψ' : ℝ → H} {x : ℝ}
    (hderiv : HasDerivAt ψ (ψ' x) x) (hcont : ContinuousAt ψ' x)
    {E : Ω → (H →L[ℂ] H)} {ω : Ω} (hE : 0 ≤ E ω) (hnull : E ω (ψ x) = 0)
    (hnonzero : E ω (orthDeriv (ψ x) (ψ' x)) ≠ 0) :
    Filter.Tendsto (fun y ↦ clOutcomeQFI (ψ y) (ψ' y) E ω) (𝓝[≠] x)
      (𝓝 (outcomeQFI (ψ x) (ψ' x) E ω)) := by
  let T : H →L[ℂ] H := CFC.sqrt (E ω)
  have hTψx : T (ψ x) = 0 := sqrt_apply_eq_zero_of_nonneg_apply_eq_zero hE hnull
  have hT_orth : T (orthDeriv (ψ x) (ψ' x)) = T (ψ' x) := by
    rw [orthDeriv_def, map_sub, map_smul, hTψx, smul_zero, sub_zero]
  have hT_ne : T (ψ' x) ≠ 0 := by
    rw [← hT_orth]
    exact sqrt_apply_ne_zero_of_nonneg_apply_ne_zero hE hnonzero
  have hTderiv : HasDerivAt (fun t ↦ T (ψ t)) (T (ψ' x)) x :=
    hasDerivAt_clm_apply_const hderiv T
  let q : ℝ → H := fun y ↦ (y - x)⁻¹ • T (ψ y)
  have hq_tendsto : Tendsto q (𝓝[≠] x) (𝓝 (T (ψ' x))) := by
    have hslope := hTderiv.tendsto_slope
    have hslope_eq : slope (fun t ↦ T (ψ t)) x = q := by
      ext y
      simp [slope_def_module, hTψx, q]
    rwa [hslope_eq] at hslope
  have hu'_tendsto : Tendsto (fun y ↦ T (ψ' y)) (𝓝[≠] x) (𝓝 (T (ψ' x))) :=
    (T.continuous.continuousAt.comp hcont).tendsto.mono_left nhdsWithin_le_nhds
  have hq_ne : ∀ᶠ y in 𝓝[≠] x, q y ≠ 0 := hq_tendsto.eventually_ne hT_ne
  have hy_ne : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
  have hev : (fun y ↦ 4 * (⟪T (ψ' y), q y⟫_ℂ).re ^ 2 / ‖q y‖ ^ 2) =ᶠ[𝓝[≠] x]
      (fun y ↦ clOutcomeQFI (ψ y) (ψ' y) E ω) := by
    filter_upwards [hy_ne, hq_ne] with y hy hqy
    have hyx : y - x ≠ 0 := sub_ne_zero.mpr hy
    have hTy : T (ψ y) = (y - x) • q y := by
      dsimp only [q]
      rw [smul_inv_smul₀ hyx]
    rw [clOutcomeQFI_def, clOutcomeFI_def, outcomeProbDeriv_def,
      outcomeProb_eq_norm_sqrt_sq (ψ y) ω hE, ← inner_sqrt_apply_eq hE]
    change 4 * (⟪T (ψ' y), q y⟫_ℂ).re ^ 2 / ‖q y‖ ^ 2 =
      (2 * (⟪T (ψ' y), T (ψ y)⟫_ℂ).re) ^ 2 / ‖T (ψ y)‖ ^ 2
    rw [hTy]
    have hinner_smul : ⟪T (ψ' y), (y - x) • q y⟫_ℂ = ((y - x : ℝ) : ℂ) * ⟪T (ψ' y), q y⟫_ℂ := by
      rw [← Complex.coe_smul, inner_smul_right]
    have hnorm_smul : ‖(y - x) • q y‖ = |y - x| * ‖q y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    rw [hinner_smul, Complex.re_ofReal_mul, hnorm_smul]
    simp only [mul_pow, sq_abs]
    have hq_norm0 : ‖q y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hqy)
    have hyx2 : (y - x) ^ 2 ≠ 0 := pow_ne_zero 2 hyx
    field_simp
    ring
  have hlim : Tendsto (fun y ↦ 4 * (⟪T (ψ' y), q y⟫_ℂ).re ^ 2 / ‖q y‖ ^ 2) (𝓝[≠] x)
      (𝓝 (4 * (⟪T (ψ' x), T (ψ' x)⟫_ℂ).re ^ 2 / ‖T (ψ' x)‖ ^ 2)) := by
    have hin : Tendsto (fun y ↦ (⟪T (ψ' y), q y⟫_ℂ).re) (𝓝[≠] x)
        (𝓝 (⟪T (ψ' x), T (ψ' x)⟫_ℂ).re) :=
      (Complex.continuous_re.continuousAt.tendsto.comp (hu'_tendsto.inner hq_tendsto))
    have hden : Tendsto (fun y ↦ ‖q y‖ ^ 2) (𝓝[≠] x) (𝓝 (‖T (ψ' x)‖ ^ 2)) :=
      (hq_tendsto.norm).pow 2
    have hden0 : ‖T (ψ' x)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hT_ne)
    exact ((tendsto_const_nhds.mul (hin.pow 2)).div hden hden0)
  have hval : 4 * (⟪T (ψ' x), T (ψ' x)⟫_ℂ).re ^ 2 / ‖T (ψ' x)‖ ^ 2 =
      outcomeQFI (ψ x) (ψ' x) E ω := by
    rw [inner_self_eq_norm_sq_to_K, outcomeQFI_eq_norm_sqrt_sq (ψ x) (ψ' x) ω hE]
    have hre_sq : ((‖T (ψ' x)‖ : ℂ) ^ 2).re = ‖T (ψ' x)‖ ^ 2 := by norm_cast
    change 4 * ((‖T (ψ' x)‖ : ℂ) ^ 2).re ^ 2 / ‖T (ψ' x)‖ ^ 2 =
      4 * ‖T (orthDeriv (ψ x) (ψ' x))‖ ^ 2
    rw [hre_sq, hT_orth]
    have hden0 : ‖T (ψ' x)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hT_ne)
    field_simp
  rw [← hval]
  exact hlim.congr' hev

/-- Sharp probability-weighted post-measurement QFI limit at a null POVM operator:
`lim_{y → x} p(ω | y) I(σ_{y|ω}) = 0`. -/
theorem tendsto_outcomeProb_mul_postStateQFI_nullPOVM {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ψ ψ' : ℝ → H} {x : ℝ}
    (hderiv : HasDerivAt ψ (ψ' x) x) (hcont : ContinuousAt ψ' x)
    {E : Ω → (H →L[ℂ] H)} {ω : Ω} (hE : 0 ≤ E ω) (hnull : E ω (ψ x) = 0)
    (hnonzero : E ω (orthDeriv (ψ x) (ψ' x)) ≠ 0) :
    Filter.Tendsto (fun y ↦ outcomeProb (ψ y) E ω * postStateQFI (ψ y) (ψ' y) E ω)
      (𝓝[≠] x) (𝓝 0) := by
  let T : H →L[ℂ] H := CFC.sqrt (E ω)
  have hTψx : T (ψ x) = 0 := sqrt_apply_eq_zero_of_nonneg_apply_eq_zero hE hnull
  have hT_orth : T (orthDeriv (ψ x) (ψ' x)) = T (ψ' x) := by
    rw [orthDeriv_def, map_sub, map_smul, hTψx, smul_zero, sub_zero]
  have hT_ne : T (ψ' x) ≠ 0 := by
    rw [← hT_orth]
    exact sqrt_apply_ne_zero_of_nonneg_apply_ne_zero hE hnonzero
  have hTderiv : HasDerivAt (fun t ↦ T (ψ t)) (T (ψ' x)) x :=
    hasDerivAt_clm_apply_const hderiv T
  let q : ℝ → H := fun y ↦ (y - x)⁻¹ • T (ψ y)
  have hq_tendsto : Tendsto q (𝓝[≠] x) (𝓝 (T (ψ' x))) := by
    have hslope := hTderiv.tendsto_slope
    have hslope_eq : slope (fun t ↦ T (ψ t)) x = q := by
      ext y
      simp [slope_def_module, hTψx, q]
    rwa [hslope_eq] at hslope
  have hψ_tendsto : Tendsto ψ (𝓝[≠] x) (𝓝 (ψ x)) :=
    hderiv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hψ'_tendsto : Tendsto ψ' (𝓝[≠] x) (𝓝 (ψ' x)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  let d : ℝ → H := fun y ↦ T (orthDeriv (ψ y) (ψ' y))
  have hd_tendsto : Tendsto d (𝓝[≠] x) (𝓝 (T (ψ' x))) := by
    have hfn : d = fun y ↦ T (ψ' y) - ⟪ψ y, ψ' y⟫_ℂ • T (ψ y) := by
      ext y
      simp [d, orthDeriv_def, map_sub, map_smul]
    have h1 : Tendsto (fun y ↦ T (ψ' y)) (𝓝[≠] x) (𝓝 (T (ψ' x))) :=
      (T.continuous.continuousAt.tendsto.comp hψ'_tendsto)
    have h2 : Tendsto (fun y ↦ ⟪ψ y, ψ' y⟫_ℂ • T (ψ y)) (𝓝[≠] x)
        (𝓝 (⟪ψ x, ψ' x⟫_ℂ • T (ψ x))) :=
      (hψ_tendsto.inner hψ'_tendsto).smul (T.continuous.continuousAt.tendsto.comp hψ_tendsto)
    have hsub := h1.sub h2
    rw [hTψx, smul_zero, sub_zero] at hsub
    rwa [hfn]
  have hq_ne : ∀ᶠ y in 𝓝[≠] x, q y ≠ 0 := hq_tendsto.eventually_ne hT_ne
  have hy_ne : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
  have hev : (fun y ↦ 4 * ‖d y‖ ^ 2 - 4 * ‖⟪d y, q y⟫_ℂ‖ ^ 2 / ‖q y‖ ^ 2) =ᶠ[𝓝[≠] x]
      (fun y ↦ outcomeProb (ψ y) E ω * postStateQFI (ψ y) (ψ' y) E ω) := by
    filter_upwards [hy_ne, hq_ne] with y hy hqy
    have hyx : y - x ≠ 0 := sub_ne_zero.mpr hy
    have hTy : T (ψ y) = (y - x) • q y := by
      dsimp only [q]
      rw [smul_inv_smul₀ hyx]
    have hTy_ne : T (ψ y) ≠ 0 := by
      rw [hTy]
      exact smul_ne_zero hyx hqy
    have hp_pos : 0 < outcomeProb (ψ y) E ω := (outcomeProb_pos_iff (ψ y) ω hE).mpr hTy_ne
    rw [postStateQFI_eq_sub_sq (ψ y) (ψ' y) hp_pos, outcomeQFI_eq_norm_sqrt_sq (ψ y) (ψ' y) ω hE,
      outcomeProb_eq_norm_sqrt_sq (ψ y) ω hE, ← inner_sqrt_apply_eq hE]
    change 4 * ‖d y‖ ^ 2 - 4 * ‖⟪d y, q y⟫_ℂ‖ ^ 2 / ‖q y‖ ^ 2 =
      4 * ‖d y‖ ^ 2 - 4 * ‖⟪d y, T (ψ y)⟫_ℂ‖ ^ 2 / ‖T (ψ y)‖ ^ 2
    rw [hTy]
    have hinner_smul : ⟪d y, (y - x) • q y⟫_ℂ = ((y - x : ℝ) : ℂ) * ⟪d y, q y⟫_ℂ := by
      rw [← Complex.coe_smul, inner_smul_right]
    have hnorm_smul : ‖(y - x) • q y‖ = |y - x| * ‖q y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    rw [hinner_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_smul,
      mul_pow, sq_abs]
    have hq_norm0 : ‖q y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hqy)
    have hyx2 : (y - x) ^ 2 ≠ 0 := pow_ne_zero 2 hyx
    field_simp
  have hlim : Tendsto (fun y ↦ 4 * ‖d y‖ ^ 2 - 4 * ‖⟪d y, q y⟫_ℂ‖ ^ 2 / ‖q y‖ ^ 2) (𝓝[≠] x)
      (𝓝 (4 * ‖T (ψ' x)‖ ^ 2 - 4 * ‖⟪T (ψ' x), T (ψ' x)⟫_ℂ‖ ^ 2 / ‖T (ψ' x)‖ ^ 2)) := by
    have hterm1 : Tendsto (fun y ↦ 4 * ‖d y‖ ^ 2) (𝓝[≠] x) (𝓝 (4 * ‖T (ψ' x)‖ ^ 2)) :=
      tendsto_const_nhds.mul ((hd_tendsto.norm).pow 2)
    have hnum2 : Tendsto (fun y ↦ 4 * ‖⟪d y, q y⟫_ℂ‖ ^ 2) (𝓝[≠] x)
        (𝓝 (4 * ‖⟪T (ψ' x), T (ψ' x)⟫_ℂ‖ ^ 2)) :=
      tendsto_const_nhds.mul (((hd_tendsto.inner hq_tendsto).norm).pow 2)
    have hden2 : Tendsto (fun y ↦ ‖q y‖ ^ 2) (𝓝[≠] x) (𝓝 (‖T (ψ' x)‖ ^ 2)) :=
      (hq_tendsto.norm).pow 2
    have hden0 : ‖T (ψ' x)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hT_ne)
    exact hterm1.sub (hnum2.div hden2 hden0)
  have hval : 4 * ‖T (ψ' x)‖ ^ 2 - 4 * ‖⟪T (ψ' x), T (ψ' x)⟫_ℂ‖ ^ 2 / ‖T (ψ' x)‖ ^ 2 = 0 := by
    have hnorm_inner : ‖⟪T (ψ' x), T (ψ' x)⟫_ℂ‖ = ‖T (ψ' x)‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]
      simp
    rw [hnorm_inner]
    have hden0 : ‖T (ψ' x)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hT_ne)
    field_simp
    ring
  rw [hval] at hlim
  exact hlim.congr' hev

/-- Any rank-1 measurement operator `E_ω = |e⟩⟨e|` leaves zero QFI in the post-measurement state:
`postStateQFI ψ ψ' E ω = 0`. -/
theorem postStateQFI_eq_zero_of_rankOne {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {e : H} (ψ ψ' : H) {E : Ω → (H →L[ℂ] H)} (ω : Ω)
    (hE : E ω = rankOne ℂ e e) : postStateQFI ψ ψ' E ω = 0 := by
  by_cases hp : outcomeProb ψ E ω = 0
  · simp [postStateQFI_def, hp]
  · have hsym_norm : ∀ a b : H, ‖⟪a, b⟫_ℂ‖ = ‖⟪b, a⟫_ℂ‖ := fun a b ↦ by
      rw [← inner_conj_symm a b, Complex.norm_conj]
    have hprob : outcomeProb ψ E ω = ‖⟪e, ψ⟫_ℂ‖ ^ 2 := by
      have h1 : ⟪ψ, E ω ψ⟫_ℂ = ((‖⟪ψ, e⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [hE, rankOne_apply, inner_smul_right, mul_comm, ← inner_conj_symm e ψ,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [outcomeProb_def, h1, Complex.ofReal_re, hsym_norm]
    have hnum1 : (⟪orthDeriv ψ ψ', E ω (orthDeriv ψ ψ')⟫_ℂ).re =
        ‖⟪e, orthDeriv ψ ψ'⟫_ℂ‖ ^ 2 := by
      have h1 : ⟪orthDeriv ψ ψ', E ω (orthDeriv ψ ψ')⟫_ℂ =
          ((‖⟪orthDeriv ψ ψ', e⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [hE, rankOne_apply, inner_smul_right, mul_comm, ← inner_conj_symm e (orthDeriv ψ ψ'),
          Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1, Complex.ofReal_re, hsym_norm]
    have hnum2 : ‖⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ‖ ^ 2 =
        outcomeProb ψ E ω * ‖⟪e, orthDeriv ψ ψ'⟫_ℂ‖ ^ 2 := by
      rw [hE, rankOne_apply, inner_smul_right, norm_mul, mul_pow, hprob,
        hsym_norm (orthDeriv ψ ψ') e]
    rw [postStateQFI_def, hnum1, hnum2]
    field_simp
    ring

end NullPOVMAndRankOne

end Papers.arxiv_2311_06679
