module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "First integrals of
   nonlinear differential equations from nonlocal constants", arXiv:2305.00701 (v1),
   https://arxiv.org/abs/2305.00701v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00701.AffineJacobiSubfamily

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Autonomous Factor Conservation and Concrete ODE Witnesses

This module establishes the general conservation theorem for `nonautonomousFactor` together with
concrete non-vacuity and existence witnesses for the non-autonomous results in Mattia Scomparin's
*"First integrals of nonlinear differential equations from nonlocal constants"*
(`arXiv:2305.00701v1`), all proved under standard Lean axioms:

1. **General `nonautonomousFactor` conservation and witness**: proves the exact pointwise derivative
   identity `hasDerivAt_nonautonomousFactor`, the conservation theorem
   `nonautonomousFactor_eq_const` on open convex intervals, and the global non-degenerate witness
   `nonautonomousFactor_witness`.
2. **Picard–Lindelöf existence for Painlevé–Gambier IV and XX**: constructs genuine local `C²`
   solutions via Mathlib's Picard–Lindelöf theorem in `exists_isPainleveIVSolOn` and
   `exists_isPainleveXXSolOn`, verifying non-degeneracy (`x(0) = 1`, `x'(0) = 0`, `x''(0) ≠ 0`) and
   conservation of `painleveIVNonlocalConst` and `painleveXXNonlocalConst`.
3. **Time-dependent nonlocal integral witness with `ρ₂ ≠ 0` and `ρ₁' ≠ 0`**: establishes
   `timeDepNonlocalIntegral_nonzero_rho2_witness` on a global Jacobi solution with both `ρ₂ ≠ 0`
   and `deriv ρ₁ ≠ 0`.
4. **Additional compatibility, autonomy, and parametric witnesses**: proves
   `ptZeroBbar_eq_of_nucciCompat` (second equality of `\eqref{eq:rBbare}` via Nucci–Tamizhmani
   compatibility), `partialFst_B_eq_zero_of_ptZero_compatibility` (explaining why `∂_t φ = 0`
   factorization requires `∂_t B = 0` whereas Theorem `\ref{teo:xxffx}` works for general
   `∂_t B ≠ 0`), `partialFst_B_eq_zero_of_partialFst_lam_eq_pos` (the `+e^φ B` companion to Remark
   `\ref{rem:1}`), `affineSolr_counterexample_c1_neg_two` (showing `c3Bar = 0` is strictly
   necessary for `affineExplicitSol` even when `c1Bar = -2` preserves compatibility),
   `ptZeroBbar_compatibility_witness` (non-vacuity for `ptZeroBbar_compatibility`), and
   `nonautonomousPtZeroIntegralNeg_nonvacuity_witness` (non-vacuity for
   `nonautonomousPtZeroIntegralNeg_eq_const`).

## Main declarations

* `hasDerivAt_nonautonomousFactor`, `nonautonomousFactor_eq_const`, `nonautonomousFactor_witness`:
  derivative identity, conservation theorem, and global witness for `nonautonomousFactor`.
* `exists_isPainleveIVSolOn`, `exists_isPainleveXXSolOn`: local `C²` solution existence and
  nonlocal-constant conservation for Painlevé–Gambier IV and XX via Picard–Lindelöf.
* `timeDepNonlocalIntegral_nonzero_rho2_witness`: global non-vacuity witness for
  `timeDepNonlocalIntegral_eq_const` and `timeDepLocalIntegral_eq_const` with `ρ₂ ≠ 0` and
  `deriv ρ₁ ≠ 0`.
* `ptZeroBbar_eq_of_nucciCompat`, `partialFst_B_eq_zero_of_ptZero_compatibility`,
  `partialFst_B_eq_zero_of_partialFst_lam_eq_pos`, `affineSolr_counterexample_c1_neg_two`,
  `ptZeroBbar_compatibility_witness`, `nonautonomousPtZeroIntegralNeg_nonvacuity_witness`:
  Nucci–Tamizhmani representation of `ptZeroBbar`, `∂_t B = 0` necessity in the `I_±`
  factorization, `+e^φ B` autonomy companion, `c1Bar = -2`, `c3Bar ≠ 0` parametric
  counterexample, and non-vacuity witnesses for `ptZeroBbar_compatibility` and
  `nonautonomousPtZeroIntegralNeg_eq_const`.

## Source correspondence

* `scomparin_nonlocal_jacobi.tex` (`arXiv:2305.00701v1`, Section 3,
  Subsections 3.1, 3.2, and 3.2.1):
  * `\eqref{eq:mkj}`–`\eqref{eq:klk}` (lines 283–326): `hasDerivAt_nonautonomousFactor`,
    `nonautonomousFactor_eq_const`, `nonautonomousFactor_witness`.
  * `\eqref{eq:rBbare}`–`\eqref{eq:ddddsd}` (lines 371–390): `ptZeroBbar_eq_of_nucciCompat`,
    `ptZeroBbar_compatibility_witness`, `partialFst_B_eq_zero_of_ptZero_compatibility`.
  * Theorem `\ref{teo:xxffx}` and Remark `\ref{rem:1}` (lines 393–417):
    `nonautonomousPtZeroIntegralNeg_nonvacuity_witness`,
    `partialFst_B_eq_zero_of_partialFst_lam_eq_pos`.
  * `\eqref{eq:Painlevesd}`–`\eqref{eq:Painlevesgfgfd}` (lines 426–452):
    `exists_isPainleveIVSolOn`, `exists_isPainleveXXSolOn`.
  * Theorem `\ref{teo:xxkjkffx}` and Remark `\ref{rem:df}` (lines 491–511):
    `timeDepNonlocalIntegral_nonzero_rho2_witness`.
  * Subsection 3.2.1 `\eqref{eq:solr}` (lines 588–592): `affineSolr_counterexample_c1_neg_two`.

## Formalization notes

* `affineSolr_counterexample_c1_neg_two`: constructs an explicit witness with `c1Bar = -2` and
  `c3Bar = 1` where the compatibility PDE and conserved integral hold identically, yet the
  parametric Jacobi ODE fails at `t = 1`, illustrating that the side condition `c3Bar = 0` is
  needed in the affine-exponential explicit solution even when `c1Bar = -2` satisfies compatibility.
* `partialFst_B_eq_zero_of_ptZero_compatibility`: proves that under the `∂_t φ = 0` compatibility
  system with `a = exp(-φ / 2)`, `B = b * Bbar`, and `σ² = 1`, both `Bbar` and `B` must be
  time-independent (`∂_t Bbar = 0` and `∂_t B = 0`), clarifying why the `I_±` factorization requires
  an autonomous `B`.
* `partialFst_B_eq_zero_of_partialFst_lam_eq_pos`: establishes the companion `+e^φ B` autonomy
  criterion and local first-integral reduction when `∂_t φ = 0`, `∂_x λ = e^φ B`, and
  `∂_t λ(t, x) = ψ'(t)`.
-/

@[expose] public section

namespace Papers.arxiv_2305_00701

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. General `nonautonomousFactor` Conservation and Witness -/

section NonautonomousFactorConservation

private lemma hasDerivAt_exp_integral {Ω : Set (ℝ × ℝ)} {b : ℝ × ℝ → ℝ} (hb : ContinuousOn b Ω)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) (hx : ContinuousOn x J)
    (hmap : ∀ τ ∈ J, (τ, x τ) ∈ Ω) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) (σ : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (σ * ∫ τ in t₀..s, b (τ, x τ)))
      (σ * b (t, x t) * Real.exp (σ * ∫ τ in t₀..t, b (τ, x τ))) t := by
  have hbcomp : ContinuousOn (fun τ ↦ b (τ, x τ)) J :=
    hb.comp (continuous_id.continuousOn.prodMk hx) hmap
  have hint : HasDerivAt (fun s ↦ ∫ τ in t₀..s, b (τ, x τ)) (b (t, x t)) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hbcomp.mono (hJc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
      (hbcomp.stronglyMeasurableAtFilter hJ t ht)
      (hbcomp.continuousAt (hJ.mem_nhds ht))
  convert (hint.const_mul σ).exp using 1
  ring

/-- **Pointwise derivative identity for `nonautonomousFactor`**: along a `C²` curve `x` on open
convex `J` mapping into open `Ω`, when `a, φ, Bbar` are `C¹` on `Ω`, `b` is continuous on `Ω`,
`a = exp(-φ / 2)` and `B = b * Bbar` on `Ω`, `σ² = 1`, and `nonautonomousCompatibilitySystem`
holds on `Ω`, the time derivative of `nonautonomousFactor Bbar a φ b x t₀ σ` at `t ∈ J` equals
`jacobiResidual φ B x t * exp(φ(t, x(t)) / 2) * exp(σ ∫_{t₀}^t b(τ, x(τ)) dτ)`. -/
theorem hasDerivAt_nonautonomousFactor {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a φ b B Bbar : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ 1 a Ω) (hφ : ContDiffOn ℝ 1 φ Ω)
    (hBbar : ContDiffOn ℝ 1 Bbar Ω) (hb : ContinuousOn b Ω)
    (ha_eq : ∀ p ∈ Ω, a p = Real.exp (-φ p / 2))
    (hB_eq : ∀ p ∈ Ω, B p = b p * Bbar p) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hsys : nonautonomousCompatibilitySystem a φ b Bbar σ Ω)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) (hx : ContDiffOn ℝ 2 x J)
    (hmap : ∀ s ∈ J, (s, x s) ∈ Ω) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivAt (nonautonomousFactor Bbar a φ b x t₀ σ)
      (jacobiResidual φ B x t * Real.exp (φ (t, x t) / 2) *
        Real.exp (σ * ∫ τ in t₀..t, b (τ, x τ))) t := by
  have hx1_cd : ContDiffOn ℝ 1 x J := hx.of_le one_le_two
  have hx_at : ContDiffAt ℝ 2 x t := hx.contDiffAt (hJ.mem_nhds ht)
  have hx1 : HasDerivAt x (deriv x t) t := (hx_at.differentiableAt two_ne_zero).hasDerivAt
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hx_at.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hpt : (t, x t) ∈ Ω := hmap t ht
  have hBbar_d : HasDerivAt (fun s ↦ Bbar (s, x s))
      (partialFst Bbar (t, x t) + partialSnd Bbar (t, x t) * deriv x t) t :=
    hasDerivAt_comp_graph_real hΩ hBbar hpt hx1
  have hvel_d : HasDerivAt (fun s ↦ deriv x s + σ * Bbar (s, x s))
      (deriv (deriv x) t + σ * (partialFst Bbar (t, x t) + partialSnd Bbar (t, x t) * deriv x t))
      t :=
    hx2.fun_add (hBbar_d.const_mul σ)
  have hk_cd : ContDiffOn ℝ 1 (fun q ↦ a q * Real.exp (φ q)) Ω := ha.mul hφ.exp
  have hk_eq : EqOn (fun q ↦ a q * Real.exp (φ q)) (fun q ↦ Real.exp (φ q / 2)) Ω := by
    intro q hq
    dsimp only
    rw [ha_eq q hq, ← Real.exp_add]
    congr 1
    ring
  have hφ_d : HasDerivAt (fun s ↦ φ (s, x s))
      (partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t) t :=
    hasDerivAt_comp_graph_real hΩ hφ hpt hx1
  have hk_d : HasDerivAt (fun s ↦ a (s, x s) * Real.exp (φ (s, x s)))
      (Real.exp (φ (t, x t) / 2) *
        ((1 / 2) * (partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t))) t := by
    have hev : (fun s ↦ a (s, x s) * Real.exp (φ (s, x s))) =ᶠ[𝓝 t]
        fun s ↦ Real.exp (φ (s, x s) / 2) := by
      filter_upwards [hJ.mem_nhds ht] with s hs
      exact hk_eq (hmap s hs)
    have hcomp : HasDerivAt (fun s ↦ Real.exp (φ (s, x s) / 2))
        (Real.exp (φ (t, x t) / 2) *
          ((1 / 2) * (partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t))) t := by
      convert (hφ_d.div_const 2).exp using 1
      ring
    exact hcomp.congr_of_eventuallyEq hev
  have hE_d := hasDerivAt_exp_integral hb hJ hJc hx1_cd.continuousOn hmap ht₀ ht σ
  have hprod := (hvel_d.fun_mul hk_d).fun_mul hE_d
  have hfun : (fun s ↦
      (deriv x s + σ * Bbar (s, x s)) * (a (s, x s) * Real.exp (φ (s, x s))) *
        Real.exp (σ * ∫ τ in t₀..s, b (τ, x τ))) =
      nonautonomousFactor Bbar a φ b x t₀ σ := by
    ext s
    rw [nonautonomousFactor_def]
    ring
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  have hdd := deriv_prod_eq_of_nonautonomousCompatibilitySystem hΩ ha hφ hBbar hsys hJ hx1_cd
    hmap ht
  have hk_Bbar : HasDerivAt (fun s ↦ a (s, x s) * Real.exp (φ (s, x s)) * Bbar (s, x s))
      (deriv (fun τ ↦ a (τ, x τ) * Real.exp (φ (τ, x τ)) * Bbar (τ, x τ)) t) t :=
    (hasDerivAt_comp_graph_real hΩ (hk_cd.mul hBbar) hpt hx1).differentiableAt.hasDerivAt
  have hk_Bbar_prod : HasDerivAt
      (fun s ↦ (a (s, x s) * Real.exp (φ (s, x s))) * Bbar (s, x s))
      (Real.exp (φ (t, x t) / 2) *
          ((1 / 2) * (partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t)) *
          Bbar (t, x t) +
        (a (t, x t) * Real.exp (φ (t, x t))) *
          (partialFst Bbar (t, x t) + partialSnd Bbar (t, x t) * deriv x t)) t :=
    hk_d.fun_mul hBbar_d
  have ha_eφ : a (t, x t) * Real.exp (φ (t, x t)) = Real.exp (φ (t, x t) / 2) := hk_eq hpt
  have hchain : deriv (fun τ ↦ a (τ, x τ) * Real.exp (φ (τ, x τ)) * Bbar (τ, x τ)) t =
      Real.exp (φ (t, x t) / 2) *
          ((1 / 2) * (partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t)) *
          Bbar (t, x t) +
        Real.exp (φ (t, x t) / 2) *
          (partialFst Bbar (t, x t) + partialSnd Bbar (t, x t) * deriv x t) := by
    have hu := hk_Bbar.unique hk_Bbar_prod
    rwa [ha_eφ] at hu
  have hpa :
      partialFst a (t, x t) = -(1 / 2) * Real.exp (-φ (t, x t) / 2) * partialFst φ (t, x t) := by
    rw [partialFst_congrOn hΩ hpt ha_eq, partialFst_def]
    have hφt_d : HasDerivAt (fun s ↦ φ (s, x t)) (partialFst φ (t, x t)) t :=
      (hφ.differentiableAt_fst hΩ le_rfl hpt).hasDerivAt
    rw [((hφt_d.fun_neg.div_const 2).exp).deriv]
    ring
  have hpa_eφ : partialFst a (t, x t) * Real.exp (φ (t, x t)) =
      -(1 / 2) * partialFst φ (t, x t) * Real.exp (φ (t, x t) / 2) := by
    rw [hpa]
    have hexp : Real.exp (-φ (t, x t) / 2) * Real.exp (φ (t, x t)) =
        Real.exp (φ (t, x t) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linear_combination -(1 / 2) * partialFst φ (t, x t) * hexp
  rw [hchain] at hdd
  set E := Real.exp (σ * ∫ τ in t₀..t, b (τ, x τ))
  set H := Real.exp (φ (t, x t) / 2)
  have hBbar_lin :
      H * ((1 / 2) * (partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t)) * Bbar (t, x t) +
        H * (partialFst Bbar (t, x t) + partialSnd Bbar (t, x t) * deriv x t) =
      ((1 / 2) * σ * partialFst φ (t, x t) - b (t, x t)) * H * deriv x t := by
    have hdd' :
        H * ((1 / 2) * (partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t)) *
            Bbar (t, x t) +
          H * (partialFst Bbar (t, x t) + partialSnd Bbar (t, x t) * deriv x t) =
        -σ * (partialFst a (t, x t) * Real.exp (φ (t, x t)) +
          σ * (a (t, x t) * Real.exp (φ (t, x t))) * b (t, x t)) * deriv x t := by
      linear_combination hdd
    rw [hdd', hpa_eφ, ha_eφ]
    linear_combination -(b (t, x t) * H * deriv x t) * hσ
  rw [jacobiResidual_def, hB_eq (t, x t) hpt, ha_eφ]
  linear_combination
    σ * E * hBbar_lin +
      ((1 / 2) * partialFst φ (t, x t) * H * deriv x t +
        b (t, x t) * Bbar (t, x t) * H) * E * hσ

/-- **Conservation of `nonautonomousFactor`**: under the hypotheses of
`hasDerivAt_nonautonomousFactor` together with `IsJacobiSolOn φ B x J`, `nonautonomousFactor` takes
the same value at all `t₁, t₂ ∈ J`. -/
theorem nonautonomousFactor_eq_const {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a φ b B Bbar : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ 1 a Ω) (hφ : ContDiffOn ℝ 1 φ Ω)
    (hBbar : ContDiffOn ℝ 1 Bbar Ω) (hb : ContinuousOn b Ω)
    (ha_eq : ∀ p ∈ Ω, a p = Real.exp (-φ p / 2))
    (hB_eq : ∀ p ∈ Ω, B p = b p * Bbar p) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hsys : nonautonomousCompatibilitySystem a φ b Bbar σ Ω)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hsol : IsJacobiSolOn φ B x J) (hmap : ∀ s ∈ J, (s, x s) ∈ Ω)
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    nonautonomousFactor Bbar a φ b x t₀ σ t₁ = nonautonomousFactor Bbar a φ b x t₀ σ t₂ := by
  have hd : ∀ t ∈ J, HasDerivAt (nonautonomousFactor Bbar a φ b x t₀ σ) 0 t := fun t ht ↦ by
    have h := hasDerivAt_nonautonomousFactor hΩ ha hφ hBbar hb ha_eq hB_eq hσ hsys hJ hJc
      hsol.1 hmap ht₀ ht
    rwa [hsol.2 t ht, zero_mul, zero_mul] at h
  exact hJ.is_const_of_deriv_eq_zero hJc.isPreconnected
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

/-- **Concrete global non-degenerate witness for `nonautonomousFactor_eq_const`**: with
`φ(t, x) = t`, `a(t, x) = exp(-t / 2)`, `Bbar(t, x) = exp(-t / 2)`, `b(t, x) = 1 / 2`,
`B(t, x) = (1 / 2) exp(-t / 2)`, `σ = 1`, and `x(t) = 2 exp(-t / 2) - exp(-t)` on `univ`,
`x` solves `IsJacobiSolOn φ B x univ`, the planar compatibility system holds on `univ`, and
`nonautonomousFactor Bbar a φ b x 0 1 t = 1` for all `t : ℝ`. -/
theorem nonautonomousFactor_witness :
    let φ : ℝ × ℝ → ℝ := fun q ↦ q.1
    let a : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-q.1 / 2)
    let Bbar : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-q.1 / 2)
    let b : ℝ × ℝ → ℝ := fun _ ↦ 1 / 2
    let B : ℝ × ℝ → ℝ := fun q ↦ (1 / 2) * Real.exp (-q.1 / 2)
    let x : ℝ → ℝ := fun t ↦ 2 * Real.exp (-t / 2) - Real.exp (-t)
    IsJacobiSolOn φ B x univ ∧
      nonautonomousCompatibilitySystem a φ b Bbar 1 univ ∧
      ∀ t : ℝ, nonautonomousFactor Bbar a φ b x 0 1 t = 1 := by
  intro φ a Bbar b B x
  have hdx : ∀ t : ℝ, deriv x t = -Real.exp (-t / 2) + Real.exp (-t) := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp (-s / 2)) (-Real.exp (-t / 2)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) t := by
        convert ((hasDerivAt_id' t).fun_neg.div_const 2) using 1
        ring
      convert (hlin.exp.const_mul 2) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      convert (hasDerivAt_id' t).fun_neg.exp using 1
      ring
    convert (h1.fun_sub h2).deriv using 1
    ring
  have hddx : ∀ t : ℝ, deriv (deriv x) t = (1 / 2) * Real.exp (-t / 2) - Real.exp (-t) :=
    fun t ↦ by
      have hfun : deriv x = fun s : ℝ ↦ -Real.exp (-s / 2) + Real.exp (-s) := funext hdx
      rw [hfun]
      have h1 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s / 2)) ((1 / 2) * Real.exp (-t / 2)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) t := by
          convert ((hasDerivAt_id' t).fun_neg.div_const 2) using 1
          ring
        convert hlin.exp.fun_neg using 1
        ring
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        convert (hasDerivAt_id' t).fun_neg.exp using 1
        ring
      exact (h1.fun_add h2).deriv
  have hjac : IsJacobiSolOn φ B x univ := by
    refine ⟨((contDiff_const.mul (contDiff_id.neg.div_const 2).exp).sub
      contDiff_id.neg.exp).contDiffOn, fun t _ ↦ ?_⟩
    rw [jacobiResidual_def, hddx t, hdx t, partialSnd_fst, partialFst_fst]
    dsimp only [B]
    ring
  have hpa : ∀ q : ℝ × ℝ, partialFst a q = -(1 / 2) * Real.exp (-q.1 / 2) := fun q ↦ by
    rw [partialFst_def]
    have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) q.1 := by
      convert ((hasDerivAt_id' q.1).fun_neg.div_const 2) using 1
      ring
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2)) (-(1 / 2) * Real.exp (-q.1 / 2)) q.1 := by
      convert hlin.exp using 1
      ring
    exact hd.deriv
  have hk_eq : (fun q : ℝ × ℝ ↦ a q * Real.exp (φ q) * Bbar q) = fun _ ↦ (1 : ℝ) := by
    ext q
    dsimp only [a, φ, Bbar]
    rw [← Real.exp_add, ← Real.exp_add, show -q.1 / 2 + q.1 + -q.1 / 2 = 0 by ring, Real.exp_zero]
  have hsys : nonautonomousCompatibilitySystem a φ b Bbar 1 univ := fun q _ ↦ by
    rw [hk_eq, partialFst_const, partialSnd_const, hpa q]
    exact ⟨rfl, by ring⟩
  refine ⟨hjac, hsys, fun t ↦ ?_⟩
  rw [nonautonomousFactor_def, hdx t]
  dsimp only [Bbar, a, φ, b]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  have h1 : -Real.exp (-t / 2) + Real.exp (-t) + Real.exp (-t / 2) = Real.exp (-t) := by ring
  rw [h1, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    show -t + -t / 2 + t + 1 * (t * (1 / 2)) = 0 by ring, Real.exp_zero]

end NonautonomousFactorConservation

/-! ### 2. Picard–Lindelöf Existence for Painlevé–Gambier IV and XX -/

section PainleveExistence

private lemma contDiffOn_Ioo_of_hasDerivWithinAt_Icc {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {n : ℕ∞}
    {u : Set (ℝ × ℝ × ℝ)} (hF : ContDiffOn ℝ n F u) {ε : ℝ}
    {α : ℝ → ℝ × ℝ × ℝ}
    (hα : ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt α (F (α t)) (Icc (-ε) ε) t)
    (hmem : MapsTo α (Icc (-ε) ε) u) :
    ContDiffOn ℝ n α (Ioo (-ε) ε) := by
  have hF_on : ContDiffOn ℝ n (Function.uncurry (fun (_ : ℝ) ↦ F)) (Icc (-ε) ε ×ˢ u) :=
    hF.comp contDiffOn_snd fun _ hp ↦ hp.2
  have hIcc : ContDiffOn ℝ n α (Icc (-ε) ε) :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt hF_on hα hmem
  exact hIcc.mono Ioo_subset_Icc_self

private lemma hasDerivAt_components_of_Ioo {ε : ℝ} {α : ℝ → ℝ × ℝ × ℝ}
    {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hα : ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt α (F (α t)) (Icc (-ε) ε) t)
    {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    HasDerivAt (fun s ↦ (α s).1) (F (α t)).1 t ∧
      HasDerivAt (fun s ↦ (α s).2.1) (F (α t)).2.1 t ∧
      HasDerivAt (fun s ↦ (α s).2.2) (F (α t)).2.2 t := by
  have hnhds : Icc (-ε) ε ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hd : HasDerivAt α (F (α t)) t := (hα t (Ioo_subset_Icc_self ht)).hasDerivAt hnhds
  refine ⟨?_, ?_, ?_⟩
  · exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hd
  · have h2 : HasDerivAt (fun s ↦ (α s).2) (F (α t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hd
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
  · have h2 : HasDerivAt (fun s ↦ (α s).2) (F (α t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hd
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2

/-- **Local solution existence for Painlevé–Gambier IV**: by Picard–Lindelöf applied to
`F(t, x, v) = (1, v, 6 x² + t)` at `(0, 1, 0)`, there exists a `C²` solution `x` on an open
convex interval `J = (-ε, ε)` with `0 ∈ J`, `x(0) = 1`, `x'(0) = 0`, `x''(0) = 6`, and
`painleveIVNonlocalConst x 0` constant on `J`. -/
theorem exists_isPainleveIVSolOn :
    ∃ (x : ℝ → ℝ) (J : Set ℝ), IsOpen J ∧ Convex ℝ J ∧ (0 : ℝ) ∈ J ∧
      IsPainleveIVSolOn x J ∧ x 0 = 1 ∧ deriv x 0 = 0 ∧ deriv (deriv x) 0 = 6 ∧
      ∀ t₁ ∈ J, ∀ t₂ ∈ J, painleveIVNonlocalConst x 0 t₁ = painleveIVNonlocalConst x 0 t₂ := by
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (1, p.2.2, 6 * p.2.1 ^ 2 + p.1)
  have hF_cd : ContDiff ℝ 2 F :=
    contDiff_const.prodMk
      (contDiff_snd.snd.prodMk
        ((contDiff_const.mul (contDiff_snd.fst.pow 2)).add contDiff_fst))
  obtain ⟨ε, hε, a, r, L, K, hr, hPL⟩ :=
    IsPicardLindelof.of_contDiffAt_one (hF_cd.of_le one_le_two).contDiffAt
      (x₀ := ((0 : ℝ), 1, 0))
  obtain ⟨α, hα0, hα_deriv⟩ :=
    (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt
      (x := ((0 : ℝ), 1, 0)) (Metric.mem_closedBall_self hr.le)
  have hα0' : α 0 = (0, 1, 0) := hα0
  have hα_deriv' : ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt α (F (α t)) (Icc (-ε) ε) t := by
    intro t ht
    have ht' : t ∈ Icc ((0 : ℝ) - ε) ((0 : ℝ) + ε) := by simpa using ht
    have hd := hα_deriv t ht'
    simpa using hd
  let J : Set ℝ := Ioo (-ε) ε
  let x : ℝ → ℝ := fun t ↦ (α t).2.1
  have hJ_open : IsOpen J := isOpen_Ioo
  have hJ_conv : Convex ℝ J := convex_Ioo (-ε) ε
  have h0J : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hε, hε⟩
  have hα_cd : ContDiffOn ℝ 2 α J :=
    contDiffOn_Ioo_of_hasDerivWithinAt_Icc hF_cd.contDiffOn hα_deriv' (mapsTo_univ α _)
  have hx_cd : ContDiffOn ℝ 2 x J := hα_cd.snd.fst
  have ht_id : ∀ t ∈ J, (α t).1 = t := by
    have hdiff : ∀ t ∈ J, HasDerivAt (fun s ↦ (α s).1 - s) 0 t := fun t ht ↦ by
      have hc := (hasDerivAt_components_of_Ioo hα_deriv' ht).1
      simpa [F] using hc.fun_sub (hasDerivAt_id t)
    intro t ht
    have hconst := hJ_open.is_const_of_deriv_eq_zero hJ_conv.isPreconnected
      (fun s hs ↦ (hdiff s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hdiff s hs).deriv) ht h0J
    have h01 : (α 0).1 = 0 := by rw [hα0']
    linarith
  have hdx_eq : ∀ t ∈ J, deriv x t = (α t).2.2 := fun t ht ↦
    (hasDerivAt_components_of_Ioo hα_deriv' ht).2.1.deriv
  have hddx_eq : ∀ t ∈ J, deriv (deriv x) t = 6 * x t ^ 2 + t := by
    intro t ht
    have hev : deriv x =ᶠ[𝓝 t] fun s ↦ (α s).2.2 := by
      filter_upwards [hJ_open.mem_nhds ht] with s hs
      exact hdx_eq s hs
    have hd := (hasDerivAt_components_of_Ioo hα_deriv' ht).2.2.congr_of_eventuallyEq hev
    rw [hd.deriv]
    dsimp only [F, x]
    rw [ht_id t ht]
  have hsol : IsPainleveIVSolOn x J := by
    refine ⟨hx_cd, fun t ht ↦ ?_⟩
    rw [painleveIVResidual_def, hddx_eq t ht, sub_self]
  have hx0_val : x 0 = 1 := by
    dsimp only [x]
    rw [hα0']
  have hdx0_val : deriv x 0 = 0 := by
    rw [hdx_eq 0 h0J, hα0']
  have hddx0_val : deriv (deriv x) 0 = 6 := by
    rw [hddx_eq 0 h0J, hx0_val]
    norm_num
  refine ⟨x, J, hJ_open, hJ_conv, h0J, hsol, hx0_val, hdx0_val, hddx0_val, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  exact painleveIVNonlocalConst_eq_const hJ_open hJ_conv hsol h0J ht₁ ht₂

/-- **Local solution existence for Painlevé–Gambier XX**: by Picard–Lindelöf applied to
`F(t, x, v) = (1, v, (1 / 2) x⁻¹ v² + 4 x² + 2 t x)` at `(0, 1, 0)` and shrinking the interval
around `0` so `0 < x(t)`, there exists a positive `C²` solution `x` on an open convex interval
`J = (-ε, ε)` with `0 ∈ J`, `x(0) = 1`, `x'(0) = 0`, `x''(0) = 4`, and
`painleveXXNonlocalConst x 0` constant on `J`. -/
theorem exists_isPainleveXXSolOn :
    ∃ (x : ℝ → ℝ) (J : Set ℝ), IsOpen J ∧ Convex ℝ J ∧ (0 : ℝ) ∈ J ∧
      IsPainleveXXSolOn x J ∧ x 0 = 1 ∧ deriv x 0 = 0 ∧ deriv (deriv x) 0 = 4 ∧
      ∀ t₁ ∈ J, ∀ t₂ ∈ J, painleveXXNonlocalConst x 0 t₁ = painleveXXNonlocalConst x 0 t₂ := by
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun p ↦ (1, p.2.2, (1 / 2) * p.2.1⁻¹ * p.2.2 ^ 2 + 4 * p.2.1 ^ 2 + 2 * p.1 * p.2.1)
  let U : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.1}
  have hF_cd : ContDiffOn ℝ 2 F U := by
    refine contDiffOn_const.prodMk (contDiffOn_snd.snd.prodMk ?_)
    have hx_ne : ∀ p ∈ U, p.2.1 ≠ 0 := fun _ hp ↦ ne_of_gt hp
    exact (((contDiffOn_const.mul (contDiffOn_snd.fst.inv hx_ne)).mul
      (contDiffOn_snd.snd.pow 2)).add (contDiffOn_const.mul (contDiffOn_snd.fst.pow 2))).add
      ((contDiffOn_const.mul contDiffOn_fst).mul contDiffOn_snd.fst)
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_snd.fst
  have hp0_mem : ((0 : ℝ), 1, 0) ∈ U := by norm_num [U]
  have hF_at : ContDiffAt ℝ 1 F ((0 : ℝ), 1, 0) :=
    (hF_cd.of_le one_le_two).contDiffAt (hU_open.mem_nhds hp0_mem)
  obtain ⟨ε₀, hε₀, a, r, L, K, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hF_at
  obtain ⟨α, hα0, hα_deriv⟩ :=
    (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt
      (x := ((0 : ℝ), 1, 0)) (Metric.mem_closedBall_self hr.le)
  have hα0' : α 0 = (0, 1, 0) := hα0
  have hα_deriv₀ : ∀ t ∈ Icc (-ε₀) ε₀, HasDerivWithinAt α (F (α t)) (Icc (-ε₀) ε₀) t := by
    intro t ht
    have ht' : t ∈ Icc ((0 : ℝ) - ε₀) ((0 : ℝ) + ε₀) := by simpa using ht
    have hd := hα_deriv t ht'
    simpa using hd
  have hcont0 : ContinuousAt (fun t ↦ (α t).2.1) 0 := by
    have hca : ContinuousWithinAt α (Icc (-ε₀) ε₀) 0 :=
      (hα_deriv₀ 0 ⟨neg_nonpos.mpr hε₀.le, hε₀.le⟩).continuousWithinAt
    have hca_at : ContinuousAt α 0 := hca.continuousAt (Icc_mem_nhds (neg_lt_zero.mpr hε₀) hε₀)
    exact hca_at.snd.fst
  have hev_pos : ∀ᶠ t in 𝓝 (0 : ℝ), (0 : ℝ) < (α t).2.1 :=
    tendsto_const_nhds.eventually_lt hcont0.tendsto (by rw [hα0']; norm_num)
  obtain ⟨l, u, ⟨hl0, hu0⟩, hsub_pos⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev_pos
  let ε : ℝ := min ε₀ (min (-l / 2) (u / 2))
  have hε : 0 < ε := lt_min hε₀ (lt_min (half_pos (neg_pos.mpr hl0)) (half_pos hu0))
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have hIcc_sub : Icc (-ε) ε ⊆ Icc (-ε₀) ε₀ := Icc_subset_Icc (neg_le_neg hε_le) hε_le
  have hIcc_pos : ∀ t ∈ Icc (-ε) ε, 0 < (α t).2.1 := fun t ht ↦ by
    have h1 : -ε ≤ t := ht.1
    have h2 : t ≤ ε := ht.2
    have h3 : ε ≤ -l / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h4 : ε ≤ u / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    exact hsub_pos ⟨by linarith, by linarith⟩
  have hα_deriv' : ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt α (F (α t)) (Icc (-ε) ε) t := fun t ht ↦
    (hα_deriv₀ t (hIcc_sub ht)).mono hIcc_sub
  let J : Set ℝ := Ioo (-ε) ε
  let x : ℝ → ℝ := fun t ↦ (α t).2.1
  have hJ_open : IsOpen J := isOpen_Ioo
  have hJ_conv : Convex ℝ J := convex_Ioo (-ε) ε
  have h0J : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hε, hε⟩
  have hα_cd : ContDiffOn ℝ 2 α J :=
    contDiffOn_Ioo_of_hasDerivWithinAt_Icc hF_cd hα_deriv' (fun t ht ↦ hIcc_pos t ht)
  have hx_cd : ContDiffOn ℝ 2 x J := hα_cd.snd.fst
  have ht_id : ∀ t ∈ J, (α t).1 = t := by
    have hdiff : ∀ t ∈ J, HasDerivAt (fun s ↦ (α s).1 - s) 0 t := fun t ht ↦ by
      have hc := (hasDerivAt_components_of_Ioo hα_deriv' ht).1
      simpa [F] using hc.fun_sub (hasDerivAt_id t)
    intro t ht
    have hconst := hJ_open.is_const_of_deriv_eq_zero hJ_conv.isPreconnected
      (fun s hs ↦ (hdiff s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hdiff s hs).deriv) ht h0J
    have h01 : (α 0).1 = 0 := by rw [hα0']
    linarith
  have hdx_eq : ∀ t ∈ J, deriv x t = (α t).2.2 := fun t ht ↦
    (hasDerivAt_components_of_Ioo hα_deriv' ht).2.1.deriv
  have hddx_eq : ∀ t ∈ J, deriv (deriv x) t =
      (1 / 2) * (x t)⁻¹ * deriv x t ^ 2 + 4 * x t ^ 2 + 2 * t * x t := by
    intro t ht
    have hev : deriv x =ᶠ[𝓝 t] fun s ↦ (α s).2.2 := by
      filter_upwards [hJ_open.mem_nhds ht] with s hs
      exact hdx_eq s hs
    have hd := (hasDerivAt_components_of_Ioo hα_deriv' ht).2.2.congr_of_eventuallyEq hev
    rw [hd.deriv]
    dsimp only [F, x]
    rw [ht_id t ht, hdx_eq t ht]
  have hx_pos : ∀ t ∈ J, 0 < x t := fun t ht ↦ hIcc_pos t (Ioo_subset_Icc_self ht)
  have hsol : IsPainleveXXSolOn x J := by
    refine ⟨hx_cd, hx_pos, fun t ht ↦ ?_⟩
    rw [painleveXXResidual_def, hddx_eq t ht]
    ring
  have hx0_val : x 0 = 1 := by
    dsimp only [x]
    rw [hα0']
  have hdx0_val : deriv x 0 = 0 := by
    rw [hdx_eq 0 h0J, hα0']
  have hddx0_val : deriv (deriv x) 0 = 4 := by
    rw [hddx_eq 0 h0J, hx0_val, hdx0_val]
    norm_num
  refine ⟨x, J, hJ_open, hJ_conv, h0J, hsol, hx0_val, hdx0_val, hddx0_val, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  exact painleveXXNonlocalConst_eq_const hJ_open hJ_conv hsol h0J ht₁ ht₂

end PainleveExistence

/-! ### 3. Time-Dependent Nonlocal Integral Witness with `ρ₂ ≠ 0` and `ρ₁' ≠ 0` -/

section TimeDependentWitness

/-- **Global non-vacuity witness for `timeDepNonlocalIntegral_eq_const` and
`timeDepLocalIntegral_eq_const` with both `ρ₂ ≠ 0` and `deriv ρ₁ ≠ 0`**: on `ℝ` (`univ`), with
`φ(t, x) = t`, `ρ₁(y) = y / 4`, `ρ₂(y) = -y / 4`,
`B(t, x) = (x / 4) exp(-t / 2) - (x / 4) exp(-t)`, and `x(t) = exp(exp(-t / 2))`:
1. `x` solves `IsJacobiSolOn φ B x univ`.
2. For all `t : ℝ`, `ρ₁(x(t)) ≠ 0`, `ρ₂(x(t)) ≠ 0`, and `deriv ρ₁(x(t)) ≠ 0`.
3. Every compatibility hypothesis of `timeDepNonlocalIntegral_eq_const` holds on `ℝ × {x | x ≠ 0}`
   (and in particular on the open domain `Ω = univ ×ˢ Ioi 0` containing the graph of `x`).
4. `timeDepNonlocalIntegral φ ρ₁ ρ₂ x 0 0 = timeDepNonlocalIntegral φ ρ₁ ρ₂ x 0 1`, and the
   corresponding local integral `timeDepLocalIntegral_eq_const` holds with
   `ψ(t) = t + 2 exp(-t / 2)`. -/
theorem timeDepNonlocalIntegral_nonzero_rho2_witness :
    let φ : ℝ × ℝ → ℝ := fun q ↦ q.1
    let ρ₁ : ℝ → ℝ := fun y ↦ y / 4
    let ρ₂ : ℝ → ℝ := fun y ↦ -y / 4
    let B : ℝ × ℝ → ℝ := fun q ↦ (q.2 / 4) * Real.exp (-q.1 / 2) - (q.2 / 4) * Real.exp (-q.1)
    let x : ℝ → ℝ := fun t ↦ Real.exp (Real.exp (-t / 2))
    IsJacobiSolOn φ B x univ ∧
      (∀ t : ℝ, ρ₁ (x t) ≠ 0 ∧ ρ₂ (x t) ≠ 0 ∧ deriv ρ₁ (x t) ≠ 0) ∧
      (∀ p : ℝ × ℝ, p.2 ≠ 0 →
        partialFst φ p ≠ 0 ∧
          thetaFactor φ p ≠ 0 ∧
          B p * Real.exp (φ p) = ρ₁ p.2 * Real.exp (φ p / 2) + ρ₂ p.2 ∧
          partialFst (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) p = 0 ∧
          partialSnd (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) p +
            (partialFst (partialFst φ) p / partialFst φ p) * Real.exp (φ p / 2) +
            (thetaFactor φ p / 2) * (ρ₂ p.2 / ρ₁ p.2) = 0) ∧
      timeDepNonlocalIntegral φ ρ₁ ρ₂ x 0 0 = timeDepNonlocalIntegral φ ρ₁ ρ₂ x 0 1 ∧
      let ψ : ℝ → ℝ := fun t ↦ t + 2 * Real.exp (-t / 2)
      (deriv x 0 * Real.exp (φ (0, x 0) / 2) + 2 * ρ₁ (x 0) / thetaFactor φ (0, x 0)) *
          Real.exp (ψ 0 / 2) =
        (deriv x 1 * Real.exp (φ (1, x 1) / 2) + 2 * ρ₁ (x 1) / thetaFactor φ (1, x 1)) *
          Real.exp (ψ 1 / 2) := by
  intro φ ρ₁ ρ₂ B x
  have hdx : ∀ t : ℝ, deriv x t = -(1 / 2) * Real.exp (-t / 2) * x t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) t := by
      convert ((hasDerivAt_id' t).fun_neg.div_const 2) using 1
      ring
    convert hlin.exp.exp.deriv using 1
    dsimp only [x]
    ring
  have hddx : ∀ t : ℝ,
      deriv (deriv x) t = ((1 / 4) * Real.exp (-t / 2) + (1 / 4) * Real.exp (-t)) * x t :=
    fun t ↦ by
      have hfun : deriv x = fun s : ℝ ↦ -(1 / 2) * Real.exp (-s / 2) * x s := funext hdx
      rw [hfun]
      have h1 : HasDerivAt (fun s : ℝ ↦ -(1 / 2) * Real.exp (-s / 2))
          ((1 / 4) * Real.exp (-t / 2)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) t := by
          convert ((hasDerivAt_id' t).fun_neg.div_const 2) using 1
          ring
        convert (hlin.exp.const_mul (-(1 / 2))) using 1
        ring
      have h2 : HasDerivAt x (-(1 / 2) * Real.exp (-t / 2) * x t) t := by
        rw [← hdx t]
        exact (((contDiff_id.neg.div_const 2).exp.exp).differentiable one_ne_zero t).hasDerivAt
      rw [(h1.fun_mul h2).deriv]
      have hexp : Real.exp (-t / 2) * Real.exp (-t / 2) = Real.exp (-t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      linear_combination (1 / 4) * x t * hexp
  have hjac : IsJacobiSolOn φ B x univ := by
    refine ⟨((contDiff_id.neg.div_const 2).exp.exp).contDiffOn, fun t _ ↦ ?_⟩
    rw [jacobiResidual_def, hddx t, hdx t, partialSnd_fst, partialFst_fst]
    dsimp only [B]
    ring
  have hdρ₁ : ∀ y : ℝ, deriv ρ₁ y = 1 / 4 := fun y ↦ by
    have hd : HasDerivAt (fun z : ℝ ↦ z / 4) (1 / 4) y := (hasDerivAt_id' y).div_const 4
    exact hd.deriv
  have hnondeg : ∀ t : ℝ, ρ₁ (x t) ≠ 0 ∧ ρ₂ (x t) ≠ 0 ∧ deriv ρ₁ (x t) ≠ 0 := fun t ↦ by
    have hpos : 0 < x t := Real.exp_pos _
    dsimp only [ρ₁, ρ₂]
    rw [hdρ₁ (x t)]
    refine ⟨by linarith, by linarith, by norm_num⟩
  have hθ_eq : ∀ q : ℝ × ℝ, thetaFactor φ q = 1 := fun q ↦ by
    have hpf : partialFst φ = fun _ : ℝ × ℝ ↦ (1 : ℝ) := funext fun r ↦ partialFst_fst r
    rw [thetaFactor_def, hpf, partialFst_const]
    norm_num
  have hquot_eq : (fun q : ℝ × ℝ ↦ 2 * ρ₁ q.2 / thetaFactor φ q) = fun q ↦ q.2 / 2 := by
    ext q
    rw [hθ_eq q]
    dsimp only [ρ₁]
    ring
  have hcompat : ∀ p : ℝ × ℝ, p.2 ≠ 0 →
      partialFst φ p ≠ 0 ∧
        thetaFactor φ p ≠ 0 ∧
        B p * Real.exp (φ p) = ρ₁ p.2 * Real.exp (φ p / 2) + ρ₂ p.2 ∧
        partialFst (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) p = 0 ∧
        partialSnd (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) p +
          (partialFst (partialFst φ) p / partialFst φ p) * Real.exp (φ p / 2) +
          (thetaFactor φ p / 2) * (ρ₂ p.2 / ρ₁ p.2) = 0 := by
    intro p hp0
    have hpf : partialFst φ = fun _ : ℝ × ℝ ↦ (1 : ℝ) := funext fun r ↦ partialFst_fst r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [partialFst_fst]; norm_num
    · rw [hθ_eq p]; norm_num
    · dsimp only [B, φ, ρ₁, ρ₂]
      have he1 : Real.exp (-p.1 / 2) * Real.exp p.1 = Real.exp (p.1 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-p.1) * Real.exp p.1 = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linear_combination (p.2 / 4) * he1 - (p.2 / 4) * he2
    · rw [hquot_eq, partialFst_def]
      exact deriv_const p.1 (p.2 / 2)
    · have hps : partialSnd (fun q : ℝ × ℝ ↦ q.2 / 2) p = 1 / 2 := by
        rw [partialSnd_def]
        exact ((hasDerivAt_id' p.2).div_const 2).deriv
      rw [hquot_eq, hps, hpf, partialFst_const, hθ_eq p]
      dsimp only [ρ₁, ρ₂]
      have hdiv : (-p.2 / 4) / (p.2 / 4) = -1 := by
        field_simp [hp0]
      rw [hdiv]
      ring
  let Ω : Set (ℝ × ℝ) := univ ×ˢ Ioi 0
  have hΩ_open : IsOpen Ω := isOpen_univ.prod isOpen_Ioi
  have hφ_cd : ContDiffOn ℝ 3 φ Ω := contDiff_fst.contDiffOn
  have hρ₁_cd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ρ₁ q.2) Ω :=
    (contDiff_snd.div_const 4).contDiffOn
  have hρ₂_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ρ₂ q.2) Ω :=
    (continuous_snd.neg.div_const 4).continuousOn
  have hmap : ∀ s ∈ (univ : Set ℝ), (s, x s) ∈ Ω := fun s _ ↦
    ⟨mem_univ s, Real.exp_pos _⟩
  have hnonlocal : timeDepNonlocalIntegral φ ρ₁ ρ₂ x 0 0 =
      timeDepNonlocalIntegral φ ρ₁ ρ₂ x 0 1 :=
    timeDepNonlocalIntegral_eq_const hΩ_open hφ_cd hρ₁_cd hρ₂_cont
      (fun p hp ↦ (hcompat p (ne_of_gt hp.2)).1)
      (fun p hp ↦ (hcompat p (ne_of_gt hp.2)).2.1)
      (fun p hp ↦ div_ne_zero (ne_of_gt hp.2) (by norm_num))
      (fun p hp ↦ (hcompat p (ne_of_gt hp.2)).2.2.1)
      (fun p hp ↦ (hcompat p (ne_of_gt hp.2)).2.2.2.1)
      (fun p hp ↦ (hcompat p (ne_of_gt hp.2)).2.2.2.2) isOpen_univ convex_univ hjac hmap
      (mem_univ 0) (mem_univ 0) (mem_univ 1)
  refine ⟨hjac, hnondeg, hcompat, hnonlocal, ?_⟩
  intro ψ
  have hψ_cd : ContDiffOn ℝ 1 ψ univ :=
    (contDiff_id.add (contDiff_const.mul (contDiff_id.neg.div_const 2).exp)).contDiffOn
  have hψ_deriv : ∀ t : ℝ, deriv ψ t = 1 - Real.exp (-t / 2) := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp (-s / 2)) (-Real.exp (-t / 2)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) t := by
        convert ((hasDerivAt_id' t).fun_neg.div_const 2) using 1
        ring
      convert (hlin.exp.const_mul 2) using 1
      ring
    exact (h1.fun_add h2).deriv
  have hψ_eq : ∀ p ∈ Ω,
      thetaFactor φ p * (1 + (ρ₂ p.2 / ρ₁ p.2) * Real.exp (-φ p / 2)) = deriv ψ p.1 := by
    intro p hp
    rw [hθ_eq p, hψ_deriv p.1]
    dsimp only [φ, ρ₁, ρ₂]
    have hne : p.2 ≠ 0 := ne_of_gt hp.2
    have hdiv : (-p.2 / 4) / (p.2 / 4) = -1 := by
      field_simp [hne]
    rw [hdiv]
    ring
  exact timeDepLocalIntegral_eq_const hΩ_open hφ_cd hρ₁_cd hρ₂_cont
    (fun p hp ↦ (hcompat p (ne_of_gt hp.2)).1)
    (fun p hp ↦ (hcompat p (ne_of_gt hp.2)).2.1)
    (fun p hp ↦ div_ne_zero (ne_of_gt hp.2) (by norm_num))
    (fun p hp ↦ (hcompat p (ne_of_gt hp.2)).2.2.1)
    (fun p hp ↦ (hcompat p (ne_of_gt hp.2)).2.2.2.1)
    (fun p hp ↦ (hcompat p (ne_of_gt hp.2)).2.2.2.2) isOpen_univ hψ_cd isOpen_univ convex_univ
    (subset_univ univ) hψ_eq hjac hmap (mem_univ 0) (mem_univ 1)

end TimeDependentWitness

/-! ### 4. Additional Compatibility, Autonomy, and Parametric Witnesses -/

section AdditionalWitnesses

/-- **Nucci–Tamizhmani representation of `ptZeroBbar`**: on `I ×ˢ J` with `J` convex and
`x₀ ∈ J`, if `∂_t δ₁ - ∂_x δ₂ = exp(φ) * B` on `I ×ˢ J`, then at every `p ∈ I ×ˢ J`,
`ptZeroBbar φ B x₀ p = √(2 * exp(-φ p) * ∫_{x₀}^{p.2} (∂_x δ₂(p.1, y) - ∂_t δ₁(p.1, y)) dy)`. -/
theorem ptZeroBbar_eq_of_nucciCompat {I J : Set ℝ} (hJc : Convex ℝ J)
    {φ B δ₁ δ₂ : ℝ × ℝ → ℝ}
    (hcompat : ∀ q ∈ I ×ˢ J, partialFst δ₁ q - partialSnd δ₂ q = Real.exp (φ q) * B q)
    {x₀ : ℝ} (hx₀ : x₀ ∈ J) {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    ptZeroBbar φ B x₀ p =
      Real.sqrt (2 * Real.exp (-φ p) *
        ∫ y in x₀..p.2, partialSnd δ₂ (p.1, y) - partialFst δ₁ (p.1, y)) := by
  have hsub : Set.uIcc x₀ p.2 ⊆ J := hJc.ordConnected.uIcc_subset hx₀ hp.2
  have hint :
      (∫ y in x₀..p.2, Real.exp (φ (p.1, y)) * B (p.1, y)) =
        -(∫ y in x₀..p.2, partialSnd δ₂ (p.1, y) - partialFst δ₁ (p.1, y)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hq : (p.1, y) ∈ I ×ˢ J := ⟨hp.1, hsub hy⟩
    linarith [hcompat (p.1, y) hq]
  rw [ptZeroBbar_def, hint]
  congr 1
  ring

/-- **Necessity of `∂_t B = 0` in the `∂_t φ = 0` factorization**: on an open planar domain `Ω`,
when `φ` and `Bbar` are `C²` on `Ω`, `∂_t φ = 0` on `Ω`, `a = exp(-φ / 2)` on `Ω`, `B = b * Bbar` on
`Ω`, `σ² = 1`, and `nonautonomousCompatibilitySystem a φ b Bbar σ Ω` holds, we necessarily have
`∂_t Bbar p = 0` and `∂_t B p = 0` for every `p ∈ Ω`. This shows that the `I_±` compatibility
factorization forces `B` to be autonomous, in contrast to the direct `∂_t φ = 0` nonlocal integral
reduction, which allows `∂_t B ≠ 0`. -/
theorem partialFst_B_eq_zero_of_ptZero_compatibility {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a φ b B Bbar : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hBbar : ContDiffOn ℝ 2 Bbar Ω)
    (hφt : ∀ p ∈ Ω, partialFst φ p = 0)
    (ha_eq : ∀ p ∈ Ω, a p = Real.exp (-φ p / 2))
    (hB_eq : ∀ p ∈ Ω, B p = b p * Bbar p)
    {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hsys : nonautonomousCompatibilitySystem a φ b Bbar σ Ω) :
    ∀ p ∈ Ω, partialFst Bbar p = 0 ∧ partialFst B p = 0 := by
  intro p hp
  have hφ1 : ContDiffOn ℝ 1 φ Ω := hφ.of_le one_le_two
  have hBbar1 : ContDiffOn ℝ 1 Bbar Ω := hBbar.of_le one_le_two
  have hσ_ne : σ ≠ 0 := by
    intro h0
    rw [h0] at hσ
    norm_num at hσ
  have hfst_a : ∀ q ∈ Ω, partialFst a q = 0 := fun q hq ↦ by
    have hφq : HasDerivAt (fun t ↦ φ (t, q.2)) (partialFst φ q) q.1 :=
      (hφ1.differentiableAt_fst hΩ le_rfl hq).hasDerivAt
    rw [partialFst_congrOn hΩ hq ha_eq, partialFst_def,
      ((hφq.fun_neg.div_const 2).exp).deriv, hφt q hq]
    ring
  have hkeq : EqOn (fun q ↦ a q * Real.exp (φ q) * Bbar q)
      (fun q ↦ Real.exp (φ q / 2) * Bbar q) Ω := fun q hq ↦ by
    dsimp only
    rw [ha_eq q hq, ← Real.exp_add]
    congr 2
    ring
  have hBbar_fst : ∀ q ∈ Ω, partialFst Bbar q = 0 := fun q hq ↦ by
    have hk0 := (hsys q hq).1
    rw [partialFst_congrOn hΩ hq hkeq] at hk0
    have hdφ := hφ1.differentiableAt_fst hΩ le_rfl hq
    have hdBbar := hBbar1.differentiableAt_fst hΩ le_rfl hq
    have hde : DifferentiableAt ℝ (fun t ↦ Real.exp (φ (t, q.2) / 2)) q.1 :=
      (hdφ.div_const 2).exp
    rw [partialFst_mul hde hdBbar] at hk0
    have hpe : partialFst (fun r ↦ Real.exp (φ r / 2)) q = 0 := by
      rw [partialFst_def, ((hdφ.hasDerivAt.div_const 2).exp).deriv, ← partialFst_def, hφt q hq]
      ring
    rw [hpe, zero_mul, zero_add] at hk0
    exact (mul_eq_zero.mp hk0).resolve_left (Real.exp_ne_zero _)
  refine ⟨hBbar_fst p hp, ?_⟩
  have hB_formula : EqOn B (fun q ↦ -((1 / 2) * partialSnd φ q * Bbar q + partialSnd Bbar q) *
      Bbar q) Ω := by
    intro q hq
    have hk2 := (hsys q hq).2
    rw [partialSnd_congrOn hΩ hq hkeq, hfst_a q hq, zero_add] at hk2
    have hdφ := hφ1.differentiableAt_snd hΩ le_rfl hq
    have hdBbar := hBbar1.differentiableAt_snd hΩ le_rfl hq
    have hde : DifferentiableAt ℝ (fun y ↦ Real.exp (φ (q.1, y) / 2)) q.2 :=
      (hdφ.div_const 2).exp
    rw [partialSnd_mul hde hdBbar] at hk2
    have hpe : partialSnd (fun r ↦ Real.exp (φ r / 2)) q =
        Real.exp (φ q / 2) * ((1 / 2) * partialSnd φ q) := by
      rw [partialSnd_def, ((hdφ.hasDerivAt.div_const 2).exp).deriv, ← partialSnd_def]
      ring
    have hexp : Real.exp (φ q) = Real.exp (φ q / 2) * Real.exp (φ q / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hpe, hexp] at hk2
    have hlin : Real.exp (φ q / 2) *
        (((1 / 2) * partialSnd φ q * Bbar q + partialSnd Bbar q) +
          σ ^ 2 * (a q * Real.exp (φ q / 2) * b q)) = 0 := by
      linear_combination hk2
    have hlin2 := (mul_eq_zero.mp hlin).resolve_left (Real.exp_ne_zero _)
    have hae : a q * Real.exp (φ q / 2) = 1 := by
      rw [ha_eq q hq, ← Real.exp_add, show -φ q / 2 + φ q / 2 = 0 by ring, Real.exp_zero]
    rw [hσ, one_mul, hae, one_mul] at hlin2
    have hb_eq : b q = -((1 / 2) * partialSnd φ q * Bbar q + partialSnd Bbar q) := by
      linarith [hlin2]
    rw [hB_eq q hq, hb_eq]
  have hB_cd : ContDiffOn ℝ 1
      (fun q ↦ -((1 / 2) * partialSnd φ q * Bbar q + partialSnd Bbar q) * Bbar q) Ω := by
    have hφ_snd : ContDiffOn ℝ 1 (partialSnd φ) Ω := hφ.partialSnd hΩ
    have hBbar_snd : ContDiffOn ℝ 1 (partialSnd Bbar) Ω := hBbar.partialSnd hΩ
    exact (((contDiffOn_const.mul hφ_snd).mul hBbar1).add hBbar_snd).neg.mul hBbar1
  rw [partialFst_congrOn hΩ hp hB_formula]
  have hφ_snd_cd : ContDiffOn ℝ 1 (partialSnd φ) Ω := hφ.partialSnd hΩ
  have hBbar_snd_cd : ContDiffOn ℝ 1 (partialSnd Bbar) Ω := hBbar.partialSnd hΩ
  have hd_φ_snd : DifferentiableAt ℝ (fun t ↦ partialSnd φ (t, p.2)) p.1 :=
    hφ_snd_cd.differentiableAt_fst hΩ le_rfl hp
  have hd_Bbar_snd : DifferentiableAt ℝ (fun t ↦ partialSnd Bbar (t, p.2)) p.1 :=
    hBbar_snd_cd.differentiableAt_fst hΩ le_rfl hp
  have hd_Bbar : DifferentiableAt ℝ (fun t ↦ Bbar (t, p.2)) p.1 :=
    hBbar1.differentiableAt_fst hΩ le_rfl hp
  have hpf_φ_snd : partialFst (partialSnd φ) p = 0 := by
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hφ hp,
      partialSnd_congrOn hΩ hp hφt, partialSnd_const]
  have hpf_Bbar_snd : partialFst (partialSnd Bbar) p = 0 := by
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hBbar hp,
      partialSnd_congrOn hΩ hp hBbar_fst, partialSnd_const]
  have hd_b : DifferentiableAt ℝ
      (fun t ↦ -((1 / 2) * partialSnd φ (t, p.2) * Bbar (t, p.2) + partialSnd Bbar (t, p.2)))
      p.1 :=
    (((hd_φ_snd.const_mul (1 / 2)).mul hd_Bbar).add hd_Bbar_snd).neg
  have hpf_b : partialFst
      (fun q ↦ -((1 / 2) * partialSnd φ q * Bbar q + partialSnd Bbar q)) p = 0 := by
    rw [partialFst_neg,
      partialFst_add ((hd_φ_snd.const_mul (1 / 2)).mul hd_Bbar) hd_Bbar_snd,
      partialFst_mul (hd_φ_snd.const_mul (1 / 2)) hd_Bbar,
      partialFst_mul (differentiableAt_const (1 / 2)) hd_φ_snd,
      partialFst_const, hpf_φ_snd, hBbar_fst p hp, hpf_Bbar_snd]
    ring
  rw [partialFst_mul hd_b hd_Bbar, hpf_b, hBbar_fst p hp]
  ring

/-- **Autonomy criterion for local first integrals (`+e^φ B` convention)**: on an open rectangle
`I ×ˢ J`, if `φ, B` are `C¹`, `λ` is `C²`, `∂_t φ = 0`, `∂_x λ = +e^φ B`, and
`∂_t λ(t, x) = ψ'(t)` depends only on `t`, then `∂_t B = 0` on `I ×ˢ J`. Moreover, when `I` is
convex, `ψ` is `C¹` on `I`, `t₀, t ∈ I`, and `x` maps `[t₀, t]` into `J`, the nonlocal integral
`nonautonomousPtZeroIntegral φ lam x t₀ t` reduces to the local expression
`(1 / 2) x'(t)² exp(φ(t, x(t))) + λ(t, x(t)) - ψ(t) + ψ(t₀)`. -/
theorem partialFst_B_eq_zero_of_partialFst_lam_eq_pos {I J : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) (hJ : IsOpen J) {φ B lam : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (I ×ˢ J)) (hB : ContDiffOn ℝ 1 B (I ×ˢ J))
    (hlam : ContDiffOn ℝ 2 lam (I ×ˢ J))
    (hφt : ∀ p ∈ I ×ˢ J, partialFst φ p = 0)
    (hlamx : ∀ p ∈ I ×ˢ J, partialSnd lam p = Real.exp (φ p) * B p)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ I)
    (hlamt : ∀ p ∈ I ×ˢ J, partialFst lam p = deriv ψ p.1) :
    (∀ p ∈ I ×ˢ J, partialFst B p = 0) ∧
      ∀ {x : ℝ → ℝ} {t₀ t : ℝ}, t₀ ∈ I → t ∈ I → (∀ τ ∈ Set.uIcc t₀ t, x τ ∈ J) →
        nonautonomousPtZeroIntegral φ lam x t₀ t =
          (1 / 2) * deriv x t ^ 2 * Real.exp (φ (t, x t)) + lam (t, x t) - ψ t + ψ t₀ := by
  have hneg := partialFst_B_eq_zero_of_partialFst_lam_eq hI hIc hJ hφ hB hlam.neg hφt
    (fun p hp ↦ by rw [partialSnd_neg, hlamx p hp]; ring)
    hψ.neg (fun p hp ↦ by rw [partialFst_neg, hlamt p hp, deriv.fun_neg])
  refine ⟨hneg.1, fun {x t₀ t} ht₀ ht hxJ ↦ ?_⟩
  have hloc := hneg.2 ht₀ ht hxJ
  have heq : nonautonomousPtZeroIntegralNeg φ (fun q ↦ -lam q) x t₀ t =
      nonautonomousPtZeroIntegral φ lam x t₀ t := by
    rw [nonautonomousPtZeroIntegralNeg_def, nonautonomousPtZeroIntegral_def]
    simp only [partialFst_neg, intervalIntegral.integral_neg]
    ring
  rw [← heq, hloc]
  ring

/-- **Compatibility-preserving counterexample refuting `affineExplicitSol` when `c3Bar ≠ 0`**:
for `c1Bar = -2`, `c2Bar = 0`, `c3Bar = 1`, `ω₁ = 1`, `ω₂ = 0`, `I_tilde = 0`, `K_tilde = 2` on
`J = Ioi (0 : ℝ)`, with `c₁ := affineParamC1 (-2)`, `c₂ := affineParamC2 (-2) 0 1`,
`c₃ := affineParamC3 (-2) 1 0`, and `x := affineExplicitSol (-2) 0 1 0 0 2`:
1. The compatibility PDE `2 * (deriv c₃ y * c₁ y - c₃ y * deriv c₁ y) / c₁ y ^ 2 + deriv c₃ y = 0`
   holds for ALL `y : ℝ` (so `parametricFirstIntegralLocal` IS conserved).
2. `∀ t ∈ J, 0 < parametricDenom c₃ c₁ c₂ (t, x t) / c₁ (x t)`.
3. `∀ t ∈ J, affineIntegralKRepaired (-2) 0 1 0 0 x t = 2`.
4. `parametricJacobiResidual c₁ c₂ c₃ x 1 ≠ 0 ∧ ¬ IsParametricJacobiSolOn c₁ c₂ c₃ x J`,
   showing that `c3Bar = 0` is strictly necessary for `affineExplicitSol` even when the
   compatibility PDE holds identically. -/
theorem affineSolr_counterexample_c1_neg_two :
    let J : Set ℝ := Ioi (0 : ℝ)
    let c₁ := affineParamC1 (-2)
    let c₂ := affineParamC2 (-2) 0 1
    let c₃ := affineParamC3 (-2) 1 0
    let x := affineExplicitSol (-2) 0 1 0 0 2
    (∀ y : ℝ, 2 * (deriv c₃ y * c₁ y - c₃ y * deriv c₁ y) / c₁ y ^ 2 + deriv c₃ y = 0) ∧
      (∀ t ∈ J, 0 < parametricDenom c₃ c₁ c₂ (t, x t) / c₁ (x t)) ∧
      (∀ t ∈ J, affineIntegralKRepaired (-2) 0 1 0 0 x t = 2) ∧
      parametricJacobiResidual c₁ c₂ c₃ x 1 ≠ 0 ∧
      ¬ IsParametricJacobiSolOn c₁ c₂ c₃ x J := by
  intro J c₁ c₂ c₃ x
  have hdc1 : ∀ y : ℝ, deriv c₁ y = 0 := fun y ↦ deriv_const y (-2 : ℝ)
  have hdc3 : ∀ y : ℝ, deriv c₃ y = -Real.exp (-y) := fun y ↦ by
    have hd : HasDerivAt (fun z : ℝ ↦ 0 * (-2 : ℝ) + 1 * Real.exp (-z)) (-Real.exp (-y)) y := by
      convert (((hasDerivAt_id' y).fun_neg).exp.const_mul (1 : ℝ)).const_add (0 * (-2 : ℝ))
        using 1
      ring
    exact hd.deriv
  have hcompat :
      ∀ y : ℝ, 2 * (deriv c₃ y * c₁ y - c₃ y * deriv c₁ y) / c₁ y ^ 2 + deriv c₃ y = 0 :=
    fun y ↦ by
      rw [hdc1 y, hdc3 y]
      dsimp only [c₁]
      rw [affineParamC1_def]
      ring
  have hx_zero : x = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
    dsimp only [x]
    rw [affineExplicitSol_def]
    norm_num
  have hD_eq : ∀ t : ℝ, parametricDenom c₃ c₁ c₂ (t, x t) = -2 + Real.exp (-t) := fun t ↦ by
    rw [hx_zero, parametricDenom_def, hdc3 0, parametricTheta_def]
    dsimp only [c₁, c₂]
    rw [affineParamC1_def, affineParamC2_def, neg_zero, Real.exp_zero]
    have hexp : (1 / 2 : ℝ) * (-2 * (t + (1 * (-2)⁻¹ * 0 + 0))) = -t := by ring
    rw [hexp]
    ring
  have hpos : ∀ t ∈ J, 0 < parametricDenom c₃ c₁ c₂ (t, x t) / c₁ (x t) := fun t ht ↦ by
    rw [hD_eq t]
    dsimp only [c₁]
    rw [affineParamC1_def]
    have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp ht])
    exact div_pos_of_neg_of_neg (by linarith) (by norm_num)
  have hK : ∀ t ∈ J, affineIntegralKRepaired (-2) 0 1 0 0 x t = 2 := fun t _ ↦ by
    rw [hx_zero, affineIntegralKRepaired_def]
    norm_num
  have h1J : (1 : ℝ) ∈ J := Set.mem_Ioi.mpr one_pos
  have hD1 : parametricDenom c₃ c₁ c₂ (1, x 1) ≠ 0 := by
    intro h0
    have hp := hpos 1 h1J
    rw [h0, zero_div] at hp
    exact lt_irrefl 0 hp
  have hres_ne : parametricJacobiResidual c₁ c₂ c₃ x 1 ≠ 0 := fun h0 ↦ by
    have hid := parametricJacobiResidual_affineExplicitSol (c1Bar := -2) (c2Bar := 0) (c3Bar := 1)
      (ω₁ := 1) (ω₂ := 0) (I_tilde := 0) (K_tilde := 2) (by norm_num) one_ne_zero isOpen_Ioi
      (fun _ _ ↦ by norm_num) h1J hD1
    dsimp only at hid
    change parametricDenom c₃ c₁ c₂ (1, x 1) * parametricJacobiResidual c₁ c₂ c₃ x 1 =
        1 * Real.exp (-x 1) * (-2 * deriv (deriv x) 1 + 2 * deriv x 1 ^ 2 + -2) at hid
    rw [h0, mul_zero, hx_zero] at hid
    simp only [deriv_const', deriv_const, neg_zero, Real.exp_zero, mul_one, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add] at hid
    norm_num at hid
  exact ⟨hcompat, hpos, hK, hres_ne, fun hsol ↦ hres_ne (hsol.2 1 h1J)⟩

/-- **Concrete non-vacuity witness for `ptZeroBbar_compatibility`**: with `I = univ`,
`J = Ioi (-1 : ℝ)`, `Ω = univ ×ˢ Ioi (0 : ℝ) ⊆ I ×ˢ J`, `φ(t, x) = 2 * x`, `B(t, x) = -1`,
`x₀ = 0 ∈ J`, and `σ = 1`, we have
`-2 * exp(-φ(t, x)) * ∫_0^x exp(2 y) (-1) dy = 1 - exp(-2 x) > 0` on `Ω`, and both
`nonautonomousCompatibilitySystem` and the factorization `B = b * ptZeroBbar φ B 0` hold on `Ω`.
-/
theorem ptZeroBbar_compatibility_witness :
    let I : Set ℝ := univ
    let J : Set ℝ := Ioi (-1 : ℝ)
    let Ω : Set (ℝ × ℝ) := univ ×ˢ Ioi (0 : ℝ)
    let φ : ℝ × ℝ → ℝ := fun q ↦ 2 * q.2
    let B : ℝ × ℝ → ℝ := fun _ ↦ -1
    let x₀ : ℝ := 0
    Ω ⊆ I ×ˢ J ∧
      (∀ p ∈ Ω,
        0 < -2 * Real.exp (-φ p) * ∫ y in x₀..p.2, Real.exp (φ (p.1, y)) * B (p.1, y)) ∧
      nonautonomousCompatibilitySystem
          (fun q ↦ Real.exp (-φ q / 2)) φ
          (fun q ↦ -((1 / 2) * partialSnd φ q * ptZeroBbar φ B x₀ q +
            partialSnd (ptZeroBbar φ B x₀) q))
          (ptZeroBbar φ B x₀) 1 Ω ∧
        ∀ p ∈ Ω,
          B p = -((1 / 2) * partialSnd φ p * ptZeroBbar φ B x₀ p +
            partialSnd (ptZeroBbar φ B x₀) p) * ptZeroBbar φ B x₀ p := by
  intro I J Ω φ B x₀
  have hΩsub : Ω ⊆ I ×ˢ J := by
    intro p hp
    exact ⟨mem_univ _, lt_trans (by norm_num) (Set.mem_Ioi.mp hp.2)⟩
  have hint : ∀ x : ℝ, (∫ y in (0 : ℝ)..x, Real.exp (2 * y) * (-1 : ℝ)) =
      -(Real.exp (2 * x) - 1) / 2 := fun x ↦ by
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * Real.exp (2 * z)) (Real.exp (2 * y)) y :=
      fun y _ ↦ by
        convert (((hasDerivAt_id' y).const_mul (2 : ℝ)).exp.const_mul (1 / 2 : ℝ)) using 1
        ring
    have hint0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _)
    rw [intervalIntegral.integral_mul_const]
    rw [hint0]
    norm_num [Real.exp_zero]
    ring
  have hpos : ∀ p ∈ Ω,
      0 < -2 * Real.exp (-φ p) * ∫ y in x₀..p.2, Real.exp (φ (p.1, y)) * B (p.1, y) := by
    intro p hp
    dsimp only [φ, B, x₀]
    rw [hint p.2]
    have hmul : -2 * Real.exp (-(2 * p.2)) * (-(Real.exp (2 * p.2) - 1) / 2) =
        1 - Real.exp (-(2 * p.2)) := by
      have hexp : Real.exp (-(2 * p.2)) * Real.exp (2 * p.2) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linear_combination hexp
    rw [hmul, sub_pos, Real.exp_lt_one_iff]
    linarith [Set.mem_Ioi.mp hp.2]
  have hcomp := ptZeroBbar_compatibility isOpen_univ convex_univ isOpen_Ioi (convex_Ioi (-1 : ℝ))
    (contDiff_const.mul contDiff_snd).contDiffOn contDiff_const.contDiffOn
    (fun q _ ↦ by rw [partialFst_def]; exact deriv_const q.1 (2 * q.2))
    (fun q _ ↦ partialFst_const (-1) q) (x₀ := x₀) (σ := 1)
    (Set.mem_Ioi.mpr (by norm_num)) (by norm_num) hΩsub hpos
  exact ⟨hΩsub, hpos, hcomp.1, hcomp.2⟩

/-- **Concrete global non-vacuity witness for `nonautonomousPtZeroIntegralNeg_eq_const`**: with
`φ = 0`, `B(t, x) = -t`, `λ(t, x) = t * x`, and `x(t) = t ^ 3 / 6` on `univ`, `x` solves
`IsJacobiSolOn φ B x univ`, `∂_t φ = 0` and `∂_x λ = -e^φ B` hold globally, and
`nonautonomousPtZeroIntegralNeg φ lam x 0 t = 0` for all `t : ℝ`. -/
theorem nonautonomousPtZeroIntegralNeg_nonvacuity_witness :
    let φ : ℝ × ℝ → ℝ := fun _ ↦ 0
    let B : ℝ × ℝ → ℝ := fun q ↦ -q.1
    let lam : ℝ × ℝ → ℝ := fun q ↦ q.1 * q.2
    let x : ℝ → ℝ := fun t ↦ t ^ 3 / 6
    IsJacobiSolOn φ B x univ ∧
      (∀ q : ℝ × ℝ, partialFst φ q = 0 ∧ partialSnd lam q = -Real.exp (φ q) * B q) ∧
      ∀ t : ℝ, nonautonomousPtZeroIntegralNeg φ lam x 0 t = 0 := by
  intro φ B lam x
  have hdx : ∀ t : ℝ, deriv x t = t ^ 2 / 2 := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
      convert (hasDerivAt_pow 3 t).div_const 6 using 1
      ring
    exact hd.deriv
  have hddx : ∀ t : ℝ, deriv (deriv x) t = t := fun t ↦ by
    have hfun : deriv x = fun s : ℝ ↦ s ^ 2 / 2 := funext hdx
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1
      ring
    exact hd.deriv
  have hjac : IsJacobiSolOn φ B x univ := by
    refine ⟨((contDiff_id.pow 3).div_const 6).contDiffOn, fun t _ ↦ ?_⟩
    rw [jacobiResidual_def, hddx t, partialSnd_const, partialFst_const]
    dsimp only [B]
    ring
  have hφt : ∀ q ∈ (univ : Set (ℝ × ℝ)), partialFst φ q = 0 := fun q _ ↦ partialFst_const 0 q
  have hlamx : ∀ q ∈ (univ : Set (ℝ × ℝ)), partialSnd lam q = -Real.exp (φ q) * B q := fun q _ ↦ by
    dsimp only [φ, B, lam]
    rw [partialSnd_def]
    have hd : HasDerivAt (fun y : ℝ ↦ q.1 * y) q.1 q.2 := by
      convert (hasDerivAt_id' q.2).const_mul q.1 using 1
      ring
    rw [hd.deriv, Real.exp_zero]
    ring
  have h0 : nonautonomousPtZeroIntegralNeg φ lam x 0 0 = 0 := by
    rw [nonautonomousPtZeroIntegralNeg_def, hdx 0, intervalIntegral.integral_same]
    dsimp only [φ, lam, x]
    norm_num
  refine ⟨hjac, fun q ↦ ⟨hφt q (mem_univ q), hlamx q (mem_univ q)⟩, fun t ↦ ?_⟩
  exact (nonautonomousPtZeroIntegralNeg_eq_const isOpen_univ contDiff_const.contDiffOn
    (contDiff_fst.mul contDiff_snd).contDiffOn hφt hlamx isOpen_univ convex_univ hjac
    (fun s _ ↦ mem_univ _) (mem_univ 0) (mem_univ t) (mem_univ 0)).trans h0

end AdditionalWitnesses

end Papers.arxiv_2305_00701
