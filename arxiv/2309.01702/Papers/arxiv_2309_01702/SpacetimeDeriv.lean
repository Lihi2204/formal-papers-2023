module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Remy, Maria Suwińska, "On Gevrey
   regularity of solutions for inhomogeneous nonlinear moment partial differential equations",
   arXiv:2309.01702, https://arxiv.org/abs/2309.01702. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2309_01702.Polydisc
public import TauCeti.Analysis.Complex.PartialDeriv

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Polydisc Partial Derivatives and Spacetime Power-Series Embeddings

This module constructs coordinate partial derivatives `partialDerivPolydisc` and iterated
multi-index partial derivatives `partialDerivMulti` on holomorphic functions on open sets
in $\mathbb{C}^N$, computes their action on multivariate Taylor coefficients, defines the
evaluation at $t = 0$ and time Taylor coefficients `timeTaylorCoeff` on spacetime polydiscs
$D_{\rho_0,\rho_1,\dots,\rho_N}$, establishes Cauchy coefficient bounds, and constructs the
injective `ℂ`-algebra homomorphism `ofAnalyticSpacetime` into
$\mathcal{O}(D_{\rho_1,\dots,\rho_N})[[t]]$.

## Main declarations

* `partialDerivPolydisc`, `partialDerivPolydisc_mul`, `partialDerivPolydisc_comm`,
  `taylorCoeff_partialDerivPolydisc`, `partialDerivMulti`, `taylorCoeff_partialDerivMulti`:
  partial derivatives on `holomorphicFunctionsOn U`.
* `evalTimeZero`, `timeTaylorCoeff`, `taylorCoeff_timeTaylorCoeff`, `timeTaylorCoeff_mul`,
  `timeTaylorCoeff_cauchy_bound`, `norm_taylorCoeff_timeTaylorCoeff_le`: spacetime evaluation
  at `t = 0` and time Taylor coefficients with Cauchy bounds.
* `ofAnalyticSpacetime`, `ofAnalyticSpacetime_injective`, `powerSeriesPartialDeriv`,
  `powerSeriesPartialDeriv_derivative_comm`: formal power-series embeddings and operators.

## Source correspondence

In `nonlinear_moment_PDE_V11.tex`:
* Notation and Sections 2.2, 3, 5: partial derivatives on
  $\mathcal{O}(D_{\rho_1,\dots,\rho_N})$ and formal spacetime expansions of
  $a(t, x) \in \mathcal{O}(D_{\rho_0,\rho_1,\dots,\rho_N})$.
-/

public section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2309_01702

/-! ### Partial Derivatives on Holomorphic Polydiscs -/

section PartialDerivatives

variable {N : ℕ}

private noncomputable def partialDerivPolydiscFun {U : Opens (Fin N → ℂ)} (d : Fin N)
    (f : holomorphicFunctionsOn U) : holomorphicFunctionsOn U :=
  HolomorphicOn.of U (TauCeti.partialDeriv d (HolomorphicOn.extend f))
    (fun z hz ↦ by
      rw [TauCeti.partialDeriv_def]
      exact ((AnalyticAt.fderiv (HolomorphicOn.analyticOnNhd_extend (Subset.refl _) f z
        hz)).differentiableAt.clm_apply (differentiableAt_const _)).differentiableWithinAt)

private lemma extend_partialDerivPolydiscFun {U : Opens (Fin N → ℂ)} (d : Fin N)
    (f : holomorphicFunctionsOn U) {z : Fin N → ℂ} (hz : z ∈ U) :
    HolomorphicOn.extend (partialDerivPolydiscFun d f) z =
      TauCeti.partialDeriv d (HolomorphicOn.extend f) z := by
  rw [partialDerivPolydiscFun]
  exact HolomorphicOn.extend_of_mem _ _ hz

/-- Coordinate partial derivative `∂_{x_d} : 𝒪(U) →ₗ[ℂ] 𝒪(U)` on an open set
`U ⊆ Fin N → ℂ`. -/
noncomputable def partialDerivPolydisc {U : Opens (Fin N → ℂ)} (d : Fin N) :
    holomorphicFunctionsOn U →ₗ[ℂ] holomorphicFunctionsOn U where
  toFun f := partialDerivPolydiscFun d f
  map_add' f g := by
    refine HolomorphicOn.eq_of_extend_eqOn fun z hz ↦ ?_
    have hf : DifferentiableAt ℂ (HolomorphicOn.extend f) z :=
      (HolomorphicOn.differentiableOn_extend f).differentiableAt (U.isOpen.mem_nhds hz)
    have hg : DifferentiableAt ℂ (HolomorphicOn.extend g) z :=
      (HolomorphicOn.differentiableOn_extend g).differentiableAt (U.isOpen.mem_nhds hz)
    have hev : HolomorphicOn.extend (f + g) =ᶠ[𝓝 z]
        HolomorphicOn.extend f + HolomorphicOn.extend g := by
      filter_upwards [U.isOpen.mem_nhds hz] with w hw
      simp [HolomorphicOn.extend_add f g hw]
    rw [extend_partialDerivPolydiscFun d (f + g) hz, HolomorphicOn.extend_add _ _ hz,
      extend_partialDerivPolydiscFun d f hz, extend_partialDerivPolydiscFun d g hz]
    simp [TauCeti.partialDeriv_apply, hev.fderiv_eq, fderiv_add hf hg]
  map_smul' c f := by
    refine HolomorphicOn.eq_of_extend_eqOn fun z hz ↦ ?_
    have hev : HolomorphicOn.extend (c • f) =ᶠ[𝓝 z] c • HolomorphicOn.extend f := by
      filter_upwards [U.isOpen.mem_nhds hz] with w hw
      simp [HolomorphicOn.extend_smul c f hw, smul_eq_mul]
    rw [RingHom.id_apply, extend_partialDerivPolydiscFun d (c • f) hz,
      HolomorphicOn.extend_smul _ _ hz, extend_partialDerivPolydiscFun d f hz]
    simp [TauCeti.partialDeriv_apply, hev.fderiv_eq, fderiv_const_smul_field]

@[simp]
theorem extend_partialDerivPolydisc {U : Opens (Fin N → ℂ)} (d : Fin N)
    (f : holomorphicFunctionsOn U) {z : Fin N → ℂ} (hz : z ∈ U) :
    HolomorphicOn.extend (partialDerivPolydisc d f) z =
      TauCeti.partialDeriv d (HolomorphicOn.extend f) z := by
  change HolomorphicOn.extend (partialDerivPolydiscFun d f) z =
    TauCeti.partialDeriv d (HolomorphicOn.extend f) z
  exact extend_partialDerivPolydiscFun d f hz

/-- Product rule for `partialDerivPolydisc`. -/
theorem partialDerivPolydisc_mul {U : Opens (Fin N → ℂ)} (d : Fin N)
    (f g : holomorphicFunctionsOn U) :
    partialDerivPolydisc d (f * g) =
      partialDerivPolydisc d f * g + f * partialDerivPolydisc d g := by
  refine HolomorphicOn.eq_of_extend_eqOn fun z hz ↦ ?_
  have hf : DifferentiableAt ℂ (HolomorphicOn.extend f) z :=
    (HolomorphicOn.differentiableOn_extend f).differentiableAt (U.isOpen.mem_nhds hz)
  have hg : DifferentiableAt ℂ (HolomorphicOn.extend g) z :=
    (HolomorphicOn.differentiableOn_extend g).differentiableAt (U.isOpen.mem_nhds hz)
  have hev : HolomorphicOn.extend (f * g) =ᶠ[𝓝 z]
      HolomorphicOn.extend f * HolomorphicOn.extend g := by
    filter_upwards [U.isOpen.mem_nhds hz] with w hw
    simp [HolomorphicOn.extend_mul f g hw]
  rw [extend_partialDerivPolydisc d (f * g) hz, TauCeti.partialDeriv_apply, hev.fderiv_eq,
    fderiv_mul hf hg, HolomorphicOn.extend_add _ _ hz, HolomorphicOn.extend_mul _ _ hz,
    HolomorphicOn.extend_mul _ _ hz, extend_partialDerivPolydisc d f hz,
    extend_partialDerivPolydisc d g hz]
  simp only [TauCeti.partialDeriv_apply, add_apply, smul_apply, smul_eq_mul]
  ring

@[simp]
theorem partialDerivPolydisc_one {U : Opens (Fin N → ℂ)} (d : Fin N) :
    partialDerivPolydisc d (1 : holomorphicFunctionsOn U) = 0 := by
  refine HolomorphicOn.eq_of_extend_eqOn fun z hz ↦ ?_
  have hev : HolomorphicOn.extend (1 : holomorphicFunctionsOn U) =ᶠ[𝓝 z]
      fun _ ↦ (1 : ℂ) := by
    filter_upwards [U.isOpen.mem_nhds hz] with w hw
    exact HolomorphicOn.extend_one hw
  rw [extend_partialDerivPolydisc d 1 hz, TauCeti.partialDeriv_apply, hev.fderiv_eq,
    fderiv_const_apply]
  simp

/-- Commutativity of coordinate partial derivatives `∂_{x_{d₁}}` and `∂_{x_{d₂}}`. -/
theorem partialDerivPolydisc_comm {U : Opens (Fin N → ℂ)} (d₁ d₂ : Fin N)
    (f : holomorphicFunctionsOn U) :
    partialDerivPolydisc d₁ (partialDerivPolydisc d₂ f) =
      partialDerivPolydisc d₂ (partialDerivPolydisc d₁ f) := by
  refine HolomorphicOn.eq_of_extend_eqOn fun z hz ↦ ?_
  have key (a b : Fin N) :
      HolomorphicOn.extend (partialDerivPolydisc a (partialDerivPolydisc b f)) z =
        fderiv ℂ (fderiv ℂ (HolomorphicOn.extend f)) z (Pi.single a 1) (Pi.single b 1) := by
    have hev : HolomorphicOn.extend (partialDerivPolydisc b f) =ᶠ[𝓝 z]
        TauCeti.partialDeriv b (HolomorphicOn.extend f) := by
      filter_upwards [U.isOpen.mem_nhds hz] with w hw
      exact extend_partialDerivPolydisc b f hw
    have haf : AnalyticAt ℂ (HolomorphicOn.extend f) z :=
      HolomorphicOn.analyticOnNhd_extend (Subset.refl _) f z hz
    rw [extend_partialDerivPolydisc a _ hz, TauCeti.partialDeriv_apply, hev.fderiv_eq]
    have hdiff : DifferentiableAt ℂ (fderiv ℂ (HolomorphicOn.extend f)) z :=
      (AnalyticAt.fderiv haf).differentiableAt
    have hpd : TauCeti.partialDeriv b (HolomorphicOn.extend f) =
        fun w ↦ fderiv ℂ (HolomorphicOn.extend f) w (Pi.single b 1) :=
      TauCeti.partialDeriv_def b (HolomorphicOn.extend f)
    rw [hpd, fderiv_clm_apply hdiff (differentiableAt_const _)]
    simp
  rw [key d₁ d₂, key d₂ d₁]
  exact (ContDiffAt.isSymmSndFDerivAt_of_omega
    (AnalyticAt.contDiffAt (HolomorphicOn.analyticOnNhd_extend (Subset.refl _) f z hz))) _ _

/-- Taylor coefficients of `partialDerivPolydisc d f`:
`(∂_{x_d} f)_α = (α_d + 1) f_{α + e_d}`. -/
theorem taylorCoeff_partialDerivPolydisc {ρ : Fin N → ℝ} (hρ : ∀ j, 0 < ρ j)
    (d : Fin N) (f : HolomorphicPolydisc ρ) (α : Fin N → ℕ) :
    taylorCoeff (partialDerivPolydisc d f) α =
      ((α d + 1 : ℕ) : ℂ) * taylorCoeff f (α + Pi.single d 1) := by
  classical
  let c : (Fin N → ℕ) → ℂ := fun γ ↦
    ((γ d + 1 : ℕ) : ℂ) * taylorCoeff f (γ + Pi.single d 1)
  have hEq : c = taylorCoeff (partialDerivPolydisc d f) := by
    refine eq_taylorCoeff_of_hasSum hρ (partialDerivPolydisc d f) fun z hz ↦ ?_
    rw [extend_partialDerivPolydisc d f hz]
    have hf_at : DifferentiableAt ℂ (HolomorphicOn.extend f) z :=
      (HolomorphicOn.differentiableOn_extend f).differentiableAt
        ((polydisc ρ).isOpen.mem_nhds hz)
    rw [TauCeti.partialDeriv_eq_deriv_update hf_at d]
    let R₀ : Fin N → ℝ := fun j ↦ (‖z j‖ + ρ j) / 2
    let R₁ : Fin N → ℝ := fun j ↦ (R₀ j + ρ j) / 2
    have hzm (j : Fin N) : ‖z j‖ < ρ j := mem_polydisc_iff.mp hz j
    have hzR₀ (j : Fin N) : ‖z j‖ < R₀ j := by dsimp [R₀]; linarith [hzm j]
    have hR₀R₁ (j : Fin N) : R₀ j < R₁ j := by dsimp [R₁, R₀]; linarith [hzm j]
    have hR₁ρ (j : Fin N) : R₁ j < ρ j := by dsimp [R₁, R₀]; linarith [hzm j]
    have hR₀pos (j : Fin N) : 0 < R₀ j := (norm_nonneg _).trans_lt (hzR₀ j)
    have hR₁pos (j : Fin N) : 0 < R₁ j := (hR₀pos j).trans (hR₀R₁ j)
    obtain ⟨M, _, hM⟩ := exists_cauchy_bound_taylorCoeff hR₁pos hR₁ρ f
    let u : (Fin N → ℕ) → ℝ := fun β ↦ M * ∏ j, (R₀ j / R₁ j) ^ β j
    have hu_sum : Summable u := by
      refine (TauCeti.hasSum_prod_geometric_of_norm_lt_one fun j ↦ ?_).summable.mul_left M
      rw [Real.norm_of_nonneg (div_nonneg (hR₀pos j).le (hR₁pos j).le), div_lt_one (hR₁pos j)]
      exact hR₀R₁ j
    let P_other : (Fin N → ℕ) → ℂ := fun β ↦ ∏ j ∈ Finset.univ.erase d, z j ^ β j
    let F : (Fin N → ℕ) → ℂ → ℂ := fun β s ↦
      s ^ β d * (P_other β * taylorCoeff f β)
    have hF_eval (β : Fin N → ℕ) (s : ℂ) :
        (∏ j, Function.update z d s j ^ β j) * taylorCoeff f β = F β s := by
      dsimp [F, P_other]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update z d s j ^ β j)
        (Finset.mem_univ d), Function.update_self]
      have hcongr : ∏ j ∈ Finset.univ.erase d, Function.update z d s j ^ β j =
          ∏ j ∈ Finset.univ.erase d, z j ^ β j :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hcongr]
      ring
    have hF_diff (β : Fin N → ℕ) : DifferentiableOn ℂ (F β) (ball (0 : ℂ) (R₀ d)) :=
      ((differentiable_id.pow (β d)).mul (differentiable_const _)).differentiableOn
    have hF_le (β : Fin N → ℕ) (s : ℂ) (hs : s ∈ ball (0 : ℂ) (R₀ d)) :
        ‖F β s‖ ≤ u β := by
      rw [← hF_eval β s]
      have hupd (j : Fin N) : ‖Function.update z d s j‖ ≤ R₀ j := by
        by_cases hj : j = d
        · subst hj
          have hs' : ‖s‖ < R₀ j := mem_ball_zero_iff.mp hs
          simpa using hs'.le
        · simpa [Function.update_of_ne hj] using (hzR₀ j).le
      have hprod_le : (∏ j, ‖Function.update z d s j‖ ^ β j) ≤ ∏ j, R₀ j ^ β j :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hupd j) _
      calc ‖(∏ j, Function.update z d s j ^ β j) * taylorCoeff f β‖
          = (∏ j, ‖Function.update z d s j‖ ^ β j) * ‖taylorCoeff f β‖ := by
            simp [norm_prod, norm_pow]
        _ ≤ (∏ j, R₀ j ^ β j) * (M * ∏ j, (R₁ j)⁻¹ ^ β j) :=
            mul_le_mul hprod_le (hM β) (norm_nonneg _)
              (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hR₀pos _).le _)
        _ = M * ∏ j, (R₀ j / R₁ j) ^ β j := by
            rw [mul_left_comm, ← Finset.prod_mul_distrib]
            congr 1
            exact Finset.prod_congr rfl fun j _ ↦ by rw [← mul_pow, div_eq_mul_inv]
    have hsum_deriv : HasSum (fun β ↦ deriv (F β) (z d))
        (deriv (fun s ↦ ∑' β, F β s) (z d)) :=
      Complex.hasSum_deriv_of_summable_norm hu_sum hF_diff isOpen_ball hF_le
        (mem_ball_zero_iff.mpr (hzR₀ d))
    have hEq_ball : EqOn (fun s ↦ ∑' β, F β s)
        (fun s ↦ HolomorphicOn.extend f (Function.update z d s)) (ball (0 : ℂ) (R₀ d)) := by
      intro s hs
      have hupd_mem : Function.update z d s ∈ polydisc ρ := by
        rw [mem_polydisc_iff]
        intro j
        by_cases hj : j = d
        · subst hj
          have hs' : ‖s‖ < R₀ j := mem_ball_zero_iff.mp hs
          simpa using hs'.trans ((hR₀R₁ j).trans (hR₁ρ j))
        · simpa [Function.update_of_ne hj] using hzm j
      have hsum := hasSum_taylorCoeff f hupd_mem
      have hsum' : HasSum (fun β ↦ F β s) (HolomorphicOn.extend f (Function.update z d s)) :=
        hsum.congr_fun fun β ↦ (hF_eval β s).symm
      exact hsum'.tsum_eq
    have hderiv_eq : deriv (fun s ↦ ∑' β, F β s) (z d) =
        deriv (fun s ↦ HolomorphicOn.extend f (Function.update z d s)) (z d) :=
      Filter.EventuallyEq.deriv_eq
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hzR₀ d)))
          hEq_ball)
    rw [← hderiv_eq]
    have hderiv_F (β : Fin N → ℕ) : deriv (F β) (z d) =
        if β d = 0 then 0
        else (∏ j, z j ^ (β - Pi.single d (1 : ℕ) : Fin N → ℕ) j) *
          ((β d : ℂ) * taylorCoeff f β) := by
      by_cases hbd : β d = 0
      · simp [F, hbd]
      · rw [ite_eq_right hbd]
        have hd : deriv (F β) (z d) =
            ((β d : ℂ) * z d ^ (β d - 1)) * (P_other β * taylorCoeff f β) :=
          ((hasDerivAt_pow (β d) (z d)).mul_const (P_other β * taylorCoeff f β)).deriv
        rw [hd]
        have hprod : (∏ j, z j ^ (β - Pi.single d (1 : ℕ) : Fin N → ℕ) j) =
            z d ^ (β d - 1) * P_other β := by
          let g : Fin N → ℂ := fun j ↦ z j ^ (β - Pi.single d (1 : ℕ) : Fin N → ℕ) j
          change (∏ j, g j) = z d ^ (β d - 1) * P_other β
          rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ d)]
          have hg0 : g d = z d ^ (β d - 1) := by simp [g]
          rw [hg0]
          congr 1
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ d := Finset.ne_of_mem_erase hj
          simp [g, hne]
        rw [hprod]
        ring
    have hsub : HasSum (fun β : ({β : Fin N → ℕ | β d ≠ 0} : Set (Fin N → ℕ)) ↦
        deriv (F β.1) (z d)) (deriv (fun s ↦ ∑' β, F β s) (z d)) := by
      change HasSum ((fun β ↦ deriv (F β) (z d)) ∘ Subtype.val)
        (deriv (fun s ↦ ∑' β, F β s) (z d))
      refine (hasSum_subtype_iff_of_support_subset (s := {β : Fin N → ℕ | β d ≠ 0}) ?_).mpr
        hsum_deriv
      intro β hβ
      simp only [Function.mem_support, ne_eq] at hβ
      intro h0
      apply hβ
      rw [hderiv_F β, ite_eq_left h0]
    let e : (Fin N → ℕ) ≃ ({β : Fin N → ℕ | β d ≠ 0} : Set (Fin N → ℕ)) :=
      { toFun := fun γ ↦ ⟨γ + Pi.single d 1, by simp⟩
        invFun := fun β ↦ (β.1 : Fin N → ℕ) - Pi.single d 1
        left_inv := fun γ ↦ by
          ext j
          by_cases hj : j = d
          · subst hj; simp
          · simp [hj]
        right_inv := fun β ↦ by
          apply Subtype.ext
          ext j
          by_cases hj : j = d
          · subst hj
            have h1 : 1 ≤ β.1 j := Nat.pos_of_ne_zero β.2
            simp [Nat.sub_add_cancel h1]
          · simp [hj] }
    have hre := (e.hasSum_iff).mpr hsub
    refine hre.congr_fun fun γ ↦ ?_
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, hderiv_F]
    have hne : (γ + Pi.single d (1 : ℕ) : Fin N → ℕ) d ≠ 0 := by simp
    rw [ite_eq_right hne]
    have hsub_id : ((γ + Pi.single d (1 : ℕ) : Fin N → ℕ) - Pi.single d 1) = γ := by
      ext j
      by_cases hj : j = d
      · subst hj; simp
      · simp [hj]
    rw [hsub_id]
    simp [c, Pi.add_apply]
  exact (congrFun hEq α).symm

/-- Iterated coordinate partial derivative `∂_{x_1}^{q_1} ⋯ ∂_{x_N}^{q_N}` on
`holomorphicFunctionsOn U`. -/
noncomputable def partialDerivMulti {U : Opens (Fin N → ℂ)} (q : Fin N → ℕ) :
    holomorphicFunctionsOn U →ₗ[ℂ] holomorphicFunctionsOn U :=
  (List.ofFn fun d : Fin N ↦ (partialDerivPolydisc (U := U) d) ^ (q d)).prod

/-- Definitional unfolding of `partialDerivMulti`. -/
theorem partialDerivMulti_def {U : Opens (Fin N → ℂ)} (q : Fin N → ℕ) :
    partialDerivMulti (U := U) q =
      (List.ofFn fun d : Fin N ↦ (partialDerivPolydisc (U := U) d) ^ (q d)).prod := by
  rw [partialDerivMulti]

private lemma partialDerivPolydisc_commute_op {U : Opens (Fin N → ℂ)} (d₁ d₂ : Fin N) :
    Commute (partialDerivPolydisc (U := U) d₁) (partialDerivPolydisc (U := U) d₂) := by
  rw [Commute, SemiconjBy]
  refine LinearMap.ext fun f ↦ ?_
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply]
  exact partialDerivPolydisc_comm d₁ d₂ f

private lemma partialDerivPolydisc_pow_commute_op {U : Opens (Fin N → ℂ)}
    (d₁ d₂ : Fin N) (k₁ k₂ : ℕ) :
    Commute ((partialDerivPolydisc (U := U) d₁) ^ k₁)
      ((partialDerivPolydisc (U := U) d₂) ^ k₂) :=
  ((partialDerivPolydisc_commute_op d₁ d₂).pow_left k₁).pow_right k₂

private lemma partialDerivPolydisc_pow_commute_list {U : Opens (Fin N → ℂ)}
    (d : Fin N) (k : ℕ) (q : Fin N → ℕ) (L : List (Fin N)) :
    Commute ((partialDerivPolydisc (U := U) d) ^ k)
      (L.map fun i ↦ (partialDerivPolydisc (U := U) i) ^ (q i)).prod := by
  induction L with
  | nil => simp [Commute.one_right]
  | cons a t ih =>
    simpa only [List.map_cons, List.prod_cons] using
      (partialDerivPolydisc_pow_commute_op d a k (q a)).mul_right ih

@[simp]
theorem partialDerivMulti_zero {U : Opens (Fin N → ℂ)} :
    partialDerivMulti (U := U) 0 = LinearMap.id := by
  rw [partialDerivMulti_def]
  have hL : (List.ofFn fun d : Fin N ↦ (partialDerivPolydisc (U := U) d) ^ ((0 : Fin N → ℕ) d)) =
      List.replicate N (1 : Module.End ℂ (holomorphicFunctionsOn U)) := by
    simp [List.ofFn_eq_map, List.map_const']
  rw [hL, List.prod_replicate, one_pow]
  rfl

theorem partialDerivMulti_single {U : Opens (Fin N → ℂ)} (d : Fin N) (k : ℕ) :
    partialDerivMulti (U := U) (Pi.single d k) =
      (partialDerivPolydisc (U := U) d) ^ k := by
  rw [partialDerivMulti_def]
  have hsingle (L : List (Fin N)) (hnd : L.Nodup) :
      (L.map fun i ↦ (partialDerivPolydisc (U := U) i) ^ (Pi.single d k i)).prod =
        if d ∈ L then (partialDerivPolydisc (U := U) d) ^ k else 1 := by
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons, List.mem_cons]
      rw [ih hnd.2]
      by_cases had : a = d
      · subst had
        have hnot : a ∉ t := hnd.1
        simp [hnot]
      · have hzero : (Pi.single d k : Fin N → ℕ) a = 0 := by simp [had]
        rw [hzero, pow_zero, one_mul]
        simp [Ne.symm had]
  rw [List.ofFn_eq_map, hsingle (List.finRange N) (List.nodup_finRange N)]
  exact ite_eq_left (List.mem_finRange d)

theorem partialDerivMulti_add {U : Opens (Fin N → ℂ)} (q₁ q₂ : Fin N → ℕ) :
    partialDerivMulti (U := U) (q₁ + q₂) =
      (partialDerivMulti (U := U) q₁).comp (partialDerivMulti (U := U) q₂) := by
  rw [partialDerivMulti_def, partialDerivMulti_def, partialDerivMulti_def, ← Module.End.mul_eq_comp]
  have hlist (L : List (Fin N)) :
      (L.map fun d ↦ (partialDerivPolydisc (U := U) d) ^ (q₁ d + q₂ d)).prod =
        (L.map fun d ↦ (partialDerivPolydisc (U := U) d) ^ (q₁ d)).prod *
          (L.map fun d ↦ (partialDerivPolydisc (U := U) d) ^ (q₂ d)).prod := by
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        List.map_cons, List.prod_cons, pow_add, ih]
      have hc := (partialDerivPolydisc_pow_commute_list (U := U) a (q₂ a) q₁ t).eq
      calc ((partialDerivPolydisc (U := U) a ^ q₁ a * partialDerivPolydisc (U := U) a ^ q₂ a) *
            ((List.map (fun d ↦ partialDerivPolydisc (U := U) d ^ q₁ d) t).prod *
              (List.map (fun d ↦ partialDerivPolydisc (U := U) d ^ q₂ d) t).prod))
          = partialDerivPolydisc (U := U) a ^ q₁ a *
              ((partialDerivPolydisc (U := U) a ^ q₂ a *
                (List.map (fun d ↦ partialDerivPolydisc (U := U) d ^ q₁ d) t).prod) *
                (List.map (fun d ↦ partialDerivPolydisc (U := U) d ^ q₂ d) t).prod) := by
            simp only [mul_assoc]
        _ = partialDerivPolydisc (U := U) a ^ q₁ a *
              (((List.map (fun d ↦ partialDerivPolydisc (U := U) d ^ q₁ d) t).prod *
                partialDerivPolydisc (U := U) a ^ q₂ a) *
                (List.map (fun d ↦ partialDerivPolydisc (U := U) d ^ q₂ d) t).prod) := by
            rw [hc]
        _ = (partialDerivPolydisc (U := U) a ^ q₁ a *
              (List.map (fun d ↦ partialDerivPolydisc (U := U) d ^ q₁ d) t).prod) *
              (partialDerivPolydisc (U := U) a ^ q₂ a *
                (List.map (fun d ↦ partialDerivPolydisc (U := U) d ^ q₂ d) t).prod) := by
            simp only [mul_assoc]
  simpa [List.ofFn_eq_map] using hlist (List.finRange N)

theorem partialDerivMulti_comm {U : Opens (Fin N → ℂ)} (q₁ q₂ : Fin N → ℕ)
    (f : holomorphicFunctionsOn U) :
    partialDerivMulti q₁ (partialDerivMulti q₂ f) =
      partialDerivMulti q₂ (partialDerivMulti q₁ f) := by
  change (partialDerivMulti q₁).comp (partialDerivMulti q₂) f =
    (partialDerivMulti q₂).comp (partialDerivMulti q₁) f
  rw [← partialDerivMulti_add, ← partialDerivMulti_add, add_comm]

@[simp]
theorem partialDerivMulti_apply_single {U : Opens (Fin N → ℂ)} (d : Fin N) (k : ℕ)
    (f : holomorphicFunctionsOn U) :
    partialDerivMulti (U := U) (Pi.single d k) f =
      ((partialDerivPolydisc (U := U) d) ^ k) f := by
  rw [partialDerivMulti_single]

theorem taylorCoeff_iterate_partialDerivPolydisc {ρ : Fin N → ℝ} (hρ : ∀ j, 0 < ρ j)
    (d : Fin N) (k : ℕ) (f : HolomorphicPolydisc ρ) (α : Fin N → ℕ) :
    taylorCoeff (((partialDerivPolydisc d) ^ k) f) α =
      (((α d + k).descFactorial k : ℕ) : ℂ) * taylorCoeff f (α + Pi.single d k) := by
  induction k generalizing α with
  | zero => simp
  | succ k ih =>
    rw [Module.End.iterate_succ', LinearMap.comp_apply,
      taylorCoeff_partialDerivPolydisc hρ d, ih]
    have hadd : (α + Pi.single d 1) + Pi.single d k = α + Pi.single d (k + 1) := by
      ext j
      by_cases hj : j = d
      · subst hj; simp; ring
      · simp [hj]
    rw [hadd]
    have hd1 : (α + Pi.single d (1 : ℕ) : Fin N → ℕ) d = α d + 1 := by simp
    have hdesc : (α d + (k + 1)).descFactorial (k + 1) =
        (α d + 1) * ((α + Pi.single d (1 : ℕ) : Fin N → ℕ) d + k).descFactorial k := by
      rw [hd1]
      have h1 : α d + (k + 1) = (α d + 1) + k := by ring
      have h2 : α d + 1 + k = (α d + k) + 1 := by ring
      have hsub : α d + k + 1 - k = α d + 1 := by omega
      rw [h1, h2, Nat.descFactorial_succ, hsub]
    rw [hdesc]
    push_cast
    ring

/-- Taylor coefficients of `partialDerivMulti q f`:
`(∂_x^q f)_α = (∏ d, ((α d + q d)! / α d !)) * f_{α + q}`. -/
theorem taylorCoeff_partialDerivMulti {ρ : Fin N → ℝ} (hρ : ∀ j, 0 < ρ j)
    (q : Fin N → ℕ) (f : HolomorphicPolydisc ρ) (α : Fin N → ℕ) :
    taylorCoeff (partialDerivMulti q f) α =
      (∏ d, (((α d + q d).descFactorial (q d) : ℕ) : ℂ)) * taylorCoeff f (α + q) := by
  have hsum : q = ∑ d : Fin N, Pi.single d (q d) := (Finset.univ_sum_single q).symm
  let P (S : Finset (Fin N)) (α : Fin N → ℕ) : Prop :=
    taylorCoeff (partialDerivMulti (∑ d ∈ S, Pi.single d (q d)) f) α =
      (∏ d ∈ S, (((α d + q d).descFactorial (q d) : ℕ) : ℂ)) *
        taylorCoeff f (α + ∑ d ∈ S, Pi.single d (q d))
  have hP : P (Finset.univ : Finset (Fin N)) α := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on generalizing α with
    | empty => simp [P]
    | @insert d S hd ih =>
      simp only [P, Finset.sum_insert hd, Finset.prod_insert hd]
      rw [partialDerivMulti_add, LinearMap.comp_apply, partialDerivMulti_apply_single,
        taylorCoeff_iterate_partialDerivPolydisc hρ, ih]
      have hcomm : (α + Pi.single d (q d)) + ∑ i ∈ S, Pi.single i (q i) =
          α + (Pi.single d (q d) + ∑ i ∈ S, Pi.single i (q i)) := by abel
      rw [hcomm]
      have hprod : ∏ i ∈ S,
          ((((α + Pi.single d (q d) : Fin N → ℕ) i + q i).descFactorial (q i) : ℕ) : ℂ) =
          ∏ i ∈ S, (((α i + q i).descFactorial (q i) : ℕ) : ℂ) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ d := fun h ↦ hd (h ▸ hi)
        have heq : (α + Pi.single d (q d) : Fin N → ℕ) i = α i := by simp [hne]
        rw [heq]
      rw [hprod]
      ring
  simpa only [P, ← hsum] using hP

end PartialDerivatives

/-! ### Formal Time-Series Embedding of Spacetime Analytic Functions -/

section SpacetimeEmbeddings

variable {N : ℕ}

private noncomputable def evalTimeZeroFun {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (a : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) : HolomorphicPolydisc ρ :=
  HolomorphicOn.of (polydisc ρ) (fun x ↦ HolomorphicOn.extend a (Fin.cons 0 x))
    (fun x hx ↦ by
      have ha : DifferentiableOn ℂ (HolomorphicOn.extend a) (spacetimePolydisc ρ₀ ρ) := by
        rw [spacetimePolydisc_def]
        exact HolomorphicOn.differentiableOn_extend a
      have hdiff_cons :
          Differentiable ℂ (fun y : Fin N → ℂ ↦ (Fin.cons (0 : ℂ) y : Fin (N + 1) → ℂ)) :=
        differentiable_pi.mpr fun i ↦
          Fin.cases (differentiable_const _) (fun j ↦ differentiable_apply j) i
      have hmem : (Fin.cons (0 : ℂ) x : Fin (N + 1) → ℂ) ∈ spacetimePolydisc ρ₀ ρ :=
        mem_spacetimePolydisc_iff.mpr ⟨by simpa using hρ₀, by simpa [Fin.tail] using hx⟩
      exact ((ha.differentiableAt ((spacetimePolydisc ρ₀ ρ).isOpen.mem_nhds hmem)).comp x
        (hdiff_cons x)).differentiableWithinAt)

private lemma extend_evalTimeZeroFun {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (a : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) {x : Fin N → ℂ} (hx : x ∈ polydisc ρ) :
    HolomorphicOn.extend (evalTimeZeroFun hρ₀ a) x = HolomorphicOn.extend a (Fin.cons 0 x) := by
  rw [evalTimeZeroFun]
  exact HolomorphicOn.extend_of_mem _ _ hx

/-- Evaluation at `t = 0`: `𝒪(D_{ρ₀,ρ₁,…,ρ_N}) →ₐ[ℂ] 𝒪(D_{ρ₁,…,ρ_N})`. -/
noncomputable def evalTimeZero {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀) :
    HolomorphicPolydisc (Fin.cons ρ₀ ρ) →ₐ[ℂ] HolomorphicPolydisc ρ where
  toFun a := evalTimeZeroFun hρ₀ a
  map_one' := by
    refine HolomorphicOn.eq_of_extend_eqOn fun x hx ↦ ?_
    have hmem : (Fin.cons (0 : ℂ) x : Fin (N + 1) → ℂ) ∈ polydisc (Fin.cons ρ₀ ρ) := by
      rw [← spacetimePolydisc_def]
      exact mem_spacetimePolydisc_iff.mpr ⟨by simpa using hρ₀, by simpa [Fin.tail] using hx⟩
    rw [extend_evalTimeZeroFun hρ₀ _ hx, HolomorphicOn.extend_one hx,
      HolomorphicOn.extend_one hmem]
  map_mul' a b := by
    refine HolomorphicOn.eq_of_extend_eqOn fun x hx ↦ ?_
    have hmem : (Fin.cons (0 : ℂ) x : Fin (N + 1) → ℂ) ∈ polydisc (Fin.cons ρ₀ ρ) := by
      rw [← spacetimePolydisc_def]
      exact mem_spacetimePolydisc_iff.mpr ⟨by simpa using hρ₀, by simpa [Fin.tail] using hx⟩
    rw [extend_evalTimeZeroFun hρ₀ _ hx, HolomorphicOn.extend_mul _ _ hx,
      extend_evalTimeZeroFun hρ₀ _ hx, extend_evalTimeZeroFun hρ₀ _ hx,
      HolomorphicOn.extend_mul a b hmem]
  map_zero' := by
    refine HolomorphicOn.eq_of_extend_eqOn fun x hx ↦ ?_
    rw [extend_evalTimeZeroFun hρ₀ _ hx, HolomorphicOn.extend_zero,
      HolomorphicOn.extend_zero]
  map_add' a b := by
    refine HolomorphicOn.eq_of_extend_eqOn fun x hx ↦ ?_
    have hmem : (Fin.cons (0 : ℂ) x : Fin (N + 1) → ℂ) ∈ polydisc (Fin.cons ρ₀ ρ) := by
      rw [← spacetimePolydisc_def]
      exact mem_spacetimePolydisc_iff.mpr ⟨by simpa using hρ₀, by simpa [Fin.tail] using hx⟩
    rw [extend_evalTimeZeroFun hρ₀ _ hx, HolomorphicOn.extend_add _ _ hx,
      extend_evalTimeZeroFun hρ₀ _ hx, extend_evalTimeZeroFun hρ₀ _ hx,
      HolomorphicOn.extend_add a b hmem]
  commutes' c := by
    refine HolomorphicOn.eq_of_extend_eqOn fun x hx ↦ ?_
    have hmem : (Fin.cons (0 : ℂ) x : Fin (N + 1) → ℂ) ∈ polydisc (Fin.cons ρ₀ ρ) := by
      rw [← spacetimePolydisc_def]
      exact mem_spacetimePolydisc_iff.mpr ⟨by simpa using hρ₀, by simpa [Fin.tail] using hx⟩
    rw [extend_evalTimeZeroFun hρ₀ _ hx, HolomorphicOn.extend_algebraMap c hx,
      HolomorphicOn.extend_algebraMap c hmem]

@[simp]
theorem extend_evalTimeZero {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (a : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) {x : Fin N → ℂ} (hx : x ∈ polydisc ρ) :
    HolomorphicOn.extend (evalTimeZero hρ₀ a) x = HolomorphicOn.extend a (Fin.cons 0 x) := by
  change HolomorphicOn.extend (evalTimeZeroFun hρ₀ a) x = HolomorphicOn.extend a (Fin.cons 0 x)
  exact extend_evalTimeZeroFun hρ₀ a hx

/-- Taylor coefficients of `evalTimeZero hρ₀ a`. -/
@[simp]
theorem taylorCoeff_evalTimeZero {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (hρ : ∀ d, 0 < ρ d) (a : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) (α : Fin N → ℕ) :
    taylorCoeff (evalTimeZero hρ₀ a) α = taylorCoeff a (Fin.cons 0 α) := by
  classical
  have hEq : (fun γ : Fin N → ℕ ↦ taylorCoeff a (Fin.cons 0 γ)) =
      taylorCoeff (evalTimeZero hρ₀ a) := by
    refine eq_taylorCoeff_of_hasSum hρ (evalTimeZero hρ₀ a) fun x hx ↦ ?_
    rw [extend_evalTimeZero hρ₀ a hx]
    have hmem : (Fin.cons (0 : ℂ) x : Fin (N + 1) → ℂ) ∈ polydisc (Fin.cons ρ₀ ρ) := by
      rw [← spacetimePolydisc_def]
      exact mem_spacetimePolydisc_iff.mpr ⟨by simpa using hρ₀, by simpa [Fin.tail] using hx⟩
    have ha := hasSum_taylorCoeff a hmem
    let f_full : (Fin (N + 1) → ℕ) → ℂ := fun β ↦
      (∏ k, (Fin.cons (0 : ℂ) x : Fin (N + 1) → ℂ) k ^ β k) * taylorCoeff a β
    let Rng : Set (Fin (N + 1) → ℕ) := Set.range (fun γ : Fin N → ℕ ↦ Fin.cons 0 γ)
    have hsupp : Function.support f_full ⊆ Rng := by
      intro β hβ
      by_contra hnot
      apply hβ
      have hβ0 : β 0 ≠ 0 := by
        intro h0
        apply hnot
        refine ⟨Fin.tail β, ?_⟩
        ext i
        refine Fin.cases (by simpa using h0.symm) (fun j ↦ rfl) i
      simp [f_full, Fin.prod_univ_succ, zero_pow hβ0]
    have hsub : HasSum (fun β : Rng ↦ f_full β.1)
        (HolomorphicOn.extend a (Fin.cons 0 x)) :=
      (hasSum_subtype_iff_of_support_subset hsupp).mpr ha
    let e : (Fin N → ℕ) ≃ Rng :=
      { toFun := fun γ ↦ ⟨Fin.cons 0 γ, ⟨γ, rfl⟩⟩
        invFun := fun β ↦ Fin.tail (β.1 : Fin (N + 1) → ℕ)
        left_inv := fun γ ↦ by simp [Fin.tail_cons]
        right_inv := fun x ↦ by
          rcases x with ⟨β, γ, hγ⟩
          apply Subtype.ext
          dsimp
          subst hγ
          simp [Fin.tail_cons] }
    have hre := (e.hasSum_iff).mpr hsub
    refine hre.congr_fun fun γ ↦ ?_
    simp [e, f_full, Fin.prod_univ_succ]
  exact (congrFun hEq α).symm

/-- The `j`-th coefficient `a_j(x) ∈ 𝒪(D_{ρ₁,…,ρ_N})` in the expansion
`a(t, x) = ∑_j a_j(x) t^j`. -/
noncomputable def timeTaylorCoeff {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (a : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) (j : ℕ) : HolomorphicPolydisc ρ :=
  ((j.factorial : ℂ)⁻¹) • evalTimeZero hρ₀ (((partialDerivPolydisc 0) ^ j) a)

/-- Definitional unfolding of `timeTaylorCoeff`. -/
theorem timeTaylorCoeff_def {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (a : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) (j : ℕ) :
    timeTaylorCoeff hρ₀ a j =
      ((j.factorial : ℂ)⁻¹) • evalTimeZero hρ₀ (((partialDerivPolydisc 0) ^ j) a) := by
  rw [timeTaylorCoeff]

@[simp]
theorem timeTaylorCoeff_zero {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀) (j : ℕ) :
    timeTaylorCoeff hρ₀ (0 : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) j = 0 := by
  simp [timeTaylorCoeff_def]

theorem timeTaylorCoeff_add {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (a b : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) (j : ℕ) :
    timeTaylorCoeff hρ₀ (a + b) j = timeTaylorCoeff hρ₀ a j + timeTaylorCoeff hρ₀ b j := by
  simp [timeTaylorCoeff_def, smul_add]

theorem timeTaylorCoeff_smul {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (c : ℂ) (a : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) (j : ℕ) :
    timeTaylorCoeff hρ₀ (c • a) j = c • timeTaylorCoeff hρ₀ a j := by
  rw [timeTaylorCoeff_def, timeTaylorCoeff_def, map_smul, map_smul, smul_comm]

theorem timeTaylorCoeff_sub {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (a b : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) (j : ℕ) :
    timeTaylorCoeff hρ₀ (a - b) j = timeTaylorCoeff hρ₀ a j - timeTaylorCoeff hρ₀ b j := by
  simp [timeTaylorCoeff_def, smul_sub]

@[simp]
theorem timeTaylorCoeff_zero_idx {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (a : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) :
    timeTaylorCoeff hρ₀ a 0 = evalTimeZero hρ₀ a := by
  simp [timeTaylorCoeff_def]

private lemma cons_pos {a₀ : ℝ} {a : Fin N → ℝ} (ha₀ : 0 < a₀) (ha : ∀ d, 0 < a d) :
    ∀ d, 0 < (Fin.cons a₀ a : Fin (N + 1) → ℝ) d := by
  intro d
  rcases Fin.eq_zero_or_eq_succ d with rfl | ⟨j, rfl⟩
  · simpa using ha₀
  · simpa using ha j

private lemma cons_lt {a₀ b₀ : ℝ} {a b : Fin N → ℝ} (h₀ : a₀ < b₀) (h : ∀ d, a d < b d) :
    ∀ d, (Fin.cons a₀ a : Fin (N + 1) → ℝ) d < (Fin.cons b₀ b : Fin (N + 1) → ℝ) d := by
  intro d
  rcases Fin.eq_zero_or_eq_succ d with rfl | ⟨j, rfl⟩
  · simpa using h₀
  · simpa using h j

/-- Exact Taylor coefficient identity `(a_j)_α = a_{(j, α)}`. -/
@[simp]
theorem taylorCoeff_timeTaylorCoeff {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (hρ : ∀ d, 0 < ρ d) (a : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) (j : ℕ) (α : Fin N → ℕ) :
    taylorCoeff (timeTaylorCoeff hρ₀ a j) α = taylorCoeff a (Fin.cons j α) := by
  have hcons : ∀ d, 0 < (Fin.cons ρ₀ ρ : Fin (N + 1) → ℝ) d := cons_pos hρ₀ hρ
  rw [timeTaylorCoeff_def, taylorCoeff_smul hρ, taylorCoeff_evalTimeZero hρ₀ hρ,
    taylorCoeff_iterate_partialDerivPolydisc hcons]
  have hsum : (Fin.cons 0 α : Fin (N + 1) → ℕ) + Pi.single 0 j = Fin.cons j α := by
    ext i
    refine Fin.cases (by simp) (fun k ↦ by simp) i
  have hdesc : (((Fin.cons 0 α : Fin (N + 1) → ℕ) 0 + j).descFactorial j : ℂ) =
      (j.factorial : ℂ) := by
    simp [Nat.descFactorial_self]
  rw [hsum, hdesc, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]

@[simp]
theorem timeTaylorCoeff_one {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (hρ : ∀ d, 0 < ρ d) (j : ℕ) :
    timeTaylorCoeff hρ₀ (1 : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) j =
      if j = 0 then 1 else 0 := by
  have hcons : ∀ d, 0 < (Fin.cons ρ₀ ρ : Fin (N + 1) → ℝ) d := cons_pos hρ₀ hρ
  refine eq_of_taylorCoeff_eq fun α ↦ ?_
  rw [taylorCoeff_timeTaylorCoeff hρ₀ hρ, taylorCoeff_one_fun hcons]
  have hcons0 : (Fin.cons j α : Fin (N + 1) → ℕ) = 0 ↔ j = 0 ∧ α = 0 := by
    constructor
    · intro h
      refine ⟨by simpa using congrFun h 0, ?_⟩
      ext d
      simpa using congrFun h d.succ
    · rintro ⟨rfl, rfl⟩
      ext i
      refine Fin.cases rfl (fun _ ↦ rfl) i
  by_cases hj : j = 0
  · subst hj
    simp [hcons0, taylorCoeff_one_fun hρ]
  · simp [hj, hcons0]

theorem timeTaylorCoeff_algebraMap {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (hρ : ∀ d, 0 < ρ d) (c : ℂ) (j : ℕ) :
    timeTaylorCoeff hρ₀ (algebraMap ℂ (HolomorphicPolydisc (Fin.cons ρ₀ ρ)) c) j =
      if j = 0 then algebraMap ℂ (HolomorphicPolydisc ρ) c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, timeTaylorCoeff_smul, timeTaylorCoeff_one hρ₀ hρ]
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]

theorem timeTaylorCoeff_mul {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (hρ : ∀ d, 0 < ρ d) (a b : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) (j : ℕ) :
    timeTaylorCoeff hρ₀ (a * b) j =
      ∑ p ∈ Finset.antidiagonal j,
        timeTaylorCoeff hρ₀ a p.1 * timeTaylorCoeff hρ₀ b p.2 := by
  classical
  have hcons : ∀ d, 0 < (Fin.cons ρ₀ ρ : Fin (N + 1) → ℝ) d := cons_pos hρ₀ hρ
  refine eq_of_taylorCoeff_eq fun α ↦ ?_
  rw [taylorCoeff_timeTaylorCoeff hρ₀ hρ, taylorCoeff_mul hcons]
  have hR : taylorCoeff (∑ p ∈ Finset.antidiagonal j,
      timeTaylorCoeff hρ₀ a p.1 * timeTaylorCoeff hρ₀ b p.2) α =
      ∑ p ∈ Finset.antidiagonal j,
        ∑ q ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm α),
          taylorCoeff a (Fin.cons p.1 q.1) * taylorCoeff b (Fin.cons p.2 q.2) := by
    have hadd : ∀ S : Finset (ℕ × ℕ),
        taylorCoeff (∑ p ∈ S, timeTaylorCoeff hρ₀ a p.1 * timeTaylorCoeff hρ₀ b p.2) α =
          ∑ p ∈ S, taylorCoeff (timeTaylorCoeff hρ₀ a p.1 * timeTaylorCoeff hρ₀ b p.2) α := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, taylorCoeff_add hρ, ih]
    rw [hadd]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [taylorCoeff_mul hρ]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [taylorCoeff_timeTaylorCoeff hρ₀ hρ, taylorCoeff_timeTaylorCoeff hρ₀ hρ]
  rw [hR, Finset.sum_sigma']
  let f_map : ((Fin (N + 1) →₀ ℕ) × (Fin (N + 1) →₀ ℕ)) →
      (Σ _ : ℕ × ℕ, (Fin N →₀ ℕ) × (Fin N →₀ ℕ)) := fun r ↦
    ⟨(r.1 0, r.2 0),
      (Finsupp.equivFunOnFinite.symm (Fin.tail r.1),
       Finsupp.equivFunOnFinite.symm (Fin.tail r.2))⟩
  refine Finset.sum_bij (fun r _ ↦ f_map r) ?_ ?_ ?_ ?_
  · intro r hr
    have hrsum := congrArg Finsupp.equivFunOnFinite (Finset.mem_antidiagonal.mp hr)
    have hr0 : r.1 0 + r.2 0 = j := by simpa using congrFun hrsum 0
    have hrtail : Finsupp.equivFunOnFinite.symm (Fin.tail r.1) +
        Finsupp.equivFunOnFinite.symm (Fin.tail r.2) =
        Finsupp.equivFunOnFinite.symm α := by
      ext d
      exact congrFun hrsum d.succ
    simp [f_map, Finset.mem_sigma, Finset.mem_antidiagonal, hr0, hrtail]
  · intro r₁ _ r₂ _ h
    simp only [f_map, Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
    rcases h with ⟨⟨h10, h20⟩, h1t, h2t⟩
    have h1t' := congrArg Finsupp.equivFunOnFinite h1t
    have h2t' := congrArg Finsupp.equivFunOnFinite h2t
    ext i
    · refine Fin.cases h10 (fun d ↦ congrFun h1t' d) i
    · refine Fin.cases h20 (fun d ↦ congrFun h2t' d) i
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hmem
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hmem
    refine ⟨(Finsupp.equivFunOnFinite.symm (Fin.cons p1 q1),
        Finsupp.equivFunOnFinite.symm (Fin.cons p2 q2)), ?_, ?_⟩
    · rw [Finset.mem_antidiagonal]
      ext i
      refine Fin.cases ?_ (fun d ↦ ?_) i
      · simpa using hmem.1
      · have hq := congrArg Finsupp.equivFunOnFinite hmem.2
        simpa using congrFun hq d
    · simp [f_map, Fin.tail_cons]
  · intro r _
    congr 1 <;> [congr 1; congr 1] <;> ext i <;> refine Fin.cases rfl (fun d ↦ rfl) i

/-- Cauchy bound on Taylor coefficients of `timeTaylorCoeff hρ₀ a j`. -/
theorem norm_taylorCoeff_timeTaylorCoeff_le {ρ₀ : ℝ} {ρ r : Fin N → ℝ} {r₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hr₀ : 0 < r₀) (hr₀ρ : r₀ < ρ₀)
    (hr : ∀ d, 0 < r d) (hrρ : ∀ d, r d < ρ d)
    (a : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) :
    ∃ M ≥ 0, ∀ j α,
      ‖taylorCoeff (timeTaylorCoeff hρ₀ a j) α‖ ≤ M * r₀⁻¹ ^ j * ∏ d, (r d)⁻¹ ^ α d := by
  let R : Fin (N + 1) → ℝ := Fin.cons r₀ r
  have hRpos : ∀ k, 0 < R k := cons_pos hr₀ hr
  have hRρ : ∀ k, R k < (Fin.cons ρ₀ ρ : Fin (N + 1) → ℝ) k := cons_lt hr₀ρ hrρ
  have hρpos : ∀ d, 0 < ρ d := fun d ↦ (hr d).trans (hrρ d)
  obtain ⟨M, hM0, hM⟩ := exists_cauchy_bound_taylorCoeff hRpos hRρ a
  refine ⟨M, hM0, fun j α ↦ ?_⟩
  rw [taylorCoeff_timeTaylorCoeff hρ₀ hρpos]
  have hMa := hM (Fin.cons j α)
  simp only [R, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at hMa
  linarith

/-- Cauchy sup-norm bound on `timeTaylorCoeff`: for `0 < r₀ < ρ₀` and `0 ≤ r' d < r d < ρ d`,
`∃ C > 0, ∀ j x, x ∈ polydisc r' → ‖extend (timeTaylorCoeff hρ₀ a j) x‖ ≤ C * r₀⁻¹ ^ j`. -/
theorem timeTaylorCoeff_cauchy_bound {ρ₀ : ℝ} {ρ r' r : Fin N → ℝ} {r₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hr₀ : 0 < r₀) (hr₀ρ : r₀ < ρ₀)
    (hr'_nonneg : ∀ d, 0 ≤ r' d) (hr'r : ∀ d, r' d < r d) (hrρ : ∀ d, r d < ρ d)
    (a : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) :
    ∃ C > 0, ∀ j : ℕ, ∀ x ∈ polydisc r',
      ‖HolomorphicOn.extend (timeTaylorCoeff hρ₀ a j) x‖ ≤ C * r₀⁻¹ ^ j := by
  have hrpos : ∀ d, 0 < r d := fun d ↦ (hr'_nonneg d).trans_lt (hr'r d)
  obtain ⟨M, _, hM⟩ := norm_taylorCoeff_timeTaylorCoeff_le hρ₀ hr₀ hr₀ρ hrpos hrρ a
  let P : ℝ := ∏ d, (1 - r' d / r d)⁻¹
  have hPpos : 0 < P := Finset.prod_pos fun d _ ↦ by
    have hlt : r' d / r d < 1 := (div_lt_one (hrpos d)).mpr (hr'r d)
    exact inv_pos.mpr (sub_pos.mpr hlt)
  let C : ℝ := (M + 1) * P
  have hCpos : 0 < C := mul_pos (by linarith) hPpos
  refine ⟨C, hCpos, fun j x hx ↦ ?_⟩
  have hρpos : ∀ d, 0 < ρ d := fun d ↦ (hrpos d).trans (hrρ d)
  have hx' : ∀ d, ‖x d‖ < r' d := mem_polydisc_iff.mp hx
  have hxρ : x ∈ polydisc ρ := by
    rw [mem_polydisc_iff]
    intro d
    exact (hx' d).trans ((hr'r d).trans (hrρ d))
  have hsum_x := hasSum_taylorCoeff (timeTaylorCoeff hρ₀ a j) hxρ
  have hnorm_sum : Summable (fun α : Fin N → ℕ ↦ ‖(∏ d, x d ^ α d) *
      taylorCoeff (timeTaylorCoeff hρ₀ a j) α‖) :=
    summable_norm_taylorCoeff _ hxρ
  have hterm (α : Fin N → ℕ) :
      ‖(∏ d, x d ^ α d) * taylorCoeff (timeTaylorCoeff hρ₀ a j) α‖ ≤
        (M * r₀⁻¹ ^ j) * ∏ d, (r' d / r d) ^ α d := by
    have hMa := hM j α
    have hxp : (∏ d, ‖x d‖ ^ α d) ≤ ∏ d, r' d ^ α d :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun d _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hx' d).le _
    calc ‖(∏ d, x d ^ α d) * taylorCoeff (timeTaylorCoeff hρ₀ a j) α‖
        = (∏ d, ‖x d‖ ^ α d) * ‖taylorCoeff (timeTaylorCoeff hρ₀ a j) α‖ := by
          simp [norm_prod, norm_pow]
      _ ≤ (∏ d, r' d ^ α d) * (M * r₀⁻¹ ^ j * ∏ d, (r d)⁻¹ ^ α d) :=
          mul_le_mul hxp hMa (norm_nonneg _)
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hr'_nonneg _) _)
      _ = (M * r₀⁻¹ ^ j) * ((∏ d, r' d ^ α d) * ∏ d, (r d)⁻¹ ^ α d) := by ring
      _ = (M * r₀⁻¹ ^ j) * ∏ d, (r' d / r d) ^ α d := by
          rw [← Finset.prod_mul_distrib]
          congr 1
          exact Finset.prod_congr rfl fun d _ ↦ by rw [← mul_pow, div_eq_mul_inv]
  have hgeom : HasSum (fun α : Fin N → ℕ ↦ ∏ d, (r' d / r d) ^ α d) P := by
    refine TauCeti.hasSum_prod_geometric_of_norm_lt_one fun d ↦ ?_
    have hnn : 0 ≤ r' d / r d := div_nonneg (hr'_nonneg d) (hrpos d).le
    rw [Real.norm_of_nonneg hnn, div_lt_one (hrpos d)]
    exact hr'r d
  have hdom := hgeom.mul_left (M * r₀⁻¹ ^ j)
  have htsum_norm : ∑' α, ‖(∏ d, x d ^ α d) * taylorCoeff (timeTaylorCoeff hρ₀ a j) α‖ ≤
      (M * r₀⁻¹ ^ j) * P := by
    rw [← hdom.tsum_eq]
    exact hnorm_sum.tsum_le_tsum hterm hdom.summable
  calc ‖HolomorphicOn.extend (timeTaylorCoeff hρ₀ a j) x‖
      = ‖∑' α, (∏ d, x d ^ α d) * taylorCoeff (timeTaylorCoeff hρ₀ a j) α‖ := by
        rw [hsum_x.tsum_eq]
    _ ≤ ∑' α, ‖(∏ d, x d ^ α d) * taylorCoeff (timeTaylorCoeff hρ₀ a j) α‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ (M * r₀⁻¹ ^ j) * P := htsum_norm
    _ ≤ ((M + 1) * P) * r₀⁻¹ ^ j := by
        have hinv : 0 ≤ r₀⁻¹ ^ j := by positivity
        nlinarith [hPpos]

/-- `ℂ`-algebra homomorphism from `𝒪(D_{ρ₀,ρ₁,…,ρ_N})` into `𝒪(D_{ρ₁,…,ρ_N})[[t]]`. -/
noncomputable def ofAnalyticSpacetime {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (hρ : ∀ d, 0 < ρ d) :
    HolomorphicPolydisc (Fin.cons ρ₀ ρ) →ₐ[ℂ] PowerSeries (HolomorphicPolydisc ρ) where
  toFun a := PowerSeries.mk (timeTaylorCoeff hρ₀ a)
  map_one' := by
    ext j
    simp [timeTaylorCoeff_one hρ₀ hρ]
  map_mul' a b := by
    ext j
    simp [PowerSeries.coeff_mul, timeTaylorCoeff_mul hρ₀ hρ]
  map_zero' := by
    ext j
    simp
  map_add' a b := by
    ext j
    simp [timeTaylorCoeff_add]
  commutes' c := by
    ext j
    rw [PowerSeries.coeff_mk, timeTaylorCoeff_algebraMap hρ₀ hρ,
      PowerSeries.algebraMap_apply, PowerSeries.coeff_C]

@[simp]
theorem coeff_ofAnalyticSpacetime {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (hρ : ∀ d, 0 < ρ d) (a : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) (j : ℕ) :
    PowerSeries.coeff j (ofAnalyticSpacetime hρ₀ hρ a) = timeTaylorCoeff hρ₀ a j := by
  change PowerSeries.coeff j (PowerSeries.mk (timeTaylorCoeff hρ₀ a)) = timeTaylorCoeff hρ₀ a j
  simp

theorem ofAnalyticSpacetime_injective {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀)
    (hρ : ∀ d, 0 < ρ d) :
    Function.Injective (ofAnalyticSpacetime hρ₀ hρ) := by
  intro a b hab
  refine eq_of_taylorCoeff_eq fun β ↦ ?_
  have hj := congrArg (PowerSeries.coeff (β 0)) hab
  simp only [coeff_ofAnalyticSpacetime] at hj
  have ht := congrArg (fun g ↦ taylorCoeff g (Fin.tail β)) hj
  rw [taylorCoeff_timeTaylorCoeff hρ₀ hρ, taylorCoeff_timeTaylorCoeff hρ₀ hρ] at ht
  have hcon : Fin.cons (β 0) (Fin.tail β) = β := by
    ext i
    refine Fin.cases rfl (fun k ↦ rfl) i
  simpa only [hcon] using ht

/-- Coefficientwise spatial partial derivative `∂_{x_d}` on
`PowerSeries (HolomorphicPolydisc ρ)`. -/
noncomputable def powerSeriesPartialDeriv {ρ : Fin N → ℝ} (d : Fin N) :
    PowerSeries (HolomorphicPolydisc ρ) →ₗ[ℂ] PowerSeries (HolomorphicPolydisc ρ) where
  toFun u := PowerSeries.mk fun j ↦ partialDerivPolydisc d (PowerSeries.coeff j u)
  map_add' u v := by ext j; simp
  map_smul' c u := by ext j; simp

@[simp]
theorem coeff_powerSeriesPartialDeriv {ρ : Fin N → ℝ} (d : Fin N)
    (u : PowerSeries (HolomorphicPolydisc ρ)) (j : ℕ) :
    PowerSeries.coeff j (powerSeriesPartialDeriv d u) =
      partialDerivPolydisc d (PowerSeries.coeff j u) := by
  change PowerSeries.coeff j
      (PowerSeries.mk fun k ↦ partialDerivPolydisc d (PowerSeries.coeff k u)) =
    partialDerivPolydisc d (PowerSeries.coeff j u)
  simp

/-- `∂_{x_d}` commutes with formal time differentiation `∂_t` on
`𝒪(D_{ρ₁,…,ρ_N})[[t]]`. -/
theorem powerSeriesPartialDeriv_derivative_comm {ρ : Fin N → ℝ} (d : Fin N)
    (u : PowerSeries (HolomorphicPolydisc ρ)) :
    powerSeriesPartialDeriv d (PowerSeries.derivative u) =
      PowerSeries.derivative (powerSeriesPartialDeriv d u) := by
  ext j
  simp only [coeff_powerSeriesPartialDeriv, PowerSeries.coeff_derivative]
  have hnat : ((j : HolomorphicPolydisc ρ) + 1) =
      ((j + 1 : ℕ) : HolomorphicPolydisc ρ) := by
    push_cast
    rfl
  rw [hnat, ← nsmul_eq_mul', ← nsmul_eq_mul', map_nsmul]

end SpacetimeEmbeddings

end Papers.arxiv_2309_01702
