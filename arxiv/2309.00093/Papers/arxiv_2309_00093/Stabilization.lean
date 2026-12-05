module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Kirsten Morris, "Boundary
   Control and Observer Design Via Backstepping for a Coupled Parabolic-Elliptic System",
   arXiv:2309.00093, https://arxiv.org/abs/2309.00093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00093.Kernels
public import Papers.arxiv_2309_00093.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generator.Similarity

/-!
# State-Feedback Boundary Stabilization via Backstepping

This module formalizes the boundary stabilization theory (Section 2 of Alalabi and Morris, 2023,
`arXiv:2309.00093v1`) for the coupled parabolic–elliptic system on $(0, 1)$ under standard Lean
axioms:

* `ctrlFeedbackFunctional`, `feedbackCtrlH2Submodule`, `feedbackCtrlDomain`, `feedbackCtrlOp`:
  the Neumann state-feedback law
  $u(t) = \int_0^1 k_x^a(c_2; 1, y)\,w(y)\,dy + k^a(c_2; 1, 1)\,w(1)$
  and closed-loop generator on $L^2(0, 1)$.
* `backstepping_intertwines_secondDerivL`, `targetCtrlOp`, `targetCtrlSemigroup`,
  `feedbackCtrlSemigroup`, `backstepping_intertwines_feedbackCtrlOp`,
  `backstepping_ctrl_classicalSolution`: exact operator intertwining, semigroup generation,
  similarity conjugation, and classical $H^2(0, 1)$ solution correspondence.
* `norm_ellipticTarget_le_of_pos`: elliptic state bound in the target coordinates.
* `targetCtrlSemigroup_hasGrowthBound_of_cond`,
  `targetCtrlSemigroup_isUniformlyExponentiallyStable_of_cond`,
  `feedbackCtrlSemigroup_isUniformlyExponentiallyStable_of_erfi_cond`: exponential stability of the
  target and closed-loop systems.
* `thmStab_counterexample_neg_gamma` and `stabilization_sim_witness`: counterexample without
  `0 < γ` and Subsection 2.1 simulation witness.

## Main declarations

* `Papers.arxiv_2309_00093.ctrlFeedbackFunctional`, `feedbackCtrlDomain`, `feedbackCtrlOp`
* `Papers.arxiv_2309_00093.targetCtrlOp`, `targetCtrlSemigroup`, `feedbackCtrlSemigroup`
* `Papers.arxiv_2309_00093.backstepping_intertwines_secondDerivL`,
  `backstepping_intertwines_feedbackCtrlOp`, `backstepping_ctrl_classicalSolution`
* `Papers.arxiv_2309_00093.norm_ellipticTarget_le_of_pos`,
  `targetCtrlSemigroup_hasGrowthBound_of_cond`,
  `targetCtrlSemigroup_isUniformlyExponentiallyStable_of_cond`,
  `feedbackCtrlSemigroup_isUniformlyExponentiallyStable_of_erfi_cond`
* `Papers.arxiv_2309_00093.thmStab_counterexample_neg_gamma`, `stabilization_sim_witness`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  * State-feedback law and target system (`\label{thm1}`, `\eqref{27}`, `\eqref{19}`--`\eqref{22}`):
    `ctrlFeedbackFunctional`, `feedbackCtrlDomain`, `feedbackCtrlOp`, `targetCtrlOp`,
    `backstepping_intertwines_feedbackCtrlOp`, `feedbackCtrlSemigroup`,
    `backstepping_ctrl_classicalSolution`.
  * Elliptic target bound (`\label{lemma}`, `\eqref{tt9}`): `norm_ellipticTarget_le_of_pos`.
  * Target and closed-loop Lyapunov stability (`\label{thm-stab}`, `\eqref{c_1}`,
    `\eqref{bound on c1}`): `targetCtrlSemigroup_hasGrowthBound_of_cond`,
    `targetCtrlSemigroup_isUniformlyExponentiallyStable_of_cond`,
    `feedbackCtrlSemigroup_isUniformlyExponentiallyStable_of_erfi_cond`.
  * Subsection 2.1 numerical simulation parameters: `stabilization_sim_witness`.

## Formalization Notes

* Section 2, `\label{thm-stab}` (`\eqref{c_1}`) and the boundary stabilization theorem
  (`\eqref{bound on c1}`) in `arXiv:2309.00093v1`: both statements omit the hypothesis `0 < γ`
  assumed in `\label{lemma}`, without which `|α * β| / γ < 0` for `γ < 0` makes the inequalities
  hold while the closed-loop semigroup is unstable (`thmStab_counterexample_neg_gamma`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2309_00093

/-! ### 1. Boundary feedback functional, closed-loop domain, and Volterra intertwining -/

private lemma ae_imp_Ioo_stab {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g) :
    ∀ᵐ x, x ∈ Ι (0 : ℝ) 1 → f x = g x := by
  rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact h

private lemma ae_imp_Ioc_sub_Ioo {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ y, y ∈ Ι (0 : ℝ) x → f y = g y := by
  rw [uIoc_of_le hx.1.le, ← ae_restrict_iff' measurableSet_Ioc]
  exact ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioo_right hx.2) h

private lemma linearPMap_congr_apply {A B : L2Unit →ₗ.[ℝ] L2Unit} (h : A = B) {x : L2Unit}
    (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

private lemma value_backsteppingEquivH2 (c₂ : ℝ) (u : H2Unit) :
    TauCeti.Wkp.value 2 (backsteppingEquivH2 c₂ u) =
      backsteppingEquivL2 c₂ (TauCeti.Wkp.value 2 u) := by
  rw [backsteppingEquivH2_apply, ← TauCeti.Wkp.valueL_apply 2, map_sub,
    TauCeti.Wkp.valueL_apply 2, TauCeti.Wkp.valueL_apply 2, value_lowerVolterraH2CLM,
    backsteppingEquivL2_apply, volterraKaCLM_def]

/-- Boundary feedback functional on $H^1(0, 1)$:
$w \mapsto \int_0^1 k_x^a(c_2; 1, y)\,w(y)\,dy + k^a(c_2; 1, 1)\,w(1)$. -/
def ctrlFeedbackFunctional (c₂ : ℝ) : H1Unit →L[ℝ] ℝ :=
  (innerSL ℝ (kernelKaDerivXAtOneL2 c₂)).comp TauCeti.W1p.valueL +
    (kernelKa c₂ 1 1) • evalH1CLM 1 (right_mem_Icc.2 zero_le_one)

theorem ctrlFeedbackFunctional_def (c₂ : ℝ) (u : H1Unit) :
    ctrlFeedbackFunctional c₂ u =
      ⟪kernelKaDerivXAtOneL2 c₂, valH1 u⟫_ℝ +
        kernelKa c₂ 1 1 * evalH1 u 1 (right_mem_Icc.2 zero_le_one) := by
  unfold ctrlFeedbackFunctional
  rw [add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    TauCeti.W1p.valueL_apply, ← valH1_def, evalH1CLM_apply]

theorem ctrlFeedbackFunctional_eq_integral (c₂ : ℝ) (u : H1Unit) :
    ctrlFeedbackFunctional c₂ u =
      (∫ y in (0 : ℝ)..1, pderivX (kernelKa c₂) 1 y * TauCeti.W1p.value u y) +
        kernelKa c₂ 1 1 * evalH1 u 1 (right_mem_Icc.2 zero_le_one) := by
  rw [ctrlFeedbackFunctional_def, inner_L2Unit_eq]
  congr 1
  refine intervalIntegral.integral_congr_ae (ae_imp_Ioo_stab ?_)
  filter_upwards [kernelKaDerivXAtOneL2_coeFn_ae c₂] with y hy
  rw [hy, valH1_def]

private lemma ctrlFeedbackFunctional_apply_integral_rep (c₂ : ℝ) (u : H1Unit) :
    ctrlFeedbackFunctional c₂ u =
      (∫ y in (0 : ℝ)..1, pderivX (kernelKa c₂) 1 y *
        TauCeti.W1p.intervalRepresentativeL zero_lt_one u (projIcc 0 1 zero_le_one y)) +
        kernelKa c₂ 1 1 * evalH1 u 1 (right_mem_Icc.2 zero_le_one) := by
  rw [ctrlFeedbackFunctional_eq_integral]
  congr 1
  refine intervalIntegral.integral_congr_ae (ae_imp_Ioo_stab ?_)
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u] with y hy
  rw [hy]

/-- The closed subspace of $H^2(0, 1)$ satisfying the feedback boundary conditions
$w'(0) = 0$ and $w'(1) = \int_0^1 k_x^a(c_2; 1, y)\,w(y)\,dy + k^a(c_2; 1, 1)\,w(1)$. -/
@[expose] def feedbackCtrlH2Submodule (c₂ : ℝ) : Submodule ℝ H2Unit :=
  LinearMap.ker (neumannTraceL -
    (0 : H2Unit →L[ℝ] ℝ).prod ((ctrlFeedbackFunctional c₂).comp toH1L)).toLinearMap

theorem mem_feedbackCtrlH2Submodule_iff (c₂ : ℝ) (u : H2Unit) :
    u ∈ feedbackCtrlH2Submodule c₂ ↔
      (neumannTraceL u).1 = 0 ∧ (neumannTraceL u).2 = ctrlFeedbackFunctional c₂ (toH1 u) := by
  rw [feedbackCtrlH2Submodule, LinearMap.mem_ker]
  change (neumannTraceL -
    (0 : H2Unit →L[ℝ] ℝ).prod ((ctrlFeedbackFunctional c₂).comp toH1L)) u = (0, 0) ↔ _
  rw [sub_apply, ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.comp_apply,
    toH1L_apply, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  dsimp only
  rw [sub_zero, sub_eq_zero]

theorem isClosed_feedbackCtrlH2Submodule (c₂ : ℝ) :
    IsClosed (feedbackCtrlH2Submodule c₂ : Set H2Unit) := by
  change IsClosed {u : H2Unit | (neumannTraceL -
    (0 : H2Unit →L[ℝ] ℝ).prod ((ctrlFeedbackFunctional c₂).comp toH1L)) u = (0, 0)}
  exact isClosed_eq (neumannTraceL -
    (0 : H2Unit →L[ℝ] ℝ).prod ((ctrlFeedbackFunctional c₂).comp toH1L)).continuous
    continuous_const

/-- The closed-loop feedback domain in $L^2(0, 1)$. -/
@[expose] def feedbackCtrlDomain (c₂ : ℝ) : Submodule ℝ L2Unit :=
  LinearMap.range ((TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen)
    (p := 2) 2).toLinearMap.comp (feedbackCtrlH2Submodule c₂).subtype)

theorem mem_feedbackCtrlDomain_iff_exists (c₂ : ℝ) (w : L2Unit) :
    w ∈ feedbackCtrlDomain c₂ ↔
      ∃ u : H2Unit, (neumannTraceL u).1 = 0 ∧
        (neumannTraceL u).2 = ctrlFeedbackFunctional c₂ (toH1 u) ∧
        TauCeti.Wkp.value 2 u = w := by
  constructor
  · rintro ⟨⟨u, hu⟩, h⟩
    obtain ⟨h0, h1⟩ := (mem_feedbackCtrlH2Submodule_iff c₂ u).mp hu
    refine ⟨u, h0, h1, ?_⟩
    change TauCeti.Wkp.valueL 2 u = w at h
    rwa [TauCeti.Wkp.valueL_apply] at h
  · rintro ⟨u, h0, h1, rfl⟩
    exact ⟨⟨u, (mem_feedbackCtrlH2Submodule_iff c₂ u).mpr ⟨h0, h1⟩⟩,
      TauCeti.Wkp.valueL_apply 2 u⟩

private theorem valueL_comp_feedbackSubtype_injective (c₂ : ℝ) :
    Function.Injective ((TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen)
      (p := 2) 2).toLinearMap.comp (feedbackCtrlH2Submodule c₂).subtype) := fun u v h => by
  apply Subtype.ext; apply TauCeti.Wkp.ext 2
  change TauCeti.Wkp.valueL 2 (u : H2Unit) = TauCeti.Wkp.valueL 2 (v : H2Unit) at h
  rwa [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply] at h

/-- Canonical linear equivalence between `feedbackCtrlH2Submodule c₂` and
`feedbackCtrlDomain c₂`. -/
def feedbackCtrlH2Equiv (c₂ : ℝ) :
    feedbackCtrlH2Submodule c₂ ≃ₗ[ℝ] feedbackCtrlDomain c₂ :=
  LinearEquiv.ofInjective _ (valueL_comp_feedbackSubtype_injective c₂)

theorem coe_feedbackCtrlH2Equiv_apply (c₂ : ℝ) (u : feedbackCtrlH2Submodule c₂) :
    (feedbackCtrlH2Equiv c₂ u : L2Unit) = TauCeti.Wkp.value 2 (u : H2Unit) :=
  TauCeti.Wkp.valueL_apply 2 (u : H2Unit)

theorem value_coe_feedbackCtrlH2Equiv_symm (c₂ : ℝ) (w : feedbackCtrlDomain c₂) :
    TauCeti.Wkp.value 2 ((feedbackCtrlH2Equiv c₂).symm w : H2Unit) = (w : L2Unit) := by
  have h := congrArg Subtype.val ((feedbackCtrlH2Equiv c₂).apply_symm_apply w)
  rwa [coe_feedbackCtrlH2Equiv_apply] at h

private lemma neumannTraceL_lowerVolterraH2CLM_ka (c₂ : ℝ) (u : H2Unit) :
    neumannTraceL (lowerVolterraH2CLM (kernelKa c₂) (contDiff_kernelKa c₂) u) =
      (0, ctrlFeedbackFunctional c₂ (toH1 u)) := by
  rw [neumannTraceL_apply]
  have h0 : TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one
      (lowerVolterraH2CLM (kernelKa c₂) (contDiff_kernelKa c₂) u)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
    rw [derivIntervalRepresentativeL_lowerVolterraH2CLM_zero, kernelKa_bc_diag]
    ring
  have h1 : TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one
      (lowerVolterraH2CLM (kernelKa c₂) (contDiff_kernelKa c₂) u)
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = ctrlFeedbackFunctional c₂ (toH1 u) := by
    rw [derivIntervalRepresentativeL_lowerVolterraH2CLM, ctrlFeedbackFunctional_apply_integral_rep,
      TauCeti.Wkp.firstOrder_succ, TauCeti.Wkp.firstOrder_zero, ← toH1_def]
    change kernelKa c₂ 1 1 * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) + _ = _
    ring
  exact Prod.ext h0 h1

/-- Exact transformation of Neumann boundary traces under the $H^2(0, 1)$ Volterra backstepping
equivalence `backsteppingEquivH2 c₂`. -/
theorem neumannTraceL_backsteppingEquivH2 (c₂ : ℝ) (u : H2Unit) :
    neumannTraceL (backsteppingEquivH2 c₂ u) =
      ((neumannTraceL u).1, (neumannTraceL u).2 - ctrlFeedbackFunctional c₂ (toH1 u)) := by
  rw [backsteppingEquivH2_apply, map_sub, neumannTraceL_lowerVolterraH2CLM_ka]
  ext <;> simp

theorem backsteppingEquivH2_mem_neumannH2Submodule_iff (c₂ : ℝ) (u : H2Unit) :
    backsteppingEquivH2 c₂ u ∈ neumannH2Submodule ↔ u ∈ feedbackCtrlH2Submodule c₂ := by
  rw [mem_neumannH2Submodule_iff, neumannTraceL_backsteppingEquivH2,
    mem_feedbackCtrlH2Submodule_iff, Prod.ext_iff, sub_eq_zero]

theorem backsteppingEquivL2_mem_neumannDomain_iff (c₂ : ℝ) (w : L2Unit) :
    backsteppingEquivL2 c₂ w ∈ neumannDomain ↔ w ∈ feedbackCtrlDomain c₂ := by
  constructor
  · intro hw
    obtain ⟨uTilde, huTilde_tr, huTilde_val⟩ := (mem_neumannDomain_iff_exists _).mp hw
    let u : H2Unit := (backsteppingEquivH2 c₂).symm uTilde
    have hu_mem : u ∈ feedbackCtrlH2Submodule c₂ := by
      rw [← backsteppingEquivH2_mem_neumannH2Submodule_iff, mem_neumannH2Submodule_iff]
      simpa [u] using huTilde_tr
    have hu_val : TauCeti.Wkp.value 2 u = w := by
      apply (backsteppingEquivL2 c₂).injective
      have hv := value_backsteppingEquivH2 c₂ u
      simp only [u, ContinuousLinearEquiv.apply_symm_apply] at hv
      rw [← hv, huTilde_val]
    obtain ⟨h0, h1⟩ := (mem_feedbackCtrlH2Submodule_iff c₂ u).mp hu_mem
    exact (mem_feedbackCtrlDomain_iff_exists c₂ w).mpr ⟨u, h0, h1, hu_val⟩
  · intro hw
    obtain ⟨u, h0, h1, hu_val⟩ := (mem_feedbackCtrlDomain_iff_exists c₂ w).mp hw
    have hu_mem : u ∈ feedbackCtrlH2Submodule c₂ :=
      (mem_feedbackCtrlH2Submodule_iff c₂ u).mpr ⟨h0, h1⟩
    have huTilde_mem : backsteppingEquivH2 c₂ u ∈ neumannH2Submodule :=
      (backsteppingEquivH2_mem_neumannH2Submodule_iff c₂ u).mpr hu_mem
    refine (mem_neumannDomain_iff_exists _).mpr
      ⟨backsteppingEquivH2 c₂ u, (mem_neumannH2Submodule_iff _).mp huTilde_mem, ?_⟩
    rw [value_backsteppingEquivH2, hu_val]

private lemma pderivX_kernelKa_diag_add_pderivY (c x : ℝ) :
    pderivX (kernelKa c) x x + pderivY (kernelKa c) x x = -(1 / 2) * c := by
  have hd : HasDerivAt (fun s : ℝ => kernelKa c s s) (-(1 / 2) * c) x := by
    have heq : (fun s : ℝ => kernelKa c s s) = fun s => -(1 / 2) * c * s :=
      funext (kernelKa_bc_diag c)
    rw [heq]
    simpa using (hasDerivAt_id x).const_mul (-(1 / 2) * c)
  exact (hasDerivAt_diag_kernel (contDiff_kernelKa c) x).unique hd

private lemma intervalIntegrable_kernel_mul_L2 (K : ℝ → ℝ → ℝ)
    (hK : Continuous (Function.uncurry K)) (f : L2Unit) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun y => K x y * (f : ℝ → ℝ) y) volume 0 x := by
  have hf : IntervalIntegrable (f : ℝ → ℝ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (Lp.memLp f).integrable one_le_two
  have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right hx.2
  have hf_sub : IntervalIntegrable (f : ℝ → ℝ) volume 0 x := hf.mono_set hsub
  have hKc : ContinuousOn (fun y => K x y) (Set.uIcc 0 x) :=
    (hK.comp (continuous_const.prodMk continuous_id)).continuousOn
  simpa only [mul_comm] using hf_sub.mul_continuousOn hKc

/-- Core differential intertwining identity of Volterra backstepping: for every `u ∈ H^2(0, 1)`
satisfying the left Neumann boundary condition `u'(0) = 0`,
`(I - K^a)(u'') = ((I - K^a) u)'' - c₂ ((I - K^a) u)`. -/
theorem backstepping_intertwines_secondDerivL (c₂ : ℝ) (u : H2Unit)
    (hu0 : (neumannTraceL u).1 = 0) :
    backsteppingEquivL2 c₂ (secondDerivL u) =
      secondDerivL (backsteppingEquivH2 c₂ u) -
        c₂ • TauCeti.Wkp.value 2 (backsteppingEquivH2 c₂ u) := by
  have hleft_trace : TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one u
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
    rw [neumannTraceL_apply] at hu0
    exact hu0
  let Ku := lowerVolterraH2CLM (kernelKa c₂) (contDiff_kernelKa c₂) u
  have hRHS_eq : secondDerivL (backsteppingEquivH2 c₂ u) -
      c₂ • TauCeti.Wkp.value 2 (backsteppingEquivH2 c₂ u) =
      secondDerivL u - secondDerivL Ku -
        c₂ • (TauCeti.Wkp.value 2 u - volterraKaCLM c₂ (TauCeti.Wkp.value 2 u)) := by
    rw [value_backsteppingEquivH2, backsteppingEquivL2_apply, backsteppingEquivH2_apply, map_sub]
  rw [hRHS_eq, backsteppingEquivL2_apply]
  refine Lp.ext ?_
  have hw0_ae : (TauCeti.Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x => TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 u)
        (projIcc 0 1 zero_le_one x) := by
    rw [← TauCeti.Wkp.value_firstOrder 1 u]
    exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 u)
  have hw1_ae : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x => TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one u
        (projIcc 0 1 zero_le_one x) := by
    rw [TauCeti.Wkp.firstOrder_succ, TauCeti.Wkp.firstOrder_zero]
    exact TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL zero_lt_one u
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    Lp.coeFn_sub (secondDerivL u) (volterraKaCLM c₂ (secondDerivL u)),
    Lp.coeFn_sub (secondDerivL u - secondDerivL Ku)
      (c₂ • (TauCeti.Wkp.value 2 u - volterraKaCLM c₂ (TauCeti.Wkp.value 2 u))),
    Lp.coeFn_sub (secondDerivL u) (secondDerivL Ku),
    Lp.coeFn_smul c₂ (TauCeti.Wkp.value 2 u - volterraKaCLM c₂ (TauCeti.Wkp.value 2 u)),
    Lp.coeFn_sub (TauCeti.Wkp.value 2 u) (volterraKaCLM c₂ (TauCeti.Wkp.value 2 u)),
    coeFn_lowerVolterraCLM (contDiff_kernelKa c₂).continuous (secondDerivL u),
    coeFn_lowerVolterraCLM (contDiff_kernelKa c₂).continuous (TauCeti.Wkp.value 2 u),
    secondDerivL_coeFn_ae Ku,
    iteratedGradient_lowerVolterraH2CLM_ae (kernelKa c₂) (contDiff_kernelKa c₂) u,
    hw0_ae, hw1_ae]
    with x hx hLsub hRsub1 hRsub2 hRsmul hRvsub hKa_dd hKa_val hKu_coe hKu_ig hw0 hw1
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  rw [hLsub, Pi.sub_apply, hRsub1, Pi.sub_apply, hRsub2, Pi.sub_apply, hRsmul, Pi.smul_apply,
    smul_eq_mul, hRvsub, Pi.sub_apply, volterraKaCLM_def, hKa_dd, hKa_val, hKu_coe, hKu_ig]
  have hint_dd : ∫ y in (0 : ℝ)..x, kernelKa c₂ x y * (secondDerivL u : ℝ → ℝ) y =
      ∫ y in (0 : ℝ)..x, kernelKa c₂ x y * TauCeti.Wkp.iteratedGradient 1 u y 1 := by
    refine intervalIntegral.integral_congr_ae (ae_imp_Ioc_sub_Ioo ?_ hx)
    filter_upwards [secondDerivL_coeFn_ae u] with y hy
    rw [hy]
  have hibp := integral_mul_iteratedGradient_H2_zero_right (contDiff_kernelKa c₂) u hxIcc
  rw [hleft_trace, kernelKa_bc_y_zero, mul_zero, sub_zero, zero_mul, add_zero] at hibp
  have hint_pde : ∫ y in (0 : ℝ)..x, pderivYY (kernelKa c₂) x y * TauCeti.Wkp.value 2 u y =
      (∫ y in (0 : ℝ)..x, pderivXX (kernelKa c₂) x y * TauCeti.Wkp.value 2 u y) -
        c₂ * ∫ y in (0 : ℝ)..x, kernelKa c₂ x y * TauCeti.Wkp.value 2 u y := by
    have hcongr : ∫ y in (0 : ℝ)..x, pderivYY (kernelKa c₂) x y * TauCeti.Wkp.value 2 u y =
        ∫ y in (0 : ℝ)..x, (pderivXX (kernelKa c₂) x y * TauCeti.Wkp.value 2 u y -
          c₂ * (kernelKa c₂ x y * TauCeti.Wkp.value 2 u y)) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hpde := kernelKa_pde c₂ x y
      calc pderivYY (kernelKa c₂) x y * TauCeti.Wkp.value 2 u y
          = (pderivXX (kernelKa c₂) x y - c₂ * kernelKa c₂ x y) * TauCeti.Wkp.value 2 u y := by
              congr 1; linarith
        _ = pderivXX (kernelKa c₂) x y * TauCeti.Wkp.value 2 u y -
              c₂ * (kernelKa c₂ x y * TauCeti.Wkp.value 2 u y) := by ring
    have hi1 := intervalIntegrable_kernel_mul_L2 (pderivXX (kernelKa c₂))
      (contDiff_pderivX (contDiff_pderivX (contDiff_kernelKa c₂))).continuous
      (TauCeti.Wkp.value 2 u) hxIcc
    have hi2 := (intervalIntegrable_kernel_mul_L2 (kernelKa c₂)
      (contDiff_kernelKa c₂).continuous (TauCeti.Wkp.value 2 u) hxIcc).const_mul c₂
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  rw [hint_dd, hibp, hint_pde]
  have hdiag : 2 * pderivX (kernelKa c₂) x x + 2 * pderivY (kernelKa c₂) x x = -c₂ := by
    linarith [pderivX_kernelKa_diag_add_pderivY c₂ x]
  rw [projIcc_of_mem zero_le_one hxIcc] at hw0 hw1
  rw [hw0, hw1, show 2 * pderivX (kernelKa c₂) x x + pderivY (kernelKa c₂) x x =
    -c₂ - pderivY (kernelKa c₂) x x by linarith [hdiag] ]
  ring

/-! ### 2. Closed-loop feedback operator, target system, and `Theorem \ref{thm1}` -/

/-- Closed-loop state-feedback generator $A_{\mathrm{fb}} = \Delta - \rho I + \alpha \beta
(\gamma I - \Delta)^{-1}$ on the feedback domain `feedbackCtrlDomain c₂`. -/
@[expose] def feedbackCtrlOp (ρ α β γ c₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    L2Unit →ₗ.[ℝ] L2Unit where
  domain := feedbackCtrlDomain c₂
  toFun :=
    let L : feedbackCtrlDomain c₂ →ₗ[ℝ] L2Unit :=
      secondDerivL.toLinearMap.comp
        ((feedbackCtrlH2Submodule c₂).subtype.comp (feedbackCtrlH2Equiv c₂).symm.toLinearMap)
    let S : feedbackCtrlDomain c₂ →ₗ[ℝ] L2Unit := (feedbackCtrlDomain c₂).subtype
    L - ρ • S + (α * β) • ((ellipticOpInv γ hγ).toLinearMap.comp S)

@[simp]
theorem feedbackCtrlOp_domain (ρ α β γ c₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    (feedbackCtrlOp ρ α β γ c₂ hγ).domain = feedbackCtrlDomain c₂ := rfl

theorem feedbackCtrlOp_apply (ρ α β γ c₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (w : (feedbackCtrlOp ρ α β γ c₂ hγ).domain) :
    feedbackCtrlOp ρ α β γ c₂ hγ w =
      secondDerivL ((feedbackCtrlH2Equiv c₂).symm ⟨w, w.property⟩ : H2Unit) -
        ρ • (w : L2Unit) + (α * β) • ellipticOpInv γ hγ (w : L2Unit) := rfl

/-- Bounded perturbation part of the state-feedback target system:
$-(c_2 + \rho) I + \alpha \beta (I - K^a)(\gamma I - \Delta)^{-1}(I + L^a)$. -/
def targetCtrlPerturb (ρ α β γ c₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    L2Unit →L[ℝ] L2Unit :=
  -(c₂ + ρ) • ContinuousLinearMap.id ℝ L2Unit +
    (α * β) • ((backsteppingEquivL2 c₂).toContinuousLinearMap.comp
      ((ellipticOpInv γ hγ).comp (backsteppingEquivL2 c₂).symm.toContinuousLinearMap))

theorem targetCtrlPerturb_apply (ρ α β γ c₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) (w : L2Unit) :
    targetCtrlPerturb ρ α β γ c₂ hγ w =
      -(c₂ + ρ) • w +
        (α * β) •
          backsteppingEquivL2 c₂ (ellipticOpInv γ hγ ((backsteppingEquivL2 c₂).symm w)) := by
  simp only [targetCtrlPerturb, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

/-- State-feedback target generator on `neumannDomain`. -/
@[expose] def targetCtrlOp (ρ α β γ c₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) : L2Unit →ₗ.[ℝ] L2Unit where
  domain := neumannDomain
  toFun :=
    let L : neumannDomain →ₗ[ℝ] L2Unit := laplacianNeumann.toFun
    (targetCtrlPerturb ρ α β γ c₂ hγ).toLinearMap.comp neumannDomain.subtype + L

@[simp]
theorem targetCtrlOp_domain (ρ α β γ c₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    (targetCtrlOp ρ α β γ c₂ hγ).domain = neumannDomain := rfl

theorem targetCtrlOp_apply (ρ α β γ c₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (w : (targetCtrlOp ρ α β γ c₂ hγ).domain) :
    targetCtrlOp ρ α β γ c₂ hγ w =
      laplacianNeumann ⟨w, w.property⟩ - (c₂ + ρ) • (w : L2Unit) +
        (α * β) • backsteppingEquivL2 c₂
          (ellipticOpInv γ hγ ((backsteppingEquivL2 c₂).symm (w : L2Unit))) := by
  change (targetCtrlPerturb ρ α β γ c₂ hγ) (w : L2Unit) + laplacianNeumann ⟨w, w.property⟩ = _
  rw [targetCtrlPerturb_apply, neg_smul]
  abel

private lemma laplacianNeumann_eq_coupledOp_zero :
    laplacianNeumann =
      coupledOp 0 0 0 1 (fun n h => by linarith [sq_nonneg ((n : ℝ) * Real.pi)]) := by
  refine LinearPMap.ext rfl fun w hw1 hw2 => ?_
  rw [coupledOp_apply]
  simp only [zero_smul, sub_zero, zero_mul, add_zero]

private theorem exists_targetCtrlSemigroup (ρ α β γ c₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    ∃ T : TauCeti.Semigroups.StronglyContinuousSemigroup L2Unit,
      T.generator = targetCtrlOp ρ α β γ c₂ hγ := by
  let hγ₁ : ∀ n : ℕ, (1 : ℝ) ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
    linarith [sq_nonneg ((n : ℝ) * Real.pi)]
  let S₀ := coupledSemigroup 0 0 0 1 hγ₁
  have hS₀_gen : S₀.generator = laplacianNeumann :=
    (coupledSemigroup_generator 0 0 0 1 hγ₁).trans laplacianNeumann_eq_coupledOp_zero.symm
  obtain ⟨ω₀, M₀, hb₀⟩ := S₀.existsGrowthBound
  obtain ⟨T, hTgen, _⟩ := S₀.exists_generator_eq_vadd hb₀ (targetCtrlPerturb ρ α β γ c₂ hγ)
  have hvadd : ((targetCtrlPerturb ρ α β γ c₂ hγ : L2Unit →ₗ[ℝ] L2Unit) +ᵥ laplacianNeumann) =
      targetCtrlOp ρ α β γ c₂ hγ := by
    refine LinearPMap.ext (LinearPMap.vadd_domain _ _) fun w hw1 hw2 => ?_
    rw [LinearPMap.vadd_apply]
    change targetCtrlPerturb ρ α β γ c₂ hγ w + laplacianNeumann ⟨w, hw1⟩ = _
    rw [targetCtrlOp_apply, targetCtrlPerturb_apply, neg_smul]
    have hlap_eq : laplacianNeumann ⟨w, hw1⟩ =
        laplacianNeumann ⟨(⟨w, hw2⟩ : (targetCtrlOp ρ α β γ c₂ hγ).domain), hw2⟩ := rfl
    rw [hlap_eq]
    abel
  refine ⟨T, ?_⟩
  rw [hS₀_gen, hvadd] at hTgen
  exact hTgen

/-- The unique $C_0$-semigroup on $L^2(0, 1)$ generated by the target operator `targetCtrlOp`. -/
def targetCtrlSemigroup (ρ α β γ c₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    TauCeti.Semigroups.StronglyContinuousSemigroup L2Unit :=
  (exists_targetCtrlSemigroup ρ α β γ c₂ hγ).choose

@[simp]
theorem targetCtrlSemigroup_generator (ρ α β γ c₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    (targetCtrlSemigroup ρ α β γ c₂ hγ).generator = targetCtrlOp ρ α β γ c₂ hγ :=
  (exists_targetCtrlSemigroup ρ α β γ c₂ hγ).choose_spec

theorem existsUnique_targetCtrlSemigroup (ρ α β γ c₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    ∃! T : TauCeti.Semigroups.StronglyContinuousSemigroup L2Unit,
      T.generator = targetCtrlOp ρ α β γ c₂ hγ :=
  ⟨targetCtrlSemigroup ρ α β γ c₂ hγ, targetCtrlSemigroup_generator ρ α β γ c₂ hγ,
    fun _ hT => TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq
      (hT.trans (targetCtrlSemigroup_generator ρ α β γ c₂ hγ).symm)⟩

/-- Exact operator intertwining: the backstepping transformation $T = I - K^a$ conjugates
`feedbackCtrlOp` onto `targetCtrlOp`. -/
theorem backstepping_intertwines_feedbackCtrlOp (ρ α β γ c₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) {w : L2Unit}
    (hw : w ∈ feedbackCtrlDomain c₂) :
    backsteppingEquivL2 c₂ (feedbackCtrlOp ρ α β γ c₂ hγ ⟨w, hw⟩) =
      targetCtrlOp ρ α β γ c₂ hγ
        ⟨backsteppingEquivL2 c₂ w, (backsteppingEquivL2_mem_neumannDomain_iff c₂ w).mpr hw⟩ := by
  let u := (feedbackCtrlH2Equiv c₂).symm ⟨w, hw⟩
  have hu_mem : (u : H2Unit) ∈ feedbackCtrlH2Submodule c₂ := u.property
  have hu_tr := (mem_feedbackCtrlH2Submodule_iff c₂ (u : H2Unit)).mp hu_mem
  have hu_val : TauCeti.Wkp.value 2 (u : H2Unit) = w :=
    value_coe_feedbackCtrlH2Equiv_symm c₂ ⟨w, hw⟩
  let uTilde := backsteppingEquivH2 c₂ (u : H2Unit)
  have huTilde_mem : uTilde ∈ neumannH2Submodule :=
    (backsteppingEquivH2_mem_neumannH2Submodule_iff c₂ (u : H2Unit)).mpr hu_mem
  have huTilde_val : TauCeti.Wkp.value 2 uTilde = backsteppingEquivL2 c₂ w := by
    rw [← hu_val]; exact value_backsteppingEquivH2 c₂ (u : H2Unit)
  have huTilde_eq : (⟨uTilde, huTilde_mem⟩ : neumannH2Submodule) =
      neumannH2Equiv.symm ⟨backsteppingEquivL2 c₂ w,
        (backsteppingEquivL2_mem_neumannDomain_iff c₂ w).mpr hw⟩ := by
    apply neumannH2Equiv.injective
    ext1
    rw [neumannH2Equiv.apply_symm_apply, coe_neumannH2Equiv_apply, huTilde_val]
  have hlap : laplacianNeumann ⟨backsteppingEquivL2 c₂ w,
      (backsteppingEquivL2_mem_neumannDomain_iff c₂ w).mpr hw⟩ = secondDerivL uTilde := by
    rw [laplacianNeumann_apply, ← huTilde_eq]
  have hinter := backstepping_intertwines_secondDerivL c₂ (u : H2Unit) hu_tr.1
  rw [huTilde_val] at hinter
  rw [feedbackCtrlOp_apply, map_add, map_sub, map_smul, map_smul, hinter,
    targetCtrlOp_apply, hlap]
  simp only [ContinuousLinearEquiv.symm_apply_apply, add_smul]
  abel

/-- The unique closed-loop $C_0$-semigroup on $L^2(0, 1)$ under backstepping boundary state
feedback, defined by similarity transport of `targetCtrlSemigroup` along
$(I - K^a)^{-1} = I + L^a$. -/
def feedbackCtrlSemigroup (ρ α β γ c₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    TauCeti.Semigroups.StronglyContinuousSemigroup L2Unit :=
  (targetCtrlSemigroup ρ α β γ c₂ hγ).similar (backsteppingEquivL2 c₂).symm

@[simp]
theorem feedbackCtrlSemigroup_generator (ρ α β γ c₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    (feedbackCtrlSemigroup ρ α β γ c₂ hγ).generator = feedbackCtrlOp ρ α β γ c₂ hγ := by
  let T := targetCtrlSemigroup ρ α β γ c₂ hγ
  let e := (backsteppingEquivL2 c₂).symm
  have hdom : (feedbackCtrlSemigroup ρ α β γ c₂ hγ).generator.domain =
      feedbackCtrlDomain c₂ := by
    ext w
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain, feedbackCtrlSemigroup,
      TauCeti.Semigroups.StronglyContinuousSemigroup.mem_similar_domain_iff,
      ← T.generator_domain, targetCtrlSemigroup_generator, targetCtrlOp_domain]
    change (backsteppingEquivL2 c₂) w ∈ neumannDomain ↔ w ∈ feedbackCtrlDomain c₂
    exact backsteppingEquivL2_mem_neumannDomain_iff c₂ w
  refine LinearPMap.ext hdom fun w hw1 hw2 => ?_
  have hw_dom : w ∈ (T.similar e).domain := by
    rwa [← TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
  change (T.similar e).generator ⟨w, hw1⟩ = feedbackCtrlOp ρ α β γ c₂ hγ ⟨w, hw2⟩
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.similar_generator_apply T e hw_dom]
  apply (backsteppingEquivL2 c₂).injective
  have he_symm : e.symm = backsteppingEquivL2 c₂ := ContinuousLinearEquiv.symm_symm _
  have hw_back : backsteppingEquivL2 c₂ w ∈ (targetCtrlOp ρ α β γ c₂ hγ).domain :=
    (backsteppingEquivL2_mem_neumannDomain_iff c₂ w).mpr hw2
  have hgen_T : T.generator ⟨e.symm w, by
      rw [T.generator_domain]; exact (T.mem_similar_domain_iff e w).mp hw_dom⟩ =
      targetCtrlOp ρ α β γ c₂ hγ ⟨backsteppingEquivL2 c₂ w, hw_back⟩ := by
    have hmem1 : e.symm w ∈ T.generator.domain := by
      rw [T.generator_domain]; exact (T.mem_similar_domain_iff e w).mp hw_dom
    have hmem2 : e.symm w ∈ (targetCtrlOp ρ α β γ c₂ hγ).domain := by
      rw [← targetCtrlSemigroup_generator ρ α β γ c₂ hγ]; exact hmem1
    have h1 := linearPMap_congr_apply (targetCtrlSemigroup_generator ρ α β γ c₂ hγ) hmem1 hmem2
    have heq : (⟨e.symm w, hmem2⟩ : (targetCtrlOp ρ α β γ c₂ hγ).domain) =
        ⟨backsteppingEquivL2 c₂ w, hw_back⟩ := by
      ext1; simp [he_symm]
    rwa [heq] at h1
  rw [show e (T.generator _) = (backsteppingEquivL2 c₂).symm (T.generator _) from rfl,
    ContinuousLinearEquiv.apply_symm_apply, hgen_T,
    backstepping_intertwines_feedbackCtrlOp ρ α β γ c₂ hγ hw2]

theorem existsUnique_feedbackCtrlSemigroup (ρ α β γ c₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    ∃! S : TauCeti.Semigroups.StronglyContinuousSemigroup L2Unit,
      S.generator = feedbackCtrlOp ρ α β γ c₂ hγ :=
  ⟨feedbackCtrlSemigroup ρ α β γ c₂ hγ, feedbackCtrlSemigroup_generator ρ α β γ c₂ hγ,
    fun _ hS => TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq
      (hS.trans (feedbackCtrlSemigroup_generator ρ α β γ c₂ hγ).symm)⟩

/-- Classical backstepping solution correspondence: for every initial state
$w_0 \in D(A_{\mathrm{fb}})$, the closed-loop trajectory $w(t) = S_{\mathrm{fb}}(t) w_0$ together
with $v(t) = \beta (A^\gamma)^{-1} w(t)$ satisfies the coupled parabolic-elliptic PDE with
backstepping Neumann boundary feedback $u(t)$, and the transformed state
$\tilde{w}(t) = (I - K^a) w(t)$ together with $v(t)$ solves the homogeneous-Neumann target PDE
on $[0, \infty)$. -/
theorem backstepping_ctrl_classicalSolution (ρ α β γ c₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) {w₀ : L2Unit}
    (hw₀ : w₀ ∈ feedbackCtrlDomain c₂) :
    let S := feedbackCtrlSemigroup ρ α β γ c₂ hγ
    let T := targetCtrlSemigroup ρ α β γ c₂ hγ
    let w : ℝ → L2Unit := fun t => S.realOperator t w₀
    let wTilde : ℝ → L2Unit := fun t => T.realOperator t (backsteppingEquivL2 c₂ w₀)
    w 0 = w₀ ∧ wTilde 0 = backsteppingEquivL2 c₂ w₀ ∧
    (∀ t : ℝ, 0 ≤ t →
      ∃ (hw_mem : w t ∈ feedbackCtrlDomain c₂) (hwTilde_mem : wTilde t ∈ neumannDomain)
        (hv_mem : β • ellipticOpInv γ hγ (w t) ∈ neumannDomain),
      let wH2 : H2Unit := ((feedbackCtrlH2Equiv c₂).symm ⟨w t, hw_mem⟩ : H2Unit)
      let wTildeH2 : H2Unit := ((neumannH2Equiv.symm ⟨wTilde t, hwTilde_mem⟩) : H2Unit)
      let vH2 : H2Unit := ((neumannH2Equiv.symm ⟨β • ellipticOpInv γ hγ (w t), hv_mem⟩) : H2Unit)
      let v : L2Unit := β • ellipticOpInv γ hγ (w t)
      let u : ℝ := (∫ y in (0 : ℝ)..1, pderivX (kernelKa c₂) 1 y * w t y) +
        kernelKa c₂ 1 1 * evalH1 (toH1 wH2) 1 (right_mem_Icc.2 zero_le_one)
      wTilde t = w t - volterraKaCLM c₂ (w t) ∧
      w t = wTilde t + volterraLaCLM c₂ (wTilde t) ∧
      HasDerivWithinAt w
        (secondDerivL wH2 - ρ • w t + α • v) (Set.Ici 0) t ∧
      secondDerivL vH2 - γ • v + β • w t = 0 ∧
      neumannTraceL wH2 = (0, u) ∧
      neumannTraceL vH2 = (0, 0) ∧
      HasDerivWithinAt wTilde
        (secondDerivL wTildeH2 - (c₂ + ρ) • wTilde t + α • v - α • volterraKaCLM c₂ v)
        (Set.Ici 0) t ∧
      secondDerivL vH2 - γ • v + β • wTilde t + β • volterraLaCLM c₂ (wTilde t) = 0 ∧
      neumannTraceL wTildeH2 = (0, 0)) := by
  intro S T w wTilde
  have hw₀S : w₀ ∈ S.domain := by
    rw [← S.generator_domain, feedbackCtrlSemigroup_generator]; exact hw₀
  have hwTilde₀_mem : backsteppingEquivL2 c₂ w₀ ∈ neumannDomain :=
    (backsteppingEquivL2_mem_neumannDomain_iff c₂ w₀).mpr hw₀
  have hwTilde₀T : backsteppingEquivL2 c₂ w₀ ∈ T.domain := by
    rw [← T.generator_domain, targetCtrlSemigroup_generator]; exact hwTilde₀_mem
  have hwTilde_eq : ∀ t : ℝ, wTilde t = backsteppingEquivL2 c₂ (w t) := fun t => by
    dsimp only [w, wTilde, S, feedbackCtrlSemigroup]
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.similar_realOperator_apply,
      ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨S.realOperator_zero_apply w₀, T.realOperator_zero_apply _, fun t ht => ?_⟩
  have hw_mem : w t ∈ feedbackCtrlDomain c₂ := by
    have hm := S.realOperator_mem_domain (s := t) hw₀S
    rwa [← S.generator_domain, feedbackCtrlSemigroup_generator] at hm
  have hwTilde_mem : wTilde t ∈ neumannDomain := by
    rw [hwTilde_eq t]; exact (backsteppingEquivL2_mem_neumannDomain_iff c₂ (w t)).mpr hw_mem
  have hv_mem : β • ellipticOpInv γ hγ (w t) ∈ neumannDomain :=
    neumannDomain.smul_mem β (ellipticOpInv_mem_neumannDomain γ hγ (w t))
  refine ⟨hw_mem, hwTilde_mem, hv_mem, ?_⟩
  dsimp only
  set wH2 : H2Unit := ((feedbackCtrlH2Equiv c₂).symm ⟨w t, hw_mem⟩ : H2Unit)
  set wTildeH2 : H2Unit := ((neumannH2Equiv.symm ⟨wTilde t, hwTilde_mem⟩) : H2Unit)
  set vH2 : H2Unit := ((neumannH2Equiv.symm ⟨β • ellipticOpInv γ hγ (w t), hv_mem⟩) : H2Unit)
  set v : L2Unit := β • ellipticOpInv γ hγ (w t)
  have hw_back : w t = wTilde t + volterraLaCLM c₂ (wTilde t) := by
    rw [hwTilde_eq t, ← backsteppingEquivL2_symm_apply c₂, ContinuousLinearEquiv.symm_apply_apply]
  have hderiv_w : HasDerivWithinAt w (secondDerivL wH2 - ρ • w t + α • v) (Set.Ici 0) t := by
    have h1 := S.realOperator_hasDerivWithinAt_Ici ⟨w₀, hw₀S⟩ ht
    have hgen_eq : S.generator ⟨w t, (by
        rw [S.generator_domain]; exact S.realOperator_mem_domain hw₀S)⟩ =
        feedbackCtrlOp ρ α β γ c₂ hγ ⟨w t, hw_mem⟩ :=
      linearPMap_congr_apply (feedbackCtrlSemigroup_generator ρ α β γ c₂ hγ) _ hw_mem
    rw [hgen_eq, feedbackCtrlOp_apply] at h1
    have hsmul : (α * β) • ellipticOpInv γ hγ (w t) = α • v := by
      dsimp only [v]; rw [smul_smul]
    simpa only [w, hsmul] using h1
  have hell_v : secondDerivL vH2 - γ • v + β • w t = 0 := by
    have heq_ell := ellipticOp_comp_ellipticOpInv γ hγ (w t)
    rw [ellipticOp_apply] at heq_ell
    have hv_smul := congrArg (fun z : L2Unit => β • z) heq_ell
    rw [smul_sub, smul_comm β γ _] at hv_smul
    have hlap_v : β • laplacianNeumann ⟨ellipticOpInv γ hγ (w t),
        ellipticOpInv_mem_neumannDomain γ hγ (w t)⟩ = secondDerivL vH2 := by
      have hv_coe : (⟨v, hv_mem⟩ : neumannDomain) =
          β • ⟨ellipticOpInv γ hγ (w t), ellipticOpInv_mem_neumannDomain γ hγ (w t)⟩ := rfl
      have hsymm : (neumannH2Equiv.symm ⟨v, hv_mem⟩ : H2Unit) =
          β • (neumannH2Equiv.symm ⟨ellipticOpInv γ hγ (w t),
            ellipticOpInv_mem_neumannDomain γ hγ (w t)⟩ : H2Unit) := by
        rw [hv_coe, map_smul]; rfl
      rw [show vH2 = (neumannH2Equiv.symm ⟨v, hv_mem⟩ : H2Unit) from rfl, hsymm, map_smul]
      rfl
    rw [hlap_v] at hv_smul
    have h1 : γ • v - secondDerivL vH2 = β • w t := hv_smul
    rw [← h1]
    abel
  have htr_w : neumannTraceL wH2 =
      (0, (∫ y in (0 : ℝ)..1, pderivX (kernelKa c₂) 1 y * w t y) +
        kernelKa c₂ 1 1 * evalH1 (toH1 wH2) 1 (right_mem_Icc.2 zero_le_one)) := by
    have hmem := (mem_feedbackCtrlH2Submodule_iff c₂ wH2).mp
      ((feedbackCtrlH2Equiv c₂).symm ⟨w t, hw_mem⟩).property
    have hval_w : TauCeti.Wkp.value 2 wH2 = w t :=
      value_coe_feedbackCtrlH2Equiv_symm c₂ ⟨w t, hw_mem⟩
    have hval_toH1 : TauCeti.W1p.value (toH1 wH2) = w t := by
      rw [← valH1_def, valH1_toH1, hval_w]
    have hfb := ctrlFeedbackFunctional_eq_integral c₂ (toH1 wH2)
    rw [hval_toH1] at hfb
    exact Prod.ext hmem.1 (hmem.2.trans hfb)
  have htr_v : neumannTraceL vH2 = (0, 0) :=
    (mem_neumannH2Submodule_iff vH2).mp
      (neumannH2Equiv.symm ⟨v, hv_mem⟩).property
  have htr_wTilde : neumannTraceL wTildeH2 = (0, 0) :=
    (mem_neumannH2Submodule_iff wTildeH2).mp
      (neumannH2Equiv.symm ⟨wTilde t, hwTilde_mem⟩).property
  have hderiv_wTilde : HasDerivWithinAt wTilde
      (secondDerivL wTildeH2 - (c₂ + ρ) • wTilde t + α • v - α • volterraKaCLM c₂ v)
      (Set.Ici 0) t := by
    have h1 := T.realOperator_hasDerivWithinAt_Ici ⟨backsteppingEquivL2 c₂ w₀, hwTilde₀T⟩ ht
    have hgen_eq : T.generator ⟨wTilde t, (by
        rw [T.generator_domain]; exact T.realOperator_mem_domain hwTilde₀T)⟩ =
        targetCtrlOp ρ α β γ c₂ hγ ⟨wTilde t, hwTilde_mem⟩ :=
      linearPMap_congr_apply (targetCtrlSemigroup_generator ρ α β γ c₂ hγ) _ hwTilde_mem
    rw [hgen_eq, targetCtrlOp_apply] at h1
    have hlap_wTilde : laplacianNeumann ⟨wTilde t, hwTilde_mem⟩ = secondDerivL wTildeH2 := rfl
    have hback_v : backsteppingEquivL2 c₂
        (ellipticOpInv γ hγ ((backsteppingEquivL2 c₂).symm (wTilde t))) =
        ellipticOpInv γ hγ (w t) - volterraKaCLM c₂ (ellipticOpInv γ hγ (w t)) := by
      rw [backsteppingEquivL2_symm_apply, ← hw_back, backsteppingEquivL2_apply]
    rw [hlap_wTilde, hback_v] at h1
    have hrew : secondDerivL wTildeH2 - (c₂ + ρ) • wTilde t +
        (α * β) • (ellipticOpInv γ hγ (w t) - volterraKaCLM c₂ (ellipticOpInv γ hγ (w t))) =
        secondDerivL wTildeH2 - (c₂ + ρ) • wTilde t + α • v - α • volterraKaCLM c₂ v := by
      dsimp only [v]
      rw [smul_sub, (volterraKaCLM c₂).map_smul, ← smul_smul α β, ← smul_smul α β]
      abel
    rw [hrew] at h1
    exact h1
  have hell_target : secondDerivL vH2 - γ • v + β • wTilde t +
      β • volterraLaCLM c₂ (wTilde t) = 0 := by
    have hbw : β • w t = β • wTilde t + β • volterraLaCLM c₂ (wTilde t) := by
      conv_lhs => rw [hw_back, smul_add]
    rw [add_assoc, ← hbw]
    exact hell_v
  exact ⟨hwTilde_eq t, hw_back, hderiv_w, hell_v, htr_w, htr_v, hderiv_wTilde, hell_target,
    htr_wTilde⟩

/-! ### 3. Elliptic estimate (`Lemma \ref{lemma}`), Lyapunov stability (`Theorem \ref{thm-stab}`),
and stabilization criterion -/

private lemma norm_ellipticOpInv_le_of_pos {γ : ℝ} (hγ_pos : 0 < γ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) (z : L2Unit) :
    ‖ellipticOpInv γ hγ z‖ ≤ (1 / γ) * ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)), mul_pow,
    norm_sq_eq_tsum_cosineCoeff, norm_sq_eq_tsum_cosineCoeff, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => ?_)
    (memℓp_two_summable (cosineCoeff_memℓp _))
    ((memℓp_two_summable (cosineCoeff_memℓp _)).mul_left _)
  rw [ellipticOpInv_cosineCoeff, mul_pow]
  have hden : γ ≤ γ + ((n : ℝ) * Real.pi) ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  have hinv_le : |(γ + ((n : ℝ) * Real.pi) ^ 2)⁻¹| ≤ 1 / γ := by
    rw [abs_of_pos (inv_pos.mpr (hγ_pos.trans_le hden)), one_div]
    exact inv_anti₀ hγ_pos hden
  have hsq : ((γ + ((n : ℝ) * Real.pi) ^ 2)⁻¹) ^ 2 ≤ (1 / γ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hinv_le 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- For $\gamma > 0$, the elliptic state $v = \beta (A^\gamma)^{-1} w$ associated with
$\tilde{w} = (I - K^a) w$ obeys
$\|v\|_{L^2} \le \frac{|\beta|}{\gamma} (1 + \|\ell^a\|) \|\tilde{w}\|_{L^2}$. -/
theorem norm_ellipticTarget_le_of_pos {γ : ℝ} (hγ_pos : 0 < γ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) (β c₂ : ℝ) (wTilde : L2Unit) :
    ‖β • ellipticOpInv γ hγ ((backsteppingEquivL2 c₂).symm wTilde)‖ ≤
      (|β| / γ) * (1 + ‖volterraLaCLM c₂‖) * ‖wTilde‖ := by
  have hw_le : ‖(backsteppingEquivL2 c₂).symm wTilde‖ ≤ (1 + ‖volterraLaCLM c₂‖) * ‖wTilde‖ := by
    rw [backsteppingEquivL2_symm_apply]
    calc ‖wTilde + volterraLaCLM c₂ wTilde‖
        ≤ ‖wTilde‖ + ‖volterraLaCLM c₂ wTilde‖ := norm_add_le _ _
      _ ≤ 1 * ‖wTilde‖ + ‖volterraLaCLM c₂‖ * ‖wTilde‖ :=
          add_le_add (by rw [one_mul]) ((volterraLaCLM c₂).le_opNorm wTilde)
      _ = (1 + ‖volterraLaCLM c₂‖) * ‖wTilde‖ := by ring
  rw [norm_smul, Real.norm_eq_abs]
  calc |β| * ‖ellipticOpInv γ hγ ((backsteppingEquivL2 c₂).symm wTilde)‖
      ≤ |β| * ((1 / γ) * ‖(backsteppingEquivL2 c₂).symm wTilde‖) :=
        mul_le_mul_of_nonneg_left (norm_ellipticOpInv_le_of_pos hγ_pos hγ _) (abs_nonneg β)
    _ ≤ |β| * ((1 / γ) * ((1 + ‖volterraLaCLM c₂‖) * ‖wTilde‖)) := by
        gcongr
    _ = (|β| / γ) * (1 + ‖volterraLaCLM c₂‖) * ‖wTilde‖ := by ring

private lemma inner_targetCtrlOp_le {ρ α β γ c₂ : ℝ} (hγ_pos : 0 < γ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (wTilde : (targetCtrlOp ρ α β γ c₂ hγ).domain) :
    ⟪targetCtrlOp ρ α β γ c₂ hγ wTilde, (wTilde : L2Unit)⟫_ℝ ≤
      -((c₂ + ρ) - (|α * β| / γ) * (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖)) *
        ‖(wTilde : L2Unit)‖ ^ 2 := by
  let u := neumannH2Equiv.symm ⟨(wTilde : L2Unit), wTilde.property⟩
  have hu_tr : neumannTraceL (u : H2Unit) = (0, 0) :=
    (mem_neumannH2Submodule_iff _).mp u.property
  have hu_val : TauCeti.Wkp.value 2 (u : H2Unit) = (wTilde : L2Unit) :=
    value_coe_neumannH2Equiv_symm ⟨(wTilde : L2Unit), wTilde.property⟩
  have hlap : ⟪laplacianNeumann ⟨(wTilde : L2Unit), wTilde.property⟩, (wTilde : L2Unit)⟫_ℝ ≤ 0 := by
    change ⟪secondDerivL (u : H2Unit), (wTilde : L2Unit)⟫_ℝ ≤ 0
    rw [← hu_val, ← valH1_toH1 (u : H2Unit),
      inner_secondDerivL_valH1 (u : H2Unit) (toH1 (u : H2Unit))]
    have htr0 : evalDerivH2 (u : H2Unit) 0 (left_mem_Icc.2 zero_le_one) = 0 := by
      have := congrArg Prod.fst hu_tr
      rwa [neumannTraceL_eq_evalDerivH2] at this
    have htr1 : evalDerivH2 (u : H2Unit) 1 (right_mem_Icc.2 zero_le_one) = 0 := by
      have := congrArg Prod.snd hu_tr
      rwa [neumannTraceL_eq_evalDerivH2] at this
    rw [htr0, htr1, zero_mul, zero_mul, sub_zero, zero_sub]
    exact neg_nonpos.mpr real_inner_self_nonneg
  let v : L2Unit := β • ellipticOpInv γ hγ ((backsteppingEquivL2 c₂).symm (wTilde : L2Unit))
  have hv_norm : ‖v‖ ≤ (|β| / γ) * (1 + ‖volterraLaCLM c₂‖) * ‖(wTilde : L2Unit)‖ :=
    norm_ellipticTarget_le_of_pos hγ_pos hγ β c₂ (wTilde : L2Unit)
  have hTv_norm : ‖backsteppingEquivL2 c₂ v‖ ≤ (1 + ‖volterraKaCLM c₂‖) * ‖v‖ := by
    rw [backsteppingEquivL2_apply]
    calc ‖v - volterraKaCLM c₂ v‖
        ≤ ‖v‖ + ‖volterraKaCLM c₂ v‖ := norm_sub_le _ _
      _ ≤ 1 * ‖v‖ + ‖volterraKaCLM c₂‖ * ‖v‖ :=
          add_le_add (by rw [one_mul]) ((volterraKaCLM c₂).le_opNorm v)
      _ = (1 + ‖volterraKaCLM c₂‖) * ‖v‖ := by ring
  have hα_inner : α * ⟪backsteppingEquivL2 c₂ v, (wTilde : L2Unit)⟫_ℝ ≤
      (|α * β| / γ) * (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖) *
        ‖(wTilde : L2Unit)‖ ^ 2 := by
    calc α * ⟪backsteppingEquivL2 c₂ v, (wTilde : L2Unit)⟫_ℝ
        ≤ |α| * |⟪backsteppingEquivL2 c₂ v, (wTilde : L2Unit)⟫_ℝ| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |α| * (‖backsteppingEquivL2 c₂ v‖ * ‖(wTilde : L2Unit)‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg α)
      _ ≤ |α| * (((1 + ‖volterraKaCLM c₂‖) * ‖v‖) * ‖(wTilde : L2Unit)‖) := by
          gcongr
      _ ≤ |α| * (((1 + ‖volterraKaCLM c₂‖) *
            ((|β| / γ) * (1 + ‖volterraLaCLM c₂‖) * ‖(wTilde : L2Unit)‖)) *
            ‖(wTilde : L2Unit)‖) := by
          gcongr
      _ = (|α * β| / γ) * (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖) *
            ‖(wTilde : L2Unit)‖ ^ 2 := by
          rw [abs_mul]; ring
  rw [targetCtrlOp_apply, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hsmul_v : (α * β) • backsteppingEquivL2 c₂
      (ellipticOpInv γ hγ ((backsteppingEquivL2 c₂).symm (wTilde : L2Unit))) =
      α • backsteppingEquivL2 c₂ v := by
    dsimp only [v]; rw [(backsteppingEquivL2 c₂).map_smul, smul_smul]
  rw [show (α * β) * ⟪backsteppingEquivL2 c₂
      (ellipticOpInv γ hγ ((backsteppingEquivL2 c₂).symm (wTilde : L2Unit))), (wTilde : L2Unit)⟫_ℝ =
      α * ⟪backsteppingEquivL2 c₂ v, (wTilde : L2Unit)⟫_ℝ from by
    have h := congrArg (fun z : L2Unit => ⟪z, (wTilde : L2Unit)⟫_ℝ) hsmul_v
    simpa only [inner_smul_left, RCLike.conj_to_real] using h]
  linarith

/-- If $\gamma > 0$ and
$c_3 := (c_2 + \rho) - \frac{|\alpha \beta|}{\gamma}(1 + \|\ell^a\|)(1 + \|k^a\|) > 0$, then
the target semigroup `targetCtrlSemigroup` has exponential growth bound `(-c₃, 1)`. -/
theorem targetCtrlSemigroup_hasGrowthBound_of_cond {ρ α β γ c₂ : ℝ} (hγ_pos : 0 < γ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (hcond : (|α * β| / γ) * (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖) < c₂ + ρ) :
    let c₃ := (c₂ + ρ) - (|α * β| / γ) * (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖)
    0 < c₃ ∧ (targetCtrlSemigroup ρ α β γ c₂ hγ).HasGrowthBound (-c₃) 1 := by
  intro c₃
  refine ⟨sub_pos.mpr hcond, ?_⟩
  let T := targetCtrlSemigroup ρ α β γ c₂ hγ
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl
    fun t ht => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₀ => ?_
  let f : L2Unit → ℝ := fun z => ‖T.realOperator t z‖ - Real.exp (-c₃ * t) * ‖z‖
  have hf_cont : Continuous f :=
    ((T.realOperator t).continuous.norm).sub (continuous_const.mul continuous_norm)
  have hf_le : ∀ z ∈ T.domain, f z ≤ 0 := by
    intro z hz
    dsimp only [f]
    let g : ℝ → ℝ := fun s => Real.exp (2 * c₃ * s) * ‖T.realOperator s z‖ ^ 2
    have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt g
          (Real.exp (2 * c₃ * s) * (2 * c₃ * ‖T.realOperator s z‖ ^ 2 +
            2 * ⟪T.generator ⟨T.realOperator s z, (by
              rw [T.generator_domain]; exact T.realOperator_mem_domain hz)⟩,
              T.realOperator s z⟫_ℝ)) (Set.Ici 0) s := by
      intro s hs
      have h_orb := T.realOperator_hasDerivWithinAt_Ici ⟨z, hz⟩ hs
      have h_norm := HasDerivWithinAt.norm_sq h_orb
      have h_exp : HasDerivWithinAt (fun r : ℝ => Real.exp (2 * c₃ * r))
          (Real.exp (2 * c₃ * s) * (2 * c₃)) (Set.Ici 0) s := by
        have hd := ((hasDerivAt_id s).const_mul (2 * c₃)).exp
        refine (hd.congr_deriv ?_).hasDerivWithinAt
        simp only [id_eq]; ring
      have hprod := h_exp.mul h_norm
      refine hprod.congr_deriv ?_
      rw [real_inner_comm (T.realOperator s z)]
      ring
    have hg_nonpos : ∀ s ∈ Set.Ici (0 : ℝ),
        Real.exp (2 * c₃ * s) * (2 * c₃ * ‖T.realOperator s z‖ ^ 2 +
          2 * ⟪T.generator ⟨T.realOperator s z, (by
            rw [T.generator_domain]; exact T.realOperator_mem_domain hz)⟩,
            T.realOperator s z⟫_ℝ) ≤ 0 := by
      intro s _
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have hmem : T.realOperator s z ∈ (targetCtrlOp ρ α β γ c₂ hγ).domain := by
        rw [← targetCtrlSemigroup_generator ρ α β γ c₂ hγ, T.generator_domain]
        exact T.realOperator_mem_domain hz
      have hgen_eq : T.generator ⟨T.realOperator s z, (by
          rw [T.generator_domain]; exact T.realOperator_mem_domain hz)⟩ =
          targetCtrlOp ρ α β γ c₂ hγ ⟨T.realOperator s z, hmem⟩ :=
        linearPMap_congr_apply (targetCtrlSemigroup_generator ρ α β γ c₂ hγ) _ hmem
      rw [hgen_eq]
      have hin := inner_targetCtrlOp_le hγ_pos hγ ⟨T.realOperator s z, hmem⟩
      change _ ≤ -c₃ * ‖T.realOperator s z‖ ^ 2 at hin
      linarith
    have hg_cont : ContinuousOn g (Set.Ici (0 : ℝ)) := by
      refine ContinuousOn.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn ?_
      exact ((T.realOperator_continuousOn_Ici z).norm).pow 2
    have hg_anti : AntitoneOn g (Set.Ici (0 : ℝ)) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hg_cont
        (fun s hs => (hg_deriv s (interior_subset hs)).mono interior_subset)
        (fun s hs => hg_nonpos s (interior_subset hs))
    have hg_le := hg_anti self_mem_Ici ht ht
    simp only [g, mul_zero, Real.exp_zero, one_mul, T.realOperator_zero_apply] at hg_le
    have hsq : ‖T.realOperator t z‖ ^ 2 ≤ Real.exp (-2 * c₃ * t) * ‖z‖ ^ 2 := by
      have hexp_pos : 0 < Real.exp (2 * c₃ * t) := Real.exp_pos _
      rw [show -2 * c₃ * t = -(2 * c₃ * t) by ring, Real.exp_neg, inv_mul_eq_div,
        le_div_iff₀ hexp_pos, mul_comm]
      exact hg_le
    have hrt : ‖T.realOperator t z‖ ≤ Real.exp (-c₃ * t) * ‖z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← Real.exp_nat_mul]
      simpa only [Nat.cast_ofNat, show (2 : ℝ) * (-c₃ * t) = -2 * c₃ * t by ring] using hsq
    linarith
  have hdense : Dense (T.domain : Set L2Unit) := T.dense_domain
  have hclosed : IsClosed {z : L2Unit | f z ≤ 0} := isClosed_le hf_cont continuous_const
  have hall : f w₀ ≤ 0 :=
    (hdense.closure_eq ▸ hclosed.closure_subset_iff.mpr hf_le) (Set.mem_univ w₀)
  dsimp only [f] at hall
  linarith

/-- If $\gamma > 0$ and
$\frac{|\alpha \beta|}{\gamma}(1 + \|\ell^a\|)(1 + \|k^a\|) < c_2 + \rho$, the target semigroup
`targetCtrlSemigroup` is uniformly exponentially stable and the elliptic state
$v(t) = \beta (A^\gamma)^{-1} (I + L^a) \tilde{w}(t)$ decays exponentially at rate $c_3$. -/
theorem targetCtrlSemigroup_isUniformlyExponentiallyStable_of_cond {ρ α β γ c₂ : ℝ} (hγ_pos : 0 < γ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (hcond : (|α * β| / γ) * (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖) < c₂ + ρ) :
    let c₃ := (c₂ + ρ) - (|α * β| / γ) * (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖)
    0 < c₃ ∧
      (targetCtrlSemigroup ρ α β γ c₂ hγ).IsUniformlyExponentiallyStable ∧
      (∀ (wTilde₀ : L2Unit) {t : ℝ}, 0 ≤ t →
        ‖β • ellipticOpInv γ hγ ((backsteppingEquivL2 c₂).symm
          ((targetCtrlSemigroup ρ α β γ c₂ hγ).realOperator t wTilde₀))‖ ≤
          (|β| / γ) * (1 + ‖volterraLaCLM c₂‖) * Real.exp (-c₃ * t) * ‖wTilde₀‖) := by
  intro c₃
  obtain ⟨hc₃, hb⟩ := targetCtrlSemigroup_hasGrowthBound_of_cond hγ_pos hγ hcond
  refine ⟨hc₃, (TauCeti.Semigroups.StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff
    _).mpr ⟨c₃, hc₃, 1, hb⟩, fun wTilde₀ t ht => ?_⟩
  have hv := norm_ellipticTarget_le_of_pos hγ_pos hγ β c₂
    ((targetCtrlSemigroup ρ α β γ c₂ hγ).realOperator t wTilde₀)
  have horb : ‖(targetCtrlSemigroup ρ α β γ c₂ hγ).realOperator t wTilde₀‖ ≤
      Real.exp (-c₃ * t) * ‖wTilde₀‖ := by
    have hbd := ((targetCtrlSemigroup ρ α β γ c₂ hγ).realOperator t).le_opNorm wTilde₀
    have hgn := hb.bound t ht
    rw [one_mul] at hgn
    exact hbd.trans (mul_le_mul_of_nonneg_right hgn (norm_nonneg wTilde₀))
  calc ‖β • ellipticOpInv γ hγ ((backsteppingEquivL2 c₂).symm
        ((targetCtrlSemigroup ρ α β γ c₂ hγ).realOperator t wTilde₀))‖
      ≤ (|β| / γ) * (1 + ‖volterraLaCLM c₂‖) *
          ‖(targetCtrlSemigroup ρ α β γ c₂ hγ).realOperator t wTilde₀‖ := hv
    _ ≤ (|β| / γ) * (1 + ‖volterraLaCLM c₂‖) * (Real.exp (-c₃ * t) * ‖wTilde₀‖) := by gcongr
    _ = (|β| / γ) * (1 + ‖volterraLaCLM c₂‖) * Real.exp (-c₃ * t) * ‖wTilde₀‖ := by ring

/-- Explicit `erfi`/`erf` state-feedback stabilization criterion: if $\gamma > 0$, $c_2 > 0$, and
$$c_2 + \rho > \frac{|\alpha \beta|}{\gamma}\left(1 + \sqrt{\frac{c_2 \pi}{8}}
  \,\mathrm{erfi}\!\left(\sqrt{\frac{c_2}{2}}\right)^{1/2}
  \mathrm{erf}\!\left(\sqrt{\frac{c_2}{2}}\right)^{1/2}\right)^2,$$
then both `targetCtrlSemigroup` and `feedbackCtrlSemigroup` are uniformly exponentially stable. -/
theorem feedbackCtrlSemigroup_isUniformlyExponentiallyStable_of_erfi_cond {ρ α β γ c₂ : ℝ}
    (hγ_pos : 0 < γ) (hc₂_pos : 0 < c₂) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (herfi : (|α * β| / γ) *
      (1 + √(c₂ * Real.pi / 8) *
        (Real.erfi √(c₂ / 2) * TauCeti.Real.erf √(c₂ / 2)) ^ ((1 : ℝ) / 2)) ^ 2 < c₂ + ρ) :
    (targetCtrlSemigroup ρ α β γ c₂ hγ).IsUniformlyExponentiallyStable ∧
      (feedbackCtrlSemigroup ρ α β γ c₂ hγ).IsUniformlyExponentiallyStable ∧
      (∃ (c₃ M : ℝ), 0 < c₃ ∧ 1 ≤ M ∧
        (feedbackCtrlSemigroup ρ α β γ c₂ hγ).HasGrowthBound (-c₃) M ∧
        ∀ (w₀ : L2Unit) {t : ℝ}, 0 ≤ t →
          ‖β • ellipticOpInv γ hγ ((feedbackCtrlSemigroup ρ α β γ c₂ hγ).realOperator t w₀)‖ ≤
            (|β| / γ) * M * Real.exp (-c₃ * t) * ‖w₀‖) := by
  let B : ℝ := √(c₂ * Real.pi / 8) *
    (Real.erfi √(c₂ / 2) * TauCeti.Real.erf √(c₂ / 2)) ^ ((1 : ℝ) / 2)
  have hB0 : 0 ≤ B := by
    have he1 : 0 ≤ Real.erfi √(c₂ / 2) := Real.erfi_nonneg (Real.sqrt_nonneg _)
    have he2 : 0 ≤ TauCeti.Real.erf √(c₂ / 2) := TauCeti.Real.erf_nonneg (Real.sqrt_nonneg _)
    positivity
  have hk_le : 1 + ‖volterraKaCLM c₂‖ ≤ 1 + B := by
    gcongr; exact norm_volterraKaCLM_le hc₂_pos
  have hl_le : 1 + ‖volterraLaCLM c₂‖ ≤ 1 + B := by
    gcongr; exact norm_volterraLaCLM_le hc₂_pos
  have hprod_le : (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖) ≤ (1 + B) ^ 2 := by
    rw [sq]
    exact mul_le_mul hl_le hk_le (by positivity) (by linarith)
  have hcond :
      (|α * β| / γ) * (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖) < c₂ + ρ := by
    have hmul := mul_le_mul_of_nonneg_left hprod_le (show 0 ≤ |α * β| / γ by positivity)
    rw [← mul_assoc] at hmul
    exact hmul.trans_lt herfi
  obtain ⟨hc₃, hT_stab, _⟩ :=
    targetCtrlSemigroup_isUniformlyExponentiallyStable_of_cond hγ_pos hγ hcond
  have hS_stab : (feedbackCtrlSemigroup ρ α β γ c₂ hγ).IsUniformlyExponentiallyStable := by
    rw [feedbackCtrlSemigroup,
      TauCeti.Semigroups.StronglyContinuousSemigroup.isUniformlyExponentiallyStable_similar]
    exact hT_stab
  let T := targetCtrlSemigroup ρ α β γ c₂ hγ
  let e := (backsteppingEquivL2 c₂).symm
  let c₃ := (c₂ + ρ) - (|α * β| / γ) * (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖)
  have hT_gb := (targetCtrlSemigroup_hasGrowthBound_of_cond hγ_pos hγ hcond).2
  let M : ℝ := max 1 (‖(e : L2Unit →L[ℝ] L2Unit)‖ * ‖(e.symm : L2Unit →L[ℝ] L2Unit)‖)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hS_gb : (feedbackCtrlSemigroup ρ α β γ c₂ hγ).HasGrowthBound (-c₃) M := by
    refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound hM1
      fun t ht => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by linarith) (Real.exp_pos _).le)
      fun w => ?_
    rw [feedbackCtrlSemigroup,
      TauCeti.Semigroups.StronglyContinuousSemigroup.similar_realOperator_apply]
    have h1 : ‖T.realOperator t (e.symm w)‖ ≤
        Real.exp (-c₃ * t) * (‖(e.symm : L2Unit →L[ℝ] L2Unit)‖ * ‖w‖) := by
      have hb := hT_gb.bound t ht
      rw [one_mul] at hb
      exact ((T.realOperator t).le_opNorm _).trans
        (mul_le_mul hb ((e.symm : L2Unit →L[ℝ] L2Unit).le_opNorm w) (norm_nonneg _)
          (Real.exp_pos _).le)
    calc ‖e (T.realOperator t (e.symm w))‖
        ≤ ‖(e : L2Unit →L[ℝ] L2Unit)‖ * ‖T.realOperator t (e.symm w)‖ :=
          (e : L2Unit →L[ℝ] L2Unit).le_opNorm _
      _ ≤ ‖(e : L2Unit →L[ℝ] L2Unit)‖ *
            (Real.exp (-c₃ * t) * (‖(e.symm : L2Unit →L[ℝ] L2Unit)‖ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (‖(e : L2Unit →L[ℝ] L2Unit)‖ * ‖(e.symm : L2Unit →L[ℝ] L2Unit)‖) *
            Real.exp (-c₃ * t) * ‖w‖ := by ring
      _ ≤ M * Real.exp (-c₃ * t) * ‖w‖ := by
          gcongr; exact le_max_right _ _
  refine ⟨hT_stab, hS_stab, c₃, M, hc₃, hM1, hS_gb, fun w₀ t ht => ?_⟩
  have horb : ‖(feedbackCtrlSemigroup ρ α β γ c₂ hγ).realOperator t w₀‖ ≤
      M * Real.exp (-c₃ * t) * ‖w₀‖ :=
    ((feedbackCtrlSemigroup ρ α β γ c₂ hγ).realOperator t).le_opNorm w₀ |>.trans
      (mul_le_mul_of_nonneg_right (hS_gb.bound t ht) (norm_nonneg w₀))
  rw [norm_smul, Real.norm_eq_abs]
  calc |β| * ‖ellipticOpInv γ hγ ((feedbackCtrlSemigroup ρ α β γ c₂ hγ).realOperator t w₀)‖
      ≤ |β| * ((1 / γ) * ‖(feedbackCtrlSemigroup ρ α β γ c₂ hγ).realOperator t w₀‖) :=
        mul_le_mul_of_nonneg_left (norm_ellipticOpInv_le_of_pos hγ_pos hγ _) (abs_nonneg β)
    _ ≤ |β| * ((1 / γ) * (M * Real.exp (-c₃ * t) * ‖w₀‖)) := by gcongr
    _ = (|β| / γ) * M * Real.exp (-c₃ * t) * ‖w₀‖ := by ring

/-! ### 4. Counterexample for `γ < 0` and §2.1 numerical simulation witness -/

private lemma norm_volterraKaCLM_tiny : ‖volterraKaCLM (1 / 100)‖ ≤ 1 / 100 := by
  have h := norm_volterraKaCLM_le (by norm_num : (0 : ℝ) < 1 / 100)
  have hb := kernelNormBound_le_half_mul_exp (by norm_num : (0 : ℝ) < 1 / 100)
  have hexp : Real.exp ((1 / 100 : ℝ) / 4) ≤ 2 := by
    have h1 := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ (1 / 100 : ℝ) / 4)
      (by norm_num : (1 / 100 : ℝ) / 4 ≤ 1)
    linarith
  have hmul : (1 / 100 : ℝ) / 2 * Real.exp ((1 / 100 : ℝ) / 4) ≤ 1 / 100 := by linarith
  exact h.trans (hb.trans hmul)

private lemma norm_volterraLaCLM_tiny : ‖volterraLaCLM (1 / 100)‖ ≤ 1 / 100 := by
  have h := norm_volterraLaCLM_le (by norm_num : (0 : ℝ) < 1 / 100)
  have hb := kernelNormBound_le_half_mul_exp (by norm_num : (0 : ℝ) < 1 / 100)
  have hexp : Real.exp ((1 / 100 : ℝ) / 4) ≤ 2 := by
    have h1 := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ (1 / 100 : ℝ) / 4)
      (by norm_num : (1 / 100 : ℝ) / 4 ≤ 1)
    linarith
  have hmul : (1 / 100 : ℝ) / 2 * Real.exp ((1 / 100 : ℝ) / 4) ≤ 1 / 100 := by linarith
  exact h.trans (hb.trans hmul)

private def reflectModeZero : L2Unit →L[ℝ] L2Unit :=
  (2 : ℝ) • ((innerSL ℝ (cosineBasisFun 0)).smulRight (cosineBasisFun 0)) -
    ContinuousLinearMap.id ℝ L2Unit

private lemma reflectModeZero_apply (w : L2Unit) :
    reflectModeZero w = (2 * cosineCoeff w 0) • cosineBasisFun 0 - w := by
  dsimp only [reflectModeZero]
  rw [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_smul, cosineCoeff_def]
  rfl

private lemma norm_reflectModeZero_le (w : L2Unit) : ‖reflectModeZero w‖ ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_tsum_cosineCoeff,
    norm_sq_eq_tsum_cosineCoeff]
  refine le_of_eq (tsum_congr fun n => ?_)
  rw [reflectModeZero_apply, cosineCoeff_sub, cosineCoeff_smul, cosineCoeff_cosineBasisFun]
  by_cases hn : n = 0
  · subst hn; simp only [↓reduceIte, mul_one]; ring
  · simp only [hn, ↓reduceIte, mul_zero, zero_sub, neg_sq]

private lemma reflectModeZero_self_adjoint (u v : L2Unit) :
    ⟪reflectModeZero u, v⟫_ℝ = ⟪u, reflectModeZero v⟫_ℝ := by
  simp only [reflectModeZero_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, ← cosineCoeff_def, real_inner_comm (cosineBasisFun 0)]
  ring

/-- Counterexample showing that the state-feedback gain inequalities fail without `0 < γ`:
for `ρ = 0, α = 1, β = -10, γ = -1, c₂ = 1 / 100`, both operator-norm and `erfi`/`erf` gain
inequalities hold because `γ < 0` flips the sign of `|α * β| / γ`, yet neither
`targetCtrlSemigroup` nor `feedbackCtrlSemigroup` is uniformly exponentially stable. -/
theorem thmStab_counterexample_neg_gamma :
    ∃ (ρ α β γ c₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2),
      0 < c₂ ∧ α ≠ 0 ∧ β ≠ 0 ∧
        (|α * β| / γ) * (1 + ‖volterraLaCLM c₂‖) * (1 + ‖volterraKaCLM c₂‖) < c₂ + ρ ∧
        (|α * β| / γ) *
          (1 + √(c₂ * Real.pi / 8) *
            (Real.erfi √(c₂ / 2) * TauCeti.Real.erf √(c₂ / 2)) ^ ((1 : ℝ) / 2)) ^ 2 < c₂ + ρ ∧
        ¬ (targetCtrlSemigroup ρ α β γ c₂ hγ).IsUniformlyExponentiallyStable ∧
        ¬ (feedbackCtrlSemigroup ρ α β γ c₂ hγ).IsUniformlyExponentiallyStable := by
  have hγ : ∀ n : ℕ, (-1 : ℝ) ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num at h
    · have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have h3 : (3 : ℝ) < (n : ℝ) * Real.pi := by nlinarith
      have hsq : (9 : ℝ) < ((n : ℝ) * Real.pi) ^ 2 := by nlinarith
      linarith
  have hcond1 : (|1 * (-10 : ℝ)| / (-1 : ℝ)) * (1 + ‖volterraLaCLM (1 / 100)‖) *
      (1 + ‖volterraKaCLM (1 / 100)‖) < (1 / 100 : ℝ) + 0 := by
    have hnonpos : (|1 * (-10 : ℝ)| / (-1 : ℝ)) * (1 + ‖volterraLaCLM (1 / 100)‖) *
        (1 + ‖volterraKaCLM (1 / 100)‖) ≤ 0 := by
      have hneg : |1 * (-10 : ℝ)| / (-1 : ℝ) ≤ 0 := by norm_num
      have h1 : 0 ≤ 1 + ‖volterraLaCLM (1 / 100)‖ := by positivity
      have h2 : 0 ≤ 1 + ‖volterraKaCLM (1 / 100)‖ := by positivity
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg h1) h2
    linarith
  have hcond2 : (|1 * (-10 : ℝ)| / (-1 : ℝ)) *
      (1 + √((1 / 100 : ℝ) * Real.pi / 8) *
        (Real.erfi √((1 / 100 : ℝ) / 2) *
          TauCeti.Real.erf √((1 / 100 : ℝ) / 2)) ^ ((1 : ℝ) / 2)) ^ 2 <
      (1 / 100 : ℝ) + 0 := by
    have hneg : |1 * (-10 : ℝ)| / (-1 : ℝ) ≤ 0 := by norm_num
    have hsq : 0 ≤ (1 + √((1 / 100 : ℝ) * Real.pi / 8) *
        (Real.erfi √((1 / 100 : ℝ) / 2) *
          TauCeti.Real.erf √((1 / 100 : ℝ) / 2)) ^ ((1 : ℝ) / 2)) ^ 2 := sq_nonneg _
    have hnonpos : (|1 * (-10 : ℝ)| / (-1 : ℝ)) * _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hsq
    linarith
  let T := targetCtrlSemigroup 0 1 (-10) (-1) (1 / 100) hγ
  have hnot_T : ¬ T.IsUniformlyExponentiallyStable := by
    intro hstab
    let E : L2Unit →L[ℝ] L2Unit :=
      (-10 : ℝ) • ((backsteppingEquivL2 (1 / 100)).toContinuousLinearMap.comp
        ((ellipticOpInv (-1) hγ).comp (backsteppingEquivL2 (1 / 100)).symm.toContinuousLinearMap) -
          ellipticOpInv (-1) hγ)
    have hR_norm : ‖ellipticOpInv (-1) hγ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        norm_sq_eq_tsum_cosineCoeff, norm_sq_eq_tsum_cosineCoeff]
      refine Summable.tsum_le_tsum (fun n => ?_)
        (memℓp_two_summable (cosineCoeff_memℓp _)) (memℓp_two_summable (cosineCoeff_memℓp _))
      rw [ellipticOpInv_cosineCoeff, mul_pow]
      have hsq : ((-1 + ((n : ℝ) * Real.pi) ^ 2)⁻¹) ^ 2 ≤ 1 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · norm_num
        · have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
          have h3 : (3 : ℝ) < (n : ℝ) * Real.pi := by nlinarith
          have hden : (1 : ℝ) ≤ -1 + ((n : ℝ) * Real.pi) ^ 2 := by nlinarith
          have hinv : ((-1 + ((n : ℝ) * Real.pi) ^ 2)⁻¹) ^ 2 ≤ 1 ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hden) 2
          simpa using hinv
      exact mul_le_of_le_one_left (sq_nonneg _) hsq
    have hE_norm : ‖E‖ ≤ 1 := by
      let K := volterraKaCLM (1 / 100)
      let L := volterraLaCLM (1 / 100)
      let R := ellipticOpInv (-1) hγ
      have hdecomp : ((backsteppingEquivL2 (1 / 100)).toContinuousLinearMap.comp
          (R.comp (backsteppingEquivL2 (1 / 100)).symm.toContinuousLinearMap) - R) =
          R.comp L - K.comp (R.comp (ContinuousLinearMap.id ℝ L2Unit + L)) := by
        apply ContinuousLinearMap.ext; intro w
        rw [sub_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.coe_coe, add_apply, ContinuousLinearMap.id_apply,
          backsteppingEquivL2_symm_apply, backsteppingEquivL2_apply, map_add]
        abel
      have hbd1 : ‖R.comp L‖ ≤ 1 / 100 :=
        (ContinuousLinearMap.opNorm_comp_le R L).trans
          ((mul_le_mul hR_norm norm_volterraLaCLM_tiny (norm_nonneg L) zero_le_one).trans_eq
            (one_mul _))
      have hbd2 : ‖K.comp (R.comp (ContinuousLinearMap.id ℝ L2Unit + L))‖ ≤ 2 / 100 := by
        have hidL : ‖ContinuousLinearMap.id ℝ L2Unit + L‖ ≤ 2 := by
          calc ‖ContinuousLinearMap.id ℝ L2Unit + L‖
              ≤ ‖ContinuousLinearMap.id ℝ L2Unit‖ + ‖L‖ := norm_add_le _ _
            _ ≤ 1 + 1 / 100 := add_le_add ContinuousLinearMap.norm_id_le norm_volterraLaCLM_tiny
            _ ≤ 2 := by norm_num
        have hRL : ‖R.comp (ContinuousLinearMap.id ℝ L2Unit + L)‖ ≤ 2 :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul hR_norm hidL (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul norm_volterraKaCLM_tiny hRL (norm_nonneg _) (by norm_num)).trans_eq
            (by norm_num))
      dsimp only [E]
      rw [hdecomp, norm_smul, Real.norm_eq_abs, show |(-10 : ℝ)| = 10 by norm_num]
      calc 10 * ‖R.comp L - K.comp (R.comp (ContinuousLinearMap.id ℝ L2Unit + L))‖
          ≤ 10 * (‖R.comp L‖ + ‖K.comp (R.comp (ContinuousLinearMap.id ℝ L2Unit + L))‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
        _ ≤ 10 * (1 / 100 + 2 / 100) := by linarith
        _ ≤ 1 := by norm_num
    have hinner_nonneg : ∀ w : T.domain, 0 ≤ ⟪T.generator ⟨(w : L2Unit), (by
        rw [T.generator_domain]; exact w.property)⟩, reflectModeZero (w : L2Unit)⟫_ℝ := by
      intro w
      have hw_dom : (w : L2Unit) ∈ (targetCtrlOp 0 1 (-10) (-1) (1 / 100) hγ).domain := by
        rw [← targetCtrlSemigroup_generator 0 1 (-10) (-1) (1 / 100) hγ, T.generator_domain]
        exact w.property
      have hw_lap : (w : L2Unit) ∈ laplacianNeumann.domain := by
        rw [laplacianNeumann_domain, ← targetCtrlOp_domain 0 1 (-10) (-1) (1 / 100) hγ]
        exact hw_dom
      have hgen_eq : T.generator ⟨(w : L2Unit), (by rw [T.generator_domain]; exact w.property)⟩ =
          targetCtrlOp 0 1 (-10) (-1) (1 / 100) hγ ⟨(w : L2Unit), hw_dom⟩ :=
        linearPMap_congr_apply (targetCtrlSemigroup_generator 0 1 (-10) (-1) (1 / 100) hγ) _ hw_dom
      rw [hgen_eq, targetCtrlOp_apply]
      have hsplit : laplacianNeumann ⟨(w : L2Unit), hw_dom⟩ - ((1 / 100 : ℝ) + 0) • (w : L2Unit) +
          ((1 : ℝ) * (-10 : ℝ)) • backsteppingEquivL2 (1 / 100)
            (ellipticOpInv (-1) hγ ((backsteppingEquivL2 (1 / 100)).symm (w : L2Unit))) =
          (laplacianNeumann ⟨(w : L2Unit), hw_lap⟩ - (1 / 100 : ℝ) • (w : L2Unit) +
            (-10 : ℝ) • ellipticOpInv (-1) hγ (w : L2Unit)) + E (w : L2Unit) := by
        dsimp only [E]
        rw [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, add_zero, one_mul,
          smul_sub]
        have hlap_eq : laplacianNeumann ⟨(w : L2Unit), hw_dom⟩ =
            laplacianNeumann ⟨(w : L2Unit), hw_lap⟩ := rfl
        rw [hlap_eq]
        abel
      rw [hsplit, inner_add_left]
      have hdiag : ⟪laplacianNeumann ⟨(w : L2Unit), hw_lap⟩ - (1 / 100 : ℝ) • (w : L2Unit) +
          (-10 : ℝ) • ellipticOpInv (-1) hγ (w : L2Unit), reflectModeZero (w : L2Unit)⟫_ℝ ≥
          8 * ‖(w : L2Unit)‖ ^ 2 := by
        let A₀w := laplacianNeumann ⟨(w : L2Unit), hw_lap⟩ - (1 / 100 : ℝ) • (w : L2Unit) +
          (-10 : ℝ) • ellipticOpInv (-1) hγ (w : L2Unit)
        have hpar := (cosineBasis.hasSum_inner_mul_inner A₀w (reflectModeZero (w : L2Unit))).tsum_eq
        have hcoeff : ∀ n : ℕ, cosineCoeff A₀w n =
            (-((n : ℝ) * Real.pi) ^ 2 - 1 / 100 +
              (-10 : ℝ) / (-1 + ((n : ℝ) * Real.pi) ^ 2)) * cosineCoeff (w : L2Unit) n := by
          intro n
          dsimp only [A₀w]
          have hcomm := real_inner_comm (cosineBasisFun n)
            (laplacianNeumann ⟨(w : L2Unit), hw_lap⟩)
          rw [cosineCoeff_add, cosineCoeff_sub, cosineCoeff_smul, cosineCoeff_smul,
            cosineCoeff_def (laplacianNeumann _), ← hcomm,
            inner_laplacianNeumann_cosineBasisFun, ellipticOpInv_cosineCoeff, div_eq_mul_inv]
          ring
        have hts : ⟪A₀w, reflectModeZero (w : L2Unit)⟫_ℝ =
            ∑' n : ℕ, (if n = 0 then (1 : ℝ) else (-1 : ℝ)) *
              (-((n : ℝ) * Real.pi) ^ 2 - 1 / 100 +
                (-10 : ℝ) / (-1 + ((n : ℝ) * Real.pi) ^ 2)) *
              (cosineCoeff (w : L2Unit) n) ^ 2 := by
          rw [← hpar]
          refine tsum_congr fun n => ?_
          rw [cosineBasis_apply, real_inner_comm (cosineBasisFun n) A₀w, ← cosineCoeff_def,
            ← cosineCoeff_def, reflectModeZero_apply, cosineCoeff_sub, cosineCoeff_smul,
            cosineCoeff_cosineBasisFun, hcoeff n]
          by_cases hn : n = 0
          · subst hn; simp only [↓reduceIte, mul_one]; ring
          · simp only [hn, ↓reduceIte, mul_zero, zero_sub]; ring
        have hterm : ∀ n : ℕ,
            8 * (cosineCoeff (w : L2Unit) n) ^ 2 ≤
              (if n = 0 then (1 : ℝ) else (-1 : ℝ)) *
                (-((n : ℝ) * Real.pi) ^ 2 - 1 / 100 +
                  (-10 : ℝ) / (-1 + ((n : ℝ) * Real.pi) ^ 2)) *
                (cosineCoeff (w : L2Unit) n) ^ 2 := fun n => by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · norm_num
          · simp only [Nat.ne_of_gt hn, ↓reduceIte]
            have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
            have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
            have h3 : (3 : ℝ) < (n : ℝ) * Real.pi := by nlinarith
            have hsq : (9 : ℝ) < ((n : ℝ) * Real.pi) ^ 2 := by nlinarith
            have hden : (8 : ℝ) < -1 + ((n : ℝ) * Real.pi) ^ 2 := by linarith
            have hdiv : (-10 : ℝ) / (-1 + ((n : ℝ) * Real.pi) ^ 2) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
            linarith
        have hsum1 : Summable fun n : ℕ => 8 * (cosineCoeff (w : L2Unit) n) ^ 2 :=
          (memℓp_two_summable (cosineCoeff_memℓp (w : L2Unit))).mul_left 8
        have hsum2 := cosineBasis.summable_inner_mul_inner A₀w (reflectModeZero (w : L2Unit))
        have hsum2' : Summable fun n : ℕ =>
            (if n = 0 then (1 : ℝ) else (-1 : ℝ)) *
              (-((n : ℝ) * Real.pi) ^ 2 - 1 / 100 +
                (-10 : ℝ) / (-1 + ((n : ℝ) * Real.pi) ^ 2)) *
              (cosineCoeff (w : L2Unit) n) ^ 2 := by
          refine hsum2.congr fun n => ?_
          rw [cosineBasis_apply, real_inner_comm (cosineBasisFun n) A₀w, ← cosineCoeff_def,
            ← cosineCoeff_def, reflectModeZero_apply, cosineCoeff_sub, cosineCoeff_smul,
            cosineCoeff_cosineBasisFun, hcoeff n]
          by_cases hn : n = 0
          · subst hn; simp only [↓reduceIte, mul_one]; ring
          · simp only [hn, ↓reduceIte, mul_zero, zero_sub]; ring
        calc 8 * ‖(w : L2Unit)‖ ^ 2
            = ∑' n : ℕ, 8 * (cosineCoeff (w : L2Unit) n) ^ 2 := by
                rw [norm_sq_eq_tsum_cosineCoeff, tsum_mul_left]
          _ ≤ ⟪A₀w, reflectModeZero (w : L2Unit)⟫_ℝ := by
                rw [hts]; exact Summable.tsum_le_tsum hterm hsum1 hsum2'
      have hE_in : |⟪E (w : L2Unit), reflectModeZero (w : L2Unit)⟫_ℝ| ≤ 1 * ‖(w : L2Unit)‖ ^ 2 := by
        calc |⟪E (w : L2Unit), reflectModeZero (w : L2Unit)⟫_ℝ|
            ≤ ‖E (w : L2Unit)‖ * ‖reflectModeZero (w : L2Unit)‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖E‖ * ‖(w : L2Unit)‖) * ‖(w : L2Unit)‖ :=
              mul_le_mul (E.le_opNorm _) (norm_reflectModeZero_le _) (norm_nonneg _)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ ≤ (1 * ‖(w : L2Unit)‖) * ‖(w : L2Unit)‖ := by gcongr
          _ = 1 * ‖(w : L2Unit)‖ ^ 2 := by ring
      have hE_neg := neg_abs_le ⟪E (w : L2Unit), reflectModeZero (w : L2Unit)⟫_ℝ
      nlinarith [sq_nonneg ‖(w : L2Unit)‖]
    let w₀ : L2Unit := cosineBasisFun 0
    have hw₀_dom : w₀ ∈ T.domain := by
      rw [← T.generator_domain, targetCtrlSemigroup_generator, targetCtrlOp_domain]
      exact cosineBasisFun_mem_neumannDomain 0
    let φ : ℝ → ℝ := fun t => ⟪T.realOperator t w₀, reflectModeZero (T.realOperator t w₀)⟫_ℝ
    have hφ_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt φ
          (2 * ⟪T.generator ⟨T.realOperator t w₀, (by
            rw [T.generator_domain]; exact T.realOperator_mem_domain hw₀_dom)⟩,
            reflectModeZero (T.realOperator t w₀)⟫_ℝ) (Set.Ici 0) t := by
      intro t ht
      have horb := T.realOperator_hasDerivWithinAt_Ici ⟨w₀, hw₀_dom⟩ ht
      have hJ_orb := reflectModeZero.hasFDerivAt.comp_hasDerivWithinAt t horb
      have hprod := HasDerivWithinAt.inner ℝ horb hJ_orb
      refine hprod.congr_deriv ?_
      simp only [Function.comp_apply]
      rw [← reflectModeZero_self_adjoint (T.realOperator t w₀),
        real_inner_comm _ (reflectModeZero (T.realOperator t w₀))]
      ring
    have hφ_cont : ContinuousOn φ (Set.Ici (0 : ℝ)) :=
      (T.realOperator_continuousOn_Ici w₀).inner
        (reflectModeZero.continuous.comp_continuousOn (T.realOperator_continuousOn_Ici w₀))
    have hφ_mono : MonotoneOn φ (Set.Ici (0 : ℝ)) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hφ_cont
        (fun t ht => (hφ_deriv t (interior_subset ht)).mono interior_subset)
        (fun t _ => mul_nonneg zero_le_two (hinner_nonneg
          ⟨T.realOperator t w₀, T.realOperator_mem_domain hw₀_dom⟩))
    have hge1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ ‖T.realOperator t‖ := fun t ht => by
      have h0 : φ 0 = 1 := by
        dsimp only [φ]
        rw [T.realOperator_zero_apply, reflectModeZero_apply, cosineCoeff_cosineBasisFun]
        dsimp only [w₀]
        simp only [↓reduceIte, mul_one]
        rw [two_smul, add_sub_cancel_right, real_inner_self_eq_norm_sq,
          orthonormal_cosineBasisFun.norm_eq_one 0, one_pow]
      have hmon : 1 ≤ φ t := h0 ▸ hφ_mono self_mem_Ici ht ht
      have hup : φ t ≤ ‖T.realOperator t w₀‖ ^ 2 := by
        calc φ t ≤ ‖T.realOperator t w₀‖ * ‖reflectModeZero (T.realOperator t w₀)‖ :=
              le_abs_self _ |>.trans (abs_real_inner_le_norm _ _)
          _ ≤ ‖T.realOperator t w₀‖ * ‖T.realOperator t w₀‖ :=
              mul_le_mul_of_nonneg_left (norm_reflectModeZero_le _) (norm_nonneg _)
          _ = ‖T.realOperator t w₀‖ ^ 2 := by ring
      have hnorm_w0 : ‖w₀‖ = 1 := orthonormal_cosineBasisFun.norm_eq_one 0
      have hsq : 1 ≤ ‖T.realOperator t‖ ^ 2 := by
        have h1 : ‖T.realOperator t w₀‖ ^ 2 ≤ ‖T.realOperator t‖ ^ 2 := by
          have := (T.realOperator t).le_opNorm w₀
          rw [hnorm_w0, mul_one] at this
          exact pow_le_pow_left₀ (norm_nonneg _) this 2
        linarith
      nlinarith [norm_nonneg (T.realOperator t)]
    have htend := hstab.tendsto_norm_atTop_zero
    rw [Metric.tendsto_nhds] at htend
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend (1 / 2) (by norm_num))
    have hlt := hN N le_rfl
    have hg := hge1 (N : ℝ) N.coe_nonneg
    rw [T.realOperator_coe] at hg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    linarith
  have hnot_fb :
      ¬ (feedbackCtrlSemigroup 0 1 (-10) (-1) (1 / 100) hγ).IsUniformlyExponentiallyStable := by
    rw [feedbackCtrlSemigroup,
      TauCeti.Semigroups.StronglyContinuousSemigroup.isUniformlyExponentiallyStable_similar]
    exact hnot_T
  exact ⟨0, 1, -10, -1, 1 / 100, hγ, by norm_num, by norm_num, by norm_num, hcond1, hcond2,
    hnot_T, hnot_fb⟩

/-- Numerical simulation parameter witness (`γ = 1/4, ρ = 1/3, α = 1/4, β = 1/2`): the open-loop
system `coupledSemigroup` is unstable (`λ₀ = 1/6 > 0`), whereas the feedback control gain
`c₂ = 1.2 - ρ = 13/15` satisfies the explicit `erfi`/`erf` gain condition and yields uniform
exponential stability of `feedbackCtrlSemigroup`. -/
theorem stabilization_sim_witness :
    let hγ : ∀ n : ℕ, (1 / 4 : ℝ) ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
      linarith [sq_nonneg ((n : ℝ) * Real.pi)]
    ¬ (coupledSemigroup (1 / 3) (1 / 4) (1 / 2) (1 / 4) hγ).IsUniformlyExponentiallyStable ∧
      (|(1 / 4 : ℝ) * (1 / 2 : ℝ)| / (1 / 4 : ℝ)) *
        (1 + √((13 / 15 : ℝ) * Real.pi / 8) *
          (Real.erfi √((13 / 15 : ℝ) / 2) *
            TauCeti.Real.erf √((13 / 15 : ℝ) / 2)) ^ ((1 : ℝ) / 2)) ^ 2 <
        (13 / 15 : ℝ) + 1 / 3 ∧
      (feedbackCtrlSemigroup (1 / 3) (1 / 4) (1 / 2) (1 / 4)
        (13 / 15) hγ).IsUniformlyExponentiallyStable := by
  intro hγ
  have hopen_not :
      ¬ (coupledSemigroup (1 / 3) (1 / 4) (1 / 2) (1 / 4) hγ).IsUniformlyExponentiallyStable := by
    rw [coupledSemigroup_isUniformlyExponentiallyStable_iff]
    push Not
    refine ⟨0, ?_⟩
    simp only [coupledEigenvalue_def, Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, sub_zero]
    norm_num
  have hker : √((13 / 15 : ℝ) * Real.pi / 8) *
      (Real.erfi √((13 / 15 : ℝ) / 2) *
        TauCeti.Real.erf √((13 / 15 : ℝ) / 2)) ^ ((1 : ℝ) / 2) ≤ 9 / 20 := by
    have htay := kernelNormBound_le_taylor (c := 13 / 15) (by norm_num) (by norm_num)
    set x : ℝ := √((13 / 15 : ℝ) / 2)
    have hx_sq : x ^ 2 = 13 / 30 := by
      dsimp only [x]; exact (Real.sq_sqrt (by norm_num)).trans (by norm_num)
    have hfac : ((13 / 15 : ℝ) / 2) * (x + x ^ 3 / 3 + x ^ 5 / 5) *
        (x - x ^ 3 / 3 + x ^ 5 / 10) ≤ (9 / 20 : ℝ) ^ 2 := by
      have hpow3 : x ^ 3 = (13 / 30 : ℝ) * x := by rw [pow_succ, hx_sq]
      have hpow5 : x ^ 5 = (13 / 30 : ℝ) ^ 2 * x := by
        calc x ^ 5 = (x ^ 2) ^ 2 * x := by ring
          _ = (13 / 30 : ℝ) ^ 2 * x := by rw [hx_sq]
      calc ((13 / 15 : ℝ) / 2) * (x + x ^ 3 / 3 + x ^ 5 / 5) *
            (x - x ^ 3 / 3 + x ^ 5 / 10)
          = (13 / 30 : ℝ) * ((1 + (13 / 30 : ℝ) / 3 + (13 / 30 : ℝ) ^ 2 / 5) * x) *
              ((1 - (13 / 30 : ℝ) / 3 + (13 / 30 : ℝ) ^ 2 / 10) * x) := by
                rw [hpow3, hpow5]; ring
        _ = (13 / 30 : ℝ) * (1 + (13 / 30 : ℝ) / 3 + (13 / 30 : ℝ) ^ 2 / 5) *
              (1 - (13 / 30 : ℝ) / 3 + (13 / 30 : ℝ) ^ 2 / 10) * x ^ 2 := by ring
        _ = (13 / 30 : ℝ) * (1 + (13 / 30 : ℝ) / 3 + (13 / 30 : ℝ) ^ 2 / 5) *
              (1 - (13 / 30 : ℝ) / 3 + (13 / 30 : ℝ) ^ 2 / 10) * (13 / 30 : ℝ) := by rw [hx_sq]
        _ ≤ (9 / 20 : ℝ) ^ 2 := by norm_num
    have hsqrt : √(((13 / 15 : ℝ) / 2) * (x + x ^ 3 / 3 + x ^ 5 / 5) *
        (x - x ^ 3 / 3 + x ^ 5 / 10)) ≤ 9 / 20 := by
      calc √(((13 / 15 : ℝ) / 2) * (x + x ^ 3 / 3 + x ^ 5 / 5) *
            (x - x ^ 3 / 3 + x ^ 5 / 10))
          ≤ √((9 / 20 : ℝ) ^ 2) := Real.sqrt_le_sqrt hfac
        _ = 9 / 20 := Real.sqrt_sq (by norm_num)
    exact htay.trans hsqrt
  have herfi : (|(1 / 4 : ℝ) * (1 / 2 : ℝ)| / (1 / 4 : ℝ)) *
      (1 + √((13 / 15 : ℝ) * Real.pi / 8) *
        (Real.erfi √((13 / 15 : ℝ) / 2) *
          TauCeti.Real.erf √((13 / 15 : ℝ) / 2)) ^ ((1 : ℝ) / 2)) ^ 2 <
      (13 / 15 : ℝ) + 1 / 3 := by
    have hnn : 0 ≤ 1 + √((13 / 15 : ℝ) * Real.pi / 8) *
        (Real.erfi √((13 / 15 : ℝ) / 2) *
          TauCeti.Real.erf √((13 / 15 : ℝ) / 2)) ^ ((1 : ℝ) / 2) := by
      have he1 : 0 ≤ Real.erfi √((13 / 15 : ℝ) / 2) := Real.erfi_nonneg (Real.sqrt_nonneg _)
      have he2 : 0 ≤ TauCeti.Real.erf √((13 / 15 : ℝ) / 2) :=
        TauCeti.Real.erf_nonneg (Real.sqrt_nonneg _)
      positivity
    have hbd_sq : (1 + √((13 / 15 : ℝ) * Real.pi / 8) *
        (Real.erfi √((13 / 15 : ℝ) / 2) *
          TauCeti.Real.erf √((13 / 15 : ℝ) / 2)) ^ ((1 : ℝ) / 2)) ^ 2 ≤ (1 + 9 / 20 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnn (by linarith) 2
    have hnum : (|(1 / 4 : ℝ) * (1 / 2 : ℝ)| / (1 / 4 : ℝ)) = 1 / 2 := by norm_num
    rw [hnum]
    linarith
  have hstab := (feedbackCtrlSemigroup_isUniformlyExponentiallyStable_of_erfi_cond
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 13 / 15) hγ herfi).2.1
  exact ⟨hopen_not, herfi, hstab⟩

end Papers.arxiv_2309_00093

end
