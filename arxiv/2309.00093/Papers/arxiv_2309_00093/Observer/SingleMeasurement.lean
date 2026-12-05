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
public import Papers.arxiv_2309_00093.Observer.RobinLaplacian
public import Papers.arxiv_2309_00093.Stabilization
public import Papers.arxiv_2309_00093.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Observer Design with a Single Boundary Measurement $w(1, t)$

This module formalizes Subsection 3.2 and the single-measurement part of Subsection 3.3 of Alalabi
and Morris (2023, `arXiv:2309.00093v1`) on observer design when only the parabolic boundary
measurement $w(1, t)$ is available:

* `obs1BdryGain`, `obs1ErrOp`, `obs1ErrSemigroup`, `obs1TargetFunctional`, `obs1TargetDomain`,
  `obs1TargetOp`, `obs1TargetSemigroup`: the single-measurement error generator
  `\eqref{2newlabelequation74}` with $\eta_1(x) = 0$, $\eta_2 = -k^a(o_2; 1, 1) = o_2 / 2$, the
  target error system `\eqref{2newlabel22}`, exact backstepping intertwining
  (`Theorem \ref{2newlabelTheorem17}`), and classical $H^2(0, 1)$ solution correspondence.
* `obs1ErrSemigroup_isUniformlyExponentiallyStable_of_cond`,
  `obs1ErrSemigroup_isUniformlyExponentiallyStable_of_erfi_norm_cond`,
  `obs1ErrSemigroup_isUniformlyExponentiallyStable_of_erfi_cond`: Lyapunov exponential stability
  (`Theorem \ref{2newlabelTheorem18}`, Corollary `\eqref{c3w(1)}`, and the closed-loop observer
  error theorem).
* `obs1_counterexample_neg_gamma`: counterexample showing `0 < γ` cannot be omitted in
  `\eqref{1c_3-w(1)}` or `\eqref{c3w(1)}`.
* `obs1_sim_witness`, `obs1_cor_c3w1_discrepancy_at_sim_params`, `obs1_erfi_witness`: §3.3
  simulation witness ($\gamma = 1$, $\rho = 1$, $\alpha = 1/2$, $\beta = 1/2$, $o_2 = 1/2$,
  $c_2 = 1/2$) satisfying `\eqref{1c_3-w(1)}`, refutation of the literal printed `\eqref{c3w(1)}`
  at those parameters due to the $\sqrt{o_2 \pi / 2}$ factor, and a witness (`ρ = 2, o₂ = 1/2`)
  satisfying `\eqref{c3w(1)}`.

## Main declarations

* `Papers.arxiv_2309_00093.obs1BdryGain`, `obs1ErrOp`, `obs1ErrSemigroup`,
  `existsUnique_obs1ErrSemigroup`
* `Papers.arxiv_2309_00093.obs1TargetFunctional`, `obs1TargetH2Submodule`, `obs1TargetDomain`,
  `obs1TargetH2Equiv`, `obs1TargetOp`, `obs1TargetSemigroup`
* `Papers.arxiv_2309_00093.backstepping_intertwines_obs1ErrOp`,
  `obs1_classicalSolution_correspondence`
* `Papers.arxiv_2309_00093.obs1ErrSemigroup_isUniformlyExponentiallyStable_of_cond`,
  `obs1ErrSemigroup_isUniformlyExponentiallyStable_of_erfi_norm_cond`,
  `obs1ErrSemigroup_isUniformlyExponentiallyStable_of_erfi_cond`
* `Papers.arxiv_2309_00093.obs1_counterexample_neg_gamma`, `obs1_sim_witness`,
  `obs1_cor_c3w1_discrepancy_at_sim_params`, `obs1_erfi_witness`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  * Single-measurement observer error dynamics (`\eqref{2newlabelequation74}`,
    `\eqref{2newlabeloutputinjection3.1}`): `obs1BdryGain`, `obs1ErrOp`, `obs1ErrSemigroup`.
  * Backstepping transformation and target error dynamics (`\label{2newlabelTheorem17}`,
    `\eqref{2newlabel22}`): `obs1TargetFunctional`, `obs1TargetDomain`, `obs1TargetOp`,
    `backstepping_intertwines_obs1ErrOp`, `obs1_classicalSolution_correspondence`.
  * Lyapunov exponential stability (`\label{2newlabelTheorem18}`, `\eqref{1c_3-w(1)}`,
    Corollary `\eqref{c3w(1)}`): `obs1ErrSemigroup_isUniformlyExponentiallyStable_of_cond`,
    `obs1ErrSemigroup_isUniformlyExponentiallyStable_of_erfi_norm_cond`,
    `obs1ErrSemigroup_isUniformlyExponentiallyStable_of_erfi_cond`.
  * Subsection 3.3 single-measurement numerical simulation parameters: `obs1_sim_witness`,
    `obs1_cor_c3w1_discrepancy_at_sim_params`, `obs1_erfi_witness`.

## Formalization Notes

* `\label{2newlabelTheorem18}` / `\eqref{1c_3-w(1)}` and Corollary `\eqref{c3w(1)}`: the source
  omits `0 < γ`, without which both `\eqref{1c_3-w(1)}` and `\eqref{c3w(1)}` hold for negative `γ`
  while the semigroup is unstable (`obs1_counterexample_neg_gamma`).
* Corollary `\eqref{c3w(1)}` and Subsection 3.3: `\eqref{c3w(1)}` prints $\sqrt{o_2 \pi / 2}$ in
  place of the $\sqrt{o_2 \pi / 8}$ bound from `\label{bounds on k, l}`. The printed inequality
  remains a valid sufficient condition for `0 < γ, o₂`, but fails at the §3.3 simulation parameters
  $\gamma = \rho = 1$, $\alpha = \beta = o_2 = 1/2$ (`obs1_cor_c3w1_discrepancy_at_sim_params`),
  where `\eqref{1c_3-w(1)}` nevertheless holds and gives stability (`obs1_sim_witness`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2309_00093

/-! ### 1. Single-measurement error generator, target system, and
`Theorem \ref{2newlabelTheorem17}` -/

private lemma ae_imp_Ioo_obs1 {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g) :
    ∀ᵐ x, x ∈ Ι (0 : ℝ) 1 → f x = g x := by
  rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact h

private lemma setIntegral_Ioo_eq_interval_obs1 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, f x = ∫ x in a..b, f x := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hab]

private lemma linearPMap_congr_apply_obs1 {A B : L2Unit →ₗ.[ℝ] L2Unit} (h : A = B) {x : L2Unit}
    (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

private lemma value_backsteppingEquivH2_obs1 (o₂ : ℝ) (u : H2Unit) :
    TauCeti.Wkp.value 2 (backsteppingEquivH2 o₂ u) =
      backsteppingEquivL2 o₂ (TauCeti.Wkp.value 2 u) := by
  rw [backsteppingEquivH2_apply, ← TauCeti.Wkp.valueL_apply 2, map_sub,
    TauCeti.Wkp.valueL_apply 2, TauCeti.Wkp.valueL_apply 2, value_lowerVolterraH2CLM,
    backsteppingEquivL2_apply, volterraKaCLM_def]

/-- Boundary output injection gain $\eta_2 = -k^a(o_2; 1, 1) = o_2 / 2$ for the single
measurement $w(1, t)$ observer. -/
def obs1BdryGain (o₂ : ℝ) : ℝ := -kernelKa o₂ 1 1

theorem obs1BdryGain_eq (o₂ : ℝ) : obs1BdryGain o₂ = o₂ / 2 := by
  rw [obs1BdryGain, kernelKa_bc_diag]
  ring

/-- Single-measurement observation error generator on `robinDomain (kernelKa o₂ 1 1)`. -/
def obs1ErrOp (ρ α β γ o₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    L2Unit →ₗ.[ℝ] L2Unit :=
  ((-ρ • ContinuousLinearMap.id ℝ L2Unit +
    (α * β) • ellipticOpInv γ hγ : L2Unit →L[ℝ] L2Unit) : L2Unit →ₗ[ℝ] L2Unit) +ᵥ
      robinLaplacian (kernelKa o₂ 1 1)

@[simp]
theorem obs1ErrOp_domain (ρ α β γ o₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    (obs1ErrOp ρ α β γ o₂ hγ).domain = robinDomain (kernelKa o₂ 1 1) := by
  unfold obs1ErrOp
  rw [LinearPMap.vadd_domain, robinLaplacian_domain]

theorem obs1ErrOp_apply (ρ α β γ o₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (w : (obs1ErrOp ρ α β γ o₂ hγ).domain) :
    obs1ErrOp ρ α β γ o₂ hγ w =
      secondDerivL ((robinH2Equiv (kernelKa o₂ 1 1)).symm
        ⟨(w : L2Unit), by rw [← obs1ErrOp_domain ρ α β γ o₂ hγ]; exact w.property⟩ : H2Unit) -
        ρ • (w : L2Unit) + (α * β) • ellipticOpInv γ hγ (w : L2Unit) := by
  have hw_lap : (w : L2Unit) ∈ (robinLaplacian (kernelKa o₂ 1 1)).domain := by
    rw [robinLaplacian_domain, ← obs1ErrOp_domain ρ α β γ o₂ hγ]; exact w.property
  have h1 : obs1ErrOp ρ α β γ o₂ hγ w =
      (-ρ • ContinuousLinearMap.id ℝ L2Unit + (α * β) • ellipticOpInv γ hγ) (w : L2Unit) +
        robinLaplacian (kernelKa o₂ 1 1) ⟨(w : L2Unit), hw_lap⟩ := by
    unfold obs1ErrOp; exact LinearPMap.vadd_apply _ _ w
  rw [h1, add_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply, robinLaplacian_apply,
    neg_smul]; abel

private theorem exists_obs1ErrSemigroup (ρ α β γ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup L2Unit,
      S.generator = obs1ErrOp ρ α β γ o₂ hγ := by
  let S₀ := robinLaplacianSemigroup (kernelKa o₂ 1 1)
  obtain ⟨ω₀, M₀, hb₀⟩ := S₀.existsGrowthBound
  obtain ⟨S, hSgen, _⟩ := S₀.exists_generator_eq_vadd hb₀
    (-ρ • ContinuousLinearMap.id ℝ L2Unit + (α * β) • ellipticOpInv γ hγ)
  exact ⟨S, by rwa [robinLaplacianSemigroup_generator] at hSgen⟩

/-- The unique $C_0$-semigroup on $L^2(0, 1)$ generated by `obs1ErrOp`. -/
def obs1ErrSemigroup (ρ α β γ o₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    TauCeti.Semigroups.StronglyContinuousSemigroup L2Unit :=
  (exists_obs1ErrSemigroup ρ α β γ o₂ hγ).choose

@[simp]
theorem obs1ErrSemigroup_generator (ρ α β γ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    (obs1ErrSemigroup ρ α β γ o₂ hγ).generator = obs1ErrOp ρ α β γ o₂ hγ :=
  (exists_obs1ErrSemigroup ρ α β γ o₂ hγ).choose_spec

/-- Unique $C_0$-semigroup generation for `obs1ErrOp`. -/
theorem existsUnique_obs1ErrSemigroup (ρ α β γ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    ∃! S : TauCeti.Semigroups.StronglyContinuousSemigroup L2Unit,
      S.generator = obs1ErrOp ρ α β γ o₂ hγ :=
  ⟨obs1ErrSemigroup ρ α β γ o₂ hγ, obs1ErrSemigroup_generator ρ α β γ o₂ hγ,
    fun _ hS => TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq
      (hS.trans (obs1ErrSemigroup_generator ρ α β γ o₂ hγ).symm)⟩

/-- Nonlocal boundary functional on $L^2(0, 1)$ for the single-measurement target error PDE:
$\tilde{e} \mapsto -\int_0^1 k_x^a(o_2; 1, y)\,(I + L^a)\tilde{e}(y)\,dy$. -/
def obs1TargetFunctional (o₂ : ℝ) : L2Unit →L[ℝ] ℝ :=
  -((innerSL ℝ (kernelKaDerivXAtOneL2 o₂)).comp
    (backsteppingEquivL2 o₂).symm.toContinuousLinearMap)

theorem obs1TargetFunctional_def (o₂ : ℝ) (wTilde : L2Unit) :
    obs1TargetFunctional o₂ wTilde =
      -⟪kernelKaDerivXAtOneL2 o₂, (backsteppingEquivL2 o₂).symm wTilde⟫_ℝ := by
  unfold obs1TargetFunctional; rfl

theorem obs1TargetFunctional_eq_integral (o₂ : ℝ) (wTilde : L2Unit) :
    obs1TargetFunctional o₂ wTilde =
      -∫ y in (0 : ℝ)..1, pderivX (kernelKa o₂) 1 y *
        ((wTilde + volterraLaCLM o₂ wTilde : L2Unit) : ℝ → ℝ) y := by
  rw [obs1TargetFunctional_def, inner_L2Unit_eq, backsteppingEquivL2_symm_apply]
  congr 1; refine intervalIntegral.integral_congr_ae (ae_imp_Ioo_obs1 ?_)
  filter_upwards [kernelKaDerivXAtOneL2_coeFn_ae o₂] with y hy; rw [hy]

private def obs1TargetTraceDiffL (o₂ : ℝ) : H2Unit →L[ℝ] ℝ × ℝ :=
  neumannTraceL - (0 : H2Unit →L[ℝ] ℝ).prod ((obs1TargetFunctional o₂).comp
    (TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2) 2))

private lemma obs1TargetTraceDiffL_apply (o₂ : ℝ) (uTilde : H2Unit) :
    obs1TargetTraceDiffL o₂ uTilde =
      ((neumannTraceL uTilde).1,
        (neumannTraceL uTilde).2 - obs1TargetFunctional o₂ (TauCeti.Wkp.value 2 uTilde)) := by
  dsimp only [obs1TargetTraceDiffL]
  rw [sub_apply, ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.comp_apply,
    TauCeti.Wkp.valueL_apply, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  exact ⟨by simp, rfl⟩

/-- The closed subspace of $H^2(0, 1)$ satisfying the single-measurement target boundary
conditions $\tilde{e}'(0) = 0$ and
$\tilde{e}'(1) = \mathrm{obs1TargetFunctional}(o_2)(\tilde{e})$. -/
def obs1TargetH2Submodule (o₂ : ℝ) : Submodule ℝ H2Unit :=
  LinearMap.ker (obs1TargetTraceDiffL o₂).toLinearMap

theorem mem_obs1TargetH2Submodule_iff (o₂ : ℝ) (uTilde : H2Unit) :
    uTilde ∈ obs1TargetH2Submodule o₂ ↔
      (neumannTraceL uTilde).1 = 0 ∧
        (neumannTraceL uTilde).2 = obs1TargetFunctional o₂ (TauCeti.Wkp.value 2 uTilde) := by
  rw [obs1TargetH2Submodule, LinearMap.mem_ker]
  change obs1TargetTraceDiffL o₂ uTilde = (0, 0) ↔ _
  rw [obs1TargetTraceDiffL_apply, Prod.ext_iff]; dsimp only; rw [sub_eq_zero]

/-- Domain in $L^2(0, 1)$ of the single-measurement target error generator. -/
def obs1TargetDomain (o₂ : ℝ) : Submodule ℝ L2Unit :=
  LinearMap.range ((TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen)
    (p := 2) 2).toLinearMap.comp (obs1TargetH2Submodule o₂).subtype)

theorem mem_obs1TargetDomain_iff_exists (o₂ : ℝ) (wTilde : L2Unit) :
    wTilde ∈ obs1TargetDomain o₂ ↔
      ∃ uTilde : H2Unit, (neumannTraceL uTilde).1 = 0 ∧
        (neumannTraceL uTilde).2 = obs1TargetFunctional o₂ wTilde ∧
        TauCeti.Wkp.value 2 uTilde = wTilde := by
  constructor
  · rintro ⟨⟨uTilde, hu⟩, h⟩
    obtain ⟨h0, h1⟩ := (mem_obs1TargetH2Submodule_iff o₂ uTilde).mp hu
    have hval : TauCeti.Wkp.value 2 uTilde = wTilde := by
      change TauCeti.Wkp.valueL 2 uTilde = wTilde at h; rwa [TauCeti.Wkp.valueL_apply] at h
    exact ⟨uTilde, h0, hval ▸ h1, hval⟩
  · rintro ⟨uTilde, h0, h1, rfl⟩
    exact ⟨⟨uTilde, (mem_obs1TargetH2Submodule_iff o₂ uTilde).mpr ⟨h0, h1⟩⟩,
      TauCeti.Wkp.valueL_apply 2 uTilde⟩

private theorem valueL_comp_obs1TargetSubtype_injective (o₂ : ℝ) :
    Function.Injective ((TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen)
      (p := 2) 2).toLinearMap.comp (obs1TargetH2Submodule o₂).subtype) := fun u v h => by
  apply Subtype.ext; apply TauCeti.Wkp.ext 2
  change TauCeti.Wkp.valueL 2 (u : H2Unit) = TauCeti.Wkp.valueL 2 (v : H2Unit) at h
  rwa [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply] at h

/-- Canonical linear equivalence between `obs1TargetH2Submodule o₂` and `obs1TargetDomain o₂`. -/
def obs1TargetH2Equiv (o₂ : ℝ) : obs1TargetH2Submodule o₂ ≃ₗ[ℝ] obs1TargetDomain o₂ :=
  LinearEquiv.ofInjective _ (valueL_comp_obs1TargetSubtype_injective o₂)

theorem coe_obs1TargetH2Equiv_apply (o₂ : ℝ) (uTilde : obs1TargetH2Submodule o₂) :
    (obs1TargetH2Equiv o₂ uTilde : L2Unit) = TauCeti.Wkp.value 2 (uTilde : H2Unit) :=
  TauCeti.Wkp.valueL_apply 2 (uTilde : H2Unit)

theorem value_coe_obs1TargetH2Equiv_symm (o₂ : ℝ) (wTilde : obs1TargetDomain o₂) :
    TauCeti.Wkp.value 2 ((obs1TargetH2Equiv o₂).symm wTilde : H2Unit) = (wTilde : L2Unit) := by
  have h := congrArg Subtype.val ((obs1TargetH2Equiv o₂).apply_symm_apply wTilde)
  rwa [coe_obs1TargetH2Equiv_apply] at h

theorem backsteppingEquivH2_mem_obs1TargetH2Submodule_iff (o₂ : ℝ) (u : H2Unit) :
    backsteppingEquivH2 o₂ u ∈ obs1TargetH2Submodule o₂ ↔
      u ∈ robinH2Submodule (kernelKa o₂ 1 1) := by
  rw [mem_obs1TargetH2Submodule_iff, neumannTraceL_backsteppingEquivH2,
    mem_robinH2Submodule_iff, value_backsteppingEquivH2_obs1,
    obs1TargetFunctional_def, ContinuousLinearEquiv.symm_apply_apply,
    ctrlFeedbackFunctional_def, valH1_toH1]
  exact ⟨fun ⟨h0, h1⟩ => ⟨h0, by linarith⟩, fun ⟨h0, h1⟩ => ⟨h0, by linarith⟩⟩

theorem backsteppingEquivL2_mem_obs1TargetDomain_iff (o₂ : ℝ) (w : L2Unit) :
    backsteppingEquivL2 o₂ w ∈ obs1TargetDomain o₂ ↔ w ∈ robinDomain (kernelKa o₂ 1 1) := by
  constructor
  · intro hw
    obtain ⟨uTilde, h0, h1, huTilde_val⟩ := (mem_obs1TargetDomain_iff_exists o₂ _).mp hw
    let u : H2Unit := (backsteppingEquivH2 o₂).symm uTilde
    have hu_mem : u ∈ robinH2Submodule (kernelKa o₂ 1 1) := by
      rw [← backsteppingEquivH2_mem_obs1TargetH2Submodule_iff]
      simpa [u] using (mem_obs1TargetH2Submodule_iff o₂ uTilde).mpr ⟨h0, huTilde_val.symm ▸ h1⟩
    have hu_val : TauCeti.Wkp.value 2 u = w := (backsteppingEquivL2 o₂).injective (by
      have hv := value_backsteppingEquivH2_obs1 o₂ u
      simp only [u, ContinuousLinearEquiv.apply_symm_apply] at hv; rw [← hv, huTilde_val])
    obtain ⟨hr0, hr1⟩ := (mem_robinH2Submodule_iff (kernelKa o₂ 1 1) u).mp hu_mem
    exact (mem_robinDomain_iff_exists (kernelKa o₂ 1 1) w).mpr ⟨u, hr0, hr1, hu_val⟩
  · intro hw
    obtain ⟨u, hr0, hr1, hu_val⟩ := (mem_robinDomain_iff_exists (kernelKa o₂ 1 1) w).mp hw
    obtain ⟨h0, h1⟩ := (mem_obs1TargetH2Submodule_iff o₂ _).mp
      ((backsteppingEquivH2_mem_obs1TargetH2Submodule_iff o₂ u).mpr
        ((mem_robinH2Submodule_iff (kernelKa o₂ 1 1) u).mpr ⟨hr0, hr1⟩))
    have hv := value_backsteppingEquivH2_obs1 o₂ u; rw [hu_val] at hv
    exact (mem_obs1TargetDomain_iff_exists o₂ _).mpr ⟨backsteppingEquivH2 o₂ u, h0, hv ▸ h1, hv⟩

/-- Single-measurement target error generator on `obs1TargetDomain o₂`. -/
def obs1TargetOp (ρ α β γ o₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    L2Unit →ₗ.[ℝ] L2Unit where
  domain := obs1TargetDomain o₂
  toFun :=
    secondDerivL.toLinearMap.comp
        ((obs1TargetH2Submodule o₂).subtype.comp (obs1TargetH2Equiv o₂).symm.toLinearMap) +
      ((-(o₂ + ρ) • ContinuousLinearMap.id ℝ L2Unit +
        (α * β) • ((backsteppingEquivL2 o₂).toContinuousLinearMap.comp
          ((ellipticOpInv γ hγ).comp
            (backsteppingEquivL2 o₂).symm.toContinuousLinearMap))).toLinearMap.comp
        (obs1TargetDomain o₂).subtype)

@[simp]
theorem obs1TargetOp_domain (ρ α β γ o₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    (obs1TargetOp ρ α β γ o₂ hγ).domain = obs1TargetDomain o₂ := by rfl

theorem obs1TargetOp_apply (ρ α β γ o₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (wTilde : (obs1TargetOp ρ α β γ o₂ hγ).domain) :
    obs1TargetOp ρ α β γ o₂ hγ wTilde =
      secondDerivL ((obs1TargetH2Equiv o₂).symm
        ⟨(wTilde : L2Unit), by rw [← obs1TargetOp_domain ρ α β γ o₂ hγ]; exact wTilde.property⟩ :
        H2Unit) - (o₂ + ρ) • (wTilde : L2Unit) +
        (α * β) • backsteppingEquivL2 o₂
          (ellipticOpInv γ hγ ((backsteppingEquivL2 o₂).symm (wTilde : L2Unit))) := by
  have h1 : obs1TargetOp ρ α β γ o₂ hγ wTilde =
      secondDerivL ((obs1TargetH2Equiv o₂).symm
        ⟨(wTilde : L2Unit), by rw [← obs1TargetOp_domain ρ α β γ o₂ hγ]; exact wTilde.property⟩ :
        H2Unit) + (-(o₂ + ρ) • ContinuousLinearMap.id ℝ L2Unit +
        (α * β) • ((backsteppingEquivL2 o₂).toContinuousLinearMap.comp
          ((ellipticOpInv γ hγ).comp (backsteppingEquivL2 o₂).symm.toContinuousLinearMap)))
        (wTilde : L2Unit) := rfl
  rw [h1, add_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, neg_smul]; abel

/-- Operator intertwining for the single-measurement observer: the lower-triangular Volterra
equivalence $T = I - K^a$ conjugates `obs1ErrOp ρ α β γ o₂` onto `obs1TargetOp ρ α β γ o₂`. -/
theorem backstepping_intertwines_obs1ErrOp (ρ α β γ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) {w : L2Unit}
    (hw : w ∈ robinDomain (kernelKa o₂ 1 1)) :
    backsteppingEquivL2 o₂
        (obs1ErrOp ρ α β γ o₂ hγ ⟨w, by rw [obs1ErrOp_domain]; exact hw⟩) =
      obs1TargetOp ρ α β γ o₂ hγ ⟨backsteppingEquivL2 o₂ w, by
        rw [obs1TargetOp_domain]
        exact (backsteppingEquivL2_mem_obs1TargetDomain_iff o₂ w).mpr hw⟩ := by
  let u := (robinH2Equiv (kernelKa o₂ 1 1)).symm ⟨w, hw⟩
  have hu_tr := (mem_robinH2Submodule_iff (kernelKa o₂ 1 1) (u : H2Unit)).mp u.property
  have hu_val : TauCeti.Wkp.value 2 (u : H2Unit) = w :=
    value_coe_robinH2Equiv_symm (kernelKa o₂ 1 1) ⟨w, hw⟩
  let uTilde := backsteppingEquivH2 o₂ (u : H2Unit)
  have huTilde_mem : uTilde ∈ obs1TargetH2Submodule o₂ :=
    (backsteppingEquivH2_mem_obs1TargetH2Submodule_iff o₂ (u : H2Unit)).mpr u.property
  have huTilde_val : TauCeti.Wkp.value 2 uTilde = backsteppingEquivL2 o₂ w := by
    rw [← hu_val]; exact value_backsteppingEquivH2_obs1 o₂ (u : H2Unit)
  have huTilde_eq : (⟨uTilde, huTilde_mem⟩ : obs1TargetH2Submodule o₂) =
      (obs1TargetH2Equiv o₂).symm ⟨backsteppingEquivL2 o₂ w,
        (backsteppingEquivL2_mem_obs1TargetDomain_iff o₂ w).mpr hw⟩ :=
    (obs1TargetH2Equiv o₂).injective (Subtype.ext (by
      rw [(obs1TargetH2Equiv o₂).apply_symm_apply, coe_obs1TargetH2Equiv_apply, huTilde_val]))
  have hinter := backstepping_intertwines_secondDerivL o₂ (u : H2Unit) hu_tr.1
  rw [huTilde_val] at hinter
  rw [obs1ErrOp_apply, map_add, map_sub, map_smul, map_smul, hinter, obs1TargetOp_apply,
    ← huTilde_eq]
  simp only [ContinuousLinearEquiv.symm_apply_apply]; rw [add_smul]; abel

/-- The unique $C_0$-semigroup on $L^2(0, 1)$ generated by `obs1TargetOp`, constructed via
similarity transport of `obs1ErrSemigroup` along `backsteppingEquivL2 o₂`. -/
def obs1TargetSemigroup (ρ α β γ o₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    TauCeti.Semigroups.StronglyContinuousSemigroup L2Unit :=
  (obs1ErrSemigroup ρ α β γ o₂ hγ).similar (backsteppingEquivL2 o₂)

@[simp]
theorem obs1TargetSemigroup_generator (ρ α β γ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    (obs1TargetSemigroup ρ α β γ o₂ hγ).generator = obs1TargetOp ρ α β γ o₂ hγ := by
  let S := obs1ErrSemigroup ρ α β γ o₂ hγ
  let e := backsteppingEquivL2 o₂
  have hdom : (obs1TargetSemigroup ρ α β γ o₂ hγ).generator.domain =
      (obs1TargetOp ρ α β γ o₂ hγ).domain := by
    rw [obs1TargetOp_domain]; ext wTilde
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain, obs1TargetSemigroup,
      TauCeti.Semigroups.StronglyContinuousSemigroup.mem_similar_domain_iff,
      ← S.generator_domain, obs1ErrSemigroup_generator, obs1ErrOp_domain]
    conv_rhs => rw [← e.apply_symm_apply wTilde]
    exact (backsteppingEquivL2_mem_obs1TargetDomain_iff o₂ (e.symm wTilde)).symm
  refine LinearPMap.ext hdom fun wTilde hw1 hw2 => ?_
  have hw_dom : wTilde ∈ (S.similar e).domain := by
    rwa [← TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
  change (S.similar e).generator ⟨wTilde, hw1⟩ = obs1TargetOp ρ α β γ o₂ hγ ⟨wTilde, hw2⟩
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.similar_generator_apply S e hw_dom]
  have hw_mem : e.symm wTilde ∈ robinDomain (kernelKa o₂ 1 1) := by
    have h := (S.mem_similar_domain_iff e wTilde).mp hw_dom
    rwa [← S.generator_domain, obs1ErrSemigroup_generator, obs1ErrOp_domain] at h
  have hw_err : e.symm wTilde ∈ (obs1ErrOp ρ α β γ o₂ hγ).domain := by
    rw [obs1ErrOp_domain]; exact hw_mem
  rw [linearPMap_congr_apply_obs1 (obs1ErrSemigroup_generator ρ α β γ o₂ hγ) _ hw_err]
  have hinter := backstepping_intertwines_obs1ErrOp ρ α β γ o₂ hγ hw_mem
  rwa [show (⟨backsteppingEquivL2 o₂ (e.symm wTilde), by
      rw [obs1TargetOp_domain]
      exact (backsteppingEquivL2_mem_obs1TargetDomain_iff o₂ (e.symm wTilde)).mpr hw_mem⟩ :
      (obs1TargetOp ρ α β γ o₂ hγ).domain) = ⟨wTilde, hw2⟩ from
    Subtype.ext (e.apply_symm_apply wTilde)] at hinter

/-- Classical backstepping solution correspondence for the single-measurement observer: for every
initial error state `ew₀ ∈ robinDomain (kernelKa o₂ 1 1)`, the error trajectory
`ew(t) = obs1ErrSemigroup t ew₀` and target trajectory `eTildeW(t) = (I - K^a) ew(t)` together
with `ev(t) = β (A^γ)⁻¹ ew(t)` yield classical $H^2(0, 1)$ solutions of the Robin error PDE and
nonlocal-boundary target PDE on $[0, \infty)$. -/
theorem obs1_classicalSolution_correspondence (ρ α β γ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) {ew₀ : L2Unit}
    (hew₀ : ew₀ ∈ robinDomain (kernelKa o₂ 1 1)) :
    let S := obs1ErrSemigroup ρ α β γ o₂ hγ
    let T := obs1TargetSemigroup ρ α β γ o₂ hγ
    let ew : ℝ → L2Unit := fun t => S.realOperator t ew₀
    let eTildeW : ℝ → L2Unit := fun t => T.realOperator t (backsteppingEquivL2 o₂ ew₀)
    ew 0 = ew₀ ∧ eTildeW 0 = backsteppingEquivL2 o₂ ew₀ ∧
    (∀ t : ℝ, 0 ≤ t →
      ∃ (hew_mem : ew t ∈ robinDomain (kernelKa o₂ 1 1))
        (heTildeW_mem : eTildeW t ∈ obs1TargetDomain o₂)
        (hev_mem : β • ellipticOpInv γ hγ (ew t) ∈ neumannDomain),
      let ewH2 : H2Unit := ((robinH2Equiv (kernelKa o₂ 1 1)).symm ⟨ew t, hew_mem⟩ : H2Unit)
      let eTildeWH2 : H2Unit := ((obs1TargetH2Equiv o₂).symm ⟨eTildeW t, heTildeW_mem⟩ : H2Unit)
      let ev : L2Unit := β • ellipticOpInv γ hγ (ew t)
      let evH2 : H2Unit := (neumannH2Equiv.symm ⟨ev, hev_mem⟩ : H2Unit)
      eTildeW t = ew t - volterraKaCLM o₂ (ew t) ∧
      ew t = eTildeW t + volterraLaCLM o₂ (eTildeW t) ∧
      HasDerivWithinAt ew (secondDerivL ewH2 - ρ • ew t + α • ev) (Set.Ici 0) t ∧
      secondDerivL evH2 - γ • ev + β • ew t = 0 ∧
      neumannTraceL ewH2 =
        (0, -obs1BdryGain o₂ * evalH1 (toH1 ewH2) 1 (right_mem_Icc.2 zero_le_one)) ∧
      neumannTraceL evH2 = (0, 0) ∧
      HasDerivWithinAt eTildeW
        (secondDerivL eTildeWH2 - (o₂ + ρ) • eTildeW t + α • ev - α • volterraKaCLM o₂ ev)
        (Set.Ici 0) t ∧
      secondDerivL evH2 - γ • ev + β • eTildeW t + β • volterraLaCLM o₂ (eTildeW t) = 0 ∧
      neumannTraceL eTildeWH2 =
        (0, -∫ y in (0 : ℝ)..1, pderivX (kernelKa o₂) 1 y *
          ((eTildeW t + volterraLaCLM o₂ (eTildeW t) : L2Unit) : ℝ → ℝ) y)) := by
  intro S T ew eTildeW
  have hew₀S : ew₀ ∈ S.domain := by
    rw [← S.generator_domain, obs1ErrSemigroup_generator, obs1ErrOp_domain]; exact hew₀
  have heTilde₀T : backsteppingEquivL2 o₂ ew₀ ∈ T.domain := by
    rw [← T.generator_domain, obs1TargetSemigroup_generator, obs1TargetOp_domain]
    exact (backsteppingEquivL2_mem_obs1TargetDomain_iff o₂ ew₀).mpr hew₀
  have heTilde_eq : ∀ t : ℝ, eTildeW t = backsteppingEquivL2 o₂ (ew t) := fun t => by
    dsimp only [ew, eTildeW, T, obs1TargetSemigroup]
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.similar_realOperator_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨S.realOperator_zero_apply ew₀, T.realOperator_zero_apply _, fun t ht => ?_⟩
  have hew_mem : ew t ∈ robinDomain (kernelKa o₂ 1 1) := by
    have hm := S.realOperator_mem_domain (s := t) hew₀S
    rwa [← S.generator_domain, obs1ErrSemigroup_generator, obs1ErrOp_domain] at hm
  have heTildeW_mem : eTildeW t ∈ obs1TargetDomain o₂ := by
    rw [heTilde_eq t]; exact (backsteppingEquivL2_mem_obs1TargetDomain_iff o₂ (ew t)).mpr hew_mem
  have hev_mem : β • ellipticOpInv γ hγ (ew t) ∈ neumannDomain :=
    neumannDomain.smul_mem β (ellipticOpInv_mem_neumannDomain γ hγ (ew t))
  refine ⟨hew_mem, heTildeW_mem, hev_mem, ?_⟩
  dsimp only
  set ewH2 : H2Unit := ((robinH2Equiv (kernelKa o₂ 1 1)).symm ⟨ew t, hew_mem⟩ : H2Unit)
  set eTildeWH2 : H2Unit := ((obs1TargetH2Equiv o₂).symm ⟨eTildeW t, heTildeW_mem⟩ : H2Unit)
  set ev : L2Unit := β • ellipticOpInv γ hγ (ew t)
  set evH2 : H2Unit := (neumannH2Equiv.symm ⟨ev, hev_mem⟩ : H2Unit)
  have hew_back : ew t = eTildeW t + volterraLaCLM o₂ (eTildeW t) := by
    rw [heTilde_eq t, ← backsteppingEquivL2_symm_apply o₂, ContinuousLinearEquiv.symm_apply_apply]
  have hderiv_ew : HasDerivWithinAt ew (secondDerivL ewH2 - ρ • ew t + α • ev) (Set.Ici 0) t := by
    have h1 := S.realOperator_hasDerivWithinAt_Ici ⟨ew₀, hew₀S⟩ ht
    have hew_err : ew t ∈ (obs1ErrOp ρ α β γ o₂ hγ).domain := by
      rw [obs1ErrOp_domain]; exact hew_mem
    rw [linearPMap_congr_apply_obs1 (obs1ErrSemigroup_generator ρ α β γ o₂ hγ) _ hew_err,
      obs1ErrOp_apply] at h1
    rwa [show (α * β) • ellipticOpInv γ hγ (ew t) = α • ev from (smul_smul α β _).symm] at h1
  have hell_ev : secondDerivL evH2 - γ • ev + β • ew t = 0 := by
    have heq := ellipticOp_comp_ellipticOpInv γ hγ (ew t); rw [ellipticOp_apply] at heq
    have hs := congrArg (fun z : L2Unit => β • z) heq
    rw [smul_sub, smul_comm β γ _] at hs
    have hlap : β • laplacianNeumann
        ⟨ellipticOpInv γ hγ (ew t), ellipticOpInv_mem_neumannDomain γ hγ (ew t)⟩ =
        secondDerivL evH2 := by
      have hsymm : (neumannH2Equiv.symm ⟨ev, hev_mem⟩ : H2Unit) =
          β • (neumannH2Equiv.symm ⟨ellipticOpInv γ hγ (ew t),
            ellipticOpInv_mem_neumannDomain γ hγ (ew t)⟩ : H2Unit) := by
        rw [show (⟨ev, hev_mem⟩ : neumannDomain) =
          β • ⟨ellipticOpInv γ hγ (ew t), ellipticOpInv_mem_neumannDomain γ hγ (ew t)⟩ from rfl,
          map_smul]; rfl
      rw [show evH2 = (neumannH2Equiv.symm ⟨ev, hev_mem⟩ : H2Unit) from rfl, hsymm, map_smul]; rfl
    rw [hlap] at hs; change γ • ev - secondDerivL evH2 = β • ew t at hs; rw [← hs]; abel
  have htr_ew : neumannTraceL ewH2 =
      (0, -obs1BdryGain o₂ * evalH1 (toH1 ewH2) 1 (right_mem_Icc.2 zero_le_one)) := by
    have hm := (mem_robinH2Submodule_iff (kernelKa o₂ 1 1) ewH2).mp
      ((robinH2Equiv (kernelKa o₂ 1 1)).symm ⟨ew t, hew_mem⟩).property
    exact Prod.ext hm.1 (by rw [hm.2, obs1BdryGain, neg_neg])
  have hderiv_eTilde : HasDerivWithinAt eTildeW
      (secondDerivL eTildeWH2 - (o₂ + ρ) • eTildeW t + α • ev - α • volterraKaCLM o₂ ev)
      (Set.Ici 0) t := by
    have h1 := T.realOperator_hasDerivWithinAt_Ici ⟨backsteppingEquivL2 o₂ ew₀, heTilde₀T⟩ ht
    have heTilde_op : eTildeW t ∈ (obs1TargetOp ρ α β γ o₂ hγ).domain := by
      rw [obs1TargetOp_domain]; exact heTildeW_mem
    rw [linearPMap_congr_apply_obs1 (obs1TargetSemigroup_generator ρ α β γ o₂ hγ) _ heTilde_op,
      obs1TargetOp_apply] at h1
    have hback_v : backsteppingEquivL2 o₂
        (ellipticOpInv γ hγ ((backsteppingEquivL2 o₂).symm (eTildeW t))) =
        ellipticOpInv γ hγ (ew t) - volterraKaCLM o₂ (ellipticOpInv γ hγ (ew t)) := by
      rw [heTilde_eq t, ContinuousLinearEquiv.symm_apply_apply, backsteppingEquivL2_apply]
    rw [hback_v] at h1
    rwa [show secondDerivL eTildeWH2 - (o₂ + ρ) • eTildeW t +
        (α * β) • (ellipticOpInv γ hγ (ew t) - volterraKaCLM o₂ (ellipticOpInv γ hγ (ew t))) =
        secondDerivL eTildeWH2 - (o₂ + ρ) • eTildeW t + α • ev - α • volterraKaCLM o₂ ev from by
      dsimp only [ev]
      rw [smul_sub, (volterraKaCLM o₂).map_smul, ← smul_smul α β, ← smul_smul α β]; abel] at h1
  have hell_target : secondDerivL evH2 - γ • ev + β • eTildeW t +
      β • volterraLaCLM o₂ (eTildeW t) = 0 := by
    rw [add_assoc, ← smul_add, ← hew_back]; exact hell_ev
  have htr_eTilde : neumannTraceL eTildeWH2 =
      (0, -∫ y in (0 : ℝ)..1, pderivX (kernelKa o₂) 1 y *
        ((eTildeW t + volterraLaCLM o₂ (eTildeW t) : L2Unit) : ℝ → ℝ) y) := by
    have hm := (mem_obs1TargetH2Submodule_iff o₂ eTildeWH2).mp
      ((obs1TargetH2Equiv o₂).symm ⟨eTildeW t, heTildeW_mem⟩).property
    exact Prod.ext hm.1 (by
      rw [hm.2, value_coe_obs1TargetH2Equiv_symm o₂ ⟨eTildeW t, heTildeW_mem⟩,
        obs1TargetFunctional_eq_integral])
  exact ⟨heTilde_eq t, hew_back, hderiv_ew, hell_ev, htr_ew,
    (mem_neumannH2Submodule_iff evH2).mp (neumannH2Equiv.symm ⟨ev, hev_mem⟩).property,
    hderiv_eTilde, hell_target, htr_eTilde⟩

/-! ### 2. Lyapunov exponential stability (`Theorem \ref{2newlabelTheorem18}` and
Corollary \eqref{c3w(1)}) -/

private def obs1DecayRate (ρ α β γ o₂ : ℝ) : ℝ :=
  (o₂ + ρ) - (|α * β| / γ) * (1 + ‖volterraLaCLM o₂‖) * (1 + ‖volterraKaCLM o₂‖) -
    ((1 + ‖volterraLaCLM o₂‖) ^ 2 * ‖kernelKaDerivXAtOneL2 o₂‖ ^ 2 + 2) / 2

private lemma inner_obs1TargetOp_le {ρ α β γ o₂ : ℝ} (hγ_pos : 0 < γ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (wTilde : (obs1TargetOp ρ α β γ o₂ hγ).domain) :
    ⟪obs1TargetOp ρ α β γ o₂ hγ wTilde, (wTilde : L2Unit)⟫_ℝ ≤
      -(obs1DecayRate ρ α β γ o₂) * ‖(wTilde : L2Unit)‖ ^ 2 := by
  have hw_dom : (wTilde : L2Unit) ∈ obs1TargetDomain o₂ := by
    rw [← obs1TargetOp_domain ρ α β γ o₂ hγ]; exact wTilde.property
  let uTilde := (obs1TargetH2Equiv o₂).symm ⟨(wTilde : L2Unit), hw_dom⟩
  have hu_tr := (mem_obs1TargetH2Submodule_iff o₂ (uTilde : H2Unit)).mp uTilde.property
  have hu_val : TauCeti.Wkp.value 2 (uTilde : H2Unit) = (wTilde : L2Unit) :=
    value_coe_obs1TargetH2Equiv_symm o₂ ⟨(wTilde : L2Unit), hw_dom⟩
  have hval1 : valH1 (toH1 (uTilde : H2Unit)) = (wTilde : L2Unit) :=
    (valH1_toH1 (uTilde : H2Unit)).trans hu_val
  have hibp : ⟪secondDerivL (uTilde : H2Unit), (wTilde : L2Unit)⟫_ℝ =
      obs1TargetFunctional o₂ (wTilde : L2Unit) *
        evalH1 (toH1 (uTilde : H2Unit)) 1 (right_mem_Icc.2 zero_le_one) -
        ‖derivH1 (toH1 (uTilde : H2Unit))‖ ^ 2 := by
    conv_lhs => rw [← hval1]
    rw [inner_secondDerivL_valH1 (uTilde : H2Unit) (toH1 (uTilde : H2Unit))]
    have htr0 : evalDerivH2 (uTilde : H2Unit) 0 (left_mem_Icc.2 zero_le_one) = 0 := by
      have h := hu_tr.1; rwa [neumannTraceL_eq_evalDerivH2] at h
    have htr1 : evalDerivH2 (uTilde : H2Unit) 1 (right_mem_Icc.2 zero_le_one) =
        obs1TargetFunctional o₂ (wTilde : L2Unit) := by
      have h := hu_tr.2; rwa [neumannTraceL_eq_evalDerivH2, hu_val] at h
    rw [htr0, htr1, zero_mul, sub_zero, real_inner_self_eq_norm_sq]
  have hfunc_le : |obs1TargetFunctional o₂ (wTilde : L2Unit)| ≤
      ‖kernelKaDerivXAtOneL2 o₂‖ * (1 + ‖volterraLaCLM o₂‖) * ‖(wTilde : L2Unit)‖ := by
    rw [obs1TargetFunctional_def, abs_neg]
    have hinv_le : ‖(backsteppingEquivL2 o₂).symm (wTilde : L2Unit)‖ ≤
        (1 + ‖volterraLaCLM o₂‖) * ‖(wTilde : L2Unit)‖ := by
      rw [backsteppingEquivL2_symm_apply]
      have h1 := norm_add_le (wTilde : L2Unit) (volterraLaCLM o₂ (wTilde : L2Unit))
      have h2 := (volterraLaCLM o₂).le_opNorm (wTilde : L2Unit)
      linarith
    calc |⟪kernelKaDerivXAtOneL2 o₂, (backsteppingEquivL2 o₂).symm (wTilde : L2Unit)⟫_ℝ|
        ≤ ‖kernelKaDerivXAtOneL2 o₂‖ * ‖(backsteppingEquivL2 o₂).symm (wTilde : L2Unit)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖kernelKaDerivXAtOneL2 o₂‖ * ((1 + ‖volterraLaCLM o₂‖) * ‖(wTilde : L2Unit)‖) := by gcongr
      _ = ‖kernelKaDerivXAtOneL2 o₂‖ * (1 + ‖volterraLaCLM o₂‖) * ‖(wTilde : L2Unit)‖ := by ring
  have hag := evalH1_sq_le_weighted (toH1 (uTilde : H2Unit)) (right_mem_Icc.2 zero_le_one)
    (by norm_num : (0 : ℝ) < 2)
  rw [hval1] at hag
  have hfunc_sq : (obs1TargetFunctional o₂ (wTilde : L2Unit)) ^ 2 ≤
      (1 + ‖volterraLaCLM o₂‖) ^ 2 * ‖kernelKaDerivXAtOneL2 o₂‖ ^ 2 * ‖(wTilde : L2Unit)‖ ^ 2 := by
    rw [← sq_abs (obs1TargetFunctional o₂ (wTilde : L2Unit))]
    exact (pow_le_pow_left₀ (abs_nonneg _) hfunc_le 2).trans_eq (by ring)
  have hlap_le : ⟪secondDerivL (uTilde : H2Unit), (wTilde : L2Unit)⟫_ℝ ≤
      (((1 + ‖volterraLaCLM o₂‖) ^ 2 * ‖kernelKaDerivXAtOneL2 o₂‖ ^ 2 + 2) / 2) *
        ‖(wTilde : L2Unit)‖ ^ 2 := by
    have hsq := sq_nonneg (obs1TargetFunctional o₂ (wTilde : L2Unit) -
      evalH1 (toH1 (uTilde : H2Unit)) 1 (right_mem_Icc.2 zero_le_one))
    rw [hibp]; nlinarith [sq_nonneg ‖(wTilde : L2Unit)‖]
  let v : L2Unit := β • ellipticOpInv γ hγ ((backsteppingEquivL2 o₂).symm (wTilde : L2Unit))
  have hv_norm : ‖v‖ ≤ (|β| / γ) * (1 + ‖volterraLaCLM o₂‖) * ‖(wTilde : L2Unit)‖ :=
    norm_ellipticTarget_le_of_pos hγ_pos hγ β o₂ (wTilde : L2Unit)
  have hTv_norm : ‖backsteppingEquivL2 o₂ v‖ ≤ (1 + ‖volterraKaCLM o₂‖) * ‖v‖ := by
    rw [backsteppingEquivL2_apply]
    linarith [norm_sub_le v (volterraKaCLM o₂ v), (volterraKaCLM o₂).le_opNorm v]
  have hα_inner : α * ⟪backsteppingEquivL2 o₂ v, (wTilde : L2Unit)⟫_ℝ ≤
      (|α * β| / γ) * (1 + ‖volterraLaCLM o₂‖) * (1 + ‖volterraKaCLM o₂‖) *
        ‖(wTilde : L2Unit)‖ ^ 2 := by
    calc α * ⟪backsteppingEquivL2 o₂ v, (wTilde : L2Unit)⟫_ℝ
        ≤ |α| * |⟪backsteppingEquivL2 o₂ v, (wTilde : L2Unit)⟫_ℝ| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |α| * (‖backsteppingEquivL2 o₂ v‖ * ‖(wTilde : L2Unit)‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg α)
      _ ≤ |α| * (((1 + ‖volterraKaCLM o₂‖) *
            ((|β| / γ) * (1 + ‖volterraLaCLM o₂‖) * ‖(wTilde : L2Unit)‖)) *
            ‖(wTilde : L2Unit)‖) := by gcongr; exact hTv_norm.trans (by gcongr)
      _ = (|α * β| / γ) * (1 + ‖volterraLaCLM o₂‖) * (1 + ‖volterraKaCLM o₂‖) *
            ‖(wTilde : L2Unit)‖ ^ 2 := by rw [abs_mul]; ring
  rw [obs1TargetOp_apply, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    show (α * β) * ⟪backsteppingEquivL2 o₂
        (ellipticOpInv γ hγ ((backsteppingEquivL2 o₂).symm (wTilde : L2Unit))),
        (wTilde : L2Unit)⟫_ℝ =
      α * ⟪backsteppingEquivL2 o₂ v, (wTilde : L2Unit)⟫_ℝ from by
        have h : (α * β) • backsteppingEquivL2 o₂
            (ellipticOpInv γ hγ ((backsteppingEquivL2 o₂).symm (wTilde : L2Unit))) =
            α • backsteppingEquivL2 o₂ v := by
          dsimp only [v]; rw [(backsteppingEquivL2 o₂).map_smul, smul_smul]
        simpa only [inner_smul_left, RCLike.conj_to_real] using
          congrArg (fun z : L2Unit => ⟪z, (wTilde : L2Unit)⟫_ℝ) h]
  dsimp only [obs1DecayRate]; linarith

/-- Lyapunov exponential stability for the single-measurement observer: if $\gamma > 0$ and the
operator-norm gain condition holds with positive margin $c_3 > 0$, then `obs1TargetSemigroup` has
exponential growth bound `(-c₃, 1)` and both `obs1TargetSemigroup` and `obs1ErrSemigroup` are
uniformly exponentially stable. -/
theorem obs1ErrSemigroup_isUniformlyExponentiallyStable_of_cond {ρ α β γ o₂ : ℝ}
    (hγ_pos : 0 < γ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (hcond : (|α * β| / γ) * (1 + ‖volterraLaCLM o₂‖) * (1 + ‖volterraKaCLM o₂‖) +
      ((1 + ‖volterraLaCLM o₂‖) ^ 2 * ‖kernelKaDerivXAtOneL2 o₂‖ ^ 2 + 2) / 2 < o₂ + ρ) :
    let c₃ := (o₂ + ρ) - (|α * β| / γ) * (1 + ‖volterraLaCLM o₂‖) * (1 + ‖volterraKaCLM o₂‖) -
      ((1 + ‖volterraLaCLM o₂‖) ^ 2 * ‖kernelKaDerivXAtOneL2 o₂‖ ^ 2 + 2) / 2
    0 < c₃ ∧
      (obs1TargetSemigroup ρ α β γ o₂ hγ).HasGrowthBound (-c₃) 1 ∧
      (obs1TargetSemigroup ρ α β γ o₂ hγ).IsUniformlyExponentiallyStable ∧
      (obs1ErrSemigroup ρ α β γ o₂ hγ).IsUniformlyExponentiallyStable ∧
      (∀ (ew₀ : L2Unit) {t : ℝ}, 0 ≤ t →
        ‖β • ellipticOpInv γ hγ ((obs1ErrSemigroup ρ α β γ o₂ hγ).realOperator t ew₀)‖ ≤
          (|β| / γ) * (1 + ‖volterraLaCLM o₂‖) * (1 + ‖volterraKaCLM o₂‖) *
            Real.exp (-c₃ * t) * ‖ew₀‖) := by
  intro c₃
  have hc₃ : 0 < c₃ := by dsimp only [c₃]; linarith
  let T := obs1TargetSemigroup ρ α β γ o₂ hγ
  have hb : T.HasGrowthBound (-c₃) 1 := by
    refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl
      fun t ht => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₀ => ?_
    let f : L2Unit → ℝ := fun z => ‖T.realOperator t z‖ - Real.exp (-c₃ * t) * ‖z‖
    have hf_le : ∀ z ∈ T.domain, f z ≤ 0 := fun z hz => by
      let g : ℝ → ℝ := fun s => Real.exp (2 * c₃ * s) * ‖T.realOperator s z‖ ^ 2
      have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt g (Real.exp (2 * c₃ * s) * (2 * c₃ * ‖T.realOperator s z‖ ^ 2 +
            2 * ⟪T.generator ⟨T.realOperator s z, by
              rw [T.generator_domain]; exact T.realOperator_mem_domain hz⟩,
              T.realOperator s z⟫_ℝ)) (Set.Ici 0) s := fun s hs => by
        have h_exp : HasDerivWithinAt (fun r : ℝ => Real.exp (2 * c₃ * r))
            (Real.exp (2 * c₃ * s) * (2 * c₃)) (Set.Ici 0) s :=
          (((hasDerivAt_id' s).const_mul (2 * c₃)).exp.congr_deriv (by ring)).hasDerivWithinAt
        refine (h_exp.mul (HasDerivWithinAt.norm_sq
          (T.realOperator_hasDerivWithinAt_Ici ⟨z, hz⟩ hs))).congr_deriv ?_
        rw [real_inner_comm (T.realOperator s z)]; ring
      have hg_nonpos : ∀ s ∈ Set.Ici (0 : ℝ),
          Real.exp (2 * c₃ * s) * (2 * c₃ * ‖T.realOperator s z‖ ^ 2 +
            2 * ⟪T.generator ⟨T.realOperator s z, by
              rw [T.generator_domain]; exact T.realOperator_mem_domain hz⟩,
              T.realOperator s z⟫_ℝ) ≤ 0 := fun s _ => by
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        have hmem : T.realOperator s z ∈ (obs1TargetOp ρ α β γ o₂ hγ).domain := by
          rw [← obs1TargetSemigroup_generator ρ α β γ o₂ hγ, T.generator_domain]
          exact T.realOperator_mem_domain hz
        rw [linearPMap_congr_apply_obs1 (obs1TargetSemigroup_generator ρ α β γ o₂ hγ) _ hmem]
        have hin := inner_obs1TargetOp_le hγ_pos hγ ⟨T.realOperator s z, hmem⟩
        change _ ≤ -c₃ * ‖T.realOperator s z‖ ^ 2 at hin; linarith
      have hg_cont : ContinuousOn g (Set.Ici (0 : ℝ)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (((T.realOperator_continuousOn_Ici z).norm).pow 2)
      have hg_le := (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hg_cont
        (fun s hs => (hg_deriv s (interior_subset hs)).mono interior_subset)
        (fun s hs => hg_nonpos s (interior_subset hs))) self_mem_Ici ht ht
      simp only [g, mul_zero, Real.exp_zero, one_mul, T.realOperator_zero_apply] at hg_le
      have hsq : ‖T.realOperator t z‖ ^ 2 ≤ Real.exp (-2 * c₃ * t) * ‖z‖ ^ 2 := by
        rw [show -2 * c₃ * t = -(2 * c₃ * t) by ring, Real.exp_neg, inv_mul_eq_div,
          le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hg_le
      have hrt : ‖T.realOperator t z‖ ≤ Real.exp (-c₃ * t) * ‖z‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← Real.exp_nat_mul]
        simpa only [Nat.cast_ofNat, show (2 : ℝ) * (-c₃ * t) = -2 * c₃ * t by ring] using hsq
      dsimp only [f]; linarith
    have hclosed : IsClosed {z : L2Unit | f z ≤ 0} := isClosed_le
      (((T.realOperator t).continuous.norm).sub (continuous_const.mul continuous_norm))
      continuous_const
    have hall : f w₀ ≤ 0 :=
      (T.dense_domain.closure_eq ▸ hclosed.closure_subset_iff.mpr hf_le) (Set.mem_univ w₀)
    dsimp only [f] at hall; linarith
  have hT_stab : T.IsUniformlyExponentiallyStable :=
    (TauCeti.Semigroups.StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff T).mpr
      ⟨c₃, hc₃, 1, hb⟩
  have hS_stab : (obs1ErrSemigroup ρ α β γ o₂ hγ).IsUniformlyExponentiallyStable := by
    rwa [← (TauCeti.Semigroups.StronglyContinuousSemigroup.isUniformlyExponentiallyStable_similar
      (S := obs1ErrSemigroup ρ α β γ o₂ hγ) (backsteppingEquivL2 o₂))]
  refine ⟨hc₃, hb, hT_stab, hS_stab, fun ew₀ t ht => ?_⟩
  have hS_eq : (obs1ErrSemigroup ρ α β γ o₂ hγ).realOperator t ew₀ =
      (backsteppingEquivL2 o₂).symm (T.realOperator t (backsteppingEquivL2 o₂ ew₀)) := by
    have hsim := (obs1ErrSemigroup ρ α β γ o₂ hγ).similar_realOperator_apply
      (backsteppingEquivL2 o₂) t (backsteppingEquivL2 o₂ ew₀)
    rw [ContinuousLinearEquiv.symm_apply_apply] at hsim
    change T.realOperator t (backsteppingEquivL2 o₂ ew₀) =
      backsteppingEquivL2 o₂ ((obs1ErrSemigroup ρ α β γ o₂ hγ).realOperator t ew₀) at hsim
    rw [hsim, ContinuousLinearEquiv.symm_apply_apply]
  rw [hS_eq]
  have hT_orb : ‖T.realOperator t (backsteppingEquivL2 o₂ ew₀)‖ ≤
      Real.exp (-c₃ * t) * ‖backsteppingEquivL2 o₂ ew₀‖ := by
    have hbnd := hb.bound t ht; rw [one_mul] at hbnd
    exact ((T.realOperator t).le_opNorm _).trans (mul_le_mul_of_nonneg_right hbnd (norm_nonneg _))
  have hback_ew₀ : ‖backsteppingEquivL2 o₂ ew₀‖ ≤ (1 + ‖volterraKaCLM o₂‖) * ‖ew₀‖ := by
    rw [backsteppingEquivL2_apply]
    linarith [norm_sub_le ew₀ (volterraKaCLM o₂ ew₀), (volterraKaCLM o₂).le_opNorm ew₀]
  calc ‖β • ellipticOpInv γ hγ ((backsteppingEquivL2 o₂).symm
        (T.realOperator t (backsteppingEquivL2 o₂ ew₀)))‖
      ≤ (|β| / γ) * (1 + ‖volterraLaCLM o₂‖) *
          ‖T.realOperator t (backsteppingEquivL2 o₂ ew₀)‖ :=
        norm_ellipticTarget_le_of_pos hγ_pos hγ β o₂ _
    _ ≤ (|β| / γ) * (1 + ‖volterraLaCLM o₂‖) *
          (Real.exp (-c₃ * t) * ((1 + ‖volterraKaCLM o₂‖) * ‖ew₀‖)) := by
        gcongr; exact hT_orb.trans (mul_le_mul_of_nonneg_left hback_ew₀ (Real.exp_pos _).le)
    _ = (|β| / γ) * (1 + ‖volterraLaCLM o₂‖) * (1 + ‖volterraKaCLM o₂‖) *
          Real.exp (-c₃ * t) * ‖ew₀‖ := by ring

/-- Literal printed `erfi`/`erf` single-measurement observer stability criterion: if
$\gamma > 0$, $o_2 > 0$, and
$$o_2 + \rho > \left(\frac{|\alpha \beta|}{\gamma} + \frac{\|k^a_x(1, \cdot)\|^2}{2}\right)
  \left(1 + \sqrt{\frac{o_2 \pi}{2}} \mathrm{erfi}\!\left(\sqrt{\frac{o_2}{2}}\right)^{1/2}
    \mathrm{erf}\!\left(\sqrt{\frac{o_2}{2}}\right)^{1/2}\right)^2 + 1,$$
then both `obs1TargetSemigroup` and `obs1ErrSemigroup` are uniformly exponentially stable. -/
theorem obs1ErrSemigroup_isUniformlyExponentiallyStable_of_erfi_norm_cond {ρ α β γ o₂ : ℝ}
    (hγ_pos : 0 < γ) (ho₂_pos : 0 < o₂) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (herfi : (|α * β| / γ + ‖kernelKaDerivXAtOneL2 o₂‖ ^ 2 / 2) *
        (1 + √(o₂ * Real.pi / 2) *
          (Real.erfi √(o₂ / 2) * TauCeti.Real.erf √(o₂ / 2)) ^ ((1 : ℝ) / 2)) ^ 2 +
        1 < o₂ + ρ) :
    (obs1TargetSemigroup ρ α β γ o₂ hγ).IsUniformlyExponentiallyStable ∧
      (obs1ErrSemigroup ρ α β γ o₂ hγ).IsUniformlyExponentiallyStable := by
  let B₈ : ℝ := √(o₂ * Real.pi / 8) *
    (Real.erfi √(o₂ / 2) * TauCeti.Real.erf √(o₂ / 2)) ^ ((1 : ℝ) / 2)
  let B₂ : ℝ := √(o₂ * Real.pi / 2) *
    (Real.erfi √(o₂ / 2) * TauCeti.Real.erf √(o₂ / 2)) ^ ((1 : ℝ) / 2)
  have hB_le : B₈ ≤ B₂ := by
    have he1 := Real.erfi_nonneg (Real.sqrt_nonneg (o₂ / 2))
    have he2 := TauCeti.Real.erf_nonneg (Real.sqrt_nonneg (o₂ / 2))
    have hsq : √(o₂ * Real.pi / 8) ≤ √(o₂ * Real.pi / 2) :=
      Real.sqrt_le_sqrt (by nlinarith [mul_nonneg ho₂_pos.le Real.pi_pos.le])
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have hk_le : 1 + ‖volterraKaCLM o₂‖ ≤ 1 + B₂ :=
    (add_le_add le_rfl (norm_volterraKaCLM_le ho₂_pos)).trans (add_le_add le_rfl hB_le)
  have hl_le : 1 + ‖volterraLaCLM o₂‖ ≤ 1 + B₂ :=
    (add_le_add le_rfl (norm_volterraLaCLM_le ho₂_pos)).trans (add_le_add le_rfl hB_le)
  have hB₂_nn : 0 ≤ 1 + B₂ := by linarith [norm_nonneg (volterraKaCLM o₂)]
  have hprod_le : (1 + ‖volterraLaCLM o₂‖) * (1 + ‖volterraKaCLM o₂‖) ≤ (1 + B₂) ^ 2 := by
    rw [sq]; exact mul_le_mul hl_le hk_le (by positivity) hB₂_nn
  have hl_sq : (1 + ‖volterraLaCLM o₂‖) ^ 2 ≤ (1 + B₂) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hl_le 2
  have hcond : (|α * β| / γ) * (1 + ‖volterraLaCLM o₂‖) * (1 + ‖volterraKaCLM o₂‖) +
      ((1 + ‖volterraLaCLM o₂‖) ^ 2 * ‖kernelKaDerivXAtOneL2 o₂‖ ^ 2 + 2) / 2 < o₂ + ρ := by
    have h1 : (|α * β| / γ) * (1 + ‖volterraLaCLM o₂‖) * (1 + ‖volterraKaCLM o₂‖) ≤
        (|α * β| / γ) * (1 + B₂) ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
    have h2 : ((1 + ‖volterraLaCLM o₂‖) ^ 2 * ‖kernelKaDerivXAtOneL2 o₂‖ ^ 2) / 2 ≤
        (‖kernelKaDerivXAtOneL2 o₂‖ ^ 2 / 2) * (1 + B₂) ^ 2 := by
      calc ((1 + ‖volterraLaCLM o₂‖) ^ 2 * ‖kernelKaDerivXAtOneL2 o₂‖ ^ 2) / 2
          ≤ ((1 + B₂) ^ 2 * ‖kernelKaDerivXAtOneL2 o₂‖ ^ 2) / 2 := by gcongr
        _ = (‖kernelKaDerivXAtOneL2 o₂‖ ^ 2 / 2) * (1 + B₂) ^ 2 := by ring
    have herfi' : (|α * β| / γ) * (1 + B₂) ^ 2 +
        (‖kernelKaDerivXAtOneL2 o₂‖ ^ 2 / 2) * (1 + B₂) ^ 2 + 1 < o₂ + ρ := by
      dsimp only [B₂]; linarith [herfi]
    linarith
  obtain ⟨-, -, hT, hS, -⟩ :=
    obs1ErrSemigroup_isUniformlyExponentiallyStable_of_cond hγ_pos hγ hcond
  exact ⟨hT, hS⟩

/-- Explicit `erfi`/`erf` single-measurement observer stability criterion with $\|k^a_x(1, \cdot)\|$
bounded by $M_x$: if $\gamma > 0$, $o_2 > 0$, and
$$o_2 + \rho > \left(\frac{|\alpha \beta|}{\gamma} + \frac{M_x^2}{2}\right)
  \left(1 + \sqrt{\frac{o_2 \pi}{2}} \mathrm{erfi}\!\left(\sqrt{\frac{o_2}{2}}\right)^{1/2}
    \mathrm{erf}\!\left(\sqrt{\frac{o_2}{2}}\right)^{1/2}\right)^2 + 1$$
where $M_x = \frac{o_2}{2}\left(1 + \frac{o_2}{2}\right) e^{o_2 / 4}
\left(\sqrt{\frac{\pi}{2 o_2}} \mathrm{erf}\!\left(\sqrt{\frac{o_2}{2}}\right)\right)^{1/2}$,
then both `obs1TargetSemigroup` and `obs1ErrSemigroup` are uniformly exponentially stable. -/
theorem obs1ErrSemigroup_isUniformlyExponentiallyStable_of_erfi_cond {ρ α β γ o₂ : ℝ}
    (hγ_pos : 0 < γ) (ho₂_pos : 0 < o₂) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (herfi : (|α * β| / γ +
        ((o₂ / 2) * (1 + o₂ / 2) * Real.exp (o₂ / 4) *
          (√(Real.pi / (2 * o₂)) * TauCeti.Real.erf √(o₂ / 2)) ^ ((1 : ℝ) / 2)) ^ 2 / 2) *
        (1 + √(o₂ * Real.pi / 2) *
          (Real.erfi √(o₂ / 2) * TauCeti.Real.erf √(o₂ / 2)) ^ ((1 : ℝ) / 2)) ^ 2 +
        1 < o₂ + ρ) :
    (obs1TargetSemigroup ρ α β γ o₂ hγ).IsUniformlyExponentiallyStable ∧
      (obs1ErrSemigroup ρ α β γ o₂ hγ).IsUniformlyExponentiallyStable := by
  have hkx_sq : ‖kernelKaDerivXAtOneL2 o₂‖ ^ 2 ≤
      ((o₂ / 2) * (1 + o₂ / 2) * Real.exp (o₂ / 4) *
        (√(Real.pi / (2 * o₂)) * TauCeti.Real.erf √(o₂ / 2)) ^ ((1 : ℝ) / 2)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_kernelKaDerivXAtOneL2_le ho₂_pos) 2
  have herfi' : (|α * β| / γ + ‖kernelKaDerivXAtOneL2 o₂‖ ^ 2 / 2) *
      (1 + √(o₂ * Real.pi / 2) *
        (Real.erfi √(o₂ / 2) * TauCeti.Real.erf √(o₂ / 2)) ^ ((1 : ℝ) / 2)) ^ 2 +
      1 < o₂ + ρ := by
    have hle : (|α * β| / γ + ‖kernelKaDerivXAtOneL2 o₂‖ ^ 2 / 2) *
        (1 + √(o₂ * Real.pi / 2) *
          (Real.erfi √(o₂ / 2) * TauCeti.Real.erf √(o₂ / 2)) ^ ((1 : ℝ) / 2)) ^ 2 + 1 ≤
        (|α * β| / γ +
          ((o₂ / 2) * (1 + o₂ / 2) * Real.exp (o₂ / 4) *
            (√(Real.pi / (2 * o₂)) * TauCeti.Real.erf √(o₂ / 2)) ^ ((1 : ℝ) / 2)) ^ 2 / 2) *
          (1 + √(o₂ * Real.pi / 2) *
            (Real.erfi √(o₂ / 2) * TauCeti.Real.erf √(o₂ / 2)) ^ ((1 : ℝ) / 2)) ^ 2 +
          1 := by gcongr
    exact hle.trans_lt herfi
  exact obs1ErrSemigroup_isUniformlyExponentiallyStable_of_erfi_norm_cond
    hγ_pos ho₂_pos hγ herfi'

/-! ### 3. Counterexample for `γ < 0`, §3.3 simulation witness, and Corollary \eqref{c3w(1)}
discrepancy -/

private lemma norm_liftProfileL2_true_le : ‖liftProfileL2 true‖ ≤ 1 := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    ← Lp.integral_norm_sq_eq_norm_sq (liftProfileL2 true)]
  change ∫ x in Set.Ioo (0 : ℝ) 1, ‖(liftProfileL2 true : ℝ → ℝ) x‖ ^ 2 ≤ 1
  rw [setIntegral_Ioo_eq_interval_obs1 zero_le_one]
  have hcongr : ∫ x in (0 : ℝ)..1, ‖(liftProfileL2 true : ℝ → ℝ) x‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, ((1 / 2 : ℝ) * x ^ 2) ^ 2 := by
    refine intervalIntegral.integral_congr_ae (ae_imp_Ioo_obs1 ?_)
    filter_upwards [liftProfileL2_coeFn_ae true] with x hx
    have hlp : liftProfile true x = (1 / 2 : ℝ) * x ^ 2 := rfl
    rw [hx, hlp, Real.norm_eq_abs, sq_abs]
  rw [hcongr]
  have hmono : ∫ x in (0 : ℝ)..1, ((1 / 2 : ℝ) * x ^ 2) ^ 2 ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
    intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun x : ℝ => ((1 / 2 : ℝ) * x ^ 2) ^ 2).intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) fun x hx => by
        have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
        nlinarith [sq_nonneg x]
  simpa using hmono

private lemma evalH1_toH1_cosineModeH2_zero :
    evalH1 (toH1 (cosineModeH2 0 : H2Unit)) 1 (right_mem_Icc.2 zero_le_one) = 1 := by
  have hrep : repH1 (toH1 (cosineModeH2 0 : H2Unit)) =
      ⟨fun _ : Set.Icc (0 : ℝ) 1 => (1 : ℝ), continuous_const⟩ := by
    rw [repH1_def, TauCeti.W1p.intervalRepresentativeL_eq_iff, ← valH1_def, valH1_toH1,
      value_cosineModeH2]
    filter_upwards [cosineBasisFun_coeFn_ae 0] with t ht; rw [ht, cosineMode_zero]; rfl
  rw [evalH1_def, hrep]; rfl

private def obs1Reflect0 : L2Unit →L[ℝ] L2Unit :=
  (2 : ℝ) • ((innerSL ℝ (cosineBasisFun 0)).smulRight (cosineBasisFun 0)) -
    ContinuousLinearMap.id ℝ L2Unit

private lemma obs1Reflect0_apply (w : L2Unit) :
    obs1Reflect0 w = (2 * cosineCoeff w 0) • cosineBasisFun 0 - w := by
  dsimp only [obs1Reflect0]
  rw [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_smul, cosineCoeff_def]; rfl

private lemma norm_obs1Reflect0_le (w : L2Unit) : ‖obs1Reflect0 w‖ ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_tsum_cosineCoeff,
    norm_sq_eq_tsum_cosineCoeff]
  refine le_of_eq (tsum_congr fun n => ?_)
  rw [obs1Reflect0_apply, cosineCoeff_sub, cosineCoeff_smul, cosineCoeff_cosineBasisFun]
  by_cases hn : n = 0
  · subst hn; simp only [↓reduceIte, mul_one]; ring
  · simp only [hn, ↓reduceIte, mul_zero, zero_sub, neg_sq]

private lemma obs1Reflect0_adj (u v : L2Unit) :
    ⟪obs1Reflect0 u, v⟫_ℝ = ⟪u, obs1Reflect0 v⟫_ℝ := by
  simp only [obs1Reflect0_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, ← cosineCoeff_def,
    real_inner_comm (cosineBasisFun 0)]; ring

private lemma obs1_negGamma_ne : ∀ n : ℕ, (-1 : ℝ) ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num at h
  · have hpi := Real.pi_gt_three
    have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    nlinarith [show (3 : ℝ) < (n : ℝ) * Real.pi by nlinarith]

private lemma obs1_negGamma_inner_nonneg
    (w : (obs1ErrSemigroup 2 1 (-10) (-1) (1 / 100) obs1_negGamma_ne).domain) :
    0 ≤ ⟪(obs1ErrSemigroup 2 1 (-10) (-1) (1 / 100) obs1_negGamma_ne).generator ⟨(w : L2Unit), by
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
      exact w.property⟩, obs1Reflect0 (w : L2Unit)⟫_ℝ := by
  let S := obs1ErrSemigroup 2 1 (-10) (-1) (1 / 100) obs1_negGamma_ne
  let κ : ℝ := kernelKa (1 / 100) 1 1
  have hκ_le : |κ| ≤ 1 / 100 := by dsimp only [κ]; rw [kernelKa_bc_diag]; norm_num
  have hw_dom : (w : L2Unit) ∈ (obs1ErrOp 2 1 (-10) (-1) (1 / 100) obs1_negGamma_ne).domain := by
    rw [← obs1ErrSemigroup_generator 2 1 (-10) (-1) (1 / 100) obs1_negGamma_ne, S.generator_domain]
    exact w.property
  have hw_rob : (w : L2Unit) ∈ robinDomain κ := by
    rw [← obs1ErrOp_domain 2 1 (-10) (-1) (1 / 100) obs1_negGamma_ne]; exact hw_dom
  change 0 ≤ ⟪S.generator ⟨(w : L2Unit), by rw [S.generator_domain]; exact w.property⟩,
    obs1Reflect0 (w : L2Unit)⟫_ℝ
  rw [linearPMap_congr_apply_obs1
      (obs1ErrSemigroup_generator 2 1 (-10) (-1) (1 / 100) obs1_negGamma_ne) _ hw_dom,
    obs1ErrOp_apply]
  let u : H2Unit := ((robinH2Equiv κ).symm ⟨(w : L2Unit), hw_rob⟩ : H2Unit)
  have hu_tr :=
    (mem_robinH2Submodule_iff κ u).mp ((robinH2Equiv κ).symm ⟨(w : L2Unit), hw_rob⟩).property
  have hval1 : valH1 (toH1 u) = (w : L2Unit) :=
    (valH1_toH1 u).trans (value_coe_robinH2Equiv_symm κ ⟨(w : L2Unit), hw_rob⟩)
  have htr0 : evalDerivH2 u 0 (left_mem_Icc.2 zero_le_one) = 0 := by
    have h := hu_tr.1; rwa [neumannTraceL_eq_evalDerivH2] at h
  have htr1 : evalDerivH2 u 1 (right_mem_Icc.2 zero_le_one) =
      κ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) := by
    have h := hu_tr.2; rwa [neumannTraceL_eq_evalDerivH2] at h
  have hlap_1 : ⟪secondDerivL u, cosineBasisFun 0⟫_ℝ =
      κ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) := by
    rw [inner_secondDerivL_cosineBasisFun, neumannTraceL_eq_evalDerivH2, htr0, htr1]; simp
  have hlap_w : ⟪secondDerivL u, (w : L2Unit)⟫_ℝ =
      κ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) ^ 2 - ‖derivH1 (toH1 u)‖ ^ 2 := by
    rw [← hval1, inner_secondDerivL_valH1 u (toH1 u), htr0, htr1, zero_mul, sub_zero,
      real_inner_self_eq_norm_sq]; ring
  have hlap_R : ⟪secondDerivL u, obs1Reflect0 (w : L2Unit)⟫_ℝ =
      2 * cosineCoeff (w : L2Unit) 0 * κ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) -
      κ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) ^ 2 + ‖derivH1 (toH1 u)‖ ^ 2 := by
    rw [obs1Reflect0_apply, inner_sub_right, inner_smul_right, hlap_1, hlap_w]; ring
  have hbdry_bound : |2 * cosineCoeff (w : L2Unit) 0 * κ *
      evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) -
      κ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) ^ 2| ≤
      ‖(w : L2Unit)‖ ^ 2 + ‖derivH1 (toH1 u)‖ ^ 2 := by
    set e1 := evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one)
    have hc0 : |cosineCoeff (w : L2Unit) 0| ≤ ‖(w : L2Unit)‖ := by
      rw [cosineCoeff_def]
      simpa [orthonormal_cosineBasisFun.norm_eq_one 0] using
        abs_real_inner_le_norm (cosineBasisFun 0) (w : L2Unit)
    have hag2 : e1 ^ 2 ≤ 2 * (‖(w : L2Unit)‖ ^ 2 + ‖derivH1 (toH1 u)‖ ^ 2) := by
      have h := evalH1_sq_le_two_mul (toH1 u) (right_mem_Icc.2 zero_le_one); rwa [hval1] at h
    have hterm1 : |2 * cosineCoeff (w : L2Unit) 0 * κ * e1| ≤
        (1 / 100) * (‖(w : L2Unit)‖ ^ 2 + e1 ^ 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
      have h1 : |cosineCoeff (w : L2Unit) 0| * |e1| ≤ (1 / 2) * (‖(w : L2Unit)‖ ^ 2 + e1 ^ 2) := by
        nlinarith [sq_nonneg (|cosineCoeff (w : L2Unit) 0| - |e1|),
          pow_le_pow_left₀ (abs_nonneg _) hc0 2, sq_abs e1]
      calc 2 * |cosineCoeff (w : L2Unit) 0| * |κ| * |e1|
          = 2 * |κ| * (|cosineCoeff (w : L2Unit) 0| * |e1|) := by ring
        _ ≤ 2 * (1 / 100) * ((1 / 2) * (‖(w : L2Unit)‖ ^ 2 + e1 ^ 2)) := by gcongr
        _ = (1 / 100) * (‖(w : L2Unit)‖ ^ 2 + e1 ^ 2) := by ring
    have hterm2 : |κ * e1 ^ 2| ≤ (1 / 100) * e1 ^ 2 := by
      rw [abs_mul, abs_pow, sq_abs]; exact mul_le_mul_of_nonneg_right hκ_le (sq_nonneg _)
    calc |2 * cosineCoeff (w : L2Unit) 0 * κ * e1 - κ * e1 ^ 2|
        ≤ |2 * cosineCoeff (w : L2Unit) 0 * κ * e1| + |κ * e1 ^ 2| := abs_sub _ _
      _ ≤ (1 / 100) * (‖(w : L2Unit)‖ ^ 2 + e1 ^ 2) + (1 / 100) * e1 ^ 2 :=
          add_le_add hterm1 hterm2
      _ ≤ (1 / 100) * (‖(w : L2Unit)‖ ^ 2 + 2 * (‖(w : L2Unit)‖ ^ 2 + ‖derivH1 (toH1 u)‖ ^ 2)) +
            (1 / 100) * (2 * (‖(w : L2Unit)‖ ^ 2 + ‖derivH1 (toH1 u)‖ ^ 2)) := by gcongr
      _ ≤ ‖(w : L2Unit)‖ ^ 2 + ‖derivH1 (toH1 u)‖ ^ 2 := by
          nlinarith [sq_nonneg ‖(w : L2Unit)‖, sq_nonneg ‖derivH1 (toH1 u)‖]
  have hlap_ge : -(‖(w : L2Unit)‖ ^ 2) ≤ ⟪secondDerivL u, obs1Reflect0 (w : L2Unit)⟫_ℝ := by
    linarith [neg_abs_le (2 * cosineCoeff (w : L2Unit) 0 * κ *
      evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) -
      κ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) ^ 2)]
  let Bw := -(2 : ℝ) • (w : L2Unit) +
    ((1 : ℝ) * (-10 : ℝ)) • ellipticOpInv (-1) obs1_negGamma_ne (w : L2Unit)
  have hpert_ge : 2 * ‖(w : L2Unit)‖ ^ 2 ≤ ⟪Bw, obs1Reflect0 (w : L2Unit)⟫_ℝ := by
    have hcoeff : ∀ n : ℕ, cosineCoeff Bw n =
        (-2 + (-10 : ℝ) / (-1 + ((n : ℝ) * Real.pi) ^ 2)) * cosineCoeff (w : L2Unit) n :=
      fun n => by
        dsimp only [Bw]
        rw [cosineCoeff_add, cosineCoeff_smul, cosineCoeff_smul, ellipticOpInv_cosineCoeff,
          div_eq_mul_inv (-10 : ℝ)]; ring
    have hmode : ∀ n : ℕ,
        ⟪Bw, cosineBasis n⟫_ℝ * ⟪cosineBasis n, obs1Reflect0 (w : L2Unit)⟫_ℝ =
        (if n = 0 then (1 : ℝ) else (-1 : ℝ)) *
          (-2 + (-10 : ℝ) / (-1 + ((n : ℝ) * Real.pi) ^ 2)) *
          (cosineCoeff (w : L2Unit) n) ^ 2 := fun n => by
      rw [cosineBasis_apply, real_inner_comm (cosineBasisFun n) Bw, ← cosineCoeff_def,
        ← cosineCoeff_def, obs1Reflect0_apply, cosineCoeff_sub, cosineCoeff_smul,
        cosineCoeff_cosineBasisFun, hcoeff n]
      by_cases hn : n = 0
      · subst hn; simp only [↓reduceIte, mul_one]; ring
      · simp only [hn, ↓reduceIte, mul_zero, zero_sub]; ring
    have hterm : ∀ n : ℕ, 2 * (cosineCoeff (w : L2Unit) n) ^ 2 ≤
        ⟪Bw, cosineBasis n⟫_ℝ * ⟪cosineBasis n, obs1Reflect0 (w : L2Unit)⟫_ℝ := fun n => by
      rw [hmode n]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · simp only [Nat.ne_of_gt hn, ↓reduceIte]
        have hpi := Real.pi_gt_three
        have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        have h3 : (3 : ℝ) < (n : ℝ) * Real.pi := by nlinarith
        have hdiv : (-10 : ℝ) / (-1 + ((n : ℝ) * Real.pi) ^ 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by norm_num) (by nlinarith)
        linarith
    calc 2 * ‖(w : L2Unit)‖ ^ 2
        = ∑' n : ℕ, 2 * (cosineCoeff (w : L2Unit) n) ^ 2 := by
            rw [norm_sq_eq_tsum_cosineCoeff, tsum_mul_left]
      _ ≤ ∑' n : ℕ, ⟪Bw, cosineBasis n⟫_ℝ * ⟪cosineBasis n, obs1Reflect0 (w : L2Unit)⟫_ℝ :=
            Summable.tsum_le_tsum hterm
              ((memℓp_two_summable (cosineCoeff_memℓp (w : L2Unit))).mul_left 2)
              (cosineBasis.summable_inner_mul_inner Bw (obs1Reflect0 (w : L2Unit)))
      _ = ⟪Bw, obs1Reflect0 (w : L2Unit)⟫_ℝ :=
            (cosineBasis.hasSum_inner_mul_inner Bw (obs1Reflect0 (w : L2Unit))).tsum_eq
  change 0 ≤ ⟪secondDerivL u - (2 : ℝ) • (w : L2Unit) +
    ((1 : ℝ) * (-10 : ℝ)) • ellipticOpInv (-1) obs1_negGamma_ne (w : L2Unit),
    obs1Reflect0 (w : L2Unit)⟫_ℝ
  rw [show secondDerivL u - (2 : ℝ) • (w : L2Unit) +
      ((1 : ℝ) * (-10 : ℝ)) • ellipticOpInv (-1) obs1_negGamma_ne (w : L2Unit) =
      secondDerivL u + Bw from by dsimp only [Bw]; rw [neg_smul]; abel, inner_add_left]
  nlinarith [sq_nonneg ‖(w : L2Unit)‖]

private lemma obs1_negGamma_mx_le :
    ((1 / 100 : ℝ) / 2) * (1 + (1 / 100 : ℝ) / 2) * Real.exp ((1 / 100 : ℝ) / 4) *
      (√(Real.pi / (2 * (1 / 100 : ℝ))) * TauCeti.Real.erf √((1 / 100 : ℝ) / 2)) ^
        ((1 : ℝ) / 2) ≤ 1 := by
  have hexp : Real.exp ((1 / 100 : ℝ) / 4) ≤ 2 := by
    linarith [exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ (1 / 100 : ℝ) / 4) (by norm_num)]
  have hsqrt_le : √(Real.pi / (2 * (1 / 100 : ℝ))) *
      TauCeti.Real.erf √((1 / 100 : ℝ) / 2) ≤ 1 := by
    calc √(Real.pi / (2 * (1 / 100 : ℝ))) * TauCeti.Real.erf √((1 / 100 : ℝ) / 2)
        ≤ √(Real.pi / (2 * (1 / 100 : ℝ))) * (2 / √Real.pi * √((1 / 100 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (erf_le_two_div_sqrt_pi_mul (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _)
      _ = 2 * ((√Real.pi / √Real.pi) *
            (√(1 / (2 * (1 / 100 : ℝ))) * √((1 / 100 : ℝ) / 2))) := by
          rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
      _ = 2 * (1 * (1 / 2)) := by
          rw [div_self (Real.sqrt_pos.mpr Real.pi_pos).ne', ← Real.sqrt_mul (by norm_num),
            show 1 / (2 * (1 / 100 : ℝ)) * ((1 / 100 : ℝ) / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
      _ = 1 := by norm_num
  have hrpow_le : (√(Real.pi / (2 * (1 / 100 : ℝ))) *
      TauCeti.Real.erf √((1 / 100 : ℝ) / 2)) ^ ((1 : ℝ) / 2) ≤ 1 := by
    rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_le_sqrt hsqrt_le).trans_eq Real.sqrt_one
  exact (mul_le_of_le_one_right (by positivity) hrpow_le).trans (by nlinarith)

private lemma obs1_negGamma_cond :
    (|(1 : ℝ) * (-10 : ℝ)| / (-1 : ℝ)) * (1 + ‖volterraLaCLM (1 / 100)‖) *
      (1 + ‖volterraKaCLM (1 / 100)‖) +
      ((1 + ‖volterraLaCLM (1 / 100)‖) ^ 2 * ‖kernelKaDerivXAtOneL2 (1 / 100)‖ ^ 2 + 2) / 2 <
      (1 / 100 : ℝ) + 2 := by
  have hkx_le : ‖kernelKaDerivXAtOneL2 (1 / 100)‖ ≤ 1 :=
    (norm_kernelKaDerivXAtOneL2_le (by norm_num : (0 : ℝ) < 1 / 100)).trans obs1_negGamma_mx_le
  have hl_le : ‖volterraLaCLM (1 / 100)‖ ≤ 1 / 100 := by
    have h := norm_volterraLaCLM_le (by norm_num : (0 : ℝ) < 1 / 100)
    have hb := kernelNormBound_le_half_mul_exp (by norm_num : (0 : ℝ) < 1 / 100)
    have he := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ (1 / 100 : ℝ) / 4) (by norm_num)
    linarith
  have h1 : (|(1 : ℝ) * (-10 : ℝ)| / (-1 : ℝ)) * (1 + ‖volterraLaCLM (1 / 100)‖) *
      (1 + ‖volterraKaCLM (1 / 100)‖) ≤ -10 := by
    rw [show |(1 : ℝ) * (-10 : ℝ)| / (-1 : ℝ) = -10 by norm_num]
    nlinarith [norm_nonneg (volterraLaCLM (1 / 100)), norm_nonneg (volterraKaCLM (1 / 100))]
  have h2 : ((1 + ‖volterraLaCLM (1 / 100)‖) ^ 2 * ‖kernelKaDerivXAtOneL2 (1 / 100)‖ ^ 2 + 2) /
      2 ≤ ((1 + 1 / 100 : ℝ) ^ 2 * 1 ^ 2 + 2) / 2 := by
    have hsq1 : (1 + ‖volterraLaCLM (1 / 100)‖) ^ 2 ≤ (1 + 1 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hsq2 : ‖kernelKaDerivXAtOneL2 (1 / 100)‖ ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hkx_le 2
    gcongr
  linarith

private lemma obs1_negGamma_erfi_cond :
    (|(1 : ℝ) * (-10 : ℝ)| / (-1 : ℝ) +
      (((1 / 100 : ℝ) / 2) * (1 + (1 / 100 : ℝ) / 2) * Real.exp ((1 / 100 : ℝ) / 4) *
        (√(Real.pi / (2 * (1 / 100 : ℝ))) * TauCeti.Real.erf √((1 / 100 : ℝ) / 2)) ^
          ((1 : ℝ) / 2)) ^ 2 / 2) *
      (1 + √((1 / 100 : ℝ) * Real.pi / 2) *
        (Real.erfi √((1 / 100 : ℝ) / 2) * TauCeti.Real.erf √((1 / 100 : ℝ) / 2)) ^
          ((1 : ℝ) / 2)) ^ 2 +
      1 < (1 / 100 : ℝ) + 2 := by
  have hsq_le : (((1 / 100 : ℝ) / 2) * (1 + (1 / 100 : ℝ) / 2) * Real.exp ((1 / 100 : ℝ) / 4) *
      (√(Real.pi / (2 * (1 / 100 : ℝ))) * TauCeti.Real.erf √((1 / 100 : ℝ) / 2)) ^
        ((1 : ℝ) / 2)) ^ 2 ≤ 1 := by
    have hnn : 0 ≤ ((1 / 100 : ℝ) / 2) * (1 + (1 / 100 : ℝ) / 2) * Real.exp ((1 / 100 : ℝ) / 4) *
        (√(Real.pi / (2 * (1 / 100 : ℝ))) * TauCeti.Real.erf √((1 / 100 : ℝ) / 2)) ^
          ((1 : ℝ) / 2) := by
      have herf0 := TauCeti.Real.erf_nonneg (Real.sqrt_nonneg ((1 / 100 : ℝ) / 2))
      positivity
    exact (pow_le_pow_left₀ hnn obs1_negGamma_mx_le 2).trans_eq (by norm_num)
  have hcoef : |(1 : ℝ) * (-10 : ℝ)| / (-1 : ℝ) +
      (((1 / 100 : ℝ) / 2) * (1 + (1 / 100 : ℝ) / 2) * Real.exp ((1 / 100 : ℝ) / 4) *
        (√(Real.pi / (2 * (1 / 100 : ℝ))) * TauCeti.Real.erf √((1 / 100 : ℝ) / 2)) ^
          ((1 : ℝ) / 2)) ^ 2 / 2 ≤ 0 := by
    rw [show |(1 : ℝ) * (-10 : ℝ)| / (-1 : ℝ) = -10 by norm_num]; linarith
  have hnonpos : (|(1 : ℝ) * (-10 : ℝ)| / (-1 : ℝ) +
      (((1 / 100 : ℝ) / 2) * (1 + (1 / 100 : ℝ) / 2) * Real.exp ((1 / 100 : ℝ) / 4) *
        (√(Real.pi / (2 * (1 / 100 : ℝ))) * TauCeti.Real.erf √((1 / 100 : ℝ) / 2)) ^
          ((1 : ℝ) / 2)) ^ 2 / 2) *
      (1 + √((1 / 100 : ℝ) * Real.pi / 2) *
        (Real.erfi √((1 / 100 : ℝ) / 2) * TauCeti.Real.erf √((1 / 100 : ℝ) / 2)) ^
          ((1 : ℝ) / 2)) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoef (sq_nonneg _)
  linarith

/-- Counterexample showing that the single-measurement operator-norm and `erfi`/`erf` gain
inequalities fail without `0 < γ`: for `ρ = 2`, `α = 1`, `β = -10`, `γ = -1`, `o₂ = 1 / 100`,
both `\eqref{1c_3-w(1)}` and `\eqref{c3w(1)}` hold because `γ < 0` flips the sign of
`|α * β| / γ`, yet neither `obs1TargetSemigroup` nor `obs1ErrSemigroup` is uniformly exponentially
stable. -/
theorem obs1_counterexample_neg_gamma :
    ∃ (ρ α β γ o₂ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2),
      0 < o₂ ∧ α ≠ 0 ∧ β ≠ 0 ∧
        (|α * β| / γ) * (1 + ‖volterraLaCLM o₂‖) * (1 + ‖volterraKaCLM o₂‖) +
          ((1 + ‖volterraLaCLM o₂‖) ^ 2 * ‖kernelKaDerivXAtOneL2 o₂‖ ^ 2 + 2) / 2 < o₂ + ρ ∧
        (|α * β| / γ +
          ((o₂ / 2) * (1 + o₂ / 2) * Real.exp (o₂ / 4) *
            (√(Real.pi / (2 * o₂)) * TauCeti.Real.erf √(o₂ / 2)) ^ ((1 : ℝ) / 2)) ^ 2 / 2) *
          (1 + √(o₂ * Real.pi / 2) *
            (Real.erfi √(o₂ / 2) * TauCeti.Real.erf √(o₂ / 2)) ^ ((1 : ℝ) / 2)) ^ 2 +
          1 < o₂ + ρ ∧
        ¬ (obs1TargetSemigroup ρ α β γ o₂ hγ).IsUniformlyExponentiallyStable ∧
        ¬ (obs1ErrSemigroup ρ α β γ o₂ hγ).IsUniformlyExponentiallyStable := by
  let S := obs1ErrSemigroup 2 1 (-10) (-1) (1 / 100) obs1_negGamma_ne
  have hnot_S : ¬ S.IsUniformlyExponentiallyStable := by
    intro hstab
    let κ : ℝ := kernelKa (1 / 100) 1 1
    have hκ_eq : κ = -1 / 200 := by dsimp only [κ]; rw [kernelKa_bc_diag]; norm_num
    let u₀ : H2Unit := (cosineModeH2 0 : H2Unit) + (-2 / 401 : ℝ) • liftProfileH2 true
    let w₀ : L2Unit := TauCeti.Wkp.value 2 u₀
    have hw₀_eq : w₀ = cosineBasisFun 0 + (-2 / 401 : ℝ) • liftProfileL2 true := by
      have hval_lift : TauCeti.Wkp.value 2 (liftProfileH2 true) = liftProfileL2 true := by
        apply Lp.ext
        have hrep := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
          (toH1 (liftProfileH2 true))
        rw [← valH1_def, valH1_toH1] at hrep
        refine Filter.EventuallyEq.trans ?_ (liftProfileL2_coeFn_ae true).symm
        filter_upwards [hrep, ae_restrict_mem measurableSet_Ioo] with t ht htI
        rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htI)]
        exact evalH1_toH1_liftProfileH2 true (Ioo_subset_Icc_self htI)
      dsimp only [w₀, u₀]
      rw [← TauCeti.Wkp.valueL_apply 2, map_add, map_smul, TauCeti.Wkp.valueL_apply 2,
        TauCeti.Wkp.valueL_apply 2, value_cosineModeH2, hval_lift]
    have hu₀_tr : neumannTraceL u₀ = (0, -2 / 401) := by
      have h0 := (mem_neumannH2Submodule_iff _).mp (cosineModeH2 0).property
      dsimp only [u₀]; rw [map_add, map_smul, h0, neumannTraceL_liftProfileH2 true]; ext <;> simp
    have hu₀_eval1 : evalH1 (toH1 u₀) 1 (right_mem_Icc.2 zero_le_one) = 400 / 401 := by
      have hlp : liftProfile true 1 = 1 / 2 := by
        change (1 / 2 : ℝ) * 1 ^ 2 = 1 / 2; norm_num
      dsimp only [u₀]
      rw [toH1_map_add, toH1_map_smul, evalH1_add, evalH1_smul, evalH1_toH1_cosineModeH2_zero,
        evalH1_toH1_liftProfileH2 true (right_mem_Icc.2 zero_le_one), hlp]
      norm_num
    have hw₀_dom : w₀ ∈ S.domain := by
      rw [← S.generator_domain, obs1ErrSemigroup_generator, obs1ErrOp_domain]
      exact (mem_robinDomain_iff_exists κ w₀).mpr ⟨u₀, by rw [hu₀_tr],
        by rw [hu₀_tr, hu₀_eval1, hκ_eq]; norm_num, rfl⟩
    have hdiff_norm : ‖w₀ - cosineBasisFun 0‖ ≤ 2 / 401 := by
      rw [show w₀ - cosineBasisFun 0 = (-2 / 401 : ℝ) • liftProfileL2 true by rw [hw₀_eq]; abel,
        norm_smul, Real.norm_eq_abs, show |(-2 / 401 : ℝ)| = 2 / 401 by norm_num]
      exact mul_le_of_le_one_right (by norm_num) norm_liftProfileL2_true_le
    have hw₀_norm : ‖w₀‖ ≤ 2 := by
      have h1 := norm_add_le (cosineBasisFun 0) (w₀ - cosineBasisFun 0)
      rw [add_sub_cancel, orthonormal_cosineBasisFun.norm_eq_one 0] at h1; linarith
    let φ : ℝ → ℝ := fun t => ⟪S.realOperator t w₀, obs1Reflect0 (S.realOperator t w₀)⟫_ℝ
    have hφ_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt φ (2 * ⟪S.generator ⟨S.realOperator t w₀, by
          rw [S.generator_domain]; exact S.realOperator_mem_domain hw₀_dom⟩,
          obs1Reflect0 (S.realOperator t w₀)⟫_ℝ) (Set.Ici 0) t := fun t ht => by
      have horb := S.realOperator_hasDerivWithinAt_Ici ⟨w₀, hw₀_dom⟩ ht
      refine (HasDerivWithinAt.inner ℝ horb
        (obs1Reflect0.hasFDerivAt.comp_hasDerivWithinAt t horb)).congr_deriv ?_
      simp only [Function.comp_apply]
      rw [← obs1Reflect0_adj (S.realOperator t w₀),
        real_inner_comm _ (obs1Reflect0 (S.realOperator t w₀))]; ring
    have hφ_mono : MonotoneOn φ (Set.Ici (0 : ℝ)) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        ((S.realOperator_continuousOn_Ici w₀).inner
          (obs1Reflect0.continuous.comp_continuousOn (S.realOperator_continuousOn_Ici w₀)))
        (fun t ht => (hφ_deriv t (interior_subset ht)).mono interior_subset)
        (fun t _ => mul_nonneg zero_le_two (obs1_negGamma_inner_nonneg
          ⟨S.realOperator t w₀, S.realOperator_mem_domain hw₀_dom⟩))
    have hφ0_ge : (1 / 2 : ℝ) ≤ φ 0 := by
      dsimp only [φ]; rw [S.realOperator_zero_apply]
      have hR_c0 : obs1Reflect0 (cosineBasisFun 0) = cosineBasisFun 0 := by
        rw [obs1Reflect0_apply, cosineCoeff_cosineBasisFun]
        simp only [↓reduceIte, mul_one, two_smul, add_sub_cancel_right]
      have h1 : ⟪cosineBasisFun 0, cosineBasisFun 0⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, orthonormal_cosineBasisFun.norm_eq_one 0, one_pow]
      have hsym : ⟪cosineBasisFun 0, obs1Reflect0 w₀⟫_ℝ = ⟪w₀, cosineBasisFun 0⟫_ℝ := by
        rw [real_inner_comm, obs1Reflect0_adj, hR_c0]
      have hsplit : ⟪w₀, obs1Reflect0 w₀⟫_ℝ - ⟪cosineBasisFun 0, cosineBasisFun 0⟫_ℝ =
          ⟪w₀ - cosineBasisFun 0, obs1Reflect0 w₀⟫_ℝ +
            ⟪w₀ - cosineBasisFun 0, cosineBasisFun 0⟫_ℝ := by
        rw [inner_sub_left, inner_sub_left, hsym]; ring
      have hb1 : |⟪w₀ - cosineBasisFun 0, obs1Reflect0 w₀⟫_ℝ| ≤ (2 / 401) * 2 :=
        (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (norm_obs1Reflect0_le w₀)
          (norm_nonneg _)).trans (mul_le_mul hdiff_norm hw₀_norm (norm_nonneg _) (by norm_num)))
      have hb2 : |⟪w₀ - cosineBasisFun 0, cosineBasisFun 0⟫_ℝ| ≤ 2 / 401 :=
        (abs_real_inner_le_norm _ _).trans (by
          rw [orthonormal_cosineBasisFun.norm_eq_one 0, mul_one]; exact hdiff_norm)
      linarith [neg_abs_le ⟪w₀ - cosineBasisFun 0, obs1Reflect0 w₀⟫_ℝ,
        neg_abs_le ⟪w₀ - cosineBasisFun 0, cosineBasisFun 0⟫_ℝ]
    have hge : ∀ t : ℝ, 0 ≤ t → (1 / 4 : ℝ) ≤ ‖S.realOperator t‖ := fun t ht => by
      have hmon : (1 / 2 : ℝ) ≤ φ t := hφ0_ge.trans (hφ_mono self_mem_Ici ht ht)
      have hup : φ t ≤ ‖S.realOperator t w₀‖ ^ 2 :=
        ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
          ((mul_le_mul_of_nonneg_left (norm_obs1Reflect0_le _) (norm_nonneg _)).trans_eq (by ring))
      have h1 : ‖S.realOperator t w₀‖ ≤ 2 * ‖S.realOperator t‖ :=
        ((S.realOperator t).le_opNorm w₀).trans
          ((mul_le_mul_of_nonneg_left hw₀_norm (norm_nonneg _)).trans_eq (by ring))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [norm_nonneg (S.realOperator t)]
    have htend := hstab.tendsto_norm_atTop_zero
    rw [Metric.tendsto_nhds] at htend
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend (1 / 8) (by norm_num))
    have hlt := hN N le_rfl; have hg := hge (N : ℝ) N.coe_nonneg
    rw [S.realOperator_coe] at hg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt; linarith
  have hnot_T : ¬ (obs1TargetSemigroup 2 1 (-10) (-1) (1 / 100)
      obs1_negGamma_ne).IsUniformlyExponentiallyStable := by
    rw [obs1TargetSemigroup,
      TauCeti.Semigroups.StronglyContinuousSemigroup.isUniformlyExponentiallyStable_similar]
    exact hnot_S
  exact ⟨2, 1, -10, -1, 1 / 100, obs1_negGamma_ne, by norm_num, by norm_num, by norm_num,
    obs1_negGamma_cond, obs1_negGamma_erfi_cond, hnot_T, hnot_S⟩

private lemma sqrt_half_div_two : √((1 / 2 : ℝ) / 2) = 1 / 2 := by
  rw [show ((1 / 2 : ℝ) / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma kernelNormBound_half_le :
    √((1 / 2 : ℝ) * Real.pi / 8) *
      (Real.erfi √((1 / 2 : ℝ) / 2) * TauCeti.Real.erf √((1 / 2 : ℝ) / 2)) ^
        ((1 : ℝ) / 2) ≤ 13 / 50 := by
  have htay := kernelNormBound_le_taylor (c := 1 / 2) (by norm_num) (by norm_num)
  rw [sqrt_half_div_two] at htay ⊢
  exact htay.trans ((Real.sqrt_le_sqrt (by norm_num : _ ≤ (13 / 50 : ℝ) ^ 2)).trans_eq
    (Real.sqrt_sq (by norm_num)))

private lemma mx_half_le :
    ((1 / 2 : ℝ) / 2) * (1 + (1 / 2 : ℝ) / 2) * Real.exp ((1 / 2 : ℝ) / 4) *
      (√(Real.pi / (2 * (1 / 2 : ℝ))) * TauCeti.Real.erf √((1 / 2 : ℝ) / 2)) ^ ((1 : ℝ) / 2) ≤
      9 / 25 := by
  rw [sqrt_half_div_two]
  have hexp : Real.exp ((1 / 2 : ℝ) / 4) ≤ 73 / 64 := by
    linarith [exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ) / 4) (by norm_num)]
  have hprod : √(Real.pi / (2 * (1 / 2 : ℝ))) * TauCeti.Real.erf (1 / 2) ≤ 1 := by
    calc √(Real.pi / (2 * (1 / 2 : ℝ))) * TauCeti.Real.erf (1 / 2)
        ≤ √(Real.pi / (2 * (1 / 2 : ℝ))) * (2 / √Real.pi * (1 / 2)) :=
          mul_le_mul_of_nonneg_left (erf_le_two_div_sqrt_pi_mul (by norm_num)) (Real.sqrt_nonneg _)
      _ = √Real.pi * (1 / √Real.pi) := by
          rw [show Real.pi / (2 * (1 / 2 : ℝ)) = Real.pi by ring]; ring
      _ = 1 := mul_one_div_cancel (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hrpow : (√(Real.pi / (2 * (1 / 2 : ℝ))) * TauCeti.Real.erf (1 / 2)) ^ ((1 : ℝ) / 2) ≤ 1 := by
    rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_le_sqrt hprod).trans_eq Real.sqrt_one
  exact (mul_le_of_le_one_right (by positivity) hrpow).trans (by linarith)

/-- Single-measurement simulation parameter witness (`γ = 1, ρ = 1, α = 1/2, β = 1/2, o₂ = 1/2`
and feedback gain `c₂ = 1/2`):
(a) the open-loop system `coupledSemigroup` is uniformly exponentially stable,
(b) the state-feedback system `feedbackCtrlSemigroup` is uniformly exponentially stable,
(c) the operator-norm observer gain condition holds and `obs1ErrSemigroup` is uniformly
exponentially stable. -/
theorem obs1_sim_witness :
    let hγ : ∀ n : ℕ, (1 : ℝ) ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
      linarith [sq_nonneg ((n : ℝ) * Real.pi)]
    (coupledSemigroup 1 (1 / 2) (1 / 2) 1 hγ).IsUniformlyExponentiallyStable ∧
      (feedbackCtrlSemigroup 1 (1 / 2) (1 / 2) 1 (1 / 2) hγ).IsUniformlyExponentiallyStable ∧
      (|(1 / 2 : ℝ) * (1 / 2 : ℝ)| / 1) * (1 + ‖volterraLaCLM (1 / 2)‖) *
        (1 + ‖volterraKaCLM (1 / 2)‖) +
        ((1 + ‖volterraLaCLM (1 / 2)‖) ^ 2 * ‖kernelKaDerivXAtOneL2 (1 / 2)‖ ^ 2 + 2) / 2 <
        (1 / 2 : ℝ) + 1 ∧
      (obs1ErrSemigroup 1 (1 / 2) (1 / 2) 1 (1 / 2) hγ).IsUniformlyExponentiallyStable := by
  intro hγ
  have hopen := (coupledSemigroup_isUniformlyExponentiallyStable_iff_of_pos 1 (1 / 2) (1 / 2) 1
    (by norm_num) (by norm_num)).2.1.mpr (by norm_num)
  have hfb_cond : (|(1 / 2 : ℝ) * (1 / 2 : ℝ)| / 1) *
      (1 + √((1 / 2 : ℝ) * Real.pi / 8) *
        (Real.erfi √((1 / 2 : ℝ) / 2) * TauCeti.Real.erf √((1 / 2 : ℝ) / 2)) ^
          ((1 : ℝ) / 2)) ^ 2 <
      (1 / 2 : ℝ) + 1 := by
    have he1 := Real.erfi_nonneg (Real.sqrt_nonneg ((1 / 2 : ℝ) / 2))
    have he2 := TauCeti.Real.erf_nonneg (Real.sqrt_nonneg ((1 / 2 : ℝ) / 2))
    have hsq : (1 + √((1 / 2 : ℝ) * Real.pi / 8) *
        (Real.erfi √((1 / 2 : ℝ) / 2) * TauCeti.Real.erf √((1 / 2 : ℝ) / 2)) ^
          ((1 : ℝ) / 2)) ^ 2 ≤
        (1 + 13 / 50 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [kernelNormBound_half_le]) 2
    rw [show |(1 / 2 : ℝ) * (1 / 2 : ℝ)| / 1 = 1 / 4 by norm_num]; linarith
  have hfb := (feedbackCtrlSemigroup_isUniformlyExponentiallyStable_of_erfi_cond
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) hγ hfb_cond).2.1
  have hk_le : ‖volterraKaCLM (1 / 2)‖ ≤ 13 / 50 :=
    (norm_volterraKaCLM_le (by norm_num : (0 : ℝ) < 1 / 2)).trans kernelNormBound_half_le
  have hl_le : ‖volterraLaCLM (1 / 2)‖ ≤ 13 / 50 :=
    (norm_volterraLaCLM_le (by norm_num : (0 : ℝ) < 1 / 2)).trans kernelNormBound_half_le
  have hkx_le : ‖kernelKaDerivXAtOneL2 (1 / 2)‖ ≤ 9 / 25 :=
    (norm_kernelKaDerivXAtOneL2_le (by norm_num : (0 : ℝ) < 1 / 2)).trans mx_half_le
  have hcond : (|(1 / 2 : ℝ) * (1 / 2 : ℝ)| / 1) * (1 + ‖volterraLaCLM (1 / 2)‖) *
      (1 + ‖volterraKaCLM (1 / 2)‖) +
      ((1 + ‖volterraLaCLM (1 / 2)‖) ^ 2 * ‖kernelKaDerivXAtOneL2 (1 / 2)‖ ^ 2 + 2) / 2 <
      (1 / 2 : ℝ) + 1 := by
    have hprod : (1 + ‖volterraLaCLM (1 / 2)‖) * (1 + ‖volterraKaCLM (1 / 2)‖) ≤
        (63 / 50 : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    have hmul2 : (1 + ‖volterraLaCLM (1 / 2)‖) ^ 2 * ‖kernelKaDerivXAtOneL2 (1 / 2)‖ ^ 2 ≤
        (63 / 50 : ℝ) ^ 2 * (9 / 25 : ℝ) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (pow_le_pow_left₀ (norm_nonneg _) hkx_le 2) (sq_nonneg _) (by positivity)
    rw [show |(1 / 2 : ℝ) * (1 / 2 : ℝ)| / 1 = 1 / 4 by norm_num, mul_assoc]; linarith
  exact ⟨hopen, hfb, hcond, (obs1ErrSemigroup_isUniformlyExponentiallyStable_of_cond
    (by norm_num : (0 : ℝ) < 1) hγ hcond).2.2.2.1⟩

private lemma one_add_add_sq_div_two_le_exp {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 ≤ Real.exp u := by
  let g : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2)
  have hderiv : ∀ t, HasDerivAt g (Real.exp t - (1 + t)) t := fun t =>
    ((Real.hasDerivAt_exp t).fun_sub
      (((hasDerivAt_id' t).const_add 1).fun_add ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv
      (by ring)
  have h0 := (monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
    (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
    fun t _ => by rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp t]) self_mem_Ici hu hu
  simp only [g, Real.exp_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at h0; linarith

private lemma one_sub_add_sq_sub_cube_le_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  let g : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hderiv : ∀ t, HasDerivAt g (-Real.exp (-t) + (1 - t + t ^ 2 / 2)) t := fun t =>
    ((by simpa using (hasDerivAt_id' t).neg.exp :
        HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t).fun_sub
      ((((hasDerivAt_id' t).const_sub 1).fun_add ((hasDerivAt_pow 2 t).div_const 2)).fun_sub
        ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring)
  have h0 := (monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
    (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
    fun t ht => by
      rw [(hderiv t).deriv]
      linarith [exp_neg_le_one_sub_add_sq_div_two (interior_subset ht)]) self_mem_Ici hu hu
  simp only [g, neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_self] at h0; linarith

/-- At the single-measurement simulation parameters (`γ = 1, ρ = 1, α = 1/2, β = 1/2, o₂ = 1/2`),
the coarser `erfi`/`erf` inequality with factor $\sqrt{o_2 \pi / 2}$ is false even though the
operator-norm gain condition holds (`obs1_sim_witness`). -/
theorem obs1_cor_c3w1_discrepancy_at_sim_params :
    ¬ ((|(1 / 2 : ℝ) * (1 / 2 : ℝ)| / 1 + ‖kernelKaDerivXAtOneL2 (1 / 2)‖ ^ 2 / 2) *
        (1 + √((1 / 2 : ℝ) * Real.pi / 2) *
          (Real.erfi √((1 / 2 : ℝ) / 2) * TauCeti.Real.erf √((1 / 2 : ℝ) / 2)) ^
            ((1 : ℝ) / 2)) ^ 2 +
        1 < (1 / 2 : ℝ) + 1) := by
  have herfi_ge : 2 / √Real.pi * (523 / 960 : ℝ) ≤ Real.erfi (1 / 2) := by
    rw [Real.erfi_def]; gcongr
    have hpoly : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 + t ^ 2 + t ^ 4 / 2) = 523 / 960 := by
      rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2).intervalIntegrable 0 (1 / 2))
          ((by fun_prop : Continuous fun t : ℝ => t ^ 4 / 2).intervalIntegrable 0 (1 / 2)),
        intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 (1 / 2))
          ((by fun_prop : Continuous fun t : ℝ => t ^ 2).intervalIntegrable 0 (1 / 2)),
        intervalIntegral.integral_const, integral_pow, intervalIntegral.integral_div, integral_pow]
      norm_num
    rw [← hpoly]
    exact intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2 + t ^ 4 / 2).intervalIntegrable 0 (1 / 2))
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (t ^ 2)).intervalIntegrable 0 (1 / 2))
      fun t _ => by
        linarith [one_add_add_sq_div_two_le_exp (sq_nonneg t),
          show (t ^ 2) ^ 2 / 2 = t ^ 4 / 2 by ring]
  have herf_ge : 2 / √Real.pi * (460 / 1000 : ℝ) ≤ TauCeti.Real.erf (1 / 2) := by
    rw [TauCeti.Real.erf_def]; gcongr
    have hpoly : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6) =
        (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 3 / 3 + (1 / 2 : ℝ) ^ 5 / 10 - (1 / 2 : ℝ) ^ 7 / 42 := by
      rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2 + t ^ 4 / 2).intervalIntegrable 0
            (1 / 2))
          ((by fun_prop : Continuous fun t : ℝ => t ^ 6 / 6).intervalIntegrable 0 (1 / 2)),
        intervalIntegral.integral_add
          ((by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2).intervalIntegrable 0 (1 / 2))
          ((by fun_prop : Continuous fun t : ℝ => t ^ 4 / 2).intervalIntegrable 0 (1 / 2)),
        intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 (1 / 2))
          ((by fun_prop : Continuous fun t : ℝ => t ^ 2).intervalIntegrable 0 (1 / 2)),
        intervalIntegral.integral_const, integral_pow, intervalIntegral.integral_div, integral_pow,
        intervalIntegral.integral_div, integral_pow]
      norm_num
    have hmono : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6) ≤
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-t ^ 2) :=
      intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop :
          Continuous fun t : ℝ => 1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6).intervalIntegrable 0 (1 / 2))
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).intervalIntegrable 0 (1 / 2))
        fun t _ => by
          linarith [one_sub_add_sq_sub_cube_le_exp_neg (sq_nonneg t),
            show (t ^ 2) ^ 2 / 2 = t ^ 4 / 2 by ring, show (t ^ 2) ^ 3 / 6 = t ^ 6 / 6 by ring]
    linarith
  have hprod_ge : (1 / 4 : ℝ) < ((1 / 2 : ℝ) * Real.pi / 2) *
      (Real.erfi (1 / 2) * TauCeti.Real.erf (1 / 2)) := by
    have hstep := mul_le_mul_of_nonneg_left
      (mul_le_mul herfi_ge herf_ge (by positivity) (Real.erfi_nonneg (by norm_num)))
      (show 0 ≤ (1 / 2 : ℝ) * Real.pi / 2 by positivity)
    have hpi_cancel : ((1 / 2 : ℝ) * Real.pi / 2) *
        ((2 / √Real.pi * (523 / 960 : ℝ)) * (2 / √Real.pi * (460 / 1000 : ℝ))) =
        (523 / 960 : ℝ) * (460 / 1000 : ℝ) := by
      have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi_ne]; rw [Real.sq_sqrt Real.pi_pos.le]
    rw [hpi_cancel] at hstep; linarith
  have hB2_gt : (1 / 2 : ℝ) < √((1 / 2 : ℝ) * Real.pi / 2) *
      (Real.erfi √((1 / 2 : ℝ) / 2) * TauCeti.Real.erf √((1 / 2 : ℝ) / 2)) ^
        ((1 : ℝ) / 2) := by
    rw [sqrt_half_div_two, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    have h1 : (1 / 2 : ℝ) = √(1 / 4 : ℝ) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    conv_lhs => rw [h1]
    exact Real.sqrt_lt_sqrt (by norm_num) hprod_ge
  intro hlt
  have hsq : (3 / 2 : ℝ) ^ 2 ≤ (1 + √((1 / 2 : ℝ) * Real.pi / 2) *
      (Real.erfi √((1 / 2 : ℝ) / 2) * TauCeti.Real.erf √((1 / 2 : ℝ) / 2)) ^
        ((1 : ℝ) / 2)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hcoef : (1 / 4 : ℝ) ≤
      |(1 / 2 : ℝ) * (1 / 2 : ℝ)| / 1 + ‖kernelKaDerivXAtOneL2 (1 / 2)‖ ^ 2 / 2 := by
    rw [show |(1 / 2 : ℝ) * (1 / 2 : ℝ)| / 1 = 1 / 4 by norm_num]
    linarith [sq_nonneg ‖kernelKaDerivXAtOneL2 (1 / 2)‖]
  have hlow : (1 / 4 : ℝ) * (3 / 2 : ℝ) ^ 2 + 1 ≤
      (|(1 / 2 : ℝ) * (1 / 2 : ℝ)| / 1 + ‖kernelKaDerivXAtOneL2 (1 / 2)‖ ^ 2 / 2) *
        (1 + √((1 / 2 : ℝ) * Real.pi / 2) *
          (Real.erfi √((1 / 2 : ℝ) / 2) * TauCeti.Real.erf √((1 / 2 : ℝ) / 2)) ^
            ((1 : ℝ) / 2)) ^ 2 +
        1 := by gcongr
  linarith

/-- Positive witness for the explicit `erfi`/`erf` single-measurement observer criterion: for
`γ = 1, ρ = 2, α = 1/2, β = 1/2, o₂ = 1/2`, the inequality with factor $\sqrt{o_2 \pi / 2}$ holds
and yields uniform exponential stability of both `obs1TargetSemigroup` and `obs1ErrSemigroup`. -/
theorem obs1_erfi_witness :
    let hγ : ∀ n : ℕ, (1 : ℝ) ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
      linarith [sq_nonneg ((n : ℝ) * Real.pi)]
    (|(1 / 2 : ℝ) * (1 / 2 : ℝ)| / 1 +
      (((1 / 2 : ℝ) / 2) * (1 + (1 / 2 : ℝ) / 2) * Real.exp ((1 / 2 : ℝ) / 4) *
        (√(Real.pi / (2 * (1 / 2 : ℝ))) *
          TauCeti.Real.erf √((1 / 2 : ℝ) / 2)) ^ ((1 : ℝ) / 2)) ^ 2 / 2) *
      (1 + √((1 / 2 : ℝ) * Real.pi / 2) *
        (Real.erfi √((1 / 2 : ℝ) / 2) * TauCeti.Real.erf √((1 / 2 : ℝ) / 2)) ^
          ((1 : ℝ) / 2)) ^ 2 +
      1 < (1 / 2 : ℝ) + 2 ∧
    (obs1TargetSemigroup 2 (1 / 2) (1 / 2) 1 (1 / 2) hγ).IsUniformlyExponentiallyStable ∧
    (obs1ErrSemigroup 2 (1 / 2) (1 / 2) 1 (1 / 2) hγ).IsUniformlyExponentiallyStable := by
  intro hγ
  have he1 := Real.erfi_nonneg (Real.sqrt_nonneg ((1 / 2 : ℝ) / 2))
  have he2 := TauCeti.Real.erf_nonneg (Real.sqrt_nonneg ((1 / 2 : ℝ) / 2))
  have hB2_le : √((1 / 2 : ℝ) * Real.pi / 2) *
      (Real.erfi √((1 / 2 : ℝ) / 2) * TauCeti.Real.erf √((1 / 2 : ℝ) / 2)) ^
        ((1 : ℝ) / 2) ≤ 26 / 50 := by
    have hmul : √((1 / 2 : ℝ) * Real.pi / 2) = 2 * √((1 / 2 : ℝ) * Real.pi / 8) := by
      rw [show (1 / 2 : ℝ) * Real.pi / 2 = 2 ^ 2 * ((1 / 2 : ℝ) * Real.pi / 8) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hmul, mul_assoc]; linarith [kernelNormBound_half_le]
  have herfi : (|(1 / 2 : ℝ) * (1 / 2 : ℝ)| / 1 +
      (((1 / 2 : ℝ) / 2) * (1 + (1 / 2 : ℝ) / 2) * Real.exp ((1 / 2 : ℝ) / 4) *
        (√(Real.pi / (2 * (1 / 2 : ℝ))) *
          TauCeti.Real.erf √((1 / 2 : ℝ) / 2)) ^ ((1 : ℝ) / 2)) ^ 2 / 2) *
      (1 + √((1 / 2 : ℝ) * Real.pi / 2) *
        (Real.erfi √((1 / 2 : ℝ) / 2) * TauCeti.Real.erf √((1 / 2 : ℝ) / 2)) ^
          ((1 : ℝ) / 2)) ^ 2 +
      1 < (1 / 2 : ℝ) + 2 := by
    have hsq1 := pow_le_pow_left₀ (by positivity) mx_half_le 2
    have hsq2 : (1 + √((1 / 2 : ℝ) * Real.pi / 2) *
        (Real.erfi √((1 / 2 : ℝ) / 2) * TauCeti.Real.erf √((1 / 2 : ℝ) / 2)) ^
          ((1 : ℝ) / 2)) ^ 2 ≤
        (1 + 26 / 50 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hcoef : |(1 / 2 : ℝ) * (1 / 2 : ℝ)| / 1 +
        (((1 / 2 : ℝ) / 2) * (1 + (1 / 2 : ℝ) / 2) * Real.exp ((1 / 2 : ℝ) / 4) *
          (√(Real.pi / (2 * (1 / 2 : ℝ))) *
            TauCeti.Real.erf √((1 / 2 : ℝ) / 2)) ^ ((1 : ℝ) / 2)) ^ 2 / 2 ≤
        1 / 4 + (9 / 25 : ℝ) ^ 2 / 2 := by
      rw [show |(1 / 2 : ℝ) * (1 / 2 : ℝ)| / 1 = 1 / 4 by norm_num]; linarith
    have hmul := mul_le_mul hcoef hsq2 (sq_nonneg _) (by positivity)
    linarith
  obtain ⟨hT, hS⟩ := obs1ErrSemigroup_isUniformlyExponentiallyStable_of_erfi_cond
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) hγ herfi
  exact ⟨herfi, hT, hS⟩

end Papers.arxiv_2309_00093

end
