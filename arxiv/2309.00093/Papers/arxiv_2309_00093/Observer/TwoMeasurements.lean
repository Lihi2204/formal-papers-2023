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

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Semigroups.Generator.Similarity

/-!
# Observer Design with Two Boundary Measurements $w(1, t)$ and $v(1, t)$

This module formalizes Subsection 3.1 and the two-measurement part of Subsection 3.3 of Alalabi and
Morris (2023, `arXiv:2309.00093v1`) on observer design when both boundary measurements $w(1, t)$ and
$v(1, t)$ are available, under standard Lean axioms:

* `obs2InjectionFun`, `obs2InjectionL2`, `obs2BdryGain`: output injections
  $\eta_1(x) = \eta_2(x) = -k_y^b(o_2; x, 1)$ and $\eta_3 = \eta_4 = -k^b(o_2; 1, 1) = o_2 / 2$.
* `obs2RobinH2Submodule`, `obs2ErrDomain`, `obs2EllipticOp`, `obs2EllipticOpInv`, `obs2ErrOp`:
  the Robin-boundary error dynamics generator on $L^2(0, 1)$.
* `observerBackstepping_intertwines_secondDerivL`, `observerBackstepping_intertwines_obs2ErrOp`,
  `obs2ErrSemigroup`, `obs2_classicalSolution_correspondence`: exact transformation of the target
  error dynamics into the Robin error dynamics, $C_0$-semigroup generation, and classical
  $H^2(0, 1)$ solution correspondence.
* `obs2ErrSemigroup_isUniformlyExponentiallyStable_iff`,
  `obs2ErrSemigroup_isUniformlyExponentiallyStable_iff_of_pos`: spectral and repaired exponential
  stability criteria under `0 < o₂ + γ` and `0 ≤ α * β`, paired with counterexamples and the
  Subsection 3.3 simulation witness.

## Main declarations

* `Papers.arxiv_2309_00093.obs2InjectionFun`, `obs2InjectionL2`, `obs2BdryGain`, `obs2ErrDomain`
* `Papers.arxiv_2309_00093.obs2EllipticOp`, `obs2EllipticOpInv`, `obs2ErrOp`, `obs2ErrSemigroup`,
  `existsUnique_obs2ErrSemigroup`
* `Papers.arxiv_2309_00093.observerBackstepping_intertwines_obs2ErrOp`,
  `obs2_classicalSolution_correspondence`
* `Papers.arxiv_2309_00093.obs2ErrSemigroup_isUniformlyExponentiallyStable_iff`,
  `obs2ErrSemigroup_isUniformlyExponentiallyStable_iff_of_pos`
* `Papers.arxiv_2309_00093.obs2_counterexample_neg_shifted_gamma`,
  `obs2_counterexample_neg_coupling`, `obs2_sim_witness`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  * Two-measurement output injections and error dynamics (`\label{Theorem 11wv1}`,
    `\eqref{outputinjection2.1}`, `\eqref{outputinjection2.2}`, `\eqref{equation57}`,
    `\eqref{equation47}`): `obs2InjectionFun`, `obs2InjectionL2`, `obs2BdryGain`, `obs2ErrDomain`,
    `obs2EllipticOp`, `obs2ErrOp`, `observerBackstepping_intertwines_obs2ErrOp`, `obs2ErrSemigroup`,
    `obs2_classicalSolution_correspondence`.
  * Two-measurement stability criterion (`\eqref{critera for c1}`):
    `obs2ErrSemigroup_isUniformlyExponentiallyStable_iff`,
    `obs2ErrSemigroup_isUniformlyExponentiallyStable_iff_of_pos`.
  * Subsection 3.3 two-measurement numerical simulation parameters: `obs2_sim_witness`.

## Formalization Notes

* Subsection 3.1, eq. `\eqref{critera for c1}` in `arXiv:2309.00093v1`: the stated necessary and
  sufficient condition $(o_2 + \rho)(o_2 + \gamma) > \alpha \beta$ omits `0 < o₂ + γ` and
  `0 ≤ α * β` (`obs2_counterexample_neg_shifted_gamma`, `obs2_counterexample_neg_coupling`;
  repaired in `obs2ErrSemigroup_isUniformlyExponentiallyStable_iff_of_pos`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2309_00093

/-! ### 1. Two-measurement output injections, Robin error domain, and Volterra intertwining -/

private lemma ae_imp_Ioc_sub_Ioo_obs2 {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ y, y ∈ Ι x 1 → f y = g y := by
  rw [uIoc_of_le hx.2.le, ← ae_restrict_iff' measurableSet_Ioc,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left hx.1.le) h

private lemma linearPMap_congr_apply_obs2 {A B : L2Unit →ₗ.[ℝ] L2Unit} (h : A = B) {x : L2Unit}
    (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

private lemma value_observerBacksteppingEquivH2 (o₂ : ℝ) (u : H2Unit) :
    TauCeti.Wkp.value 2 (observerBacksteppingEquivH2 o₂ u) =
      observerBacksteppingEquivL2 o₂ (TauCeti.Wkp.value 2 u) := by
  rw [observerBacksteppingEquivH2_apply, ← TauCeti.Wkp.valueL_apply 2, map_sub,
    TauCeti.Wkp.valueL_apply 2, TauCeti.Wkp.valueL_apply 2, value_upperVolterraH2CLM,
    observerBacksteppingEquivL2_apply, ← volterraKbCLM_def o₂]

/-- In-domain output injection function $\eta_1(x) = \eta_2(x) = -k_y^b(o_2; x, 1)$. -/
@[expose] def obs2InjectionFun (o₂ x : ℝ) : ℝ := -pderivY (kernelKb o₂) x 1

theorem obs2InjectionFun_def (o₂ x : ℝ) :
    obs2InjectionFun o₂ x = -pderivY (kernelKb o₂) x 1 := rfl

private lemma continuous_obs2InjectionFun (o₂ : ℝ) : Continuous (obs2InjectionFun o₂) :=
  ((contDiff_pderivY (contDiff_kernelKb o₂)).continuous.comp
    (continuous_id.prodMk continuous_const)).neg

private lemma obs2InjectionFun_memLp (o₂ : ℝ) :
    MemLp (obs2InjectionFun o₂) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  continuous_memLp_Ioo 0 1 (continuous_obs2InjectionFun o₂)

/-- In-domain output injection $\eta_1 = \eta_2 \in L^2(0, 1)$. -/
def obs2InjectionL2 (o₂ : ℝ) : L2Unit :=
  (obs2InjectionFun_memLp o₂).toLp (obs2InjectionFun o₂)

theorem obs2InjectionL2_coeFn_ae (o₂ : ℝ) :
    (obs2InjectionL2 o₂ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] obs2InjectionFun o₂ :=
  (obs2InjectionFun_memLp o₂).coeFn_toLp

/-- Boundary output injection gain $\eta_3 = \eta_4 = -k^b(o_2; 1, 1) = o_2 / 2$. -/
@[expose] def obs2BdryGain (o₂ : ℝ) : ℝ := -kernelKb o₂ 1 1

theorem obs2BdryGain_eq (o₂ : ℝ) : obs2BdryGain o₂ = o₂ / 2 := by
  rw [obs2BdryGain, kernelKb_bc_diag]
  ring

/-- The closed subspace of $H^2(0, 1)$ satisfying the Robin error boundary conditions
$e'(0) = 0$ and $e'(1) = -\eta_3 e(1) = k^b(o_2; 1, 1)\,e(1)$. -/
@[expose] def obs2RobinH2Submodule (o₂ : ℝ) : Submodule ℝ H2Unit :=
  LinearMap.ker (neumannTraceL +
    (0 : H2Unit →L[ℝ] ℝ).prod
      ((obs2BdryGain o₂) • ((evalH1CLM 1 (right_mem_Icc.2 zero_le_one)).comp toH1L))).toLinearMap

theorem mem_obs2RobinH2Submodule_iff (o₂ : ℝ) (u : H2Unit) :
    u ∈ obs2RobinH2Submodule o₂ ↔
      (neumannTraceL u).1 = 0 ∧
        (neumannTraceL u).2 =
          -obs2BdryGain o₂ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) := by
  rw [obs2RobinH2Submodule, LinearMap.mem_ker]
  change (neumannTraceL + (0 : H2Unit →L[ℝ] ℝ).prod
    ((obs2BdryGain o₂) • ((evalH1CLM 1 (right_mem_Icc.2 zero_le_one)).comp toH1L))) u = (0, 0) ↔ _
  rw [add_apply, ContinuousLinearMap.prod_apply, zero_apply, smul_apply,
    ContinuousLinearMap.comp_apply, toH1L_apply, smul_eq_mul, evalH1CLM_apply,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  dsimp only
  rw [add_zero, add_eq_zero_iff_eq_neg, neg_mul]

theorem isClosed_obs2RobinH2Submodule (o₂ : ℝ) :
    IsClosed (obs2RobinH2Submodule o₂ : Set H2Unit) := by
  change IsClosed {u : H2Unit | (neumannTraceL + (0 : H2Unit →L[ℝ] ℝ).prod
    ((obs2BdryGain o₂) • ((evalH1CLM 1 (right_mem_Icc.2 zero_le_one)).comp toH1L))) u = (0, 0)}
  exact isClosed_eq (neumannTraceL + (0 : H2Unit →L[ℝ] ℝ).prod
    ((obs2BdryGain o₂) • ((evalH1CLM 1 (right_mem_Icc.2 zero_le_one)).comp toH1L))).continuous
    continuous_const

/-- The two-measurement error dynamics domain in $L^2(0, 1)$. -/
@[expose] def obs2ErrDomain (o₂ : ℝ) : Submodule ℝ L2Unit :=
  LinearMap.range ((TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen)
    (p := 2) 2).toLinearMap.comp (obs2RobinH2Submodule o₂).subtype)

theorem mem_obs2ErrDomain_iff_exists (o₂ : ℝ) (w : L2Unit) :
    w ∈ obs2ErrDomain o₂ ↔
      ∃ u : H2Unit, (neumannTraceL u).1 = 0 ∧
        (neumannTraceL u).2 =
          -obs2BdryGain o₂ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) ∧
        TauCeti.Wkp.value 2 u = w := by
  constructor
  · rintro ⟨⟨u, hu⟩, h⟩
    obtain ⟨h0, h1⟩ := (mem_obs2RobinH2Submodule_iff o₂ u).mp hu
    refine ⟨u, h0, h1, ?_⟩
    change TauCeti.Wkp.valueL 2 u = w at h
    rwa [TauCeti.Wkp.valueL_apply] at h
  · rintro ⟨u, h0, h1, rfl⟩
    exact ⟨⟨u, (mem_obs2RobinH2Submodule_iff o₂ u).mpr ⟨h0, h1⟩⟩,
      TauCeti.Wkp.valueL_apply 2 u⟩

private theorem valueL_comp_obs2Subtype_injective (o₂ : ℝ) :
    Function.Injective ((TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen)
      (p := 2) 2).toLinearMap.comp (obs2RobinH2Submodule o₂).subtype) := fun u v h => by
  apply Subtype.ext; apply TauCeti.Wkp.ext 2
  change TauCeti.Wkp.valueL 2 (u : H2Unit) = TauCeti.Wkp.valueL 2 (v : H2Unit) at h
  rwa [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply] at h

/-- Canonical linear equivalence between `obs2RobinH2Submodule o₂` and `obs2ErrDomain o₂`. -/
def obs2RobinH2Equiv (o₂ : ℝ) : obs2RobinH2Submodule o₂ ≃ₗ[ℝ] obs2ErrDomain o₂ :=
  LinearEquiv.ofInjective _ (valueL_comp_obs2Subtype_injective o₂)

theorem coe_obs2RobinH2Equiv_apply (o₂ : ℝ) (u : obs2RobinH2Submodule o₂) :
    (obs2RobinH2Equiv o₂ u : L2Unit) = TauCeti.Wkp.value 2 (u : H2Unit) :=
  TauCeti.Wkp.valueL_apply 2 (u : H2Unit)

theorem value_coe_obs2RobinH2Equiv_symm (o₂ : ℝ) (w : obs2ErrDomain o₂) :
    TauCeti.Wkp.value 2 ((obs2RobinH2Equiv o₂).symm w : H2Unit) = (w : L2Unit) := by
  have h := congrArg Subtype.val ((obs2RobinH2Equiv o₂).apply_symm_apply w)
  rwa [coe_obs2RobinH2Equiv_apply] at h

private lemma neumannTraceL_upperVolterraH2CLM_kb (o₂ : ℝ) (uTilde : H2Unit) :
    neumannTraceL (upperVolterraH2CLM (kernelKb o₂) (contDiff_kernelKb o₂) uTilde) =
      (0, -kernelKb o₂ 1 1 * evalH1 (toH1 uTilde) 1 (right_mem_Icc.2 zero_le_one)) := by
  rw [neumannTraceL_apply]
  have h0 : TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one
      (upperVolterraH2CLM (kernelKb o₂) (contDiff_kernelKb o₂) uTilde)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
    rw [derivIntervalRepresentativeL_upperVolterraH2CLM, kernelKb_bc_diag]
    have hint : ∫ y in (0 : ℝ)..1, pderivX (kernelKb o₂) 0 y *
        TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 uTilde)
          (projIcc 0 1 zero_le_one y) = 0 := by
      have hz : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
          pderivX (kernelKb o₂) 0 y * TauCeti.W1p.intervalRepresentativeL zero_lt_one
            (TauCeti.Wkp.firstOrder 1 uTilde) (projIcc 0 1 zero_le_one y) = 0 := fun y _ => by
        rw [kernelKb_bc_x_zero, zero_mul]
      rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
    rw [hint]; ring
  have h1 : TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one
      (upperVolterraH2CLM (kernelKb o₂) (contDiff_kernelKb o₂) uTilde)
      ⟨1, right_mem_Icc.2 zero_le_one⟩ =
      -kernelKb o₂ 1 1 * evalH1 (toH1 uTilde) 1 (right_mem_Icc.2 zero_le_one) := by
    rw [derivIntervalRepresentativeL_upperVolterraH2CLM_one, TauCeti.Wkp.firstOrder_succ,
      TauCeti.Wkp.firstOrder_zero, ← toH1_def, ← repH1_def, ← evalH1_def]
    ring
  exact Prod.ext h0 h1

private lemma evalH1_at_one_observerBacksteppingEquivH2 (o₂ : ℝ) (uTilde : H2Unit) :
    evalH1 (toH1 (observerBacksteppingEquivH2 o₂ uTilde)) 1 (right_mem_Icc.2 zero_le_one) =
      evalH1 (toH1 uTilde) 1 (right_mem_Icc.2 zero_le_one) := by
  have hto : toH1 (observerBacksteppingEquivH2 o₂ uTilde) =
      observerBacksteppingEquivH1 o₂ (toH1 uTilde) := by
    apply TauCeti.W1p.ext_value
    rw [← valH1_def, valH1_toH1, value_observerBacksteppingEquivH2,
      observerBacksteppingEquivH1_apply, ← TauCeti.W1p.valueL_apply, map_sub,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, value_upperVolterraH1CLM,
      observerBacksteppingEquivL2_apply, ← valH1_def, valH1_toH1, volterraKbCLM_def]
  rw [hto, evalH1_def, repH1_def, observerBacksteppingEquivH1_apply, map_sub,
    ContinuousMap.sub_apply, intervalRepresentativeL_upperVolterraH1CLM_one, sub_zero,
    ← repH1_def, ← evalH1_def]

/-- Exact boundary-trace identification under `observerBacksteppingEquivH2 o₂`:
$(I - K^b)$ maps `neumannH2Submodule` isomorphically onto `obs2RobinH2Submodule o₂`. -/
theorem neumannTraceL_observerBacksteppingEquivH2 (o₂ : ℝ) (uTilde : H2Unit) :
    neumannTraceL (observerBacksteppingEquivH2 o₂ uTilde) =
      ((neumannTraceL uTilde).1,
        (neumannTraceL uTilde).2 +
          kernelKb o₂ 1 1 * evalH1 (toH1 uTilde) 1 (right_mem_Icc.2 zero_le_one)) := by
  rw [observerBacksteppingEquivH2_apply, map_sub, neumannTraceL_upperVolterraH2CLM_kb,
    Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  exact ⟨by dsimp only; ring, by dsimp only; ring⟩

theorem observerBacksteppingEquivH2_mem_obs2RobinH2Submodule_iff (o₂ : ℝ) (uTilde : H2Unit) :
    observerBacksteppingEquivH2 o₂ uTilde ∈ obs2RobinH2Submodule o₂ ↔
      uTilde ∈ neumannH2Submodule := by
  rw [mem_obs2RobinH2Submodule_iff, mem_neumannH2Submodule_iff,
    neumannTraceL_observerBacksteppingEquivH2, evalH1_at_one_observerBacksteppingEquivH2,
    Prod.ext_iff, obs2BdryGain]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0, by linarith⟩

theorem observerBacksteppingEquivL2_mem_obs2ErrDomain_iff (o₂ : ℝ) (wTilde : L2Unit) :
    observerBacksteppingEquivL2 o₂ wTilde ∈ obs2ErrDomain o₂ ↔ wTilde ∈ neumannDomain := by
  constructor
  · intro hw
    obtain ⟨u, h0, h1, hu_val⟩ := (mem_obs2ErrDomain_iff_exists o₂ _).mp hw
    let uTilde : H2Unit := (observerBacksteppingEquivH2 o₂).symm u
    have hu_mem : u ∈ obs2RobinH2Submodule o₂ :=
      (mem_obs2RobinH2Submodule_iff o₂ u).mpr ⟨h0, h1⟩
    have huTilde_mem : uTilde ∈ neumannH2Submodule := by
      rw [← observerBacksteppingEquivH2_mem_obs2RobinH2Submodule_iff o₂ uTilde]
      simpa [uTilde] using hu_mem
    have huTilde_val : TauCeti.Wkp.value 2 uTilde = wTilde := by
      apply (observerBacksteppingEquivL2 o₂).injective
      have hv := value_observerBacksteppingEquivH2 o₂ uTilde
      simp only [uTilde, ContinuousLinearEquiv.apply_symm_apply] at hv
      rw [← hv, hu_val]
    exact (mem_neumannDomain_iff_exists wTilde).mpr
      ⟨uTilde, (mem_neumannH2Submodule_iff _).mp huTilde_mem, huTilde_val⟩
  · intro hwTilde
    obtain ⟨uTilde, huTilde_tr, huTilde_val⟩ := (mem_neumannDomain_iff_exists wTilde).mp hwTilde
    have huTilde_mem : uTilde ∈ neumannH2Submodule :=
      (mem_neumannH2Submodule_iff uTilde).mpr huTilde_tr
    have hu_mem : observerBacksteppingEquivH2 o₂ uTilde ∈ obs2RobinH2Submodule o₂ :=
      (observerBacksteppingEquivH2_mem_obs2RobinH2Submodule_iff o₂ uTilde).mpr huTilde_mem
    obtain ⟨h0, h1⟩ := (mem_obs2RobinH2Submodule_iff o₂ _).mp hu_mem
    refine (mem_obs2ErrDomain_iff_exists o₂ _).mpr
      ⟨observerBacksteppingEquivH2 o₂ uTilde, h0, h1, ?_⟩
    rw [value_observerBacksteppingEquivH2, huTilde_val]

private lemma pderivX_kernelKb_diag_add_pderivY (c x : ℝ) :
    pderivX (kernelKb c) x x + pderivY (kernelKb c) x x = -(1 / 2) * c := by
  have hd : HasDerivAt (fun s : ℝ => kernelKb c s s) (-(1 / 2) * c) x := by
    have heq : (fun s : ℝ => kernelKb c s s) = fun s => -(1 / 2) * c * s :=
      funext (kernelKb_bc_diag c)
    rw [heq]
    simpa using (hasDerivAt_id x).const_mul (-(1 / 2) * c)
  exact (hasDerivAt_diag_kernel (contDiff_kernelKb c) x).unique hd

private lemma intervalIntegrable_upper_kernel_mul_L2 (K : ℝ → ℝ → ℝ)
    (hK : Continuous (Function.uncurry K)) (f : L2Unit) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun y => K x y * (f : ℝ → ℝ) y) volume x 1 := by
  have hf : IntervalIntegrable (f : ℝ → ℝ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (Lp.memLp f).integrable one_le_two
  have hsub : Set.uIcc x 1 ⊆ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hx.2, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_left hx.1
  have hf_sub : IntervalIntegrable (f : ℝ → ℝ) volume x 1 := hf.mono_set hsub
  have hKc : ContinuousOn (fun y => K x y) (Set.uIcc x 1) :=
    (hK.comp (continuous_const.prodMk continuous_id)).continuousOn
  simpa only [mul_comm] using hf_sub.mul_continuousOn hKc

/-- Core differential intertwining identity for observer backstepping: for every
`uTilde ∈ H^2(0, 1)` satisfying `uTilde'(1) = 0`, setting `u = (I - K^b) uTilde`,
`(I - K^b)(uTilde'' - o₂ uTilde) = u'' - η₁ · u(1)` where `η₁(x) = -k^b_y(o₂; x, 1)`. -/
theorem observerBackstepping_intertwines_secondDerivL (o₂ : ℝ) (uTilde : H2Unit)
    (hu1 : (neumannTraceL uTilde).2 = 0) :
    observerBacksteppingEquivL2 o₂ (secondDerivL uTilde - o₂ • TauCeti.Wkp.value 2 uTilde) =
      secondDerivL (observerBacksteppingEquivH2 o₂ uTilde) -
        evalH1 (toH1 (observerBacksteppingEquivH2 o₂ uTilde)) 1 (right_mem_Icc.2 zero_le_one) •
          obs2InjectionL2 o₂ := by
  have hright_trace : TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one uTilde
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 := by
    rw [neumannTraceL_apply] at hu1
    exact hu1
  have heval1 : evalH1 (toH1 (observerBacksteppingEquivH2 o₂ uTilde)) 1
      (right_mem_Icc.2 zero_le_one) =
      evalH1 (toH1 uTilde) 1 (right_mem_Icc.2 zero_le_one) :=
    evalH1_at_one_observerBacksteppingEquivH2 o₂ uTilde
  rw [heval1]
  let Ku := upperVolterraH2CLM (kernelKb o₂) (contDiff_kernelKb o₂) uTilde
  have hLHS_eq : observerBacksteppingEquivL2 o₂
      (secondDerivL uTilde - o₂ • TauCeti.Wkp.value 2 uTilde) =
      (secondDerivL uTilde - o₂ • TauCeti.Wkp.value 2 uTilde) -
        upperVolterraCLM (kernelKb o₂) (contDiff_kernelKb o₂).continuous
          (secondDerivL uTilde - o₂ • TauCeti.Wkp.value 2 uTilde) := by
    rw [observerBacksteppingEquivL2_apply, volterraKbCLM_def]
  have hRHS_eq : secondDerivL (observerBacksteppingEquivH2 o₂ uTilde) -
      evalH1 (toH1 uTilde) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂ =
      secondDerivL uTilde - secondDerivL Ku -
        evalH1 (toH1 uTilde) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂ := by
    rw [observerBacksteppingEquivH2_apply, map_sub]
  rw [hLHS_eq, hRHS_eq]
  refine Lp.ext ?_
  have hw0_ae : (TauCeti.Wkp.value 2 uTilde : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x => TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 uTilde)
        (projIcc 0 1 zero_le_one x) := by
    rw [← TauCeti.Wkp.value_firstOrder 1 uTilde]
    exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
      (TauCeti.Wkp.firstOrder 1 uTilde)
  have hw1_ae : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uTilde) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x => TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one uTilde
        (projIcc 0 1 zero_le_one x) := by
    rw [TauCeti.Wkp.firstOrder_succ, TauCeti.Wkp.firstOrder_zero]
    exact TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL zero_lt_one uTilde
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    Lp.coeFn_sub (secondDerivL uTilde - o₂ • TauCeti.Wkp.value 2 uTilde)
      (upperVolterraCLM (kernelKb o₂) (contDiff_kernelKb o₂).continuous
        (secondDerivL uTilde - o₂ • TauCeti.Wkp.value 2 uTilde)),
    Lp.coeFn_sub (secondDerivL uTilde) (o₂ • TauCeti.Wkp.value 2 uTilde),
    Lp.coeFn_smul o₂ (TauCeti.Wkp.value 2 uTilde),
    coeFn_upperVolterraCLM (contDiff_kernelKb o₂).continuous
      (secondDerivL uTilde - o₂ • TauCeti.Wkp.value 2 uTilde),
    Lp.coeFn_sub (secondDerivL uTilde - secondDerivL Ku)
      (evalH1 (toH1 uTilde) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂),
    Lp.coeFn_sub (secondDerivL uTilde) (secondDerivL Ku),
    Lp.coeFn_smul (evalH1 (toH1 uTilde) 1 (right_mem_Icc.2 zero_le_one)) (obs2InjectionL2 o₂),
    obs2InjectionL2_coeFn_ae o₂,
    secondDerivL_coeFn_ae Ku,
    iteratedGradient_upperVolterraH2CLM_ae (kernelKb o₂) (contDiff_kernelKb o₂) uTilde,
    hw0_ae, hw1_ae]
    with x hx hLsub1 hLsub2 hLsmul hKb hRsub1 hRsub2 hRsmul hinj hKu_coe hKu_ig hw0 hw1
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  rw [hLsub1, Pi.sub_apply, hLsub2, Pi.sub_apply, hLsmul, Pi.smul_apply, smul_eq_mul, hKb,
    hRsub1, Pi.sub_apply, hRsub2, Pi.sub_apply, hRsmul, Pi.smul_apply, smul_eq_mul, hinj,
    obs2InjectionFun_def, hKu_coe, hKu_ig]
  have hint_diff : ∫ y in x..1, kernelKb o₂ x y *
      ((secondDerivL uTilde - o₂ • TauCeti.Wkp.value 2 uTilde : L2Unit) : ℝ → ℝ) y =
      (∫ y in x..1, kernelKb o₂ x y * TauCeti.Wkp.iteratedGradient 1 uTilde y 1) -
        o₂ * ∫ y in x..1, kernelKb o₂ x y * TauCeti.Wkp.value 2 uTilde y := by
    have hcongr1 : ∫ y in x..1, kernelKb o₂ x y *
        ((secondDerivL uTilde - o₂ • TauCeti.Wkp.value 2 uTilde : L2Unit) : ℝ → ℝ) y =
        ∫ y in x..1, (kernelKb o₂ x y * TauCeti.Wkp.iteratedGradient 1 uTilde y 1 -
          o₂ * (kernelKb o₂ x y * TauCeti.Wkp.value 2 uTilde y)) := by
      refine intervalIntegral.integral_congr_ae (ae_imp_Ioc_sub_Ioo_obs2 ?_ hx)
      filter_upwards [Lp.coeFn_sub (secondDerivL uTilde) (o₂ • TauCeti.Wkp.value 2 uTilde),
        Lp.coeFn_smul o₂ (TauCeti.Wkp.value 2 uTilde), secondDerivL_coeFn_ae uTilde]
        with y hy1 hy2 hy3
      have hpt : ((secondDerivL uTilde - o₂ • TauCeti.Wkp.value 2 uTilde : L2Unit) : ℝ → ℝ) y =
          TauCeti.Wkp.iteratedGradient 1 uTilde y 1 - o₂ * TauCeti.Wkp.value 2 uTilde y := by
        rw [hy1, Pi.sub_apply, hy2, Pi.smul_apply, smul_eq_mul, hy3]
      rw [hpt]; ring
    have hi1 := intervalIntegrable_upper_kernel_mul_L2 (kernelKb o₂)
      (contDiff_kernelKb o₂).continuous (secondDerivL uTilde) hxIcc
    have hi1' : IntervalIntegrable
        (fun y => kernelKb o₂ x y * TauCeti.Wkp.iteratedGradient 1 uTilde y 1) volume x 1 := by
      refine hi1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      filter_upwards [ae_imp_Ioc_sub_Ioo_obs2 (secondDerivL_coeFn_ae uTilde) hx] with y hy hyI
      rw [hy hyI]
    have hi2 := (intervalIntegrable_upper_kernel_mul_L2 (kernelKb o₂)
      (contDiff_kernelKb o₂).continuous (TauCeti.Wkp.value 2 uTilde) hxIcc).const_mul o₂
    rw [hcongr1, intervalIntegral.integral_sub hi1' hi2, intervalIntegral.integral_const_mul]
  have hibp := integral_mul_iteratedGradient_H2_left_one (contDiff_kernelKb o₂) uTilde hxIcc
  rw [hright_trace, mul_zero, zero_sub] at hibp
  have hint_pde : ∫ y in x..1, pderivYY (kernelKb o₂) x y * TauCeti.Wkp.value 2 uTilde y =
      (∫ y in x..1, pderivXX (kernelKb o₂) x y * TauCeti.Wkp.value 2 uTilde y) +
        o₂ * ∫ y in x..1, kernelKb o₂ x y * TauCeti.Wkp.value 2 uTilde y := by
    have hcongr : ∫ y in x..1, pderivYY (kernelKb o₂) x y * TauCeti.Wkp.value 2 uTilde y =
        ∫ y in x..1, (pderivXX (kernelKb o₂) x y * TauCeti.Wkp.value 2 uTilde y +
          o₂ * (kernelKb o₂ x y * TauCeti.Wkp.value 2 uTilde y)) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hpde := kernelKb_pde o₂ x y
      calc pderivYY (kernelKb o₂) x y * TauCeti.Wkp.value 2 uTilde y
          = (pderivXX (kernelKb o₂) x y + o₂ * kernelKb o₂ x y) *
              TauCeti.Wkp.value 2 uTilde y := by congr 1; linarith
        _ = pderivXX (kernelKb o₂) x y * TauCeti.Wkp.value 2 uTilde y +
              o₂ * (kernelKb o₂ x y * TauCeti.Wkp.value 2 uTilde y) := by ring
    have hi1 := intervalIntegrable_upper_kernel_mul_L2 (pderivXX (kernelKb o₂))
      (contDiff_pderivX (contDiff_pderivX (contDiff_kernelKb o₂))).continuous
      (TauCeti.Wkp.value 2 uTilde) hxIcc
    have hi2 := (intervalIntegrable_upper_kernel_mul_L2 (kernelKb o₂)
      (contDiff_kernelKb o₂).continuous (TauCeti.Wkp.value 2 uTilde) hxIcc).const_mul o₂
    rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  rw [hint_diff, hibp, hint_pde]
  have hdiag : 2 * pderivX (kernelKb o₂) x x + 2 * pderivY (kernelKb o₂) x x = -o₂ := by
    linarith [pderivX_kernelKb_diag_add_pderivY o₂ x]
  rw [projIcc_of_mem zero_le_one hxIcc] at hw0 hw1
  have hev1 : TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 uTilde)
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = evalH1 (toH1 uTilde) 1 (right_mem_Icc.2 zero_le_one) := by
    rw [TauCeti.Wkp.firstOrder_succ, TauCeti.Wkp.firstOrder_zero, ← toH1_def, ← repH1_def,
      ← evalH1_def]
  rw [hw0, hw1, hev1, show 2 * pderivX (kernelKb o₂) x x + pderivY (kernelKb o₂) x x =
    -o₂ - pderivY (kernelKb o₂) x x by linarith [hdiag] ]
  ring

/-! ### 2. Error operators, `obs2ErrSemigroup`, and `Theorem \ref{Theorem 11wv1}` -/

/-- Elliptic observation-error operator
$E_{\mathrm{obs2}} v = \gamma v - v'' + \eta_2(\cdot)\,v(1)$ on `obs2ErrDomain o₂`. -/
@[expose] def obs2EllipticOp (γ o₂ : ℝ) : L2Unit →ₗ.[ℝ] L2Unit where
  domain := obs2ErrDomain o₂
  toFun :=
    let L : obs2ErrDomain o₂ →ₗ[ℝ] L2Unit :=
      secondDerivL.toLinearMap.comp
        ((obs2RobinH2Submodule o₂).subtype.comp (obs2RobinH2Equiv o₂).symm.toLinearMap)
    let B : obs2ErrDomain o₂ →ₗ[ℝ] L2Unit :=
      { toFun := fun v =>
          evalH1 (toH1 ((obs2RobinH2Equiv o₂).symm v : H2Unit)) 1 (right_mem_Icc.2 zero_le_one) •
            obs2InjectionL2 o₂
        map_add' := fun u v => by
          rw [map_add, Submodule.coe_add, toH1_map_add,
            evalH1_add _ _ (right_mem_Icc.2 zero_le_one), add_smul]
        map_smul' := fun r u => by
          rw [map_smul, Submodule.coe_smul, RingHom.id_apply, toH1_map_smul,
            evalH1_smul _ _ (right_mem_Icc.2 zero_le_one), smul_smul] }
    γ • (obs2ErrDomain o₂).subtype - L + B

@[simp]
theorem obs2EllipticOp_domain (γ o₂ : ℝ) : (obs2EllipticOp γ o₂).domain = obs2ErrDomain o₂ := rfl

theorem obs2EllipticOp_apply (γ o₂ : ℝ) (v : (obs2EllipticOp γ o₂).domain) :
    obs2EllipticOp γ o₂ v =
      γ • (v : L2Unit) - secondDerivL ((obs2RobinH2Equiv o₂).symm ⟨v, v.property⟩ : H2Unit) +
        evalH1 (toH1 ((obs2RobinH2Equiv o₂).symm ⟨v, v.property⟩ : H2Unit)) 1
          (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂ := rfl

/-- Bounded inverse of `obs2EllipticOp γ o₂` when `o₂ + γ ≠ -(nπ)^2`:
$(I - K^b)((o_2 + \gamma)I - \Delta)^{-1}(I + L^b)$. -/
def obs2EllipticOpInv (γ o₂ : ℝ) (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    L2Unit →L[ℝ] L2Unit :=
  (observerBacksteppingEquivL2 o₂).toContinuousLinearMap.comp
    ((ellipticOpInv (o₂ + γ) ho₂γ).comp
      (observerBacksteppingEquivL2 o₂).symm.toContinuousLinearMap)

theorem obs2EllipticOpInv_mem_domain (γ o₂ : ℝ)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) (w : L2Unit) :
    obs2EllipticOpInv γ o₂ ho₂γ w ∈ obs2ErrDomain o₂ := by
  rw [obs2EllipticOpInv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, observerBacksteppingEquivL2_mem_obs2ErrDomain_iff]
  exact ellipticOpInv_mem_neumannDomain (o₂ + γ) ho₂γ _

theorem observerBackstepping_intertwines_ellipticOp (γ o₂ : ℝ) {vTilde : L2Unit}
    (hvTilde : vTilde ∈ neumannDomain) :
    observerBacksteppingEquivL2 o₂ (ellipticOp (o₂ + γ) ⟨vTilde, hvTilde⟩) =
      obs2EllipticOp γ o₂ ⟨observerBacksteppingEquivL2 o₂ vTilde,
        (observerBacksteppingEquivL2_mem_obs2ErrDomain_iff o₂ vTilde).mpr hvTilde⟩ := by
  let uTilde := neumannH2Equiv.symm ⟨vTilde, hvTilde⟩
  have huTilde_tr : neumannTraceL (uTilde : H2Unit) = (0, 0) :=
    (mem_neumannH2Submodule_iff _).mp uTilde.property
  have huTilde_val : TauCeti.Wkp.value 2 (uTilde : H2Unit) = vTilde :=
    value_coe_neumannH2Equiv_symm ⟨vTilde, hvTilde⟩
  let u := observerBacksteppingEquivH2 o₂ (uTilde : H2Unit)
  have hu_mem : u ∈ obs2RobinH2Submodule o₂ :=
    (observerBacksteppingEquivH2_mem_obs2RobinH2Submodule_iff o₂ (uTilde : H2Unit)).mpr
      uTilde.property
  have hu_val : TauCeti.Wkp.value 2 u = observerBacksteppingEquivL2 o₂ vTilde := by
    rw [← huTilde_val]; exact value_observerBacksteppingEquivH2 o₂ (uTilde : H2Unit)
  have hu_eq : (⟨u, hu_mem⟩ : obs2RobinH2Submodule o₂) =
      (obs2RobinH2Equiv o₂).symm ⟨observerBacksteppingEquivL2 o₂ vTilde,
        (observerBacksteppingEquivL2_mem_obs2ErrDomain_iff o₂ vTilde).mpr hvTilde⟩ := by
    apply (obs2RobinH2Equiv o₂).injective
    ext1
    rw [(obs2RobinH2Equiv o₂).apply_symm_apply, coe_obs2RobinH2Equiv_apply, hu_val]
  have hinter := observerBackstepping_intertwines_secondDerivL o₂ (uTilde : H2Unit)
    (congrArg Prod.snd huTilde_tr)
  have hell_eq : ellipticOp (o₂ + γ) ⟨vTilde, hvTilde⟩ =
      γ • vTilde -
        (secondDerivL (uTilde : H2Unit) - o₂ • TauCeti.Wkp.value 2 (uTilde : H2Unit)) := by
    rw [ellipticOp_apply, huTilde_val]
    change (o₂ + γ) • vTilde - secondDerivL (uTilde : H2Unit) = _
    rw [add_smul]; abel
  rw [hell_eq, map_sub, map_smul, hinter, obs2EllipticOp_apply, ← hu_eq]
  change γ • observerBacksteppingEquivL2 o₂ vTilde -
      (secondDerivL u - evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂) =
    γ • observerBacksteppingEquivL2 o₂ vTilde - secondDerivL u +
      evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂
  abel

@[simp]
theorem obs2EllipticOp_comp_obs2EllipticOpInv (γ o₂ : ℝ)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) (w : L2Unit)
    (hmem : obs2EllipticOpInv γ o₂ ho₂γ w ∈ (obs2EllipticOp γ o₂).domain :=
      obs2EllipticOpInv_mem_domain γ o₂ ho₂γ w) :
    obs2EllipticOp γ o₂ ⟨obs2EllipticOpInv γ o₂ ho₂γ w, hmem⟩ = w := by
  let wTilde := (observerBacksteppingEquivL2 o₂).symm w
  let vTilde := ellipticOpInv (o₂ + γ) ho₂γ wTilde
  have hvTilde : vTilde ∈ neumannDomain := ellipticOpInv_mem_neumannDomain (o₂ + γ) ho₂γ wTilde
  have h1 := observerBackstepping_intertwines_ellipticOp γ o₂ hvTilde
  rw [ellipticOp_comp_ellipticOpInv (o₂ + γ) ho₂γ wTilde] at h1
  have h2 : observerBacksteppingEquivL2 o₂ wTilde = w :=
    (observerBacksteppingEquivL2 o₂).apply_symm_apply w
  rw [h2] at h1
  exact h1.symm

theorem obs2EllipticOpInv_comp_obs2EllipticOp (γ o₂ : ℝ)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) (v : (obs2EllipticOp γ o₂).domain) :
    obs2EllipticOpInv γ o₂ ho₂γ (obs2EllipticOp γ o₂ v) = (v : L2Unit) := by
  let vTilde := (observerBacksteppingEquivL2 o₂).symm (v : L2Unit)
  have hvTilde : vTilde ∈ neumannDomain := by
    rw [← observerBacksteppingEquivL2_mem_obs2ErrDomain_iff o₂ vTilde]
    change observerBacksteppingEquivL2 o₂ ((observerBacksteppingEquivL2 o₂).symm (v : L2Unit)) ∈ _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact v.property
  have h1 := observerBackstepping_intertwines_ellipticOp γ o₂ hvTilde
  have hv_eq : (⟨observerBacksteppingEquivL2 o₂ vTilde,
      (observerBacksteppingEquivL2_mem_obs2ErrDomain_iff o₂ vTilde).mpr hvTilde⟩ :
      (obs2EllipticOp γ o₂).domain) = v := by
    ext1; exact (observerBacksteppingEquivL2 o₂).apply_symm_apply (v : L2Unit)
  rw [hv_eq] at h1
  rw [obs2EllipticOpInv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, ← h1,
    ContinuousLinearEquiv.symm_apply_apply, ellipticOpInv_comp_ellipticOp]
  exact (observerBacksteppingEquivL2 o₂).apply_symm_apply (v : L2Unit)

/-- Two-measurement observation error generator on `obs2ErrDomain o₂`. -/
@[expose] def obs2ErrOp (ρ α β γ o₂ : ℝ) (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    L2Unit →ₗ.[ℝ] L2Unit where
  domain := obs2ErrDomain o₂
  toFun :=
    let L : obs2ErrDomain o₂ →ₗ[ℝ] L2Unit :=
      secondDerivL.toLinearMap.comp
        ((obs2RobinH2Submodule o₂).subtype.comp (obs2RobinH2Equiv o₂).symm.toLinearMap)
    let S : obs2ErrDomain o₂ →ₗ[ℝ] L2Unit := (obs2ErrDomain o₂).subtype
    let B : obs2ErrDomain o₂ →ₗ[ℝ] L2Unit :=
      { toFun := fun w =>
          evalH1 (toH1 ((obs2RobinH2Equiv o₂).symm w : H2Unit)) 1 (right_mem_Icc.2 zero_le_one) •
            obs2InjectionL2 o₂
        map_add' := fun u v => by
          rw [map_add, Submodule.coe_add, toH1_map_add,
            evalH1_add _ _ (right_mem_Icc.2 zero_le_one), add_smul]
        map_smul' := fun r u => by
          rw [map_smul, Submodule.coe_smul, RingHom.id_apply, toH1_map_smul,
            evalH1_smul _ _ (right_mem_Icc.2 zero_le_one), smul_smul] }
    L - ρ • S - B + (α * β) • ((obs2EllipticOpInv γ o₂ ho₂γ).toLinearMap.comp S)

@[simp]
theorem obs2ErrOp_domain (ρ α β γ o₂ : ℝ)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    (obs2ErrOp ρ α β γ o₂ ho₂γ).domain = obs2ErrDomain o₂ := rfl

theorem obs2ErrOp_apply (ρ α β γ o₂ : ℝ)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (w : (obs2ErrOp ρ α β γ o₂ ho₂γ).domain) :
    obs2ErrOp ρ α β γ o₂ ho₂γ w =
      secondDerivL ((obs2RobinH2Equiv o₂).symm ⟨w, w.property⟩ : H2Unit) -
        ρ • (w : L2Unit) -
        evalH1 (toH1 ((obs2RobinH2Equiv o₂).symm ⟨w, w.property⟩ : H2Unit)) 1
          (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂ +
        (α * β) • obs2EllipticOpInv γ o₂ ho₂γ (w : L2Unit) := rfl

/-- Operator intertwining for the two-measurement observer: the upper-triangular Volterra
equivalence $I - K^b$ conjugates the target error generator `coupledOp (o₂ + ρ) α β (o₂ + γ)`
onto `obs2ErrOp ρ α β γ o₂`. -/
theorem observerBackstepping_intertwines_obs2ErrOp (ρ α β γ o₂ : ℝ)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) {wTilde : L2Unit}
    (hwTilde : wTilde ∈ neumannDomain) :
    observerBacksteppingEquivL2 o₂ (coupledOp (o₂ + ρ) α β (o₂ + γ) ho₂γ ⟨wTilde, hwTilde⟩) =
      obs2ErrOp ρ α β γ o₂ ho₂γ ⟨observerBacksteppingEquivL2 o₂ wTilde,
        (observerBacksteppingEquivL2_mem_obs2ErrDomain_iff o₂ wTilde).mpr hwTilde⟩ := by
  let uTilde := neumannH2Equiv.symm ⟨wTilde, hwTilde⟩
  have huTilde_tr : neumannTraceL (uTilde : H2Unit) = (0, 0) :=
    (mem_neumannH2Submodule_iff _).mp uTilde.property
  have huTilde_val : TauCeti.Wkp.value 2 (uTilde : H2Unit) = wTilde :=
    value_coe_neumannH2Equiv_symm ⟨wTilde, hwTilde⟩
  let u := observerBacksteppingEquivH2 o₂ (uTilde : H2Unit)
  have hu_mem : u ∈ obs2RobinH2Submodule o₂ :=
    (observerBacksteppingEquivH2_mem_obs2RobinH2Submodule_iff o₂ (uTilde : H2Unit)).mpr
      uTilde.property
  have hu_val : TauCeti.Wkp.value 2 u = observerBacksteppingEquivL2 o₂ wTilde := by
    rw [← huTilde_val]; exact value_observerBacksteppingEquivH2 o₂ (uTilde : H2Unit)
  have hu_eq : (⟨u, hu_mem⟩ : obs2RobinH2Submodule o₂) =
      (obs2RobinH2Equiv o₂).symm ⟨observerBacksteppingEquivL2 o₂ wTilde,
        (observerBacksteppingEquivL2_mem_obs2ErrDomain_iff o₂ wTilde).mpr hwTilde⟩ := by
    apply (obs2RobinH2Equiv o₂).injective
    ext1
    rw [(obs2RobinH2Equiv o₂).apply_symm_apply, coe_obs2RobinH2Equiv_apply, hu_val]
  have hinter := observerBackstepping_intertwines_secondDerivL o₂ (uTilde : H2Unit)
    (congrArg Prod.snd huTilde_tr)
  rw [huTilde_val] at hinter
  have hsplit : coupledOp (o₂ + ρ) α β (o₂ + γ) ho₂γ ⟨wTilde, hwTilde⟩ =
      (secondDerivL (uTilde : H2Unit) - o₂ • wTilde) - ρ • wTilde +
        (α * β) • ellipticOpInv (o₂ + γ) ho₂γ wTilde := by
    rw [coupledOp_apply]
    change secondDerivL (uTilde : H2Unit) - (o₂ + ρ) • wTilde +
      (α * β) • ellipticOpInv (o₂ + γ) ho₂γ wTilde = _
    rw [add_smul]; abel
  rw [hsplit, map_add, map_sub, map_smul, map_smul, hinter, obs2ErrOp_apply, ← hu_eq]
  change (secondDerivL u - evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂) -
      ρ • observerBacksteppingEquivL2 o₂ wTilde +
      (α * β) • observerBacksteppingEquivL2 o₂ (ellipticOpInv (o₂ + γ) ho₂γ wTilde) =
    secondDerivL u - ρ • observerBacksteppingEquivL2 o₂ wTilde -
      evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂ +
      (α * β) • obs2EllipticOpInv γ o₂ ho₂γ (observerBacksteppingEquivL2 o₂ wTilde)
  have hinv_eq : obs2EllipticOpInv γ o₂ ho₂γ (observerBacksteppingEquivL2 o₂ wTilde) =
      observerBacksteppingEquivL2 o₂ (ellipticOpInv (o₂ + γ) ho₂γ wTilde) := by
    rw [obs2EllipticOpInv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [hinv_eq]; abel

/-- The unique $C_0$-semigroup on $L^2(0, 1)$ generated by `obs2ErrOp`, constructed via
similarity transport of the target semigroup `coupledSemigroup (o₂ + ρ) α β (o₂ + γ)`
along `observerBacksteppingEquivL2 o₂`. -/
def obs2ErrSemigroup (ρ α β γ o₂ : ℝ)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    TauCeti.Semigroups.StronglyContinuousSemigroup L2Unit :=
  (coupledSemigroup (o₂ + ρ) α β (o₂ + γ) ho₂γ).similar (observerBacksteppingEquivL2 o₂)

@[simp]
theorem obs2ErrSemigroup_generator (ρ α β γ o₂ : ℝ)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    (obs2ErrSemigroup ρ α β γ o₂ ho₂γ).generator = obs2ErrOp ρ α β γ o₂ ho₂γ := by
  let T := coupledSemigroup (o₂ + ρ) α β (o₂ + γ) ho₂γ
  let e := observerBacksteppingEquivL2 o₂
  have hdom : (obs2ErrSemigroup ρ α β γ o₂ ho₂γ).generator.domain = obs2ErrDomain o₂ := by
    ext w
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain, obs2ErrSemigroup,
      TauCeti.Semigroups.StronglyContinuousSemigroup.mem_similar_domain_iff,
      ← T.generator_domain, coupledSemigroup_generator, coupledOp_domain]
    have hmem : w = e (e.symm w) := (e.apply_symm_apply w).symm
    conv_rhs => rw [hmem]
    exact (observerBacksteppingEquivL2_mem_obs2ErrDomain_iff o₂ (e.symm w)).symm
  refine LinearPMap.ext hdom fun w hw1 hw2 => ?_
  have hw_dom : w ∈ (T.similar e).domain := by
    rwa [← TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
  change (T.similar e).generator ⟨w, hw1⟩ = obs2ErrOp ρ α β γ o₂ ho₂γ ⟨w, hw2⟩
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.similar_generator_apply T e hw_dom]
  have hwTilde_mem : e.symm w ∈ neumannDomain := by
    have h := (T.mem_similar_domain_iff e w).mp hw_dom
    rwa [← T.generator_domain, coupledSemigroup_generator, coupledOp_domain] at h
  have hgen_T : T.generator ⟨e.symm w, by
      rw [T.generator_domain]; exact (T.mem_similar_domain_iff e w).mp hw_dom⟩ =
      coupledOp (o₂ + ρ) α β (o₂ + γ) ho₂γ ⟨e.symm w, hwTilde_mem⟩ :=
    linearPMap_congr_apply_obs2 (coupledSemigroup_generator (o₂ + ρ) α β (o₂ + γ) ho₂γ) _
      hwTilde_mem
  rw [hgen_T]
  have hinter := observerBackstepping_intertwines_obs2ErrOp ρ α β γ o₂ ho₂γ hwTilde_mem
  have heq : (⟨observerBacksteppingEquivL2 o₂ (e.symm w),
      (observerBacksteppingEquivL2_mem_obs2ErrDomain_iff o₂ (e.symm w)).mpr hwTilde_mem⟩ :
      (obs2ErrOp ρ α β γ o₂ ho₂γ).domain) = ⟨w, hw2⟩ := by
    ext1; exact e.apply_symm_apply w
  rw [heq] at hinter
  exact hinter

theorem existsUnique_obs2ErrSemigroup (ρ α β γ o₂ : ℝ)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    ∃! S : TauCeti.Semigroups.StronglyContinuousSemigroup L2Unit,
      S.generator = obs2ErrOp ρ α β γ o₂ ho₂γ :=
  ⟨obs2ErrSemigroup ρ α β γ o₂ ho₂γ, obs2ErrSemigroup_generator ρ α β γ o₂ ho₂γ,
    fun _ hS => TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq
      (hS.trans (obs2ErrSemigroup_generator ρ α β γ o₂ ho₂γ).symm)⟩

/-- Classical backstepping solution correspondence for the two-measurement observer: for every
target initial state `eTilde₀ ∈ neumannDomain`, the target orbit
`eTildeW(t) = coupledSemigroup (o₂ + ρ) α β (o₂ + γ) t eTilde₀` and transformed error orbit
`ew(t) = (I - K^b) eTildeW(t) = obs2ErrSemigroup t ((I - K^b) eTilde₀)` yield classical
$H^2(0, 1)$ solutions of the homogeneous-Neumann target error PDE and the Robin-boundary
observation error PDE on $[0, \infty)$. -/
theorem obs2_classicalSolution_correspondence (ρ α β γ o₂ : ℝ)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) {eTilde₀ : L2Unit}
    (heTilde₀ : eTilde₀ ∈ neumannDomain) :
    let T := coupledSemigroup (o₂ + ρ) α β (o₂ + γ) ho₂γ
    let S := obs2ErrSemigroup ρ α β γ o₂ ho₂γ
    let ew₀ := observerBacksteppingEquivL2 o₂ eTilde₀
    let eTildeW : ℝ → L2Unit := fun t => T.realOperator t eTilde₀
    let ew : ℝ → L2Unit := fun t => S.realOperator t ew₀
    eTildeW 0 = eTilde₀ ∧ ew 0 = ew₀ ∧
    (∀ t : ℝ, 0 ≤ t →
      ∃ (heTildeW_mem : eTildeW t ∈ neumannDomain) (hew_mem : ew t ∈ obs2ErrDomain o₂)
        (heTildeV_mem : β • ellipticOpInv (o₂ + γ) ho₂γ (eTildeW t) ∈ neumannDomain)
        (hev_mem : β • obs2EllipticOpInv γ o₂ ho₂γ (ew t) ∈ obs2ErrDomain o₂),
      let eTildeWH2 : H2Unit := (neumannH2Equiv.symm ⟨eTildeW t, heTildeW_mem⟩ : H2Unit)
      let ewH2 : H2Unit := ((obs2RobinH2Equiv o₂).symm ⟨ew t, hew_mem⟩ : H2Unit)
      let eTildeV : L2Unit := β • ellipticOpInv (o₂ + γ) ho₂γ (eTildeW t)
      let ev : L2Unit := β • obs2EllipticOpInv γ o₂ ho₂γ (ew t)
      let eTildeVH2 : H2Unit := (neumannH2Equiv.symm ⟨eTildeV, heTildeV_mem⟩ : H2Unit)
      let evH2 : H2Unit := ((obs2RobinH2Equiv o₂).symm ⟨ev, hev_mem⟩ : H2Unit)
      ew t = eTildeW t - volterraKbCLM o₂ (eTildeW t) ∧
      ev = eTildeV - volterraKbCLM o₂ eTildeV ∧
      HasDerivWithinAt eTildeW
        (secondDerivL eTildeWH2 - (o₂ + ρ) • eTildeW t + α • eTildeV) (Set.Ici 0) t ∧
      secondDerivL eTildeVH2 - (o₂ + γ) • eTildeV + β • eTildeW t = 0 ∧
      neumannTraceL eTildeWH2 = (0, 0) ∧
      neumannTraceL eTildeVH2 = (0, 0) ∧
      HasDerivWithinAt ew
        (secondDerivL ewH2 - ρ • ew t + α • ev -
          evalH1 (toH1 ewH2) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂)
        (Set.Ici 0) t ∧
      secondDerivL evH2 - γ • ev + β • ew t -
        evalH1 (toH1 evH2) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂ = 0 ∧
      neumannTraceL ewH2 =
        (0, -obs2BdryGain o₂ * evalH1 (toH1 ewH2) 1 (right_mem_Icc.2 zero_le_one)) ∧
      neumannTraceL evH2 =
        (0, -obs2BdryGain o₂ * evalH1 (toH1 evH2) 1 (right_mem_Icc.2 zero_le_one))) := by
  intro T S ew₀ eTildeW ew
  have heTilde₀T : eTilde₀ ∈ T.domain := by
    rw [← T.generator_domain, coupledSemigroup_generator]; exact heTilde₀
  have hew₀_mem : ew₀ ∈ obs2ErrDomain o₂ :=
    (observerBacksteppingEquivL2_mem_obs2ErrDomain_iff o₂ eTilde₀).mpr heTilde₀
  have hew₀S : ew₀ ∈ S.domain := by
    rw [← S.generator_domain, obs2ErrSemigroup_generator]; exact hew₀_mem
  have hew_eq : ∀ t : ℝ, ew t = observerBacksteppingEquivL2 o₂ (eTildeW t) := fun t => by
    dsimp only [ew, eTildeW, ew₀, S, obs2ErrSemigroup]
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.similar_realOperator_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨T.realOperator_zero_apply eTilde₀, S.realOperator_zero_apply ew₀, fun t ht => ?_⟩
  have heTildeW_mem : eTildeW t ∈ neumannDomain := by
    have hm := T.realOperator_mem_domain (s := t) heTilde₀T
    rwa [← T.generator_domain, coupledSemigroup_generator] at hm
  have hew_mem : ew t ∈ obs2ErrDomain o₂ := by
    rw [hew_eq t]
    exact (observerBacksteppingEquivL2_mem_obs2ErrDomain_iff o₂ (eTildeW t)).mpr heTildeW_mem
  have heTildeV_mem : β • ellipticOpInv (o₂ + γ) ho₂γ (eTildeW t) ∈ neumannDomain :=
    neumannDomain.smul_mem β (ellipticOpInv_mem_neumannDomain (o₂ + γ) ho₂γ (eTildeW t))
  have hev_mem : β • obs2EllipticOpInv γ o₂ ho₂γ (ew t) ∈ obs2ErrDomain o₂ :=
    (obs2ErrDomain o₂).smul_mem β (obs2EllipticOpInv_mem_domain γ o₂ ho₂γ (ew t))
  refine ⟨heTildeW_mem, hew_mem, heTildeV_mem, hev_mem, ?_⟩
  dsimp only
  set eTildeWH2 : H2Unit := (neumannH2Equiv.symm ⟨eTildeW t, heTildeW_mem⟩ : H2Unit)
  set ewH2 : H2Unit := ((obs2RobinH2Equiv o₂).symm ⟨ew t, hew_mem⟩ : H2Unit)
  set eTildeV : L2Unit := β • ellipticOpInv (o₂ + γ) ho₂γ (eTildeW t)
  set ev : L2Unit := β • obs2EllipticOpInv γ o₂ ho₂γ (ew t)
  set eTildeVH2 : H2Unit := (neumannH2Equiv.symm ⟨eTildeV, heTildeV_mem⟩ : H2Unit)
  set evH2 : H2Unit := ((obs2RobinH2Equiv o₂).symm ⟨ev, hev_mem⟩ : H2Unit)
  have hev_back : ev = eTildeV - volterraKbCLM o₂ eTildeV := by
    dsimp only [ev, eTildeV]
    rw [hew_eq t, obs2EllipticOpInv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      ← (observerBacksteppingEquivL2 o₂).map_smul, observerBacksteppingEquivL2_apply]
  have hderiv_eTildeW : HasDerivWithinAt eTildeW
      (secondDerivL eTildeWH2 - (o₂ + ρ) • eTildeW t + α • eTildeV) (Set.Ici 0) t := by
    have h1 := T.realOperator_hasDerivWithinAt_Ici ⟨eTilde₀, heTilde₀T⟩ ht
    have hgen_eq : T.generator ⟨eTildeW t, by
        rw [T.generator_domain]; exact T.realOperator_mem_domain heTilde₀T⟩ =
        coupledOp (o₂ + ρ) α β (o₂ + γ) ho₂γ ⟨eTildeW t, heTildeW_mem⟩ :=
      linearPMap_congr_apply_obs2 (coupledSemigroup_generator (o₂ + ρ) α β (o₂ + γ) ho₂γ) _
        heTildeW_mem
    rw [hgen_eq, coupledOp_apply] at h1
    have hlap : laplacianNeumann ⟨eTildeW t, heTildeW_mem⟩ = secondDerivL eTildeWH2 := rfl
    have hsmul : (α * β) • ellipticOpInv (o₂ + γ) ho₂γ (eTildeW t) = α • eTildeV := by
      dsimp only [eTildeV]; rw [smul_smul]
    rw [hlap, hsmul] at h1
    exact h1
  have hell_eTildeV : secondDerivL eTildeVH2 - (o₂ + γ) • eTildeV + β • eTildeW t = 0 := by
    have heq := ellipticOp_comp_ellipticOpInv (o₂ + γ) ho₂γ (eTildeW t)
    rw [ellipticOp_apply] at heq
    have hs := congrArg (fun z : L2Unit => β • z) heq
    rw [smul_sub, smul_comm β (o₂ + γ) _] at hs
    have hlap : β • laplacianNeumann ⟨ellipticOpInv (o₂ + γ) ho₂γ (eTildeW t),
        ellipticOpInv_mem_neumannDomain (o₂ + γ) ho₂γ (eTildeW t)⟩ = secondDerivL eTildeVH2 := by
      have hv_coe : (⟨eTildeV, heTildeV_mem⟩ : neumannDomain) =
          β • ⟨ellipticOpInv (o₂ + γ) ho₂γ (eTildeW t),
            ellipticOpInv_mem_neumannDomain (o₂ + γ) ho₂γ (eTildeW t)⟩ := rfl
      have hsymm : (neumannH2Equiv.symm ⟨eTildeV, heTildeV_mem⟩ : H2Unit) =
          β • (neumannH2Equiv.symm ⟨ellipticOpInv (o₂ + γ) ho₂γ (eTildeW t),
            ellipticOpInv_mem_neumannDomain (o₂ + γ) ho₂γ (eTildeW t)⟩ : H2Unit) := by
        rw [hv_coe, map_smul]; rfl
      rw [show eTildeVH2 = (neumannH2Equiv.symm ⟨eTildeV, heTildeV_mem⟩ : H2Unit) from rfl,
        hsymm, map_smul]
      rfl
    rw [hlap] at hs
    rw [← hs]
    abel
  have htr_eTildeW : neumannTraceL eTildeWH2 = (0, 0) :=
    (mem_neumannH2Submodule_iff eTildeWH2).mp
      (neumannH2Equiv.symm ⟨eTildeW t, heTildeW_mem⟩).property
  have htr_eTildeV : neumannTraceL eTildeVH2 = (0, 0) :=
    (mem_neumannH2Submodule_iff eTildeVH2).mp
      (neumannH2Equiv.symm ⟨eTildeV, heTildeV_mem⟩).property
  have hderiv_ew : HasDerivWithinAt ew
      (secondDerivL ewH2 - ρ • ew t + α • ev -
        evalH1 (toH1 ewH2) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂)
      (Set.Ici 0) t := by
    have h1 := S.realOperator_hasDerivWithinAt_Ici ⟨ew₀, hew₀S⟩ ht
    have hgen_eq : S.generator ⟨ew t, by
        rw [S.generator_domain]; exact S.realOperator_mem_domain hew₀S⟩ =
        obs2ErrOp ρ α β γ o₂ ho₂γ ⟨ew t, hew_mem⟩ :=
      linearPMap_congr_apply_obs2 (obs2ErrSemigroup_generator ρ α β γ o₂ ho₂γ) _ hew_mem
    rw [hgen_eq, obs2ErrOp_apply] at h1
    have hsmul : (α * β) • obs2EllipticOpInv γ o₂ ho₂γ (ew t) = α • ev := by
      dsimp only [ev]; rw [smul_smul]
    rw [hsmul] at h1
    have hrew : secondDerivL ewH2 - ρ • ew t -
        evalH1 (toH1 ewH2) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂ + α • ev =
        secondDerivL ewH2 - ρ • ew t + α • ev -
        evalH1 (toH1 ewH2) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂ := by abel
    rwa [hrew] at h1
  have hell_ev : secondDerivL evH2 - γ • ev + β • ew t -
      evalH1 (toH1 evH2) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂ = 0 := by
    let u₀ : L2Unit := obs2EllipticOpInv γ o₂ ho₂γ (ew t)
    have hu₀_mem : u₀ ∈ obs2ErrDomain o₂ := obs2EllipticOpInv_mem_domain γ o₂ ho₂γ (ew t)
    have heq := obs2EllipticOp_comp_obs2EllipticOpInv γ o₂ ho₂γ (ew t) hu₀_mem
    rw [obs2EllipticOp_apply] at heq
    dsimp only at heq
    have hs := congrArg (fun z : L2Unit => β • z) heq
    rw [smul_add, smul_sub, smul_comm β γ _] at hs
    have hsymm : (obs2RobinH2Equiv o₂).symm ⟨ev, hev_mem⟩ =
        β • (obs2RobinH2Equiv o₂).symm ⟨u₀, hu₀_mem⟩ := by
      have hv_coe : (⟨ev, hev_mem⟩ : obs2ErrDomain o₂) = β • ⟨u₀, hu₀_mem⟩ := rfl
      rw [hv_coe, map_smul]
    have hlap : β • secondDerivL ((obs2RobinH2Equiv o₂).symm ⟨u₀, hu₀_mem⟩ : H2Unit) =
        secondDerivL evH2 := by
      rw [show evH2 = ((obs2RobinH2Equiv o₂).symm ⟨ev, hev_mem⟩ : H2Unit) from rfl, hsymm]
      change β • secondDerivL _ = secondDerivL (β • _)
      rw [map_smul]
    have heval_smul : β • (evalH1 (toH1 ((obs2RobinH2Equiv o₂).symm ⟨u₀, hu₀_mem⟩ : H2Unit)) 1
        (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂) =
        evalH1 (toH1 evH2) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂ := by
      rw [smul_smul]
      congr 1
      rw [show evH2 = ((obs2RobinH2Equiv o₂).symm ⟨ev, hev_mem⟩ : H2Unit) from rfl, hsymm]
      change β * evalH1 (toH1 _) 1 _ = evalH1 (toH1 (β • _)) 1 _
      exact (evalH1_toH1_smul β _ (right_mem_Icc.2 zero_le_one)).symm
    change γ • (β • u₀) - β • secondDerivL ((obs2RobinH2Equiv o₂).symm ⟨u₀, hu₀_mem⟩ : H2Unit) +
        β • (evalH1 (toH1 ((obs2RobinH2Equiv o₂).symm ⟨u₀, hu₀_mem⟩ : H2Unit)) 1
          (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂) = β • ew t at hs
    rw [hlap, heval_smul] at hs
    change γ • ev - secondDerivL evH2 +
        evalH1 (toH1 evH2) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂ = β • ew t at hs
    rw [← hs]
    abel
  have htr_ew : neumannTraceL ewH2 =
      (0, -obs2BdryGain o₂ * evalH1 (toH1 ewH2) 1 (right_mem_Icc.2 zero_le_one)) := by
    have hm := (mem_obs2RobinH2Submodule_iff o₂ ewH2).mp
      ((obs2RobinH2Equiv o₂).symm ⟨ew t, hew_mem⟩).property
    exact Prod.ext hm.1 hm.2
  have htr_ev : neumannTraceL evH2 =
      (0, -obs2BdryGain o₂ * evalH1 (toH1 evH2) 1 (right_mem_Icc.2 zero_le_one)) := by
    have hm := (mem_obs2RobinH2Submodule_iff o₂ evH2).mp
      ((obs2RobinH2Equiv o₂).symm ⟨ev, hev_mem⟩).property
    exact Prod.ext hm.1 hm.2
  exact ⟨hew_eq t, hev_back, hderiv_eTildeW, hell_eTildeV, htr_eTildeW, htr_eTildeV, hderiv_ew,
    hell_ev, htr_ew, htr_ev⟩

/-! ### 3. Exponential stability criterion \eqref{critera for c1}, counterexamples,
and §3.3 witness -/

/-- Exact spectral exponential stability characterization for `obs2ErrSemigroup`. -/
theorem obs2ErrSemigroup_isUniformlyExponentiallyStable_iff (ρ α β γ o₂ : ℝ)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    (obs2ErrSemigroup ρ α β γ o₂ ho₂γ).IsUniformlyExponentiallyStable ↔
      ∀ n : ℕ, coupledEigenvalue (o₂ + ρ) α β (o₂ + γ) n < 0 := by
  rw [obs2ErrSemigroup,
    TauCeti.Semigroups.StronglyContinuousSemigroup.isUniformlyExponentiallyStable_similar]
  exact coupledSemigroup_isUniformlyExponentiallyStable_iff (o₂ + ρ) α β (o₂ + γ) ho₂γ

/-- Under `0 < o₂ + γ` and `0 ≤ α * β`, `obs2ErrSemigroup` is uniformly exponentially stable if
and only if `α * β < (o₂ + ρ) * (o₂ + γ)`. -/
theorem obs2ErrSemigroup_isUniformlyExponentiallyStable_iff_of_pos (ρ α β γ o₂ : ℝ)
    (ho₂γ_pos : 0 < o₂ + γ) (hαβ : 0 ≤ α * β) :
    let ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
      linarith [sq_nonneg ((n : ℝ) * Real.pi)]
    (obs2ErrSemigroup ρ α β γ o₂ ho₂γ).IsUniformlyExponentiallyStable ↔
      α * β < (o₂ + ρ) * (o₂ + γ) := by
  intro ho₂γ
  have hrep := (coupledSemigroup_isUniformlyExponentiallyStable_iff_of_pos
    (o₂ + ρ) α β (o₂ + γ) ho₂γ_pos hαβ).2.1
  rw [obs2ErrSemigroup,
    TauCeti.Semigroups.StronglyContinuousSemigroup.isUniformlyExponentiallyStable_similar, hrep,
    div_lt_iff₀ ho₂γ_pos]

/-- Counterexample (`o₂ + γ < 0`, `α * β > 0`) showing that `α * β < (o₂ + ρ) * (o₂ + γ)` alone
does not imply exponential stability of `obs2ErrSemigroup` when `o₂ + γ < 0`: for
`ρ = -3, α = 1, β = 1, γ = -2, o₂ = 1`, we have `(o₂ + ρ)(o₂ + γ) = 2 > 1 = α * β` and
`o₂ + γ = -1 ≠ -(nπ)^2`, yet `λ̃₀ = 1 > 0`. -/
theorem obs2_counterexample_neg_shifted_gamma :
    ∃ (ρ α β γ o₂ : ℝ) (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2),
      0 < o₂ ∧ α ≠ 0 ∧ β ≠ 0 ∧ (∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) ∧
        α * β < (o₂ + ρ) * (o₂ + γ) ∧
        0 < coupledEigenvalue (o₂ + ρ) α β (o₂ + γ) 0 ∧
        ¬ (obs2ErrSemigroup ρ α β γ o₂ ho₂γ).IsUniformlyExponentiallyStable := by
  have hγ : ∀ n : ℕ, (-2 : ℝ) ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num at h
    · have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have h3 : (3 : ℝ) < (n : ℝ) * Real.pi := by nlinarith
      have hsq : (9 : ℝ) < ((n : ℝ) * Real.pi) ^ 2 := by nlinarith
      linarith
  have ho₂γ : ∀ n : ℕ, (1 : ℝ) + (-2 : ℝ) ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num at h
    · have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have h3 : (3 : ℝ) < (n : ℝ) * Real.pi := by nlinarith
      have hsq : (9 : ℝ) < ((n : ℝ) * Real.pi) ^ 2 := by nlinarith
      linarith
  have hlam0 : 0 < coupledEigenvalue ((1 : ℝ) + (-3 : ℝ)) 1 1 ((1 : ℝ) + (-2 : ℝ)) 0 := by
    simp only [coupledEigenvalue_def, Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, sub_zero]
    norm_num
  refine ⟨-3, 1, 1, -2, 1, ho₂γ, by norm_num, by norm_num, by norm_num, hγ, by norm_num, hlam0, ?_⟩
  rw [obs2ErrSemigroup_isUniformlyExponentiallyStable_iff]
  push Not
  exact ⟨0, hlam0.le⟩

/-- Counterexample (`o₂ + γ > 0`, `α * β < 0`) showing that `α * β < (o₂ + ρ) * (o₂ + γ)` alone
does not imply exponential stability of `obs2ErrSemigroup` when `α * β < 0`: for
`ρ = -151, α = 1, β = -1000, γ = 1, o₂ = 1`, we have `0 < o₂`, `0 < γ`, `0 < o₂ + γ`, and
`(o₂ + ρ)(o₂ + γ) = -300 > -1000 = α * β`, yet `λ̃₁ > 49 > 0`. -/
theorem obs2_counterexample_neg_coupling :
    ∃ (ρ α β γ o₂ : ℝ) (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2),
      0 < o₂ ∧ 0 < γ ∧ 0 < o₂ + γ ∧ α ≠ 0 ∧ β ≠ 0 ∧
        α * β < (o₂ + ρ) * (o₂ + γ) ∧
        0 < coupledEigenvalue (o₂ + ρ) α β (o₂ + γ) 1 ∧
        ¬ (obs2ErrSemigroup ρ α β γ o₂ ho₂γ).IsUniformlyExponentiallyStable := by
  have ho₂γ : ∀ n : ℕ, (1 : ℝ) + (1 : ℝ) ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
    linarith [sq_nonneg ((n : ℝ) * Real.pi)]
  have hlam1 : 0 < coupledEigenvalue ((1 : ℝ) + (-151 : ℝ)) 1 (-1000) ((1 : ℝ) + (1 : ℝ)) 1 := by
    have hpi1 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : Real.pi < (4 : ℝ) := Real.pi_lt_four
    have hsq1 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hsq2 : Real.pi ^ 2 < (16 : ℝ) := by nlinarith
    have hdiv : (-100 : ℝ) < -1000 / (2 + Real.pi ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    simp only [coupledEigenvalue_def, Nat.cast_one, one_mul]
    linarith
  refine ⟨-151, 1, -1000, 1, 1, ho₂γ, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hlam1, ?_⟩
  rw [obs2ErrSemigroup_isUniformlyExponentiallyStable_iff]
  push Not
  exact ⟨1, hlam1.le⟩

/-- Two-measurement simulation parameter witness (`γ = 1, ρ = 1/2, α = 1, β = 1`): the open-loop
system is unstable (`λ₀ = 1/2 > 0`), whereas observer gain `o₂ = 5` satisfies
`α * β < (o₂ + ρ) * (o₂ + γ)` and yields uniform exponential stability of `obs2ErrSemigroup`. -/
theorem obs2_sim_witness :
    let hγ : ∀ n : ℕ, (1 : ℝ) ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
      linarith [sq_nonneg ((n : ℝ) * Real.pi)]
    let ho₂γ : ∀ n : ℕ, (5 : ℝ) + 1 ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
      linarith [sq_nonneg ((n : ℝ) * Real.pi)]
    ¬ (coupledSemigroup (1 / 2) 1 1 1 hγ).IsUniformlyExponentiallyStable ∧
      (1 : ℝ) * 1 < (5 + 1 / 2) * (5 + 1) ∧
      (obs2ErrSemigroup (1 / 2) 1 1 1 5 ho₂γ).IsUniformlyExponentiallyStable := by
  intro hγ ho₂γ
  have hopen : ¬ (coupledSemigroup (1 / 2) 1 1 1 hγ).IsUniformlyExponentiallyStable := by
    rw [coupledSemigroup_isUniformlyExponentiallyStable_iff]
    push Not
    refine ⟨0, ?_⟩
    simp only [coupledEigenvalue_def, Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, sub_zero]
    norm_num
  have hcond : (1 : ℝ) * 1 < (5 + 1 / 2) * (5 + 1) := by norm_num
  have hstab := (obs2ErrSemigroup_isUniformlyExponentiallyStable_iff_of_pos
    (1 / 2) 1 1 1 5 (by norm_num) (by norm_num)).mpr hcond
  exact ⟨hopen, hcond, hstab⟩

end Papers.arxiv_2309_00093

end
