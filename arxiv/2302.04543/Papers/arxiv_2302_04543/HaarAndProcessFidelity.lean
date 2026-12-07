module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Janković, Jean-Gabriel Hartmann,
   Mario Ruben, Paul-Antoine Hervieux, "Noisy Qudit vs Multiple Qubits : Conditions on Gate
   Efficiency for Enhancing Fidelity", arXiv:2302.04543 (v4), https://arxiv.org/abs/2302.04543,
   DOI: https://doi.org/10.1038/s41534-024-00829-6. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04543.Defs
public import Papers.arxiv_2302_04543.FluctuationDissipation
public import Papers.arxiv_2302_04543.SingleQuditAGI
public import Papers.arxiv_2302_04543.QuditVsQubits

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Instances.Matrix

/-!
# Haar Averaging, Averaged Fluctuation-Dissipation, and Process Infidelity

Formalization of Section 2.4 (`L401–L432`) and Appendix A.4 (`L871–L906`) of `arXiv:2302.04543v4`
(Janković, Hartmann, Ruben, Hervieux, *Noisy Qudit vs Multiple Qubits : Conditions on Gate
Efficiency for Enhancing Fidelity*) inside `Papers.arxiv_2302_04543` under standard Lean axioms.

## Main declarations

* `integral_unitaryGroup_re_trace_conj_mul_conjTranspose_mul_self`,
  `integral_unitaryGroup_normSq_trace_conj_mul_eq`, `integral_unitaryGroup_collapseVariance`:
  Haar first- and second-moment trace contractions and the averaged collapse-operator variance
  `\int d\rho \, \Delta_\rho L = c_d(L)` (`eq:haarmean`, `eq:haarmeanfull`, Appendix A.4).
* `averageGateFidelity_dissipatorOp_one`,
  `integral_interval_integral_unitaryGroup_collapseVariance`,
  `integral_unitaryGroup_deriv_infidelity_eq_quditAGISlope`,
  `deriv_averageGateInfidelity_unitaryEvol_eq_haar_integral`: reconciliation of the Haar-averaged
  first-order state-infidelity derivative from the fluctuation-dissipation theorem with the
  exact average gate infidelity slope for arbitrary Hermitian Hamiltonians (`L405`).
* `processInfidelity_eq_horodecki`, `hasDerivAt_processInfidelity_expLindbladPropagator`,
  `quditProcessSlope_spinJz`, `hasDerivAt_processInfidelity_expLindbladPropagator_spinJz`,
  `quditProcessSlope_quditLocalOp`: Horodecki proportionality between process/entanglement
  infidelity and average gate infidelity, single-qudit process slope, and spin-`j` pure dephasing
  formula `((d^2 - 1) / 12)` (`L416–L425`, `eq:process_Jz`).
* `hasDerivAt_processFidelity_expMultiLindbladPropagator`,
  `hasDerivAt_processInfidelity_expMultiLindbladPropagator`,
  `hasDerivAt_averageGateInfidelity_expMultiLindbladPropagator`: first-order multi-channel
  Lindblad semigroup process-infidelity and average-gate-infidelity derivatives for arbitrary
  Hermitian Hamiltonians `H`.
* `hasDerivAt_processInfidelity_expMultiLindbladPropagator_qudits_inhomog`,
  `hasDerivAt_processInfidelity_expMultiLindbladPropagator_qudits`,
  `hasDerivAt_averageGateInfidelity_expMultiLindbladPropagator_qudits`,
  `hasDerivAt_averageGateInfidelity_expMultiLindbladPropagator_qudits_homog`,
  `hasDerivAt_averageGateInfidelity_expMultiLindbladPropagator_qubits`,
  `hasDerivAt_processInfidelity_expMultiLindbladPropagator_qubits`: arbitrary-`H` multi-qudit and
  multi-qubit specializations (`eq:d^Ngene`, `eq:avEqubits`, `L418`, `eq:process_Jz_qubits`).
-/

public section

noncomputable section

open MeasureTheory NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_2302_04543

/-! ### 1. Haar first- and second-moment collapse-operator variance -/

section HaarCollapseAverage

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma integrable_unitaryGroup_trace_conj_mul (ρ A : Matrix d d ℂ) :
    Integrable
      (fun V : Matrix.unitaryGroup d ℂ ↦
        ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ * A).trace)
      (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) :=
  TauCeti.integrable_continuousMap (Matrix.unitaryGroup d ℂ)
    ⟨_, ((Matrix.continuous_unitaryGroup_conj ρ).mul continuous_const).matrix_trace⟩

private lemma integrable_unitaryGroup_re_trace_conj_mul (ρ A : Matrix d d ℂ) :
    Integrable
      (fun V : Matrix.unitaryGroup d ℂ ↦
        RCLike.re (((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) * A).trace)
      (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) :=
  TauCeti.integrable_continuousMap (Matrix.unitaryGroup d ℂ)
    ⟨_, Complex.continuous_re.comp
      (((Matrix.continuous_unitaryGroup_conj ρ).mul continuous_const).matrix_trace)⟩

private lemma integrable_unitaryGroup_normSq_trace_conj_mul (ρ A : Matrix d d ℂ) :
    Integrable
      (fun V : Matrix.unitaryGroup d ℂ ↦
        ‖((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ * A).trace‖ ^ 2)
      (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) :=
  TauCeti.integrable_continuousMap (Matrix.unitaryGroup d ℂ)
    ⟨_, ((((Matrix.continuous_unitaryGroup_conj ρ).mul continuous_const).matrix_trace).norm).pow
      2⟩

/-- First-moment Haar trace average (`eq:haarmean`): for any pure state `ρ`,
`\int dV \, \mathrm{Re}\,\mathrm{Tr}((V \rho V^\dagger) L^\dagger L) =`
`|d|^{-1} \mathrm{Re}\,\mathrm{Tr}(L^\dagger L)`. -/
theorem integral_unitaryGroup_re_trace_conj_mul_conjTranspose_mul_self [Nonempty d]
    {ρ : Matrix d d ℂ} (hρ : IsPureState ρ) (L : Matrix d d ℂ) :
    (∫ V : Matrix.unitaryGroup d ℂ,
        RCLike.re (((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) * (Lᴴ * L)).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      (Fintype.card d : ℝ)⁻¹ * RCLike.re (Lᴴ * L).trace := by
  have hint := integrable_unitaryGroup_trace_conj_mul ρ (Lᴴ * L)
  have hre :
      (∫ V : Matrix.unitaryGroup d ℂ,
          RCLike.re (((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ) * (Lᴴ * L)).trace
          ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
        Complex.re (∫ V : Matrix.unitaryGroup d ℂ,
          ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ * (Lᴴ * L)).trace
          ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) := by
    simpa [Complex.reCLM_apply, RCLike.re_to_complex] using
      Complex.reCLM.integral_comp_comm hint
  rw [hre, Matrix.integral_unitaryGroup_trace_conj_mul ρ (Lᴴ * L), hρ.trace, mul_one]
  have hinv : (Fintype.card d : ℂ)⁻¹ = (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hinv, Complex.re_ofReal_mul, RCLike.re_to_complex]

/-- Pure-state second-moment Haar trace contraction (`L902`):
`\int dV \, |\mathrm{Tr}(V \rho V^\dagger L)|^2 =`
`(|d| (|d| + 1))^{-1} (\mathrm{Re}\,\mathrm{Tr}(L^\dagger L) + |\mathrm{Tr}(L)|^2)`. -/
theorem integral_unitaryGroup_normSq_trace_conj_mul_eq [Nonempty d]
    {ρ : Matrix d d ℂ} (hρ : IsPureState ρ) (L : Matrix d d ℂ) :
    (∫ V : Matrix.unitaryGroup d ℂ,
        ‖((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ * L).trace‖ ^ 2
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      ((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1))⁻¹ *
        (RCLike.re (Lᴴ * L).trace + ‖L.trace‖ ^ 2) :=
  Matrix.integral_unitaryGroup_normSq_trace_conj_mul hρ.isHermitian hρ.trace hρ.mul_self L

/-- Exact Haar-averaged collapse-operator variance (`eq:haarmeanfull`, `L410`):
`\int dV \, \Delta_{V \rho V^\dagger} L = \mathrm{quditAGISlope}\ L`. -/
theorem integral_unitaryGroup_collapseVariance [Nonempty d]
    {ρ : Matrix d d ℂ} (hρ : IsPureState ρ) (L : Matrix d d ℂ) :
    (∫ V : Matrix.unitaryGroup d ℂ,
        collapseVariance L ((V : Matrix d d ℂ) * ρ * (V : Matrix d d ℂ)ᴴ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      quditAGISlope L := by
  simp_rw [collapseVariance_def]
  rw [integral_sub (integrable_unitaryGroup_re_trace_conj_mul ρ (Lᴴ * L))
    (integrable_unitaryGroup_normSq_trace_conj_mul ρ L)]
  rw [integral_unitaryGroup_re_trace_conj_mul_conjTranspose_mul_self hρ L,
    integral_unitaryGroup_normSq_trace_conj_mul_eq hρ L, quditAGISlope_def]
  have hd : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdp1 : (Fintype.card d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd, hdp1]
  ring

end HaarCollapseAverage

/-! ### 2. Averaged fluctuation-dissipation reconciliation (`L405`) -/

section AveragedFluctuationDissipation

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Average gate fidelity of the pure dissipator superoperator `dissipatorOp L` relative to the
identity gate equals `-quditAGISlope L`. -/
theorem averageGateFidelity_dissipatorOp_one [Nonempty d] (L : Matrix d d ℂ) :
    Matrix.averageGateFidelity (dissipatorOp L) 1 = -quditAGISlope L := by
  let i₀ : d := Classical.arbitrary d
  let ρ₀ : Matrix d d ℂ := Matrix.single i₀ i₀ (1 : ℂ)
  have hρ₀ : IsPureState ρ₀ := isPureState_single i₀
  rw [Matrix.averageGateFidelity_eq_integral (dissipatorOp L) 1 hρ₀.trace hρ₀.mul_self]
  have hintegrand :
      (fun V : Matrix.unitaryGroup d ℂ ↦
          RCLike.re
            (((1 : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) *
              ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) *
              ((1 : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)ᴴ *
              dissipatorOp L ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ)).trace) =
        fun V : Matrix.unitaryGroup d ℂ ↦
          -collapseVariance L ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) := by
    funext V
    have hV : IsPureState ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ) :=
      hρ₀.conj_unitary V
    have hneg := neg_re_trace_mul_dissipatorTerm_of_pure L hV
    simp only [OneMemClass.coe_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
      dissipatorOp_apply]
    linarith
  rw [hintegrand, integral_neg, integral_unitaryGroup_collapseVariance hρ₀ L]

/-- Time-integrated Haar-averaged collapse variance along any Hermitian unitary trajectory
`U(s) = \exp(-i s H)` equals `t * quditAGISlope L` (`L405`). -/
theorem integral_interval_integral_unitaryGroup_collapseVariance [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {ρ₀ : Matrix d d ℂ} (hρ₀ : IsPureState ρ₀)
    (L : Matrix d d ℂ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t,
        ∫ V : Matrix.unitaryGroup d ℂ,
          collapseVariance L
            (Matrix.unitaryChannel (unitaryEvol H s)
              ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ))
          ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      t * quditAGISlope L := by
  have hinner (s : ℝ) :
      (∫ V : Matrix.unitaryGroup d ℂ,
          collapseVariance L
            (Matrix.unitaryChannel (unitaryEvol H s)
              ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ))
          ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
        quditAGISlope L := by
    let Us : Matrix.unitaryGroup d ℂ := unitaryEvolUnitary hH s
    have hfun :
        (fun V : Matrix.unitaryGroup d ℂ ↦
            collapseVariance L
              (Matrix.unitaryChannel (unitaryEvol H s)
                ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ))) =
          fun V : Matrix.unitaryGroup d ℂ ↦
            collapseVariance L
              (((Us * V : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) * ρ₀ *
                ((Us * V : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)ᴴ) := by
      funext V
      simp only [Us, Matrix.unitaryChannel_apply, Submonoid.coe_mul, coe_unitaryEvolUnitary,
        Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hfun,
      Matrix.integral_unitaryGroup_mul_left
        (fun W : Matrix.unitaryGroup d ℂ ↦
          collapseVariance L ((W : Matrix d d ℂ) * ρ₀ * (W : Matrix d d ℂ)ᴴ)) Us,
      integral_unitaryGroup_collapseVariance hρ₀ L]
  simp_rw [hinner]
  simp [intervalIntegral.integral_const, smul_eq_mul]

/-- Haar average of the time-integrated collapse variance
`\int dV \int_0^t ds \, \Delta_{U(s) V \rho_0 V^\dagger U(s)^\dagger} L = t * quditAGISlope L`,
establishing Fubini exchange with `integral_interval_integral_unitaryGroup_collapseVariance`. -/
theorem integral_unitaryGroup_deriv_infidelity_eq_quditAGISlope [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {ρ₀ : Matrix d d ℂ} (hρ₀ : IsPureState ρ₀)
    (L : Matrix d d ℂ) (t : ℝ) :
    (∫ V : Matrix.unitaryGroup d ℂ,
        (∫ s in (0 : ℝ)..t,
          collapseVariance L
            (Matrix.unitaryChannel (unitaryEvol H s)
              ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ)))
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      t * quditAGISlope L := by
  let f : ℝ → Matrix.unitaryGroup d ℂ → ℝ := fun s V ↦
    collapseVariance L
      (Matrix.unitaryChannel (unitaryEvol H s) ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ))
  have hf_cont : Continuous (Function.uncurry f) := by
    let +nondep : NormedAlgebra ℚ (Matrix d d ℂ) := .restrictScalars ℚ ℂ _
    have hU : Continuous (fun p : ℝ × Matrix.unitaryGroup d ℂ ↦ unitaryEvol H p.1) := by
      simp only [unitaryEvol_def]
      fun_prop
    have hV : Continuous (fun p : ℝ × Matrix.unitaryGroup d ℂ ↦
        ((p.2 : Matrix d d ℂ) * ρ₀ * (p.2 : Matrix d d ℂ)ᴴ)) :=
      (Matrix.continuous_unitaryGroup_conj ρ₀).comp continuous_snd
    have hσ : Continuous (fun p : ℝ × Matrix.unitaryGroup d ℂ ↦
        Matrix.unitaryChannel (unitaryEvol H p.1)
          ((p.2 : Matrix d d ℂ) * ρ₀ * (p.2 : Matrix d d ℂ)ᴴ)) := by
      simp only [Matrix.unitaryChannel_apply]
      exact (hU.mul hV).mul hU.matrix_conjTranspose
    have h1 : Continuous (fun p : ℝ × Matrix.unitaryGroup d ℂ ↦
        RCLike.re
          ((Matrix.unitaryChannel (unitaryEvol H p.1)
            ((p.2 : Matrix d d ℂ) * ρ₀ * (p.2 : Matrix d d ℂ)ᴴ)) * (Lᴴ * L)).trace) :=
      Complex.continuous_re.comp ((hσ.mul continuous_const).matrix_trace)
    have h2 : Continuous (fun p : ℝ × Matrix.unitaryGroup d ℂ ↦
        ‖((Matrix.unitaryChannel (unitaryEvol H p.1)
          ((p.2 : Matrix d d ℂ) * ρ₀ * (p.2 : Matrix d d ℂ)ᴴ)) * L).trace‖ ^ 2) :=
      (((hσ.mul continuous_const).matrix_trace).norm).pow 2
    have heq : Function.uncurry f = fun p : ℝ × Matrix.unitaryGroup d ℂ ↦
        RCLike.re ((Matrix.unitaryChannel (unitaryEvol H p.1)
          ((p.2 : Matrix d d ℂ) * ρ₀ * (p.2 : Matrix d d ℂ)ᴴ)) * (Lᴴ * L)).trace -
        ‖((Matrix.unitaryChannel (unitaryEvol H p.1)
          ((p.2 : Matrix d d ℂ) * ρ₀ * (p.2 : Matrix d d ℂ)ᴴ)) * L).trace‖ ^ 2 := by
      funext p
      simp only [Function.uncurry, f, collapseVariance_def]
    rw [heq]
    exact h1.sub h2
  have hcomp : IsCompact (Set.uIcc (0 : ℝ) t ×ˢ (Set.univ : Set (Matrix.unitaryGroup d ℂ))) :=
    isCompact_uIcc.prod isCompact_univ
  have hint_on :
      IntegrableOn (Function.uncurry f)
        (Set.uIoc (0 : ℝ) t ×ˢ (Set.univ : Set (Matrix.unitaryGroup d ℂ)))
        (volume.prod (TauCeti.haarProb (Matrix.unitaryGroup d ℂ))) :=
    (hf_cont.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Subset.rfl)
  have hint_prod :
      Integrable (Function.uncurry f)
        ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod
          (TauCeti.haarProb (Matrix.unitaryGroup d ℂ))) := by
    have hμ :
        (volume.restrict (Set.uIoc (0 : ℝ) t)).prod
            (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
          (volume.prod (TauCeti.haarProb (Matrix.unitaryGroup d ℂ))).restrict
            (Set.uIoc (0 : ℝ) t ×ˢ (Set.univ : Set (Matrix.unitaryGroup d ℂ))) := by
      simpa only [Measure.restrict_univ] using
        Measure.prod_restrict (Set.uIoc (0 : ℝ) t)
          (Set.univ : Set (Matrix.unitaryGroup d ℂ))
    rw [hμ]
    exact hint_on
  rw [← intervalIntegral_integral_swap hint_prod]
  exact integral_interval_integral_unitaryGroup_collapseVariance hH hρ₀ L t

/-- Exact averaged fluctuation-dissipation theorem (`L405`): for `0 ≤ t`, the `γ = 0` derivative
of average gate infidelity equals the Haar average of the `γ = 0` pure-state infidelity
right-derivatives along the unitary target evolution. -/
theorem deriv_averageGateInfidelity_unitaryEvol_eq_haar_integral [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {ρ₀ : Matrix d d ℂ} (hρ₀ : IsPureState ρ₀)
    (L : Matrix d d ℂ) {t : ℝ} (ht : 0 ≤ t) :
    deriv
        (fun γ ↦ 1 - Matrix.averageGateFidelity
          (expLindbladPropagator H γ L t) (unitaryEvolUnitary hH t)) 0 =
      ∫ V : Matrix.unitaryGroup d ℂ,
        derivWithin
          (fun γ ↦ infidelity
            (expLindbladPropagator H γ L t ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ))
            (Matrix.unitaryChannel (unitaryEvol H t)
              ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ)))
          (Set.Ici 0) 0
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
  have hagi :
      deriv
          (fun γ ↦ 1 - Matrix.averageGateFidelity
            (expLindbladPropagator H γ L t) (unitaryEvolUnitary hH t)) 0 =
        t * quditAGISlope L :=
    (hasDerivAt_averageGateInfidelity_unitaryEvol hH L t).deriv
  have hstate (V : Matrix.unitaryGroup d ℂ) :
      derivWithin
          (fun γ ↦ infidelity
            (expLindbladPropagator H γ L t ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ))
            (Matrix.unitaryChannel (unitaryEvol H t)
              ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ)))
          (Set.Ici 0) 0 =
        ∫ s in (0 : ℝ)..t,
          collapseVariance L
            (Matrix.unitaryChannel (unitaryEvol H s)
              ((V : Matrix d d ℂ) * ρ₀ * (V : Matrix d d ℂ)ᴴ)) :=
    (hasDerivWithinAt_infidelity_zero_noise hH L (hρ₀.conj_unitary V) ht).derivWithin
      (uniqueDiffWithinAt_Ici 0)
  simp_rw [hstate]
  rw [hagi, integral_unitaryGroup_deriv_infidelity_eq_quditAGISlope hH hρ₀ L t]

end AveragedFluctuationDissipation

/-! ### 3. Horodecki process infidelity and arbitrary-`H` multi-qudit extensions -/

section ProcessAndMultiChannel

/-- Horodecki relation (`L416`) connecting process/entanglement infidelity and average gate
infidelity for any trace-preserving superoperator `Φ`:
`|d| (1 - F_p(\Phi, U)) = (|d| + 1) (1 - \overline{F}(\Phi, U))`. -/
theorem processInfidelity_eq_horodecki {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} (hΦ : Matrix.IsTracePreservingMap Φ)
    (U : Matrix.unitaryGroup d ℂ) :
    (Fintype.card d : ℝ) * (1 - Matrix.processFidelity Φ U) =
      ((Fintype.card d : ℝ) + 1) * (1 - Matrix.averageGateFidelity Φ U) :=
  hΦ.horodecki_averageGateFidelity U

/-- Single-channel Lindblad semigroup process infidelity derivative at `γ = 0` for arbitrary
Hermitian Hamiltonian `H`. -/
theorem hasDerivAt_processInfidelity_expLindbladPropagator {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (L : Matrix d d ℂ) (t : ℝ) :
    HasDerivAt
      (fun γ ↦ 1 - Matrix.processFidelity (expLindbladPropagator H γ L t)
        (unitaryEvolUnitary hH t))
      (t * quditProcessSlope L) 0 := by
  have hd := (hasDerivAt_processFidelity_expLindbladPropagator hH L t).const_sub (1 : ℝ)
  simpa only [neg_neg] using hd

/-- Closed-form process infidelity slope for single-qudit spin-`j` dephasing (`1 ≤ d`,
`eq:process_Jz`): `quditProcessSlope (spinJz d) = (d^2 - 1) / 12`. -/
theorem quditProcessSlope_spinJz {d : ℕ} (hd : 1 ≤ d) :
    quditProcessSlope (spinJz d) = ((d : ℝ) ^ 2 - 1) / 12 := by
  rw [quditProcessSlope_def, trace_spinJz, norm_zero, sq, mul_zero, mul_zero, sub_zero,
    re_trace_spinJz_conjTranspose_mul_self, Fintype.card_fin]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hd_ne]

/-- Single-qudit spin-`j` dephasing process infidelity derivative at `γ = 0` (`eq:process_Jz`)
for any Hermitian Hamiltonian `H` and `1 ≤ d`. -/
theorem hasDerivAt_processInfidelity_expLindbladPropagator_spinJz {d : ℕ} (hd : 1 ≤ d)
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    HasDerivAt
      (fun γ ↦ 1 - Matrix.processFidelity (expLindbladPropagator H γ (spinJz d) t)
        (unitaryEvolUnitary hH t))
      (t * (((d : ℝ) ^ 2 - 1) / 12)) 0 := by
  simpa only [quditProcessSlope_spinJz hd] using
    hasDerivAt_processInfidelity_expLindbladPropagator hH (spinJz d) t

/-- Site-independence of the process infidelity slope under lifting `L` to site `k` of an
`N`-qudit register (`1 ≤ d`):
`quditProcessSlope (quditLocalOp N d k L) = d⁻¹ (Re Tr(L^\dagger L) - d⁻¹ |Tr L|^2)`. -/
theorem quditProcessSlope_quditLocalOp {N d : ℕ} (hd : 1 ≤ d) (k : Fin N)
    (L : Matrix (Fin d) (Fin d) ℂ) :
    quditProcessSlope (quditLocalOp N d k L) =
      (d : ℝ)⁻¹ * (RCLike.re (Lᴴ * L).trace - (d : ℝ)⁻¹ * ‖L.trace‖ ^ 2) := by
  have hN : 1 ≤ N := k.pos
  have hcard : Fintype.card (Fin N → Fin d) = d ^ N := by simp
  have h1 : RCLike.re ((quditLocalOp N d k L)ᴴ * quditLocalOp N d k L).trace =
      (d : ℝ) ^ (N - 1) * RCLike.re (Lᴴ * L).trace := by
    rw [trace_quditLocalOp_conjTranspose_mul,
      show (d : ℂ) ^ (N - 1) = (((d : ℝ) ^ (N - 1) : ℝ) : ℂ) by push_cast; rfl,
      RCLike.re_to_complex, Complex.re_ofReal_mul, RCLike.re_to_complex]
  have h2 : ‖(quditLocalOp N d k L).trace‖ ^ 2 =
      ((d : ℝ) ^ (N - 1)) ^ 2 * ‖L.trace‖ ^ 2 := by
    rw [trace_quditLocalOp, norm_mul, mul_pow, norm_pow]
    simp
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdm1 : (d : ℝ) ^ (N - 1) ≠ 0 := pow_ne_zero _ hd_ne
  have hpow_eq : (d : ℝ) ^ N = (d : ℝ) ^ (N - 1) * (d : ℝ) := by
    conv_lhs => rw [show N = N - 1 + 1 by omega, pow_succ]
  rw [quditProcessSlope_def, hcard, h1, h2]
  push_cast
  rw [hpow_eq]
  field_simp [hd_ne, hdm1]

private lemma trace_conj_mul_unitary_eq {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (M : Matrix α α ℂ) :
    ((U : Matrix α α ℂ)ᴴ * M * (U : Matrix α α ℂ)).trace = M.trace := by
  have hUU : (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.2]
  rw [Matrix.trace_mul_comm ((U : Matrix α α ℂ)ᴴ * M) (U : Matrix α α ℂ), ← Matrix.mul_assoc,
    hUU, Matrix.one_mul]

private lemma conj_unitary_dissipatorTerm_eq {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (L ρ : Matrix α α ℂ) :
    (U : Matrix α α ℂ)ᴴ * dissipatorTerm L ((U : Matrix α α ℂ) * ρ * (U : Matrix α α ℂ)ᴴ) *
        (U : Matrix α α ℂ) =
      dissipatorTerm ((U : Matrix α α ℂ)ᴴ * L * (U : Matrix α α ℂ)) ρ := by
  have hUU : (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.2]
  have hUU' : (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2]
  have hLL :
      ((U : Matrix α α ℂ)ᴴ * L * (U : Matrix α α ℂ))ᴴ *
          ((U : Matrix α α ℂ)ᴴ * L * (U : Matrix α α ℂ)) =
        (U : Matrix α α ℂ)ᴴ * (Lᴴ * L) * (U : Matrix α α ℂ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix α α ℂ) (U : Matrix α α ℂ)ᴴ, hUU, Matrix.one_mul]
  rw [dissipatorTerm_def, dissipatorTerm_def, hLL]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  have hA :
      (U : Matrix α α ℂ)ᴴ * (L * ((U : Matrix α α ℂ) * (ρ * ((U : Matrix α α ℂ)ᴴ *
        (Lᴴ * (U : Matrix α α ℂ)))))) =
        (U : Matrix α α ℂ)ᴴ * L * (U : Matrix α α ℂ) * ρ *
          ((U : Matrix α α ℂ)ᴴ * Lᴴ * (U : Matrix α α ℂ)) := by
    simp only [Matrix.mul_assoc]
  have hB :
      (U : Matrix α α ℂ)ᴴ * (Lᴴ * (L * ((U : Matrix α α ℂ) * (ρ * ((U : Matrix α α ℂ)ᴴ *
        (U : Matrix α α ℂ)))))) =
        (U : Matrix α α ℂ)ᴴ * (Lᴴ * L) * (U : Matrix α α ℂ) * ρ := by
    rw [hUU', Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hC :
      (U : Matrix α α ℂ)ᴴ * ((U : Matrix α α ℂ) * (ρ * ((U : Matrix α α ℂ)ᴴ *
        (Lᴴ * (L * (U : Matrix α α ℂ)))))) =
        ρ * ((U : Matrix α α ℂ)ᴴ * (Lᴴ * L) * (U : Matrix α α ℂ)) := by
    rw [← Matrix.mul_assoc (U : Matrix α α ℂ)ᴴ (U : Matrix α α ℂ), hUU', Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [hA, hB, hC]
  simp only [Matrix.mul_assoc]

/-- Exact derivative at `s = 0` of `Matrix.processFidelity` for the multi-channel trace-preserving
Lindblad semigroup `expMultiLindbladPropagator H (fun k ↦ s * γ k) L t` relative to
`unitaryEvolUnitary hH t`, for any Hermitian Hamiltonian `H`. -/
theorem hasDerivAt_processFidelity_expMultiLindbladPropagator
    {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) (γ : ι → ℝ)
    (L : ι → Matrix α α ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Matrix.processFidelity
        (expMultiLindbladPropagator H (fun k ↦ s * γ k) L t)
        (unitaryEvolUnitary hH t))
      (-(t * ∑ k : ι, γ k * quditProcessSlope (L k))) 0 := by
  rcases isEmpty_or_nonempty α with hempty | hne
  · have hslope : (∑ k : ι, γ k * quditProcessSlope (L k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [quditProcessSlope_def]
    have hfun :
        (fun s : ℝ ↦ Matrix.processFidelity
          (expMultiLindbladPropagator H (fun k ↦ s * γ k) L t)
          (unitaryEvolUnitary hH t)) = fun _ ↦ (0 : ℝ) := by
      funext s
      simp [Matrix.processFidelity_def]
    rw [hfun, hslope, mul_zero, neg_zero]
    exact hasDerivAt_const 0 (0 : ℝ)
  · let +nondep : NormedAlgebra ℚ (Matrix α α ℂ →L[ℂ] Matrix α α ℂ) := .restrictScalars ℚ ℂ _
    let U := unitaryEvolUnitary hH t
    let Φ : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ := t • hamiltonianMap H
    let Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ := t • ∑ k : ι, (γ k : ℂ) • dissipatorOp (L k)
    have hexp_eq (s : ℝ) :
        expMultiLindbladPropagator H (fun k ↦ s * γ k) L t = expLinearMap (Φ + s • Ψ) := by
      rw [expMultiLindbladPropagator_def]
      congr 1
      ext1 ρ
      simp only [Φ, Ψ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        multiLindbladGenerator_apply, dissipatorOp_apply]
      rw [smul_add]
      congr 1
      rw [smul_comm s t]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← smul_one_smul ℂ s _, Complex.real_smul, mul_one, smul_smul, ← Complex.ofReal_mul]
    have hcont_mat (i j : α) :
        Continuous (fun u : ℝ ↦
          expLinearMap ((1 - u) • Φ)
            (Ψ (expLinearMap (u • Φ) (Matrix.single i j (1 : ℂ))))) := by
      have h1 :
          Continuous (fun u : ℝ ↦ NormedSpace.exp ((1 - u) • Φ.toContinuousLinearMap)) :=
        NormedSpace.exp_continuous.comp
          (((continuous_const (y := (1 : ℝ))).sub continuous_id).smul
            (continuous_const (y := Φ.toContinuousLinearMap)))
      have h2 :
          Continuous (fun u : ℝ ↦
            Ψ.toContinuousLinearMap
              ((NormedSpace.exp (u • Φ.toContinuousLinearMap)) (Matrix.single i j (1 : ℂ)))) :=
        Ψ.toContinuousLinearMap.continuous.comp
          ((NormedSpace.exp_continuous.comp
            (continuous_id.smul (continuous_const (y := Φ.toContinuousLinearMap)))).clm_apply
            continuous_const)
      have heq :
          (fun u : ℝ ↦
              expLinearMap ((1 - u) • Φ)
                (Ψ (expLinearMap (u • Φ) (Matrix.single i j (1 : ℂ))))) =
            fun u : ℝ ↦
              (NormedSpace.exp ((1 - u) • Φ.toContinuousLinearMap))
                (Ψ.toContinuousLinearMap
                  ((NormedSpace.exp (u • Φ.toContinuousLinearMap))
                    (Matrix.single i j (1 : ℂ)))) := by
        funext u
        have ha : ((1 - u) • Φ).toContinuousLinearMap = (1 - u) • Φ.toContinuousLinearMap := by
          ext1 x; simp
        have hb : (u • Φ).toContinuousLinearMap = u • Φ.toContinuousLinearMap := by
          ext1 x; simp
        simp only [expLinearMap_def, ha, hb]
        rfl
      rw [heq]
      exact h1.clm_apply h2
    have hint_ij (i j : α) :
        IntervalIntegrable
          (fun u : ℝ ↦
            expLinearMap ((1 - u) • Φ)
              (Ψ (expLinearMap (u • Φ) (Matrix.single i j (1 : ℂ)))))
          volume 0 1 :=
      (hcont_mat i j).intervalIntegrable 0 1
    let evalIJ (i j : α) : Matrix α α ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun X ↦ ((U : Matrix α α ℂ)ᴴ * X * (U : Matrix α α ℂ)) i j
        map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X ↦ by simp }
    have h_entry (i j : α) :
        HasDerivAt
          (fun s ↦
            ((U : Matrix α α ℂ)ᴴ *
              expMultiLindbladPropagator H (fun k ↦ s * γ k) L t (Matrix.single i j (1 : ℂ)) *
              (U : Matrix α α ℂ)) i j)
          (∫ u in (0 : ℝ)..1,
            ((U : Matrix α α ℂ)ᴴ *
              expLinearMap ((1 - u) • Φ)
                (Ψ (expLinearMap (u • Φ) (Matrix.single i j (1 : ℂ)))) *
              (U : Matrix α α ℂ)) i j)
          0 := by
      have hd0 := hasDerivAt_expLinearMap_perturbation Φ Ψ (Matrix.single i j (1 : ℂ))
      have hd1 :
          HasDerivAt
            (fun s ↦
              expMultiLindbladPropagator H (fun k ↦ s * γ k) L t (Matrix.single i j (1 : ℂ)))
            (∫ u in (0 : ℝ)..1,
              expLinearMap ((1 - u) • Φ)
                (Ψ (expLinearMap (u • Φ) (Matrix.single i j (1 : ℂ)))))
            0 :=
        hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
          simp only [hexp_eq])
      have hd2 :=
        ((evalIJ i j).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd1
      have hcomm := (evalIJ i j).toContinuousLinearMap.intervalIntegral_comp_comm (hint_ij i j)
      change HasDerivAt
        (fun s ↦ ((evalIJ i j).toContinuousLinearMap.restrictScalars ℝ)
          (expMultiLindbladPropagator H (fun k ↦ s * γ k) L t (Matrix.single i j (1 : ℂ))))
        _ 0 at hd2
      refine hd2.congr_deriv ?_
      change (evalIJ i j).toContinuousLinearMap
        (∫ u in (0 : ℝ)..1,
          expLinearMap ((1 - u) • Φ)
            (Ψ (expLinearMap (u • Φ) (Matrix.single i j (1 : ℂ))))) = _
      rw [← hcomm]
      rfl
    have h_integrand_eq (i j : α) (u : ℝ) :
        ((U : Matrix α α ℂ)ᴴ *
          expLinearMap ((1 - u) • Φ) (Ψ (expLinearMap (u • Φ) (Matrix.single i j (1 : ℂ)))) *
          (U : Matrix α α ℂ)) i j =
          (t : ℂ) * ∑ k : ι, (γ k : ℂ) *
            (dissipatorTerm
              ((unitaryEvolUnitary hH (u * t) : Matrix α α ℂ)ᴴ * L k *
                (unitaryEvolUnitary hH (u * t) : Matrix α α ℂ))
              (Matrix.single i j (1 : ℂ))) i j := by
      have hs1 : u • Φ = (u * t) • hamiltonianMap H := by
        ext1 x; simp only [Φ, LinearMap.smul_apply]; rw [smul_smul]
      have hs2 : (1 - u) • Φ = ((1 - u) * t) • hamiltonianMap H := by
        ext1 x; simp only [Φ, LinearMap.smul_apply]; rw [smul_smul]
      rw [hs1, hs2, expLinearMap_hamiltonianMap_eq_unitaryChannel hH,
        expLinearMap_hamiltonianMap_eq_unitaryChannel hH]
      let V := unitaryEvolUnitary hH (u * t)
      let σ : Matrix α α ℂ :=
        (V : Matrix α α ℂ) * Matrix.single i j (1 : ℂ) * (V : Matrix α α ℂ)ᴴ
      have hσ_eq : Matrix.unitaryChannel (unitaryEvol H (u * t)) (Matrix.single i j (1 : ℂ)) =
          σ := by
        simp only [Matrix.unitaryChannel_apply, V, coe_unitaryEvolUnitary, σ]
      rw [hσ_eq]
      have hΨ : Ψ σ = (t : ℂ) • ∑ k : ι, (γ k : ℂ) • dissipatorTerm (L k) σ := by
        simp only [Ψ, LinearMap.smul_apply, LinearMap.sum_apply, dissipatorOp_apply]
        rw [← smul_one_smul ℂ t _, Complex.real_smul, mul_one]
      rw [hΨ, LinearMap.map_smul, map_sum]
      simp only [LinearMap.map_smul, Matrix.unitaryChannel_apply, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      have hL :
          (U : Matrix α α ℂ)ᴴ * unitaryEvol H ((1 - u) * t) =
            (V : Matrix α α ℂ)ᴴ := by
        simp only [U, V, coe_unitaryEvolUnitary, unitaryEvol_conjTranspose_of_isHermitian hH,
          ← unitaryEvol_add]
        ring_nf
      have hR :
          (unitaryEvol H ((1 - u) * t))ᴴ * (U : Matrix α α ℂ) =
            (V : Matrix α α ℂ) := by
        simp only [U, V, coe_unitaryEvolUnitary, unitaryEvol_conjTranspose_of_isHermitian hH,
          ← unitaryEvol_add]
        ring_nf
      have h1 :
          (U : Matrix α α ℂ)ᴴ *
              (unitaryEvol H ((1 - u) * t) * dissipatorTerm (L k) σ *
                (unitaryEvol H ((1 - u) * t))ᴴ) *
              (U : Matrix α α ℂ) =
            ((U : Matrix α α ℂ)ᴴ * unitaryEvol H ((1 - u) * t)) * dissipatorTerm (L k) σ *
              ((unitaryEvol H ((1 - u) * t))ᴴ * (U : Matrix α α ℂ)) := by
        simp only [Matrix.mul_assoc]
      rw [h1, hL, hR]
      rw [conj_unitary_dissipatorTerm_eq V (L k) (Matrix.single i j (1 : ℂ))]
    have hint_f (i j : α) :
        IntervalIntegrable
          (fun u : ℝ ↦
            ((U : Matrix α α ℂ)ᴴ *
              expLinearMap ((1 - u) • Φ)
                (Ψ (expLinearMap (u • Φ) (Matrix.single i j (1 : ℂ)))) *
              (U : Matrix α α ℂ)) i j)
          volume 0 1 :=
      ((evalIJ i j).toContinuousLinearMap.continuous.comp (hcont_mat i j)).intervalIntegrable 0 1
    have h_sum :
        HasDerivAt
          (fun s ↦ ∑ i : α, ∑ j : α,
            ((U : Matrix α α ℂ)ᴴ *
              expMultiLindbladPropagator H (fun k ↦ s * γ k) L t (Matrix.single i j (1 : ℂ)) *
              (U : Matrix α α ℂ)) i j)
          ((t : ℂ) * ∑ k : ι, (γ k : ℂ) *
            ((‖(L k).trace‖ ^ 2 : ℂ) - (Fintype.card α : ℂ) * ((L k)ᴴ * L k).trace))
          0 := by
      have hs := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ h_entry i j
      refine hs.congr_deriv ?_
      have hint_inner (i : α) :
          (∑ j : α, ∫ u in (0 : ℝ)..1,
            ((U : Matrix α α ℂ)ᴴ *
              expLinearMap ((1 - u) • Φ)
                (Ψ (expLinearMap (u • Φ) (Matrix.single i j (1 : ℂ)))) *
              (U : Matrix α α ℂ)) i j) =
            ∫ u in (0 : ℝ)..1, ∑ j : α,
              ((U : Matrix α α ℂ)ᴴ *
                expLinearMap ((1 - u) • Φ)
                  (Ψ (expLinearMap (u • Φ) (Matrix.single i j (1 : ℂ)))) *
                (U : Matrix α α ℂ)) i j :=
        (intervalIntegral.integral_finsetSum fun j _ ↦ hint_f i j).symm
      have hint_row (i : α) :
          IntervalIntegrable
            (fun u : ℝ ↦ ∑ j : α,
              ((U : Matrix α α ℂ)ᴴ *
                expLinearMap ((1 - u) • Φ)
                  (Ψ (expLinearMap (u • Φ) (Matrix.single i j (1 : ℂ)))) *
                (U : Matrix α α ℂ)) i j)
            volume 0 1 :=
        (continuous_finsetSum Finset.univ fun j _ ↦
          (evalIJ i j).toContinuousLinearMap.continuous.comp (hcont_mat i j)).intervalIntegrable
          0 1
      have hint_outer :
          (∑ i : α, ∫ u in (0 : ℝ)..1, ∑ j : α,
            ((U : Matrix α α ℂ)ᴴ *
              expLinearMap ((1 - u) • Φ)
                (Ψ (expLinearMap (u • Φ) (Matrix.single i j (1 : ℂ)))) *
              (U : Matrix α α ℂ)) i j) =
            ∫ u in (0 : ℝ)..1, ∑ i : α, ∑ j : α,
              ((U : Matrix α α ℂ)ᴴ *
                expLinearMap ((1 - u) • Φ)
                  (Ψ (expLinearMap (u • Φ) (Matrix.single i j (1 : ℂ)))) *
                (U : Matrix α α ℂ)) i j :=
        (intervalIntegral.integral_finsetSum fun i _ ↦ hint_row i).symm
      simp_rw [hint_inner]
      rw [hint_outer]
      have h_integrand_sum (u : ℝ) :
          (∑ i : α, ∑ j : α,
            ((U : Matrix α α ℂ)ᴴ *
              expLinearMap ((1 - u) • Φ)
                (Ψ (expLinearMap (u • Φ) (Matrix.single i j (1 : ℂ)))) *
              (U : Matrix α α ℂ)) i j) =
            (t : ℂ) * ∑ k : ι, (γ k : ℂ) *
              ((‖(L k).trace‖ ^ 2 : ℂ) - (Fintype.card α : ℂ) * ((L k)ᴴ * L k).trace) := by
        simp_rw [h_integrand_eq _ _ u, ← Finset.mul_sum]
        congr 1
        have hswap_inner (i : α) :
            (∑ j : α, ∑ k : ι, (γ k : ℂ) *
              (dissipatorTerm
                ((unitaryEvolUnitary hH (u * t) : Matrix α α ℂ)ᴴ * L k *
                  (unitaryEvolUnitary hH (u * t) : Matrix α α ℂ))
                (Matrix.single i j (1 : ℂ))) i j) =
              ∑ k : ι, (γ k : ℂ) * ∑ j : α,
                (dissipatorTerm
                  ((unitaryEvolUnitary hH (u * t) : Matrix α α ℂ)ᴴ * L k *
                    (unitaryEvolUnitary hH (u * t) : Matrix α α ℂ))
                  (Matrix.single i j (1 : ℂ))) i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
        simp_rw [hswap_inner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [trace_dissipatorTerm_single_sum]
        let V := unitaryEvolUnitary hH (u * t)
        have hVV : (V : Matrix α α ℂ) * (V : Matrix α α ℂ)ᴴ = 1 := by
          rw [← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem V.2]
        have htrL : ((V : Matrix α α ℂ)ᴴ * L k * (V : Matrix α α ℂ)).trace = (L k).trace :=
          trace_conj_mul_unitary_eq V (L k)
        have htrLL :
            (((V : Matrix α α ℂ)ᴴ * L k * (V : Matrix α α ℂ))ᴴ *
              ((V : Matrix α α ℂ)ᴴ * L k * (V : Matrix α α ℂ))).trace =
              ((L k)ᴴ * L k).trace := by
          have heq :
              ((V : Matrix α α ℂ)ᴴ * L k * (V : Matrix α α ℂ))ᴴ *
                  ((V : Matrix α α ℂ)ᴴ * L k * (V : Matrix α α ℂ)) =
                (V : Matrix α α ℂ)ᴴ * ((L k)ᴴ * L k) * (V : Matrix α α ℂ) := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (V : Matrix α α ℂ) (V : Matrix α α ℂ)ᴴ, hVV, Matrix.one_mul]
          rw [heq, trace_conj_mul_unitary_eq V ((L k)ᴴ * L k)]
        rw [htrL, htrLL]
      simp_rw [h_integrand_sum]
      simp [intervalIntegral.integral_const]
    have h_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h_sum
    have h_pf := h_re.const_mul (((Fintype.card α : ℝ) ^ 2)⁻¹)
    refine h_pf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · rw [Matrix.processFidelity_def]
      rfl
    · have htr_re :
          Complex.re ((t : ℂ) * ∑ k : ι, (γ k : ℂ) *
              ((‖(L k).trace‖ ^ 2 : ℂ) - (Fintype.card α : ℂ) * ((L k)ᴴ * L k).trace)) =
            t * ∑ k : ι, γ k *
              (‖(L k).trace‖ ^ 2 - (Fintype.card α : ℝ) * RCLike.re ((L k)ᴴ * L k).trace) := by
        rw [Complex.re_ofReal_mul, Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Complex.re_ofReal_mul, Complex.sub_re]
        simp only [← Complex.ofReal_pow, ← Complex.ofReal_natCast, Complex.ofReal_re,
          Complex.re_ofReal_mul, RCLike.re_to_complex]
      have hd : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      change ((Fintype.card α : ℝ) ^ 2)⁻¹ *
          Complex.re ((t : ℂ) * ∑ k : ι, (γ k : ℂ) *
            ((‖(L k).trace‖ ^ 2 : ℂ) - (Fintype.card α : ℂ) * ((L k)ᴴ * L k).trace)) =
          -(t * ∑ k : ι, γ k * quditProcessSlope (L k))
      rw [htr_re, ← mul_assoc, mul_comm (((Fintype.card α : ℝ) ^ 2)⁻¹) t, mul_assoc,
        Finset.mul_sum, ← mul_neg t]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [quditProcessSlope_def]
      field_simp [hd]
      ring

/-- Exact derivative at `s = 0` of the process/entanglement infidelity of the multi-channel
trace-preserving Lindblad semigroup `expMultiLindbladPropagator H (fun k ↦ s * γ k) L t`
relative to `unitaryEvolUnitary hH t`, for arbitrary Hermitian `H`. -/
theorem hasDerivAt_processInfidelity_expMultiLindbladPropagator
    {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) (γ : ι → ℝ)
    (L : ι → Matrix α α ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ 1 - Matrix.processFidelity
        (expMultiLindbladPropagator H (fun k ↦ s * γ k) L t)
        (unitaryEvolUnitary hH t))
      (t * ∑ k : ι, γ k * quditProcessSlope (L k)) 0 := by
  have hd := (hasDerivAt_processFidelity_expMultiLindbladPropagator hH γ L t).const_sub (1 : ℝ)
  simpa only [neg_neg] using hd

/-- Exact derivative at `s = 0` of the average gate infidelity of the multi-channel
trace-preserving Lindblad semigroup `expMultiLindbladPropagator H (fun k ↦ s * γ k) L t`
relative to `unitaryEvolUnitary hH t`, for arbitrary Hermitian `H`. -/
theorem hasDerivAt_averageGateInfidelity_expMultiLindbladPropagator
    {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) (γ : ι → ℝ)
    (L : ι → Matrix α α ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ 1 - Matrix.averageGateFidelity
        (expMultiLindbladPropagator H (fun k ↦ s * γ k) L t)
        (unitaryEvolUnitary hH t))
      (t * ∑ k : ι, γ k * quditAGISlope (L k)) 0 := by
  rcases isEmpty_or_nonempty α with hempty | hne
  · have hslope : (∑ k : ι, γ k * quditAGISlope (L k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [quditAGISlope_def]
    have hfun :
        (fun s : ℝ ↦ 1 - Matrix.averageGateFidelity
          (expMultiLindbladPropagator H (fun k ↦ s * γ k) L t)
          (unitaryEvolUnitary hH t)) = fun _ ↦ (1 : ℝ) := by
      funext s
      simp [Matrix.averageGateFidelity_def, not_nonempty_iff.mpr hempty]
    rw [hfun, hslope, mul_zero]
    exact hasDerivAt_const 0 (1 : ℝ)
  · have hdp1 : (Fintype.card α : ℝ) + 1 ≠ 0 := by positivity
    have hpf := hasDerivAt_processInfidelity_expMultiLindbladPropagator hH γ L t
    have hmul := hpf.const_mul ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) + 1))
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · have hhor :=
        (isTracePreservingMap_expMultiLindbladPropagator H (fun k ↦ s * γ k) L
          t).horodecki_averageGateFidelity (unitaryEvolUnitary hH t)
      field_simp [hdp1] at hhor ⊢
      linarith
    · have hhor_slope :
          (Fintype.card α : ℝ) / ((Fintype.card α : ℝ) + 1) *
              ∑ k : ι, γ k * quditProcessSlope (L k) =
            ∑ k : ι, γ k * quditAGISlope (L k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : (Fintype.card α : ℝ) / ((Fintype.card α : ℝ) + 1) * quditProcessSlope (L k) =
            quditAGISlope (L k) := by
          rw [div_mul_eq_mul_div, horodecki_slope_relation (L k)]
          field_simp [hdp1]
        calc
          (Fintype.card α : ℝ) / ((Fintype.card α : ℝ) + 1) * (γ k * quditProcessSlope (L k))
            = γ k * ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) + 1) *
                quditProcessSlope (L k)) := by ring
          _ = γ k * quditAGISlope (L k) := by rw [hk]
      calc
        (Fintype.card α : ℝ) / ((Fintype.card α : ℝ) + 1) *
            (t * ∑ k : ι, γ k * quditProcessSlope (L k))
          = t * ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) + 1) *
              ∑ k : ι, γ k * quditProcessSlope (L k)) := by ring
        _ = t * ∑ k : ι, γ k * quditAGISlope (L k) := by rw [hhor_slope]

/-- Arbitrary-`H` inhomogeneous `N`-qudit process infidelity derivative at `s = 0` (`1 ≤ d`). -/
theorem hasDerivAt_processInfidelity_expMultiLindbladPropagator_qudits_inhomog
    {N d : ℕ} (hd : 1 ≤ d) {H : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hH : H.IsHermitian) (γ : Fin N → ℝ) (L : Fin N → Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ 1 - Matrix.processFidelity
        (expMultiLindbladPropagator H (fun k ↦ s * γ k)
          (fun k ↦ quditLocalOp N d k (L k)) t)
        (unitaryEvolUnitary hH t))
      (t * ∑ k : Fin N, γ k * quditProcessSlope (L k)) 0 := by
  have hsum :
      (∑ k : Fin N, γ k * quditProcessSlope (quditLocalOp N d k (L k))) =
        ∑ k : Fin N, γ k * quditProcessSlope (L k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [quditProcessSlope_quditLocalOp hd k (L k), quditProcessSlope_def, Fintype.card_fin]
  simpa only [hsum] using
    hasDerivAt_processInfidelity_expMultiLindbladPropagator hH γ
      (fun k ↦ quditLocalOp N d k (L k)) t

/-- Arbitrary-`H` homogeneous `N`-qudit process/entanglement infidelity derivative at `γ = 0`
(`L418`, `1 ≤ d`): slope `t * (N / d) * (\mathrm{Re}\,\mathrm{Tr}(L^\dagger L) -`
`d^{-1}|\mathrm{Tr}(L)|^2)`. -/
theorem hasDerivAt_processInfidelity_expMultiLindbladPropagator_qudits
    {N d : ℕ} (hd : 1 ≤ d) {H : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hH : H.IsHermitian) (L : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    HasDerivAt
      (fun γ : ℝ ↦ 1 - Matrix.processFidelity
        (expMultiLindbladPropagator H (fun _ : Fin N ↦ γ)
          (fun k ↦ quditLocalOp N d k L) t)
        (unitaryEvolUnitary hH t))
      (t * ((N : ℝ) / (d : ℝ) *
        (RCLike.re (Lᴴ * L).trace - (d : ℝ)⁻¹ * ‖L.trace‖ ^ 2))) 0 := by
  have hqu := hasDerivAt_processInfidelity_expMultiLindbladPropagator_qudits_inhomog
    hd hH (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ L) t
  have hslope :
      (∑ _k : Fin N, (1 : ℝ) * quditProcessSlope L) =
        (N : ℝ) / (d : ℝ) * (RCLike.re (Lᴴ * L).trace - (d : ℝ)⁻¹ * ‖L.trace‖ ^ 2) := by
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      quditProcessSlope_def]
    ring
  have hfun :
      (fun s : ℝ ↦ 1 - Matrix.processFidelity
        (expMultiLindbladPropagator H (fun _ : Fin N ↦ s * (1 : ℝ))
          (fun k ↦ quditLocalOp N d k L) t)
        (unitaryEvolUnitary hH t)) =
        fun γ : ℝ ↦ 1 - Matrix.processFidelity
          (expMultiLindbladPropagator H (fun _ : Fin N ↦ γ)
            (fun k ↦ quditLocalOp N d k L) t)
          (unitaryEvolUnitary hH t) := by
    funext s
    simp only [mul_one]
  rwa [hslope, hfun] at hqu

/-- Arbitrary-`H` inhomogeneous `N`-qudit average gate infidelity derivative at `s = 0`
(`eq:d^Ngene`, `1 ≤ d`). -/
theorem hasDerivAt_averageGateInfidelity_expMultiLindbladPropagator_qudits
    {N d : ℕ} (hd : 1 ≤ d) {H : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hH : H.IsHermitian) (γ : Fin N → ℝ) (L : Fin N → Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ 1 - Matrix.averageGateFidelity
        (expMultiLindbladPropagator H (fun k ↦ s * γ k)
          (fun k ↦ quditLocalOp N d k (L k)) t)
        (unitaryEvolUnitary hH t))
      (t * quditsInhomogAGISlope N d γ L) 0 := by
  have hsum :
      (∑ k : Fin N, γ k * quditAGISlope (quditLocalOp N d k (L k))) =
        quditsInhomogAGISlope N d γ L := by
    rw [quditsInhomogAGISlope_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [quditAGISlope_quditLocalOp hd k (L k)]
    ring
  simpa only [hsum] using
    hasDerivAt_averageGateInfidelity_expMultiLindbladPropagator hH γ
      (fun k ↦ quditLocalOp N d k (L k)) t

/-- Arbitrary-`H` homogeneous `N`-qudit average gate infidelity derivative at `γ = 0`
(`eq:d^Ngene`, `1 ≤ d`). -/
theorem hasDerivAt_averageGateInfidelity_expMultiLindbladPropagator_qudits_homog
    {N d : ℕ} (hd : 1 ≤ d) {H : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hH : H.IsHermitian) (L : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    HasDerivAt
      (fun γ : ℝ ↦ 1 - Matrix.averageGateFidelity
        (expMultiLindbladPropagator H (fun _ : Fin N ↦ γ)
          (fun k ↦ quditLocalOp N d k L) t)
        (unitaryEvolUnitary hH t))
      (t * quditsHomogAGISlope N d L) 0 := by
  have hqu := hasDerivAt_averageGateInfidelity_expMultiLindbladPropagator_qudits
    hd hH (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ L) t
  rw [quditsInhomogAGISlope_const] at hqu
  have hfun :
      (fun s : ℝ ↦ 1 - Matrix.averageGateFidelity
        (expMultiLindbladPropagator H (fun _ : Fin N ↦ s * (1 : ℝ))
          (fun k ↦ quditLocalOp N d k L) t)
        (unitaryEvolUnitary hH t)) =
        fun γ : ℝ ↦ 1 - Matrix.averageGateFidelity
          (expMultiLindbladPropagator H (fun _ : Fin N ↦ γ)
            (fun k ↦ quditLocalOp N d k L) t)
          (unitaryEvolUnitary hH t) := by
    funext s
    simp only [mul_one]
  rwa [hfun] at hqu

/-- Arbitrary-`H` multi-qubit pure-dephasing average gate infidelity derivative at `γ = 0`
(`eq:avEqubits`) for all `n : ℕ`. -/
theorem hasDerivAt_averageGateInfidelity_expMultiLindbladPropagator_qubits (n : ℕ)
    {H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    HasDerivAt
      (fun γ : ℝ ↦ 1 - Matrix.averageGateFidelity
        (expMultiLindbladPropagator H (fun _ : Fin n ↦ γ) (qubitDephasingOp n) t)
        (unitaryEvolUnitary hH t))
      (t * qubitsAGISlope n) 0 := by
  have hqu := hasDerivAt_averageGateInfidelity_expMultiLindbladPropagator_qudits_homog
    (N := n) (d := 2) (by norm_num) hH (spinJz 2) t
  rw [quditsHomogAGISlope_qubits] at hqu
  have hfun : (fun k : Fin n ↦ quditLocalOp n 2 k (spinJz 2)) = qubitDephasingOp n :=
    funext fun k ↦ (qubitDephasingOp_eq_quditLocalOp n k).symm
  rwa [← hfun]

/-- Scaled arbitrary-`H` multi-qubit pure-dephasing average gate infidelity derivative at `s = 0`
(`eq:avEqubits`) for all `n : ℕ` and rate `γ : ℝ`. -/
theorem hasDerivAt_averageGateInfidelity_expMultiLindbladPropagator_qubits_scaled (n : ℕ)
    {H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hH : H.IsHermitian) (γ t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ 1 - Matrix.averageGateFidelity
        (expMultiLindbladPropagator H (fun _ : Fin n ↦ s * γ) (qubitDephasingOp n) t)
        (unitaryEvolUnitary hH t))
      (t * γ * qubitsAGISlope n) 0 := by
  have hqu := hasDerivAt_averageGateInfidelity_expMultiLindbladPropagator_qudits
    (N := n) (d := 2) (by norm_num) hH (fun _ : Fin n ↦ γ) (fun _ : Fin n ↦ spinJz 2) t
  have hslope : quditsInhomogAGISlope n 2 (fun _ ↦ γ) (fun _ ↦ spinJz 2) =
      γ * qubitsAGISlope n := by
    have heq : quditsInhomogAGISlope n 2 (fun _ ↦ γ) (fun _ ↦ spinJz 2) =
        γ * quditsInhomogAGISlope n 2 (fun _ ↦ 1) (fun _ ↦ spinJz 2) := by
      simp only [quditsInhomogAGISlope_def, one_mul, ← Finset.mul_sum]
      ring
    rw [heq, quditsInhomogAGISlope_const, quditsHomogAGISlope_qubits]
  rw [hslope, ← mul_assoc] at hqu
  have hfun : (fun k : Fin n ↦ quditLocalOp n 2 k (spinJz 2)) = qubitDephasingOp n :=
    funext fun k ↦ (qubitDephasingOp_eq_quditLocalOp n k).symm
  rwa [← hfun]

/-- Arbitrary-`H` multi-qubit pure-dephasing process/entanglement infidelity derivative at `γ = 0`
(`eq:process_Jz_qubits`): slope `t * ((n : ℝ) / 4)` for all `n : ℕ`. -/
theorem hasDerivAt_processInfidelity_expMultiLindbladPropagator_qubits (n : ℕ)
    {H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    HasDerivAt
      (fun γ : ℝ ↦ 1 - Matrix.processFidelity
        (expMultiLindbladPropagator H (fun _ : Fin n ↦ γ) (qubitDephasingOp n) t)
        (unitaryEvolUnitary hH t))
      (t * ((n : ℝ) / 4)) 0 := by
  have hqu := hasDerivAt_processInfidelity_expMultiLindbladPropagator_qudits
    (N := n) (d := 2) (by norm_num) hH (spinJz 2) t
  have hslope :
      (n : ℝ) / ((2 : ℕ) : ℝ) *
          (RCLike.re ((spinJz 2)ᴴ * spinJz 2).trace - ((2 : ℕ) : ℝ)⁻¹ * ‖(spinJz 2).trace‖ ^ 2) =
        (n : ℝ) / 4 := by
    rw [trace_spinJz, norm_zero, sq, mul_zero, mul_zero, sub_zero,
      re_trace_spinJz_conjTranspose_mul_self]
    norm_num
    ring
  rw [hslope] at hqu
  have hfun : (fun k : Fin n ↦ quditLocalOp n 2 k (spinJz 2)) = qubitDephasingOp n :=
    funext fun k ↦ (qubitDephasingOp_eq_quditLocalOp n k).symm
  rwa [← hfun]

/-- Scaled arbitrary-`H` multi-qubit pure-dephasing process/entanglement infidelity derivative at
`s = 0` (`eq:process_Jz_qubits`): slope `t * γ * ((n : ℝ) / 4)` for all `n : ℕ`. -/
theorem hasDerivAt_processInfidelity_expMultiLindbladPropagator_qubits_scaled (n : ℕ)
    {H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hH : H.IsHermitian) (γ t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ 1 - Matrix.processFidelity
        (expMultiLindbladPropagator H (fun _ : Fin n ↦ s * γ) (qubitDephasingOp n) t)
        (unitaryEvolUnitary hH t))
      (t * γ * ((n : ℝ) / 4)) 0 := by
  have hqu := hasDerivAt_processInfidelity_expMultiLindbladPropagator_qudits_inhomog
    (N := n) (d := 2) (by norm_num) hH (fun _ : Fin n ↦ γ) (fun _ : Fin n ↦ spinJz 2) t
  have hslope :
      (∑ _k : Fin n, γ * quditProcessSlope (spinJz 2)) = γ * ((n : ℝ) / 4) := by
    rw [quditProcessSlope_spinJz (by norm_num)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hslope, ← mul_assoc] at hqu
  have hfun : (fun k : Fin n ↦ quditLocalOp n 2 k (spinJz 2)) = qubitDephasingOp n :=
    funext fun k ↦ (qubitDephasingOp_eq_quditLocalOp n k).symm
  rwa [← hfun]

end ProcessAndMultiChannel

end Papers.arxiv_2302_04543
