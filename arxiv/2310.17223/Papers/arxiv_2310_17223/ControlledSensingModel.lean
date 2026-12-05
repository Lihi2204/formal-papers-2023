module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venugopal V. Veeravalli, Georgios
   Fellouris, George V. Moustakides, "Quickest Change Detection with Controlled Sensing",
   arXiv:2310.17223 (v1), https://arxiv.org/abs/2310.17223. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2310_17223.ControlledSensingBasis

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Kernel.IonescuTulcea.Traj

/-!
# Controlled-Sensing Density Model, Trajectory Laws, and Transition Calculus

This module formalizes the density model `DensityModel`, Ionescu–Tulcea change-point trajectory
probability laws `Pinf` and `Ppost`, Assumption 1 independence and uniform-initial-action
verification, step-wise conditional expectation transition formulas, pre-change agreement on
`obsFiltration 𝓧 (ν - 1)`, and the Radon–Nikodym likelihood-ratio identity on
`obsFiltration 𝓧 (ν + t)` (`paper.tex`, Sections 2–3).

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2310.17223».DensityModel`: pre-change and post-change density families with
  respect to a dominating measure `lam`, common-support condition `SupportEquiv`, and step measures
  `preStepMeasure` / `postStepMeasure`.
* `Papers.«arxiv-2310.17223».actionStepKernel`, `Papers.«arxiv-2310.17223».trajStepKernel`,
  `Papers.«arxiv-2310.17223».Pinf`, `Papers.«arxiv-2310.17223».Ppost`: Markov transition kernels
  and Ionescu–Tulcea trajectory measures `P_{∞, A}` and `P_{ν, A}^θ`.
* `Papers.«arxiv-2310.17223».preRandSigma`: pre-randomization `σ`-algebra
  `σ(ℱ_{k-1}, X_k)` independent of `randVar k`.
* `Papers.«arxiv-2310.17223».condExp_piLE_step_trajMeasure`,
  `Papers.«arxiv-2310.17223».condExp_obsFiltration_step_trajMeasure`,
  `Papers.«arxiv-2310.17223».condExp_step_eq_uniform_of_law`: conditional expectation transition
  formulas and uniform-exploration averages.
* `Papers.«arxiv-2310.17223».Ppost_eq_Pinf_on_obsFiltration`,
  `Papers.«arxiv-2310.17223».Ppost_eq_lintegral_exp_llr`: pre-change filtration agreement and the
  post-change likelihood-ratio Radon–Nikodym identity.
-/

open Filter MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology

universe u v w

public section

namespace Papers.arxiv_2310_17223

/-! ### Density model and single-step observation measures -/

section DensityModelSection

/-- Pre-change and post-change densities `{f_a^{θ₀} : a ∈ 𝔸}` and `{f_a^θ : θ ∈ Θ, a ∈ 𝔸}`
with respect to a dominating measure `lam`. -/
@[ext]
structure DensityModel {𝓧 : Type u} [MeasurableSpace 𝓧] (lam : Measure 𝓧)
    (𝔸 : Type v) (Θ : Type w) where
  /-- Pre-change observation density `f_a^{θ₀}` with respect to `lam`. -/
  fPre : 𝔸 → 𝓧 → ℝ
  /-- Post-change observation density `f_a^θ` with respect to `lam`. -/
  fPost : Θ → 𝔸 → 𝓧 → ℝ
  measurable_fPre : ∀ a, Measurable (fPre a)
  measurable_fPost : ∀ θ a, Measurable (fPost θ a)
  fPre_nonneg : ∀ a x, 0 ≤ fPre a x
  fPost_nonneg : ∀ θ a x, 0 ≤ fPost θ a x
  lintegral_fPre : ∀ a, ∫⁻ x, ENNReal.ofReal (fPre a x) ∂lam = 1
  lintegral_fPost : ∀ θ a, ∫⁻ x, ENNReal.ofReal (fPost θ a x) ∂lam = 1

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

/-- Whenever the action space is nonempty, the existence of normalized probability densities forces
the observation space `𝓧` to be nonempty. -/
theorem DensityModel.nonempty_of_action [Nonempty 𝔸] (M : DensityModel lam 𝔸 Θ) :
    Nonempty 𝓧 := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := M.lintegral_fPre (Classical.arbitrary 𝔸)
  have huniv : (Set.univ : Set 𝓧) = ∅ := Set.univ_eq_empty_iff.mpr h
  rw [← setLIntegral_univ, huniv, setLIntegral_empty] at h1
  exact zero_ne_one h1

/-- Common support condition guaranteeing that log-likelihood ratios `log(fPost / fPre)` and
`log(fPost θ / fPost θ')` do not hit `log 0 = 0` defaults. -/
def DensityModel.SupportEquiv (M : DensityModel lam 𝔸 Θ) : Prop :=
  ∀ θ a x, 0 < M.fPre a x ↔ 0 < M.fPost θ a x

/-- Equivalences of supports. -/
theorem DensityModel.supportEquiv_iff (M : DensityModel lam 𝔸 Θ) :
    M.SupportEquiv ↔ ∀ θ a x, 0 < M.fPre a x ↔ 0 < M.fPost θ a x := by
  rfl

/-- Pre-change observation probability measure `f_a^{θ₀} dλ` for action `a`. -/
noncomputable def DensityModel.preStepMeasure (M : DensityModel lam 𝔸 Θ) (a : 𝔸) : Measure 𝓧 :=
  lam.withDensity (fun x ↦ ENNReal.ofReal (M.fPre a x))

/-- Definitional formula for `preStepMeasure`. -/
theorem DensityModel.preStepMeasure_def (M : DensityModel lam 𝔸 Θ) (a : 𝔸) :
    M.preStepMeasure a = lam.withDensity (fun x ↦ ENNReal.ofReal (M.fPre a x)) := by
  rfl

/-- Post-change observation probability measure `f_a^θ dλ` for parameter `θ` and action `a`. -/
noncomputable def DensityModel.postStepMeasure (M : DensityModel lam 𝔸 Θ) (θ : Θ) (a : 𝔸) :
    Measure 𝓧 :=
  lam.withDensity (fun x ↦ ENNReal.ofReal (M.fPost θ a x))

/-- Definitional formula for `postStepMeasure`. -/
theorem DensityModel.postStepMeasure_def (M : DensityModel lam 𝔸 Θ) (θ : Θ) (a : 𝔸) :
    M.postStepMeasure θ a = lam.withDensity (fun x ↦ ENNReal.ofReal (M.fPost θ a x)) := by
  rfl

instance instIsProbabilityMeasurePreStep (M : DensityModel lam 𝔸 Θ) (a : 𝔸) :
    IsProbabilityMeasure (M.preStepMeasure a) where
  measure_univ := by
    rw [DensityModel.preStepMeasure_def, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ, M.lintegral_fPre a]

instance instIsProbabilityMeasurePostStep (M : DensityModel lam 𝔸 Θ) (θ : Θ) (a : 𝔸) :
    IsProbabilityMeasure (M.postStepMeasure θ a) where
  measure_univ := by
    rw [DensityModel.postStepMeasure_def, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ, M.lintegral_fPost θ a]

/-- Under `SupportEquiv`, `postStepMeasure θ a` is absolutely continuous with respect to
`preStepMeasure a`. -/
theorem DensityModel.postStepMeasure_ac_preStepMeasure (M : DensityModel lam 𝔸 Θ)
    (hsupp : M.SupportEquiv) (θ : Θ) (a : 𝔸) :
    M.postStepMeasure θ a ≪ M.preStepMeasure a := by
  intro s hs
  rw [DensityModel.postStepMeasure_def, withDensity_apply_eq_zero'
    (M.measurable_fPost θ a).ennreal_ofReal.aemeasurable]
  rw [DensityModel.preStepMeasure_def, withDensity_apply_eq_zero'
    (M.measurable_fPre a).ennreal_ofReal.aemeasurable] at hs
  have hset : {x | ENNReal.ofReal (M.fPost θ a x) ≠ 0} =
      {x | ENNReal.ofReal (M.fPre a x) ≠ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le, hsupp θ a x]
  rw [hset]
  exact hs

/-- Under `SupportEquiv`, `preStepMeasure a` is absolutely continuous with respect to
`postStepMeasure θ a`. -/
theorem DensityModel.preStepMeasure_ac_postStepMeasure (M : DensityModel lam 𝔸 Θ)
    (hsupp : M.SupportEquiv) (θ : Θ) (a : 𝔸) :
    M.preStepMeasure a ≪ M.postStepMeasure θ a := by
  intro s hs
  rw [DensityModel.preStepMeasure_def, withDensity_apply_eq_zero'
    (M.measurable_fPre a).ennreal_ofReal.aemeasurable]
  rw [DensityModel.postStepMeasure_def, withDensity_apply_eq_zero'
    (M.measurable_fPost θ a).ennreal_ofReal.aemeasurable] at hs
  have hset : {x | ENNReal.ofReal (M.fPre a x) ≠ 0} =
      {x | ENNReal.ofReal (M.fPost θ a x) ≠ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le, hsupp θ a x]
  rw [hset]
  exact hs

/-- Under `SupportEquiv`, any two post-change observation laws are mutually absolutely
continuous. -/
theorem DensityModel.postStepMeasure_ac_postStepMeasure (M : DensityModel lam 𝔸 Θ)
    (hsupp : M.SupportEquiv) (θ₁ θ₂ : Θ) (a : 𝔸) :
    M.postStepMeasure θ₁ a ≪ M.postStepMeasure θ₂ a :=
  (M.postStepMeasure_ac_preStepMeasure hsupp θ₁ a).trans
    (M.preStepMeasure_ac_postStepMeasure hsupp θ₂ a)

/-- `postStepMeasure θ a` equals `preStepMeasure a` weighted by `exp(log(fPost / fPre))`. -/
theorem DensityModel.postStepMeasure_eq_withDensity_preStepMeasure (M : DensityModel lam 𝔸 Θ)
    (hsupp : M.SupportEquiv) (θ : Θ) (a : 𝔸) :
    M.postStepMeasure θ a = (M.preStepMeasure a).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (Real.log (M.fPost θ a x / M.fPre a x)))) := by
  have hm : Measurable (fun x ↦
      ENNReal.ofReal (Real.exp (Real.log (M.fPost θ a x / M.fPre a x)))) :=
    (((M.measurable_fPost θ a).div (M.measurable_fPre a)).log.exp).ennreal_ofReal
  rw [DensityModel.postStepMeasure_def, DensityModel.preStepMeasure_def,
    ← withDensity_mul _ (M.measurable_fPre a).ennreal_ofReal hm]
  congr 1
  ext x
  simp only [Pi.mul_apply]
  by_cases hx : 0 < M.fPre a x
  · have hx' : 0 < M.fPost θ a x := (hsupp θ a x).mp hx
    rw [Real.exp_log (div_pos hx' hx), ← ENNReal.ofReal_mul (M.fPre_nonneg a x),
      mul_div_cancel₀ _ hx.ne']
  · have hx0 : M.fPre a x = 0 := le_antisymm (not_lt.mp hx) (M.fPre_nonneg a x)
    have hx'0 : M.fPost θ a x = 0 :=
      le_antisymm (not_lt.mp ((hsupp θ a x).not.mp hx)) (M.fPost_nonneg θ a x)
    simp [hx0, hx'0]

/-- Almost everywhere under `preStepMeasure a`, `0 < M.fPre a x`. -/
theorem DensityModel.ae_pos_preStepMeasure (M : DensityModel lam 𝔸 Θ) (a : 𝔸) :
    ∀ᵐ x ∂(M.preStepMeasure a), 0 < M.fPre a x := by
  rw [DensityModel.preStepMeasure_def,
    ae_withDensity_iff (M.measurable_fPre a).ennreal_ofReal]
  refine Eventually.of_forall fun x hx ↦ ?_
  simpa only [ne_eq, ENNReal.ofReal_eq_zero, not_le] using hx

/-- Almost everywhere under `postStepMeasure θ a`, `0 < M.fPost θ a x`. -/
theorem DensityModel.ae_pos_postStepMeasure (M : DensityModel lam 𝔸 Θ) (θ : Θ) (a : 𝔸) :
    ∀ᵐ x ∂(M.postStepMeasure θ a), 0 < M.fPost θ a x := by
  rw [DensityModel.postStepMeasure_def,
    ae_withDensity_iff (M.measurable_fPost θ a).ennreal_ofReal]
  refine Eventually.of_forall fun x hx ↦ ?_
  simpa only [ne_eq, ENNReal.ofReal_eq_zero, not_le] using hx

end DensityModelSection

/-! ### Transition kernels and Ionescu–Tulcea trajectory measures -/

section TrajectoryLaws

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

/-- Single-step action-parameterized Markov kernel `(law a) × uniformMeasure 0 1` on `𝓧 × ℝ`. -/
noncomputable def actionStepKernel [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (law : 𝔸 → Measure 𝓧) :
    Kernel 𝔸 (𝓧 × ℝ) where
  toFun a := (law a).prod (TauCeti.Probability.uniformMeasure 0 1)
  measurable' := Measurable.of_discrete

instance instIsMarkovKernelActionStep [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (law : 𝔸 → Measure 𝓧) [∀ a, IsProbabilityMeasure (law a)] :
    IsMarkovKernel (actionStepKernel law) :=
  ⟨fun _ ↦ by dsimp [actionStepKernel]; infer_instance⟩

/-- Action selector at transition step `k` from prefix `Finset.Iic k`. -/
noncomputable def policyActAt [MeasurableSpace 𝔸] (A : ControlPolicy 𝓧 𝔸) :
    (k : ℕ) → (Π _ : Finset.Iic k, 𝓧 × ℝ) → 𝔸
  | 0, x => A.initAct (x ⟨0, Finset.mem_Iic.2 le_rfl⟩).2
  | m + 1, x => A.stepAct m x

private lemma measurable_policyActAt [MeasurableSpace 𝔸] (A : ControlPolicy 𝓧 𝔸) (k : ℕ) :
    Measurable (policyActAt A k) := by
  cases k with
  | zero => exact A.measurable_initAct.comp (measurable_snd.comp (measurable_pi_apply _))
  | succ m => exact A.measurable_stepAct m

/-- Evaluating `policyActAt A k` on `frestrictLe k ω` yields `A.act (k + 1) ω`. -/
@[simp]
theorem policyActAt_frestrictLe [MeasurableSpace 𝔸] [Nonempty 𝔸] (A : ControlPolicy 𝓧 𝔸)
    (k : ℕ) (ω : PathSpace 𝓧) :
    policyActAt A k (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k ω) = A.act (k + 1) ω := by
  cases k with
  | zero => rw [A.act_one, randVar_apply]; rfl
  | succ m => rw [A.act_add_two]; rfl

/-- Step `k` transition kernel `(Π _ : Finset.Iic k, 𝓧 × ℝ) ⇝ 𝓧 × ℝ`. -/
noncomputable def trajStepKernel [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (stepLaw : ℕ → 𝔸 → Measure 𝓧)
    (A : ControlPolicy 𝓧 𝔸) (k : ℕ) :
    Kernel (Π _ : Finset.Iic k, 𝓧 × ℝ) (𝓧 × ℝ) :=
  (actionStepKernel (stepLaw (k + 1))).comap (policyActAt A k) (measurable_policyActAt A k)

instance instIsMarkovKernelTrajStep [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (stepLaw : ℕ → 𝔸 → Measure 𝓧) [∀ n a, IsProbabilityMeasure (stepLaw n a)]
    (A : ControlPolicy 𝓧 𝔸) (k : ℕ) :
    IsMarkovKernel (trajStepKernel stepLaw A k) := by
  unfold trajStepKernel
  infer_instance

/-- Initial law at coordinate `0` on `𝓧 × ℝ`: deterministic unused coordinate and
`uniformMeasure 0 1` on `U₀`. -/
noncomputable def initUniformLaw [Nonempty 𝓧] : Measure (𝓧 × ℝ) :=
  (Measure.dirac (Classical.arbitrary 𝓧)).prod (TauCeti.Probability.uniformMeasure 0 1)

instance instIsProbabilityMeasureInitUniform [Nonempty 𝓧] :
    IsProbabilityMeasure (initUniformLaw (𝓧 := 𝓧)) := by
  unfold initUniformLaw
  infer_instance

/-- Trajectory probability measure `P_{∞, A}` when no change occurs (`sec:prob_form`). -/
noncomputable def Pinf [Nonempty 𝓧] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) :
    Measure (PathSpace 𝓧) :=
  Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧))
    (trajStepKernel (fun _ ↦ M.preStepMeasure) A)

/-- Definitional formula for `Pinf`. -/
theorem Pinf_def [Nonempty 𝓧] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) :
    Pinf M A = Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧))
      (trajStepKernel (fun _ ↦ M.preStepMeasure) A) := by
  rfl

/-- Step-`n` observation probability law under change at time `ν` to post-change parameter `θ`. -/
noncomputable def DensityModel.postStepLaw (M : DensityModel lam 𝔸 Θ) (ν : ℕ) (θ : Θ)
    (n : ℕ) (a : 𝔸) : Measure 𝓧 :=
  if n < ν then M.preStepMeasure a else M.postStepMeasure θ a

/-- Definitional formula for `DensityModel.postStepLaw`. -/
@[simp]
theorem DensityModel.postStepLaw_apply (M : DensityModel lam 𝔸 Θ) (ν : ℕ) (θ : Θ)
    (n : ℕ) (a : 𝔸) :
    M.postStepLaw ν θ n a = if n < ν then M.preStepMeasure a else M.postStepMeasure θ a := by
  rfl

instance instIsProbabilityMeasurePostStepLaw (M : DensityModel lam 𝔸 Θ) (ν : ℕ) (θ : Θ)
    (n : ℕ) (a : 𝔸) : IsProbabilityMeasure (M.postStepLaw ν θ n a) := by
  rw [DensityModel.postStepLaw_apply]
  split_ifs <;> infer_instance

/-- Trajectory probability measure `P_{ν, A}^θ` when change occurs at time `ν` to parameter `θ`
(`sec:prob_form`). -/
noncomputable def Ppost [Nonempty 𝓧] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (M : DensityModel lam 𝔸 Θ) (ν : ℕ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸) :
    Measure (PathSpace 𝓧) :=
  Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧))
    (trajStepKernel (M.postStepLaw ν θ) A)

/-- Definitional formula for `Ppost`. -/
theorem Ppost_def [Nonempty 𝓧] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (M : DensityModel lam 𝔸 Θ) (ν : ℕ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸) :
    Ppost M ν θ A = Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧))
      (trajStepKernel (M.postStepLaw ν θ) A) := by
  rfl

instance instIsProbabilityMeasurePinf [Nonempty 𝓧] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) :
    IsProbabilityMeasure (Pinf M A) := by
  rw [Pinf_def]
  infer_instance

instance instIsProbabilityMeasurePpost [Nonempty 𝓧] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] (M : DensityModel lam 𝔸 Θ) (ν : ℕ) (θ : Θ)
    (A : ControlPolicy 𝓧 𝔸) :
    IsProbabilityMeasure (Ppost M ν θ A) := by
  rw [Ppost_def]
  infer_instance

end TrajectoryLaws

/-! ### Independence, pre-randomization filtration, and step conditional expectations -/

section TrajectoryProperties

/-- Pre-randomization `σ`-algebra `σ(ℱ_{k-1}, X_k)` at step `k` (`⊥` at `0`), strictly excluding
`U_k = randVar k`. -/
@[instance_reducible]
def preRandSigma (𝓧 : Type u) [MeasurableSpace 𝓧] : ℕ → MeasurableSpace (PathSpace 𝓧)
  | 0 => ⊥
  | k + 1 =>
    MeasurableSpace.comap
      (fun ω : PathSpace 𝓧 ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k ω, obs (k + 1) ω))
      inferInstance

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

/-- Observation coordinate `obs n` is measurable on `PathSpace 𝓧`. -/
theorem measurable_obs (n : ℕ) : Measurable (obs (𝓧 := 𝓧) n) := by
  rw [obs_def]
  exact measurable_fst.comp (measurable_pi_apply n)

/-- Randomization variable `randVar n` is measurable on `PathSpace 𝓧`. -/
theorem measurable_randVar (n : ℕ) : Measurable (randVar (𝓧 := 𝓧) n) := by
  rw [randVar_def]
  exact measurable_snd.comp (measurable_pi_apply n)

/-- At `0`, `preRandSigma 𝓧 0 = ⊥`. -/
@[simp]
theorem preRandSigma_zero : preRandSigma 𝓧 0 = ⊥ := by
  rfl

/-- At `k + 1`, `preRandSigma 𝓧 (k + 1)` is the comap of `(frestrictLe k, obs (k + 1))`. -/
@[simp]
theorem preRandSigma_succ (k : ℕ) :
    preRandSigma 𝓧 (k + 1) =
      MeasurableSpace.comap
        (fun ω : PathSpace 𝓧 ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k ω, obs (k + 1) ω))
        inferInstance := by
  rfl

/-- `obsFiltration 𝓧 k ≤ preRandSigma 𝓧 (k + 1)`. -/
theorem obsFiltration_le_preRandSigma_succ (k : ℕ) :
    obsFiltration 𝓧 k ≤ preRandSigma 𝓧 (k + 1) := by
  cases k with
  | zero => rw [obsFiltration_zero]; exact bot_le
  | succ m =>
    rw [obsFiltration_succ, Filtration.piLE_eq_comap_frestrictLe, preRandSigma_succ]
    have hcomp : frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) (m + 1) =
        Prod.fst ∘ (fun ω : PathSpace 𝓧 ↦
          (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) (m + 1) ω, obs (m + 2) ω)) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le

/-- `preRandSigma 𝓧 k ≤ obsFiltration 𝓧 k`. -/
theorem preRandSigma_le_obsFiltration (k : ℕ) :
    preRandSigma 𝓧 k ≤ obsFiltration 𝓧 k := by
  cases k with
  | zero => rw [preRandSigma_zero, obsFiltration_zero]
  | succ m =>
    rw [preRandSigma_succ]
    refine Measurable.comap_le ?_
    refine Measurable.prodMk ?_ (measurable_obs_of_le le_rfl (by omega))
    rw [obsFiltration_succ, Filtration.piLE_eq_comap_frestrictLe,
      ← frestrictLe₂_comp_frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) (Nat.le_succ m)]
    exact (measurable_frestrictLe₂ (Nat.le_succ m)).comp (comap_measurable _)

/-- `preRandSigma 𝓧 k` is coarser than the ambient `σ`-algebra on `PathSpace 𝓧`. -/
theorem preRandSigma_le (k : ℕ) :
    preRandSigma 𝓧 k ≤ (inferInstance : MeasurableSpace (PathSpace 𝓧)) :=
  (preRandSigma_le_obsFiltration k).trans ((obsFiltration 𝓧).le k)

/-- `obs (k + 1)` is `preRandSigma 𝓧 (k + 1)`-measurable. -/
theorem measurable_obs_preRandSigma (k : ℕ) :
    Measurable[preRandSigma 𝓧 (k + 1)] (obs (k + 1)) := by
  rw [preRandSigma_succ]
  exact measurable_snd.comp (comap_measurable _)

variable [Nonempty 𝓧] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
  (stepLaw : ℕ → 𝔸 → Measure 𝓧) [∀ n a, IsProbabilityMeasure (stepLaw n a)]
  (A : ControlPolicy 𝓧 𝔸)

private lemma map_randVar_zero_traj :
    (Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧))
      (trajStepKernel stepLaw A)).map (randVar 0) = TauCeti.Probability.uniformMeasure 0 1 := by
  set P : Measure (PathSpace 𝓧) :=
    Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
  have hr0 : randVar (𝓧 := 𝓧) 0 =
      Prod.snd ∘ (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ 𝓧 × ℝ)) ∘
        frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) 0 := by
    ext ω; rw [randVar_apply]; rfl
  have hmap0 : P.map (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) 0) =
      (initUniformLaw (𝓧 := 𝓧)).map
        (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ 𝓧 × ℝ)).symm := by
    dsimp [P]
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have hmap_pi : P.map (⇑(MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ 𝓧 × ℝ)) ∘
      frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) 0) = initUniformLaw (𝓧 := 𝓧) := by
    rw [← Measure.map_map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ 𝓧 × ℝ)).measurable
        (measurable_frestrictLe 0), hmap0,
      Measure.map_map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ 𝓧 × ℝ)).measurable
        (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ 𝓧 × ℝ)).symm.measurable,
      MeasurableEquiv.self_comp_symm, Measure.map_id]
  rw [hr0, ← Measure.map_map measurable_snd (by fun_prop), hmap_pi,
    initUniformLaw, Measure.map_snd_prod, measure_univ, one_smul]

/-- Under any `stepLaw`-trajectory measure, `A.act 1` is uniformly distributed on `𝔸`. -/
theorem map_act_one_trajMeasure :
    (Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧))
      (trajStepKernel stepLaw A)).map (fun ω ↦ A.initAct (randVar 0 ω)) = uniformOn Set.univ := by
  rw [← Function.comp_def A.initAct (randVar 0),
    ← Measure.map_map A.measurable_initAct (measurable_randVar 0),
    map_randVar_zero_traj, A.map_initAct_uniform]

/-- Under `Pinf M A`, `A.act 1` has uniform distribution on `𝔸` (`ass:basic`). -/
theorem map_act_one_Pinf [Nonempty 𝔸] (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) :
    (Pinf M A).map (A.act 1) = uniformOn Set.univ := by
  have hact1 : A.act (𝓧 := 𝓧) 1 = fun ω ↦ A.initAct (randVar 0 ω) := funext A.act_one
  rw [Pinf_def, hact1]
  exact map_act_one_trajMeasure (fun _ ↦ M.preStepMeasure) A

/-- Under `Ppost M ν θ A`, `A.act 1` has uniform distribution on `𝔸` (`ass:basic`). -/
theorem map_act_one_Ppost [Nonempty 𝔸] (M : DensityModel lam 𝔸 Θ) (ν : ℕ) (θ : Θ)
    (A : ControlPolicy 𝓧 𝔸) :
    (Ppost M ν θ A).map (A.act 1) = uniformOn Set.univ := by
  have hact1 : A.act (𝓧 := 𝓧) 1 = fun ω ↦ A.initAct (randVar 0 ω) := funext A.act_one
  rw [Ppost_def, hact1]
  exact map_act_one_trajMeasure (M.postStepLaw ν θ) A

/-- Under any `stepLaw`-trajectory measure, `U_n` (`1 ≤ n`) is uniform on `[0, 1]` and
independent of `obsFiltration 𝓧 (n - 1)` (`ass:basic`). -/
theorem indep_obsFiltration_randVar_trajMeasure {n : ℕ} (hn : 1 ≤ n) :
    let P : Measure (PathSpace 𝓧) :=
      Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
    Indep (obsFiltration 𝓧 (n - 1)) (MeasurableSpace.comap (randVar n) inferInstance) P ∧
      P.map (randVar n) = TauCeti.Probability.uniformMeasure 0 1 := by
  cases n with
  | zero => omega
  | succ k =>
    set P : Measure (PathSpace 𝓧) :=
      Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
    have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ 𝓧 × ℝ)
      (μ₀ := initUniformLaw (𝓧 := 𝓧)) (κ := trajStepKernel stepLaw A) (a := k)
    have hU_map : P.map (randVar (k + 1)) = TauCeti.Probability.uniformMeasure 0 1 := by
      have hcomp_u : randVar (𝓧 := 𝓧) (k + 1) =
          (fun p : (Π _ : Finset.Iic k, 𝓧 × ℝ) × (𝓧 × ℝ) ↦ p.2.2) ∘
            (fun ω ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k ω, ω (k + 1))) := by
        ext ω; rw [randVar_apply]; rfl
      rw [hcomp_u, ← Measure.map_map (by fun_prop) (by fun_prop), ← hcomp]
      ext s hs
      rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply (hs.preimage (by fun_prop))]
      have hsec : ∀ x : Π _ : Finset.Iic k, 𝓧 × ℝ,
          trajStepKernel stepLaw A k x
            (Prod.mk x ⁻¹' ((fun p : _ × (𝓧 × ℝ) ↦ p.2.2) ⁻¹' s)) =
            TauCeti.Probability.uniformMeasure 0 1 s := fun x ↦ by
        have hsub : Prod.mk x ⁻¹'
            ((fun p : (Π _ : Finset.Iic k, 𝓧 × ℝ) × (𝓧 × ℝ) ↦ p.2.2) ⁻¹' s) =
            Set.univ ×ˢ s := by
          ext z; simp
        change ((stepLaw (k + 1) (policyActAt A k x)).prod
          (TauCeti.Probability.uniformMeasure 0 1)) _ = _
        rw [hsub, Measure.prod_prod, measure_univ, one_mul]
      simp_rw [hsec]
      rw [lintegral_const, measure_univ, mul_one]
    refine ⟨?_, hU_map⟩
    rw [Nat.add_sub_cancel]
    cases k with
    | zero =>
      rw [obsFiltration_zero]
      exact indep_bot_left _
    | succ m =>
      rw [obsFiltration_succ, Filtration.piLE_eq_comap_frestrictLe]
      rw [Indep_iff]
      rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
      have hE_eq : (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) (m + 1) ⁻¹' S) ∩
            (randVar (m + 2) ⁻¹' T) =
          (fun ω ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) (m + 1) ω, ω (m + 2))) ⁻¹'
            (S ×ˢ (Set.univ ×ˢ T)) := by
        ext ω
        simp [randVar_apply]
      have hS_eq : P (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) (m + 1) ⁻¹' S) =
          (P.map (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) (m + 1))) S :=
        (Measure.map_apply (measurable_frestrictLe (m + 1)) hS).symm
      have hT_eq : P (randVar (m + 2) ⁻¹' T) = TauCeti.Probability.uniformMeasure 0 1 T := by
        rw [← hU_map, Measure.map_apply (measurable_randVar _) hT]
      rw [hE_eq, ← Measure.map_apply (by fun_prop) (hS.prod (MeasurableSet.univ.prod hT)),
        ← hcomp, Measure.compProd_apply_prod hS (MeasurableSet.univ.prod hT)]
      have hsec : ∀ x : Π _ : Finset.Iic (m + 1), 𝓧 × ℝ,
          trajStepKernel stepLaw A (m + 1) x (Set.univ ×ˢ T) =
            TauCeti.Probability.uniformMeasure 0 1 T := fun x ↦ by
        change ((stepLaw (m + 2) (policyActAt A (m + 1) x)).prod
          (TauCeti.Probability.uniformMeasure 0 1)) (Set.univ ×ˢ T) = _
        rw [Measure.prod_prod, measure_univ, one_mul]
      simp_rw [hsec]
      rw [setLIntegral_const, hS_eq, hT_eq, mul_comm]

/-- Under any `stepLaw`-trajectory measure, `randVar k` is uniform on `[0, 1]` for all `k`. -/
theorem map_randVar_trajMeasure (k : ℕ) :
    (Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧))
      (trajStepKernel stepLaw A)).map (randVar k) = TauCeti.Probability.uniformMeasure 0 1 := by
  cases k with
  | zero => exact map_randVar_zero_traj stepLaw A
  | succ m => exact (indep_obsFiltration_randVar_trajMeasure stepLaw A (Nat.succ_pos m)).2

/-- Under any `stepLaw`-trajectory measure, `X_n` is independent of `U_n` (`1 ≤ n`, `ass:basic`). -/
theorem indepFun_obs_randVar_trajMeasure {n : ℕ} (hn : 1 ≤ n) :
    let P : Measure (PathSpace 𝓧) :=
      Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
    IndepFun (obs n) (randVar n) P := by
  cases n with
  | zero => omega
  | succ k =>
    set P : Measure (PathSpace 𝓧) :=
      Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
    have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ 𝓧 × ℝ)
      (μ₀ := initUniformLaw (𝓧 := 𝓧)) (κ := trajStepKernel stepLaw A) (a := k)
    rw [IndepFun_iff]
    rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    have hST : (obs (k + 1) ⁻¹' S) ∩ (randVar (k + 1) ⁻¹' T) =
        (fun ω ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k ω, ω (k + 1))) ⁻¹'
          (Set.univ ×ˢ (S ×ˢ T)) := by
      ext ω; simp [obs_apply, randVar_apply]
    have hS_eq : obs (k + 1) ⁻¹' S =
        (fun ω ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k ω, ω (k + 1))) ⁻¹'
          (Set.univ ×ˢ (S ×ˢ Set.univ)) := by
      ext ω; simp [obs_apply]
    have hT_eq : randVar (k + 1) ⁻¹' T =
        (fun ω ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k ω, ω (k + 1))) ⁻¹'
          (Set.univ ×ˢ (Set.univ ×ˢ T)) := by
      ext ω; simp [randVar_apply]
    rw [hST, hS_eq, hT_eq,
      ← Measure.map_apply (by fun_prop) (MeasurableSet.univ.prod (hS.prod hT)),
      ← Measure.map_apply (by fun_prop) (MeasurableSet.univ.prod (hS.prod MeasurableSet.univ)),
      ← Measure.map_apply (by fun_prop) (MeasurableSet.univ.prod (MeasurableSet.univ.prod hT)),
      ← hcomp, Measure.compProd_apply_prod MeasurableSet.univ (hS.prod hT),
      Measure.compProd_apply_prod MeasurableSet.univ (hS.prod MeasurableSet.univ),
      Measure.compProd_apply_prod MeasurableSet.univ (MeasurableSet.univ.prod hT)]
    have hk_prod (B : Set 𝓧) (C : Set ℝ) (x : Π _ : Finset.Iic k, 𝓧 × ℝ) :
        trajStepKernel stepLaw A k x (B ×ˢ C) =
          stepLaw (k + 1) (policyActAt A k x) B * TauCeti.Probability.uniformMeasure 0 1 C := by
      change ((stepLaw (k + 1) (policyActAt A k x)).prod
        (TauCeti.Probability.uniformMeasure 0 1)) (B ×ˢ C) = _
      rw [Measure.prod_prod]
    simp_rw [hk_prod, measure_univ, one_mul, mul_one]
    rw [setLIntegral_univ, setLIntegral_univ, setLIntegral_univ, lintegral_const, measure_univ,
      mul_one]
    have hmeas_g : Measurable (fun x : Π _ : Finset.Iic k, 𝓧 × ℝ ↦
        stepLaw (k + 1) (policyActAt A k x) S) :=
      (Measure.measurable_coe hS).comp
        (Measurable.of_discrete.comp (measurable_policyActAt A k))
    rw [lintegral_mul_const _ hmeas_g]

/-- Under any `stepLaw`-trajectory measure, `U_k = randVar k` is independent of
`preRandSigma 𝓧 k` for every `k : ℕ`. -/
theorem indep_preRandSigma_randVar_trajMeasure (k : ℕ) :
    let P : Measure (PathSpace 𝓧) :=
      Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
    Indep (preRandSigma 𝓧 k) (MeasurableSpace.comap (randVar k) inferInstance) P := by
  cases k with
  | zero => exact indep_bot_left _
  | succ m =>
    set P : Measure (PathSpace 𝓧) :=
      Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
    have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ 𝓧 × ℝ)
      (μ₀ := initUniformLaw (𝓧 := 𝓧)) (κ := trajStepKernel stepLaw A) (a := m)
    rw [preRandSigma_succ, Indep_iff]
    rintro _ _ ⟨E, hE, rfl⟩ ⟨T, hT, rfl⟩
    let φ : PathSpace 𝓧 → (Π _ : Finset.Iic m, 𝓧 × ℝ) × (𝓧 × ℝ) :=
      fun ω ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) m ω, ω (m + 1))
    have hφ_meas : Measurable φ := (measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1))
    let E' : Set ((Π _ : Finset.Iic m, 𝓧 × ℝ) × (𝓧 × ℝ)) := {p | (p.1, p.2.1) ∈ E}
    have hE'_meas : MeasurableSet E' :=
      hE.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    let ET' : Set ((Π _ : Finset.Iic m, 𝓧 × ℝ) × (𝓧 × ℝ)) :=
      {p | (p.1, p.2.1) ∈ E ∧ p.2.2 ∈ T}
    have hET'_meas : MeasurableSet ET' :=
      hE'_meas.inter (hT.preimage (measurable_snd.comp measurable_snd))
    have hET_pre : (fun ω ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) m ω, obs (m + 1) ω)) ⁻¹' E ∩
        (randVar (m + 1) ⁻¹' T) = φ ⁻¹' ET' := by
      ext ω; simp [φ, ET', obs_apply, randVar_apply]
    have hE_pre : (fun ω ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) m ω, obs (m + 1) ω)) ⁻¹' E =
        φ ⁻¹' E' := by
      ext ω; simp [φ, E', obs_apply]
    rw [hET_pre, hE_pre, ← Measure.map_apply hφ_meas hET'_meas,
      ← Measure.map_apply hφ_meas hE'_meas, ← hcomp, Measure.compProd_apply hET'_meas,
      Measure.compProd_apply hE'_meas]
    have hT_prob : P (randVar (m + 1) ⁻¹' T) = TauCeti.Probability.uniformMeasure 0 1 T := by
      rw [← map_randVar_trajMeasure stepLaw A (m + 1),
        Measure.map_apply (measurable_randVar _) hT]
    have hsec_ET : ∀ x : Π _ : Finset.Iic m, 𝓧 × ℝ,
        trajStepKernel stepLaw A m x (Prod.mk x ⁻¹' ET') =
          stepLaw (m + 1) (policyActAt A m x) {y | (x, y) ∈ E} *
            TauCeti.Probability.uniformMeasure 0 1 T := fun x ↦ by
      have hsub : Prod.mk x ⁻¹' ET' = {y : 𝓧 | (x, y) ∈ E} ×ˢ T := by
        ext z; simp [ET']
      change ((stepLaw (m + 1) (policyActAt A m x)).prod
        (TauCeti.Probability.uniformMeasure 0 1)) (Prod.mk x ⁻¹' ET') = _
      rw [hsub, Measure.prod_prod]
    have hsec_E : ∀ x : Π _ : Finset.Iic m, 𝓧 × ℝ,
        trajStepKernel stepLaw A m x (Prod.mk x ⁻¹' E') =
          stepLaw (m + 1) (policyActAt A m x) {y | (x, y) ∈ E} := fun x ↦ by
      have hsub : Prod.mk x ⁻¹' E' = {y : 𝓧 | (x, y) ∈ E} ×ˢ Set.univ := by
        ext z; simp [E']
      change ((stepLaw (m + 1) (policyActAt A m x)).prod
        (TauCeti.Probability.uniformMeasure 0 1)) (Prod.mk x ⁻¹' E') = _
      rw [hsub, Measure.prod_prod, measure_univ, mul_one]
    simp_rw [hsec_ET, hsec_E, hT_prob]
    have hmeas_sec : Measurable (fun x : Π _ : Finset.Iic m, 𝓧 × ℝ ↦
        stepLaw (m + 1) (policyActAt A m x) {y | (x, y) ∈ E}) := by
      have hsec_eq : (fun x : Π _ : Finset.Iic m, 𝓧 × ℝ ↦
          stepLaw (m + 1) (policyActAt A m x) {y | (x, y) ∈ E}) =
          fun x ↦ trajStepKernel stepLaw A m x (Prod.mk x ⁻¹' E') := by
        ext x; exact (hsec_E x).symm
      rw [hsec_eq]
      exact Kernel.measurable_kernel_prodMk_left hE'_meas
    exact lintegral_mul_const _ hmeas_sec

omit [Nonempty 𝓧] in
private lemma measurable_uncurry_discrete {β : Type*} [MeasurableSpace β]
    [Countable 𝔸] {f : 𝔸 → 𝓧 → β} (hf : ∀ a, Measurable (f a)) :
    Measurable (fun q : 𝔸 × 𝓧 ↦ f q.1 q.2) := by
  intro s hs
  have heq : (fun q : 𝔸 × 𝓧 ↦ f q.1 q.2) ⁻¹' s = ⋃ a : 𝔸, {a} ×ˢ (f a ⁻¹' s) := by
    ext ⟨a, x⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.of_discrete.prod (hf a hs)

/-- Almost-everywhere strict positivity along any `stepLaw`-trajectory measure for step-wise
measurable positive functions. -/
theorem ae_pos_step_trajMeasure [Countable 𝔸] [Nonempty 𝔸]
    (g : ℕ → 𝔸 → 𝓧 → ℝ) (hg_meas : ∀ n a, Measurable (g n a))
    (hg_ae : ∀ n a, ∀ᵐ x ∂(stepLaw n a), 0 < g n a x) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂(Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)),
      0 < g n (A.act n ω) (obs n ω) := by
  cases n with
  | zero => omega
  | succ k =>
    let T : Set ((Π _ : Finset.Iic k, 𝓧 × ℝ) × (𝓧 × ℝ)) :=
      {p | ¬ 0 < g (k + 1) (policyActAt A k p.1) p.2.1}
    have hgm : Measurable (fun p : (Π _ : Finset.Iic k, 𝓧 × ℝ) × (𝓧 × ℝ) ↦
        g (k + 1) (policyActAt A k p.1) p.2.1) :=
      (measurable_uncurry_discrete (hg_meas (k + 1))).comp
        (((measurable_policyActAt A k).comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd))
    have hT_meas : MeasurableSet T := (measurableSet_lt measurable_const hgm).compl
    have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ 𝓧 × ℝ)
      (μ₀ := initUniformLaw (𝓧 := 𝓧)) (κ := trajStepKernel stepLaw A) (a := k)
    have hpre : {ω : PathSpace 𝓧 | ¬ 0 < g (k + 1) (A.act (k + 1) ω) (obs (k + 1) ω)} =
        (fun ω ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k ω, ω (k + 1))) ⁻¹' T := by
      ext ω
      simp [T, policyActAt_frestrictLe, obs_apply]
    rw [ae_iff, hpre, ← Measure.map_apply (by fun_prop) hT_meas, ← hcomp,
      Measure.compProd_apply hT_meas]
    have hsec : ∀ x : Π _ : Finset.Iic k, 𝓧 × ℝ,
        trajStepKernel stepLaw A k x (Prod.mk x ⁻¹' T) = 0 := fun x ↦ by
      have hsub : Prod.mk x ⁻¹' T =
          {y : 𝓧 | ¬ 0 < g (k + 1) (policyActAt A k x) y} ×ˢ Set.univ := by
        ext z; simp [T]
      change ((stepLaw (k + 1) (policyActAt A k x)).prod
        (TauCeti.Probability.uniformMeasure 0 1)) (Prod.mk x ⁻¹' T) = 0
      rw [hsub, Measure.prod_prod, measure_univ, mul_one, ae_iff.mp (hg_ae (k + 1) _)]
    simp [hsec]

private lemma integrable_pair_step_trajMeasure [Finite 𝔸] (k : ℕ)
    (φ : 𝔸 → 𝓧 → ℝ) (hφ_meas : ∀ a, Measurable (φ a))
    (hφ_int : ∀ a, Integrable (φ a) (stepLaw (k + 1) a)) :
    let P : Measure (PathSpace 𝓧) :=
      Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
    Integrable (fun p : (Π _ : Finset.Iic k, 𝓧 × ℝ) × (𝓧 × ℝ) ↦ φ (policyActAt A k p.1) p.2.1)
      ((P.map (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k)) ⊗ₘ trajStepKernel stepLaw A k) := by
  have : Fintype 𝔸 := Fintype.ofFinite 𝔸
  set P : Measure (PathSpace 𝓧) :=
    Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
  let ψ : (Π _ : Finset.Iic k, 𝓧 × ℝ) × (𝓧 × ℝ) → ℝ :=
    fun p ↦ φ (policyActAt A k p.1) p.2.1
  have hψ_meas : Measurable ψ :=
    (measurable_uncurry_discrete hφ_meas).comp
      (((measurable_policyActAt A k).comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))
  let B : ℝ≥0∞ := ∑ a : 𝔸, ∫⁻ y, ‖φ a y‖ₑ ∂(stepLaw (k + 1) a)
  have hB_lt : B < ⊤ := ENNReal.sum_lt_top.mpr fun a _ ↦ (hφ_int a).2
  have hlint : ∫⁻ p, ‖ψ p‖ₑ ∂((P.map (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k)) ⊗ₘ
      trajStepKernel stepLaw A k) ≤ B := by
    rw [Measure.lintegral_compProd hψ_meas.eNorm]
    calc ∫⁻ x, ∫⁻ z, ‖ψ (x, z)‖ₑ ∂(trajStepKernel stepLaw A k x)
          ∂(P.map (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k))
        = ∫⁻ x, ∫⁻ y, ‖φ (policyActAt A k x) y‖ₑ ∂(stepLaw (k + 1) (policyActAt A k x))
            ∂(P.map (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k)) := by
          refine lintegral_congr fun x ↦ ?_
          change ∫⁻ z : 𝓧 × ℝ, ‖φ (policyActAt A k x) z.1‖ₑ
              ∂((stepLaw (k + 1) (policyActAt A k x)).prod
                (TauCeti.Probability.uniformMeasure 0 1)) = _
          have hφ_fst_meas : Measurable (fun z : 𝓧 × ℝ ↦ ‖φ (policyActAt A k x) z.1‖ₑ) :=
            (hφ_meas _).eNorm.comp measurable_fst
          rw [lintegral_prod _ hφ_fst_meas.aemeasurable]
          simp [measure_univ]
      _ ≤ ∫⁻ _, B ∂(P.map (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k)) := by
          refine lintegral_mono fun x ↦ ?_
          exact Finset.single_le_sum (f := fun a ↦ ∫⁻ y, ‖φ a y‖ₑ ∂(stepLaw (k + 1) a))
            (fun _ _ ↦ zero_le) (Finset.mem_univ _)
      _ = B := by simp
  exact ⟨hψ_meas.aestronglyMeasurable, lt_of_le_of_lt hlint hB_lt⟩

/-- If `φ : 𝔸 → 𝓧 → ℝ` is measurable and `stepLaw (k + 1) a`-integrable for every `a` in a
finite action space `𝔸`, then `ω ↦ φ (A.act (k + 1) ω) (obs (k + 1) ω)` is `P`-integrable. -/
theorem integrable_step_trajMeasure [Finite 𝔸] [Nonempty 𝔸] (k : ℕ)
    (φ : 𝔸 → 𝓧 → ℝ) (hφ_meas : ∀ a, Measurable (φ a))
    (hφ_int : ∀ a, Integrable (φ a) (stepLaw (k + 1) a)) :
    Integrable (fun ω ↦ φ (A.act (k + 1) ω) (obs (k + 1) ω))
      (Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)) := by
  set P : Measure (PathSpace 𝓧) :=
    Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
  have hψ_int := integrable_pair_step_trajMeasure stepLaw A k φ hφ_meas hφ_int
  dsimp only at hψ_int
  have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ ↦ 𝓧 × ℝ)
    (μ₀ := initUniformLaw (𝓧 := 𝓧)) (κ := trajStepKernel stepLaw A) (a := k)
  rw [hcomp] at hψ_int
  have hφ_comp : (fun ω ↦ φ (A.act (k + 1) ω) (obs (k + 1) ω)) =
      (fun p : (Π _ : Finset.Iic k, 𝓧 × ℝ) × (𝓧 × ℝ) ↦ φ (policyActAt A k p.1) p.2.1) ∘
        (fun ω ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k ω, ω (k + 1))) := by
    ext ω; simp
  rw [hφ_comp]
  exact hψ_int.comp_measurable (by fun_prop)

/-- Conditional expectation of `φ (A.act (k + 1) ω) (obs (k + 1) ω)` given `Filtration.piLE k`
equals `∫ y, φ (A.act (k + 1) ω) y ∂stepLaw (k + 1) (A.act (k + 1) ω)` almost surely. -/
theorem condExp_piLE_step_trajMeasure [Finite 𝔸] [Nonempty 𝔸] (k : ℕ)
    (φ : 𝔸 → 𝓧 → ℝ) (hφ_meas : ∀ a, Measurable (φ a))
    (hφ_int : ∀ a, Integrable (φ a) (stepLaw (k + 1) a)) :
    let P : Measure (PathSpace 𝓧) :=
      Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
    P[fun ω ↦ φ (A.act (k + 1) ω) (obs (k + 1) ω) |
        Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) k] =ᵐ[P]
      fun ω ↦ ∫ y, φ (A.act (k + 1) ω) y ∂(stepLaw (k + 1) (A.act (k + 1) ω)) := by
  have : Fintype 𝔸 := Fintype.ofFinite 𝔸
  set P : Measure (PathSpace 𝓧) :=
    Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
  let h : 𝔸 → ℝ := fun a ↦ ∫ y, φ a y ∂(stepLaw (k + 1) a)
  let g : PathSpace 𝓧 → ℝ := fun ω ↦ h (A.act (k + 1) ω)
  have hf_int : Integrable (fun ω ↦ φ (A.act (k + 1) ω) (obs (k + 1) ω)) P :=
    integrable_step_trajMeasure stepLaw A k φ hφ_meas hφ_int
  have hm_sub : Measurable (fun x : Π _ : Finset.Iic k, 𝓧 × ℝ ↦ h (policyActAt A k x)) :=
    (Measurable.of_discrete (f := h)).comp (measurable_policyActAt A k)
  have hg_meas : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) k] g := by
    have hg_eq : g =
        fun ω ↦ h (policyActAt A k (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k ω)) := by
      ext ω; simp [g]
    rw [hg_eq, Filtration.piLE_eq_comap_frestrictLe]
    exact (hm_sub.comp (comap_measurable _)).stronglyMeasurable
  have hg_int : Integrable g P := by
    have hgm : StronglyMeasurable g :=
      hg_meas.mono (Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ)) k)
    refine Integrable.of_bound hgm.aestronglyMeasurable
      (∑ a : 𝔸, ‖h a‖) (Eventually.of_forall fun ω ↦ ?_)
    exact Finset.single_le_sum (f := fun a ↦ ‖h a‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ (A.act (k + 1) ω))
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    (Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ)) k)
    hf_int (fun _ _ _ ↦ hg_int.integrableOn) ?_ hg_meas.aestronglyMeasurable).symm
  intro s hs _
  rw [Filtration.piLE_eq_comap_frestrictLe] at hs
  rcases hs with ⟨S, hS, rfl⟩
  let φ_pair : (Π _ : Finset.Iic k, 𝓧 × ℝ) × (𝓧 × ℝ) → ℝ :=
    fun p ↦ φ (policyActAt A k p.1) p.2.1
  let mapProj : PathSpace 𝓧 → (Π _ : Finset.Iic k, 𝓧 × ℝ) × (𝓧 × ℝ) :=
    fun ω ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k ω, ω (k + 1))
  have hmap_meas : Measurable mapProj := (measurable_frestrictLe k).prodMk (measurable_pi_apply _)
  have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ ↦ 𝓧 × ℝ)
    (μ₀ := initUniformLaw (𝓧 := 𝓧)) (κ := trajStepKernel stepLaw A) (a := k)
  have hφ_pair_meas : Measurable φ_pair :=
    (measurable_uncurry_discrete hφ_meas).comp
      (((measurable_policyActAt A k).comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))
  have hf_eq : (fun ω ↦ φ (A.act (k + 1) ω) (obs (k + 1) ω)) = fun ω ↦ φ_pair (mapProj ω) := by
    ext ω; simp [φ_pair, mapProj]
  have hpre_eq : frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k ⁻¹' S =
      mapProj ⁻¹' (S ×ˢ Set.univ) := by
    ext ω; simp [mapProj]
  have hf_int_map : Integrable φ_pair
      ((P.map (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k)) ⊗ₘ trajStepKernel stepLaw A k) :=
    integrable_pair_step_trajMeasure stepLaw A k φ hφ_meas hφ_int
  have hf_int_prod : Integrable φ_pair (P.map mapProj) := hcomp ▸ hf_int_map
  have hfib : ∀ x : Π _ : Finset.Iic k, 𝓧 × ℝ,
      ∫ b : 𝓧 × ℝ, φ_pair (x, b) ∂(trajStepKernel stepLaw A k x) =
        h (policyActAt A k x) := fun x ↦ by
    change ∫ b : 𝓧 × ℝ, φ (policyActAt A k x) b.1
        ∂((stepLaw (k + 1) (policyActAt A k x)).prod
          (TauCeti.Probability.uniformMeasure 0 1)) = _
    have hmap_fst := (measurePreserving_fst (μ := stepLaw (k + 1) (policyActAt A k x))
      (ν := TauCeti.Probability.uniformMeasure 0 1)).map_eq
    calc ∫ b : 𝓧 × ℝ, φ (policyActAt A k x) b.1
          ∂((stepLaw (k + 1) (policyActAt A k x)).prod
            (TauCeti.Probability.uniformMeasure 0 1))
        = ∫ y, φ (policyActAt A k x) y
            ∂(((stepLaw (k + 1) (policyActAt A k x)).prod
              (TauCeti.Probability.uniformMeasure 0 1)).map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable
            (hφ_meas (policyActAt A k x)).stronglyMeasurable.aestronglyMeasurable).symm
      _ = h (policyActAt A k x) := by rw [hmap_fst]
  have hg_comp : g = fun ω ↦ h (policyActAt A k (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k ω)) := by
    ext ω; simp [g]
  symm
  calc ∫ ω in frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k ⁻¹' S,
          φ (A.act (k + 1) ω) (obs (k + 1) ω) ∂P
      = ∫ p in S ×ˢ Set.univ, φ_pair p ∂(P.map mapProj) := by
        rw [hf_eq, hpre_eq, ← setIntegral_map (hS.prod MeasurableSet.univ)
          hf_int_prod.aestronglyMeasurable hmap_meas.aemeasurable]
    _ = ∫ x in S, ∫ b in Set.univ, φ_pair (x, b) ∂(trajStepKernel stepLaw A k x)
          ∂(P.map (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k)) := by
        rw [← hcomp]
        exact Measure.setIntegral_compProd hS MeasurableSet.univ hf_int_map.integrableOn
    _ = ∫ x in S, h (policyActAt A k x) ∂(P.map (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k)) := by
        simp_rw [setIntegral_univ, hfib]
    _ = ∫ ω in frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) k ⁻¹' S, g ω ∂P := by
        rw [hg_comp, setIntegral_map hS hm_sub.aestronglyMeasurable
          (measurable_frestrictLe k).aemeasurable]

/-- Conditional expectation of `φ (A.act (k + 1) ω) (obs (k + 1) ω)` given
`obsFiltration 𝓧 k` when `1 ≤ k` (`sec:prob_form`). -/
theorem condExp_obsFiltration_step_trajMeasure [Finite 𝔸] [Nonempty 𝔸] {k : ℕ}
    (hk : 1 ≤ k) (φ : 𝔸 → 𝓧 → ℝ) (hφ_meas : ∀ a, Measurable (φ a))
    (hφ_int : ∀ a, Integrable (φ a) (stepLaw (k + 1) a)) :
    let P : Measure (PathSpace 𝓧) :=
      Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
    P[fun ω ↦ φ (A.act (k + 1) ω) (obs (k + 1) ω) | obsFiltration 𝓧 k] =ᵐ[P]
      fun ω ↦ ∫ y, φ (A.act (k + 1) ω) y ∂(stepLaw (k + 1) (A.act (k + 1) ω)) := by
  rw [obsFiltration_of_pos hk]
  exact condExp_piLE_step_trajMeasure stepLaw A k φ hφ_meas hφ_int

private lemma integral_comp_randVar_eq [Fintype 𝔸] (k : ℕ)
    (g : ℝ → 𝔸) (hg_meas : Measurable g)
    (hg_unif : (TauCeti.Probability.uniformMeasure 0 1).map g = uniformOn Set.univ)
    (h : 𝔸 → ℝ) :
    let P := Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
      (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
    ∫ ω : PathSpace 𝓧, h (g (randVar k ω)) ∂P =
      (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸, h a := by
  dsimp only
  set P := Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
    (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
  have hrand_meas : Measurable (randVar (𝓧 := 𝓧) k) := measurable_randVar (𝓧 := 𝓧) k
  have hmap_g : P.map (fun ω : PathSpace 𝓧 ↦ g (randVar k ω)) = uniformOn Set.univ := by
    rw [← Function.comp_def g (randVar (𝓧 := 𝓧) k), ← Measure.map_map hg_meas hrand_meas,
      map_randVar_trajMeasure stepLaw A k, hg_unif]
  have hcomp_meas : Measurable (fun ω : PathSpace 𝓧 ↦ g (randVar (𝓧 := 𝓧) k ω)) :=
    hg_meas.comp hrand_meas
  rw [← integral_map hcomp_meas.aemeasurable
      (Measurable.of_discrete (f := h)).aestronglyMeasurable,
    hmap_g, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]

/-- When `A.act (k + 1)` acts via a uniform-law function of `randVar k`, the conditional
expectation of `φ (A.act (k + 1) ω) (obs (k + 1) ω)` given any `m ≤ preRandSigma 𝓧 k` equals
the uniform average over `a : 𝔸`. -/
theorem condExp_step_eq_uniform_of_law [Fintype 𝔸] [Nonempty 𝔸] (k : ℕ)
    {m : MeasurableSpace (PathSpace 𝓧)} (hm_le : m ≤ preRandSigma 𝓧 k)
    (g : ℝ → 𝔸) (hg_meas : Measurable g)
    (hg_unif : (TauCeti.Probability.uniformMeasure 0 1).map g = uniformOn Set.univ)
    (hact : ∀ᵐ ω ∂(Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
      (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)), A.act (k + 1) ω = g (randVar k ω))
    (φ : 𝔸 → 𝓧 → ℝ) (hφ_meas : ∀ a, Measurable (φ a))
    (hφ_int : ∀ a, Integrable (φ a) (stepLaw (k + 1) a)) :
    let P := Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
      (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
    P[fun ω ↦ φ (A.act (k + 1) ω) (obs (k + 1) ω) | m] =ᵐ[P]
      fun _ ↦ (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸, ∫ y, φ a y ∂(stepLaw (k + 1) a) := by
  set P := Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
    (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
  let h : 𝔸 → ℝ := fun a ↦ ∫ y, φ a y ∂(stepLaw (k + 1) a)
  have hpre_le_pi : preRandSigma 𝓧 k ≤ Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) k := by
    cases k with
    | zero => exact bot_le
    | succ r => exact (preRandSigma_le_obsFiltration (r + 1)).trans_eq (obsFiltration_succ r)
  have hm_pi : m ≤ Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) k := hm_le.trans hpre_le_pi
  have hm_amb : m ≤ MeasurableSpace.pi := hm_le.trans (preRandSigma_le k)
  have htower : P[fun ω ↦ φ (A.act (k + 1) ω) (obs (k + 1) ω) | m] =ᵐ[P]
      P[P[fun ω ↦ φ (A.act (k + 1) ω) (obs (k + 1) ω) |
        Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) k] | m] :=
    (condExp_condExp_of_le hm_pi
      (Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ)) k)).symm
  have hcond_pi := condExp_piLE_step_trajMeasure stepLaw A k φ hφ_meas hφ_int
  have hcongr_pi : P[fun ω ↦ φ (A.act (k + 1) ω) (obs (k + 1) ω) |
      Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) k] =ᵐ[P] fun ω ↦ h (g (randVar k ω)) := by
    filter_upwards [hcond_pi, hact] with ω h1 h2
    rw [h1]
    exact congrArg h h2
  have hcond_congr := condExp_congr_ae hcongr_pi (m := m)
  have hrand_meas : @Measurable (PathSpace 𝓧) ℝ MeasurableSpace.pi Real.measurableSpace
      (randVar (𝓧 := 𝓧) k) := measurable_randVar (𝓧 := 𝓧) k
  have hsm_rand :
      StronglyMeasurable[MeasurableSpace.comap (randVar (𝓧 := 𝓧) k) inferInstance]
        (fun ω : PathSpace 𝓧 ↦ h (g (randVar k ω))) :=
    ((Measurable.of_discrete (f := h)).comp hg_meas).stronglyMeasurable.comp_measurable
      (comap_measurable (randVar (𝓧 := 𝓧) k))
  have hindep : Indep (MeasurableSpace.comap (randVar (𝓧 := 𝓧) k) inferInstance) m P :=
    indep_of_indep_of_le_right (indep_preRandSigma_randVar_trajMeasure stepLaw A k).symm hm_le
  have hce_indep : P[fun ω : PathSpace 𝓧 ↦ h (g (randVar k ω)) | m] =ᵐ[P]
      fun _ ↦ ∫ ω : PathSpace 𝓧, h (g (randVar k ω)) ∂P :=
    condExp_indep_eq (m := MeasurableSpace.pi) hrand_meas.comap_le hm_amb hsm_rand hindep
  have hint_g := integral_comp_randVar_eq stepLaw A k g hg_meas hg_unif h
  dsimp only at hint_g ⊢
  filter_upwards [htower, hcond_congr, hce_indep] with ω h1 h2 h3
  exact (h1.trans (h2.trans h3)).trans hint_g

end TrajectoryProperties

/-! ### Pre-change filtration agreement and post-change Radon–Nikodym identity -/

section LikelihoodRatioAndAgreement

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

private lemma partialTraj_pre_eq [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸) {ν b : ℕ} (hb : b < ν) :
    Kernel.partialTraj (X := fun _ : ℕ ↦ 𝓧 × ℝ) (trajStepKernel (M.postStepLaw ν θ) A) 0 b =
      Kernel.partialTraj (X := fun _ : ℕ ↦ 𝓧 × ℝ)
        (trajStepKernel (fun _ ↦ M.preStepMeasure) A) 0 b := by
  induction b with
  | zero => simp [Kernel.partialTraj_self]
  | succ b ih =>
    have hb' : b < ν := Nat.lt_of_succ_lt hb
    rw [Kernel.partialTraj_succ_of_le (Nat.zero_le b),
      Kernel.partialTraj_succ_of_le (Nat.zero_le b), ih hb']
    have hstep : trajStepKernel (M.postStepLaw ν θ) A b =
        trajStepKernel (fun _ ↦ M.preStepMeasure) A b := by
      ext x s
      simp [trajStepKernel, actionStepKernel, hb]
    rw [hstep]

/-- Pre-change agreement on `obsFiltration 𝓧 (ν - 1)` (`1 ≤ ν`): `P_{ν, A}^θ` and `P_{∞, A}`
assign equal probability to every `ℱ_{ν - 1}`-measurable event (`sec:prob_form`). -/
theorem Ppost_eq_Pinf_on_obsFiltration [Nonempty 𝓧] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] (M : DensityModel lam 𝔸 Θ) (θ : Θ)
    (A : ControlPolicy 𝓧 𝔸) {ν : ℕ} (hν : 1 ≤ ν)
    {E : Set (PathSpace 𝓧)} (hE : MeasurableSet[obsFiltration 𝓧 (ν - 1)] E) :
    Ppost M ν θ A E = Pinf M A E := by
  cases ν with
  | zero => omega
  | succ m =>
    rw [Nat.add_sub_cancel] at hE
    cases m with
    | zero =>
      rw [obsFiltration_zero, MeasurableSpace.measurableSet_bot_iff] at hE
      rcases hE with rfl | rfl <;> simp [measure_empty, measure_univ]
    | succ r =>
      rw [obsFiltration_succ, Filtration.piLE_eq_comap_frestrictLe] at hE
      rcases hE with ⟨S, hS, rfl⟩
      rw [← Measure.map_apply (measurable_frestrictLe (r + 1)) hS,
        ← Measure.map_apply (measurable_frestrictLe (r + 1)) hS, Ppost_def, Pinf_def,
        Kernel.trajMeasure, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
        Measure.map_comp _ _ (measurable_frestrictLe _), Kernel.traj_map_frestrictLe,
        Kernel.traj_map_frestrictLe, partialTraj_pre_eq M θ A (by omega)]

private def stepExtendEquiv (N : ℕ) :
    ((Π _ : Finset.Iic N, 𝓧 × ℝ) × (𝓧 × ℝ)) ≃ᵐ (Π _ : Finset.Iic (N + 1), 𝓧 × ℝ) where
  toFun p i := if h : i.1 ≤ N then p.1 ⟨i.1, Finset.mem_Iic.2 h⟩ else p.2
  invFun y :=
    (frestrictLe₂ (π := fun _ : ℕ ↦ 𝓧 × ℝ) (Nat.le_succ N) y,
      y ⟨N + 1, Finset.mem_Iic.2 le_rfl⟩)
  left_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · have hi : i.1 ≤ N := Finset.mem_Iic.1 i.2
      simp [frestrictLe₂_apply, hi]
    · simp
  right_inv y := by
    refine funext fun i ↦ ?_
    by_cases h : i.1 ≤ N
    · simp [h, frestrictLe₂_apply]
    · have hi_val : i.1 = N + 1 := by have hle := Finset.mem_Iic.1 i.2; omega
      have hi : i = ⟨N + 1, Finset.mem_Iic.2 le_rfl⟩ := Subtype.ext hi_val
      simp [hi]
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    change Measurable fun p : (Π _ : Finset.Iic N, 𝓧 × ℝ) × (𝓧 × ℝ) ↦
      if h : i.1 ≤ N then p.1 ⟨i.1, Finset.mem_Iic.2 h⟩ else p.2
    by_cases h : i.1 ≤ N
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨i.1, Finset.mem_Iic.2 h⟩ : Finset.Iic N)).comp measurable_fst
    · simp only [h, ↓reduceDIte]
      exact measurable_snd
  measurable_invFun := by
    change Measurable fun y : Π _ : Finset.Iic (N + 1), 𝓧 × ℝ ↦
      (frestrictLe₂ (π := fun _ : ℕ ↦ 𝓧 × ℝ) (Nat.le_succ N) y,
        y ⟨N + 1, Finset.mem_Iic.2 le_rfl⟩)
    exact (measurable_frestrictLe₂ (X := fun _ : ℕ ↦ 𝓧 × ℝ) (Nat.le_succ N)).prodMk
      (measurable_pi_apply (⟨N + 1, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic (N + 1)))

private lemma map_frestrictLe_succ_trajMeasure [Nonempty 𝓧] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] (stepLaw : ℕ → 𝔸 → Measure 𝓧)
    [∀ n a, IsProbabilityMeasure (stepLaw n a)] (A : ControlPolicy 𝓧 𝔸) (N : ℕ) :
    let P : Measure (PathSpace 𝓧) :=
      Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
    P.map (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) (N + 1)) =
      ((P.map (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) N)) ⊗ₘ trajStepKernel stepLaw A N).map
        (stepExtendEquiv (𝓧 := 𝓧) N) := by
  dsimp only
  set P : Measure (PathSpace 𝓧) :=
    Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
  have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ ↦ 𝓧 × ℝ)
    (μ₀ := initUniformLaw (𝓧 := 𝓧)) (κ := trajStepKernel stepLaw A) (a := N)
  have hfn : stepExtendEquiv (𝓧 := 𝓧) N ∘
      (fun ω : PathSpace 𝓧 ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) N ω, ω (N + 1))) =
      frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) (N + 1) := by
    refine funext fun ω ↦ funext fun i ↦ ?_
    by_cases h : i.1 ≤ N
    · simp [stepExtendEquiv, frestrictLe_apply, h]
    · have hi : i.1 = N + 1 := by have hle := Finset.mem_Iic.1 i.2; omega
      simp [stepExtendEquiv, frestrictLe_apply, hi]
  rw [hcomp, Measure.map_map (stepExtendEquiv (𝓧 := 𝓧) N).measurable (by fun_prop), hfn]

private lemma prod_withDensity_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν]
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).prod ν = (μ.prod ν).withDensity (fun p ↦ f p.1) := by
  ext s hs
  have h_ind_meas : Measurable (s.indicator (fun p : α × β ↦ f p.1)) :=
    (hf.comp measurable_fst).indicator hs
  rw [Measure.prod_apply hs, withDensity_apply _ hs,
    lintegral_withDensity_eq_lintegral_mul _ hf (measurable_measure_prodMk_left hs),
    ← lintegral_indicator hs, lintegral_prod _ h_ind_meas.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  change f a * ν (Prod.mk a ⁻¹' s) = ∫⁻ b, s.indicator (fun p ↦ f p.1) (a, b) ∂ν
  have hind : (fun b ↦ s.indicator (fun p : α × β ↦ f p.1) (a, b)) =
      (Prod.mk a ⁻¹' s).indicator (fun _ ↦ f a) := by
    ext b
    by_cases h : (a, b) ∈ s <;> simp [h]
  rw [hind, lintegral_indicator (measurable_prodMk_left hs), setLIntegral_const]

private lemma compProd_withDensity_step {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (κ₁ κ₂ : Kernel α β) [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂]
    {f : α → ℝ≥0∞} (hf : Measurable f) [SFinite (μ.withDensity f)]
    {g : α → β → ℝ≥0∞} (hg : Measurable g.uncurry)
    (hκ : ∀ x, κ₁ x = (κ₂ x).withDensity (g x)) :
    (μ.withDensity f) ⊗ₘ κ₁ = (μ ⊗ₘ κ₂).withDensity (fun p ↦ f p.1 * g p.1 p.2) := by
  ext T hT
  have hfg : Measurable (fun p : α × β ↦ f p.1 * g p.1 p.2) :=
    (hf.comp measurable_fst).mul hg
  rw [Measure.compProd_apply hT,
    lintegral_withDensity_eq_lintegral_mul _ hf (Kernel.measurable_kernel_prodMk_left hT),
    withDensity_apply _ hT, ← lintegral_indicator hT,
    Measure.lintegral_compProd (hfg.indicator hT)]
  refine lintegral_congr fun x ↦ ?_
  change f x * κ₁ x (Prod.mk x ⁻¹' T) =
    ∫⁻ y, T.indicator (fun p : α × β ↦ f p.1 * g p.1 p.2) (x, y) ∂(κ₂ x)
  have hgx_meas : Measurable ((Prod.mk x ⁻¹' T).indicator (g x)) :=
    (hg.comp (measurable_const.prodMk measurable_id)).indicator (measurable_prodMk_left hT)
  rw [hκ x, withDensity_apply _ (measurable_prodMk_left hT),
    ← lintegral_indicator (measurable_prodMk_left hT), ← lintegral_const_mul _ hgx_meas]
  refine lintegral_congr fun y ↦ ?_
  by_cases h : (x, y) ∈ T <;> simp [h]

private noncomputable def llrWeight (M : DensityModel lam 𝔸 Θ) (θ : Θ)
    (a : 𝔸) (x : 𝓧) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (Real.log (M.fPost θ a x / M.fPre a x)))

private lemma measurable_llrWeight_fst (M : DensityModel lam 𝔸 Θ) (θ : Θ)
    (a : 𝔸) : Measurable (llrWeight M θ a) :=
  (((M.measurable_fPost θ a).div (M.measurable_fPre a)).log.exp).ennreal_ofReal

private lemma measurable_llrWeight [Countable 𝔸] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) :
    Measurable (fun q : 𝔸 × 𝓧 ↦ llrWeight M θ q.1 q.2) :=
  measurable_uncurry_discrete (measurable_llrWeight_fst M θ)

private noncomputable def prefixStepWeight [MeasurableSpace 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸) (N m : ℕ)
    (x : Π _ : Finset.Iic N, 𝓧 × ℝ) : ℝ≥0∞ :=
  if hm₁ : 1 ≤ m then
    if hmN : m ≤ N then
      llrWeight M θ
        (policyActAt A (m - 1) (frestrictLe₂ (π := fun _ : ℕ ↦ 𝓧 × ℝ) (by omega : m - 1 ≤ N) x))
        (x ⟨m, Finset.mem_Iic.2 hmN⟩).1
    else 1
  else 1

private lemma measurable_prefixStepWeight [Countable 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] (M : DensityModel lam 𝔸 Θ) (θ : Θ)
    (A : ControlPolicy 𝓧 𝔸) (N m : ℕ) :
    Measurable (prefixStepWeight M θ A N m) := by
  by_cases hm₁ : 1 ≤ m
  · by_cases hmN : m ≤ N
    · have hfn : prefixStepWeight M θ A N m = fun x ↦
          llrWeight M θ
            (policyActAt A (m - 1)
              (frestrictLe₂ (π := fun _ : ℕ ↦ 𝓧 × ℝ) (by omega : m - 1 ≤ N) x))
            (x ⟨m, Finset.mem_Iic.2 hmN⟩).1 := by
        ext x; simp [prefixStepWeight, hm₁, hmN]
      rw [hfn]
      exact (measurable_llrWeight M θ).comp
        (((measurable_policyActAt A (m - 1)).comp (measurable_frestrictLe₂ _)).prodMk
          (measurable_fst.comp (measurable_pi_apply _)))
    · have hfn : prefixStepWeight M θ A N m = fun _ ↦ 1 := by
        ext x; simp [prefixStepWeight, hm₁, hmN]
      rw [hfn]
      exact measurable_const
  · have hfn : prefixStepWeight M θ A N m = fun _ ↦ 1 := by
      ext x; simp [prefixStepWeight, hm₁]
    rw [hfn]
    exact measurable_const

private noncomputable def prefixDensity [MeasurableSpace 𝔸]
    (M : DensityModel lam 𝔸 Θ) (ν : ℕ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸) (N : ℕ)
    (x : Π _ : Finset.Iic N, 𝓧 × ℝ) : ℝ≥0∞ :=
  ∏ m ∈ Finset.Icc ν N, prefixStepWeight M θ A N m x

private lemma measurable_prefixDensity [Countable 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] (M : DensityModel lam 𝔸 Θ) (ν : ℕ) (θ : Θ)
    (A : ControlPolicy 𝓧 𝔸) (N : ℕ) :
    Measurable (prefixDensity M ν θ A N) :=
  Finset.measurable_prod _ fun m _ ↦ measurable_prefixStepWeight M θ A N m

private lemma prefixStepWeight_frestrictLe [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸) {N m : ℕ}
    (hm₁ : 1 ≤ m) (hmN : m ≤ N) (ω : PathSpace 𝓧) :
    prefixStepWeight M θ A N m (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) N ω) =
      llrWeight M θ (A.act m ω) (obs m ω) := by
  have hsub : frestrictLe₂ (π := fun _ : ℕ ↦ 𝓧 × ℝ) (by omega : m - 1 ≤ N)
      (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) N ω) =
      frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) (m - 1) ω := rfl
  simp only [prefixStepWeight, hm₁, hmN, ↓reduceDIte, hsub]
  cases m with
  | zero => omega
  | succ r => simp [policyActAt_frestrictLe, obs_apply, frestrictLe_apply]

private lemma map_frestrictLe_Ppost_eq_withDensity [Nonempty 𝓧] [Countable 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv)
    (θ : Θ) (A : ControlPolicy 𝓧 𝔸) {ν : ℕ} (hν : 1 ≤ ν) (N : ℕ) :
    (Ppost M ν θ A).map (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) N) =
      ((Pinf M A).map (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) N)).withDensity
        (prefixDensity M ν θ A N) := by
  induction N with
  | zero =>
    have hIcc : Finset.Icc ν 0 = ∅ := Finset.Icc_eq_empty (by omega)
    have hpd : prefixDensity M ν θ A 0 = 1 := by
      ext x; simp [prefixDensity, hIcc]
    rw [hpd, withDensity_one, Ppost_def, Pinf_def, Kernel.trajMeasure, Kernel.trajMeasure,
      Measure.map_comp _ _ (measurable_frestrictLe 0),
      Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
      Kernel.traj_map_frestrictLe]
    simp only [Kernel.partialTraj_self]
  | succ N ih =>
    rw [Ppost_def, map_frestrictLe_succ_trajMeasure, ← Ppost_def, ih]
    let κPost := trajStepKernel (M.postStepLaw ν θ) A N
    let κInf := trajStepKernel (fun _ ↦ M.preStepMeasure) A N
    let g : (Π _ : Finset.Iic N, 𝓧 × ℝ) → (𝓧 × ℝ) → ℝ≥0∞ := fun x z ↦
      if ν ≤ N + 1 then llrWeight M θ (policyActAt A N x) z.1 else 1
    have hg_meas : Measurable g.uncurry := by
      by_cases hle : ν ≤ N + 1
      · have hfn : g.uncurry = fun p : (Π _ : Finset.Iic N, 𝓧 × ℝ) × (𝓧 × ℝ) ↦
            llrWeight M θ (policyActAt A N p.1) p.2.1 := by
          ext p; simp [Function.uncurry, g, hle]
        rw [hfn]
        exact (measurable_llrWeight M θ).comp
          (((measurable_policyActAt A N).comp measurable_fst).prodMk
            (measurable_fst.comp measurable_snd))
      · have hfn : g.uncurry = fun _ ↦ (1 : ℝ≥0∞) := by
          ext p; simp [Function.uncurry, g, hle]
        rw [hfn]
        exact measurable_const
    have hκ : ∀ x, κPost x = (κInf x).withDensity (g x) := fun x ↦ by
      by_cases hle : ν ≤ N + 1
      · have hnot : ¬ (N + 1 < ν) := by omega
        have hκ_eq : κPost x = (M.postStepMeasure θ (policyActAt A N x)).prod
            (TauCeti.Probability.uniformMeasure 0 1) := by
          simp [κPost, trajStepKernel, actionStepKernel, hnot]
        have hinf_eq : κInf x = (M.preStepMeasure (policyActAt A N x)).prod
            (TauCeti.Probability.uniformMeasure 0 1) := by
          simp [κInf, trajStepKernel, actionStepKernel]
        have hstep_dens : g x = fun z ↦ llrWeight M θ (policyActAt A N x) z.1 := by
          ext z; simp [g, hle]
        rw [hκ_eq, hinf_eq, hstep_dens,
          M.postStepMeasure_eq_withDensity_preStepMeasure hsupp θ (policyActAt A N x)]
        exact prod_withDensity_fst _ _ (measurable_llrWeight_fst M θ _)
      · have hlt : N + 1 < ν := by omega
        have hstep1 : g x = 1 := by ext z; simp [g, hle]
        rw [hstep1, withDensity_one]
        simp [κPost, κInf, trajStepKernel, actionStepKernel, hlt]
    have hsfin : SFinite (((Pinf M A).map (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) N)).withDensity
        (prefixDensity M ν θ A N)) := by
      rw [← ih]; infer_instance
    rw [compProd_withDensity_step _ κPost κInf (measurable_prefixDensity M ν θ A N) hg_meas hκ,
      MeasurableEquiv.map_withDensity, Pinf_def, ← map_frestrictLe_succ_trajMeasure, ← Pinf_def]
    congr 1
    ext y
    let x := (stepExtendEquiv (𝓧 := 𝓧) N).symm y
    have hsymm1 : x.1 = frestrictLe₂ (π := fun _ : ℕ ↦ 𝓧 × ℝ) (Nat.le_succ N) y := rfl
    have hsymm2 : x.2 = y ⟨N + 1, Finset.mem_Iic.2 le_rfl⟩ := rfl
    change prefixDensity M ν θ A N x.1 * g x.1 x.2 = prefixDensity M ν θ A (N + 1) y
    have hprod_eq : prefixDensity M ν θ A N (frestrictLe₂ (π := fun _ : ℕ ↦ 𝓧 × ℝ)
          (Nat.le_succ N) y) =
        ∏ m ∈ Finset.Icc ν N, prefixStepWeight M θ A (N + 1) m y := by
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hm₁ : 1 ≤ m := hν.trans hm.1
      have hmN : m ≤ N := hm.2
      have hmN1 : m ≤ N + 1 := hmN.trans (Nat.le_succ N)
      simp only [prefixStepWeight, hm₁, hmN, hmN1, ↓reduceDIte, frestrictLe₂_apply]
      rfl
    rw [hsymm1, hsymm2, hprod_eq]
    by_cases hle : ν ≤ N + 1
    · have hIcc : Finset.Icc ν (N + 1) = insert (N + 1) (Finset.Icc ν N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [prefixDensity, hIcc, Finset.prod_insert (by simp), mul_comm]
      congr 1
      simp only [g, hle, ↓reduceIte, prefixStepWeight, show 1 ≤ N + 1 by omega, ↓reduceDIte,
        le_rfl]
      rfl
    · have hIcc1 : Finset.Icc ν N = ∅ := Finset.Icc_eq_empty (by omega)
      have hIcc2 : Finset.Icc ν (N + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp [prefixDensity, hIcc1, hIcc2, g, hle]

/-- Post-change Radon–Nikodym likelihood-ratio identity on `obsFiltration 𝓧 (ν + t)`
(`1 ≤ ν`, `paper.tex:336-341`): `P_{ν, A}^θ(E) = ∫⁻_{E} exp(∑_{m=ν}^{ν+t} Λ_{m, A}^θ) dP_{∞, A}`.
-/
theorem Ppost_eq_lintegral_exp_llr [Nonempty 𝓧] [Countable 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Nonempty 𝔸] {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv)
    (θ : Θ) (A : ControlPolicy 𝓧 𝔸) {ν : ℕ} (hν : 1 ≤ ν) (t : ℕ)
    {E : Set (PathSpace 𝓧)} (hE : MeasurableSet[obsFiltration 𝓧 (ν + t)] E) :
    Ppost M ν θ A E = ∫⁻ ω in E, ENNReal.ofReal (Real.exp
      (∑ m ∈ Finset.Icc ν (ν + t),
        Real.log (M.fPost θ (A.act m ω) (obs m ω) / M.fPre (A.act m ω) (obs m ω))))
      ∂(Pinf M A) := by
  rw [obsFiltration_of_pos (by omega), Filtration.piLE_eq_comap_frestrictLe] at hE
  rcases hE with ⟨S, hS, rfl⟩
  rw [← Measure.map_apply (measurable_frestrictLe (ν + t)) hS,
    map_frestrictLe_Ppost_eq_withDensity hsupp θ A hν (ν + t),
    withDensity_apply _ hS, setLIntegral_map hS (measurable_prefixDensity M ν θ A (ν + t))
    (measurable_frestrictLe (ν + t))]
  refine setLIntegral_congr_fun ((measurable_frestrictLe (ν + t)) hS) (fun ω _ ↦ ?_)
  change prefixDensity M ν θ A (ν + t) (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) (ν + t) ω) = _
  rw [prefixDensity]
  have hprod : ∏ m ∈ Finset.Icc ν (ν + t),
        prefixStepWeight M θ A (ν + t) m (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) (ν + t) ω) =
      ∏ m ∈ Finset.Icc ν (ν + t), ENNReal.ofReal (Real.exp
        (Real.log (M.fPost θ (A.act m ω) (obs m ω) / M.fPre (A.act m ω) (obs m ω)))) := by
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    exact prefixStepWeight_frestrictLe M θ A (hν.trans hm.1) hm.2 ω
  rw [hprod]
  clear hprod
  induction Finset.Icc ν (ν + t) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _), ih]

end LikelihoodRatioAndAgreement

end Papers.arxiv_2310_17223
