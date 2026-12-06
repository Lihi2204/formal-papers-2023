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

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Sequential.LaiLowerBound
public import Papers.arxiv_2310_17223.ControlledSensingModel

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Probability.Density

/-!
# Problem Formulation, Information Quantities, Assumptions A1–A3, and Bhattacharyya Bounds

This module formalizes Section 2 (`sec:prob_form`) of *Quickest Change Detection with Controlled
Sensing*: admissible procedure classes `inProcClass` (`𝒞_γ`), Lorden's minimax detection delay
`lordenCost` (`𝒥_θ(A, T)`) and optimal delay `optDelay`, step Kullback–Leibler divergences
`klStep` (`I_a^θ`), `klPost` (`D(f_a^θ || f_a^u)`), maximal divergence `maxKL` (`I^θ`), optimal
actions `optAction` (`a^*(u)`), cross log-likelihood mean `crossLLRMean` (`B_a(θ, u)`),
Assumptions A1–A3 (together with the cross-moment condition `AssumpA1Cross`), Bhattacharyya
coefficients (`bhatCoeff`, `avgBhatCoeff`, `maxBhatCoeff`), and Remark 1 (`rem:a3`) via a
concrete multichannel Bernoulli witness proving joint non-vacuity of all hypotheses.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2310.17223».inProcClass`, `Papers.«arxiv-2310.17223».lordenCost`,
  `Papers.«arxiv-2310.17223».optDelay`: procedure class `𝒞_γ`, Lorden delay `𝒥_θ(A, T)`, and
  minimax problem value.
* `Papers.«arxiv-2310.17223».klStep`, `Papers.«arxiv-2310.17223».klPost`,
  `Papers.«arxiv-2310.17223».maxKL`, `Papers.«arxiv-2310.17223».optAction`,
  `Papers.«arxiv-2310.17223».crossLLRMean`: step KL divergences and cross-LLR means.
* `Papers.«arxiv-2310.17223».AssumpA2`, `Papers.«arxiv-2310.17223».AssumpA1`,
  `Papers.«arxiv-2310.17223».AssumpA1Cross`, `Papers.«arxiv-2310.17223».AssumpA3`: standing
  information and second-moment assumptions.
* `Papers.«arxiv-2310.17223».bhatCoeff`, `Papers.«arxiv-2310.17223».avgBhatCoeff`,
  `Papers.«arxiv-2310.17223».maxBhatCoeff`: Bhattacharyya affinity coefficients and `0 < ρ < 1`.
* `Papers.«arxiv-2310.17223».multichannelBernoulliWitness`,
  `Papers.«arxiv-2310.17223».exists_joint_assumptions_multichannel`: Remark 1 (`rem:a3`)
  concrete multichannel witness and joint non-vacuity theorem.
-/

open Filter InformationTheory MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

universe u v w

public section

namespace Papers.arxiv_2310_17223

/-! ### Procedures, MTFA class `𝒞_γ`, and Lorden minimax objective -/

section ProblemFormulation

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

/-- The class `𝒞_γ` (`sec:prob_form`) of admissible procedures `(A, T)` whose mean time to false
alarm under `Pinf M A` is at least `γ`. -/
def inProcClass [Nonempty 𝓧] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (M : DensityModel lam 𝔸 Θ) (γ : ℝ)
    (A : ControlPolicy 𝓧 𝔸) (T : PathSpace 𝓧 → WithTop ℕ) : Prop :=
  IsStoppingTime (obsFiltration 𝓧) T ∧
    ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂(Pinf M A)

/-- Definitional characterization of `inProcClass`. -/
theorem inProcClass_def [Nonempty 𝓧] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (M : DensityModel lam 𝔸 Θ) (γ : ℝ)
    (A : ControlPolicy 𝓧 𝔸) (T : PathSpace 𝓧 → WithTop ℕ) :
    inProcClass M γ A T ↔
      IsStoppingTime (obsFiltration 𝓧) T ∧
        ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂(Pinf M A) := by rfl

/-- Monotonicity of `inProcClass` in the false-alarm bound `γ`. -/
theorem inProcClass_mono [Nonempty 𝓧] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    {M : DensityModel lam 𝔸 Θ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    {A : ControlPolicy 𝓧 𝔸} {T : PathSpace 𝓧 → WithTop ℕ}
    (hT : inProcClass M γ₂ A T) :
    inProcClass M γ₁ A T :=
  ⟨hT.1, (ENNReal.ofReal_le_ofReal hγ).trans hT.2⟩

/-- Because `obsFiltration 𝓧 0 = ⊥`, any procedure `(A, T) ∈ 𝒞_γ` with `0 < γ` satisfies `1 ≤ T`
pointwise on `PathSpace 𝓧`. -/
theorem one_le_of_inProcClass [Nonempty 𝓧] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    {M : DensityModel lam 𝔸 Θ} {γ : ℝ} (hγ : 0 < γ)
    {A : ControlPolicy 𝓧 𝔸} {T : PathSpace 𝓧 → WithTop ℕ}
    (hT : inProcClass M γ A T) (ω : PathSpace 𝓧) :
    (1 : WithTop ℕ) ≤ T ω := by
  have hbot : MeasurableSet[⊥] {ω' : PathSpace 𝓧 | T ω' ≤ 0} := by
    rw [← obsFiltration_zero (𝓧 := 𝓧)]
    exact hT.1 0
  rw [MeasurableSpace.measurableSet_bot_iff] at hbot
  rcases hbot with h_empty | h_univ
  · have hnot : ω ∉ {ω' : PathSpace 𝓧 | T ω' ≤ 0} := by rw [h_empty]; simp
    cases hτ : T ω with
    | top => exact le_top
    | coe k =>
      have hk : ¬ k ≤ 0 := by
        intro hle
        exact hnot (by simp only [Set.mem_ofPred_eq, hτ]; exact WithTop.coe_le_coe.mpr hle)
      exact WithTop.coe_le_coe.mpr (by omega)
  · have hzero : ∫⁻ ω', ENat.toENNReal (T ω') ∂(Pinf M A) = 0 := by
      have hpt : ∀ ω', ENat.toENNReal (T ω') = 0 := fun ω' ↦ by
        have hle0 : T ω' ≤ 0 := by
          have : ω' ∈ (Set.univ : Set (PathSpace 𝓧)) := Set.mem_univ ω'
          rwa [← h_univ] at this
        have heq0 : T ω' = (0 : ℕ∞) := le_antisymm hle0 bot_le
        rw [heq0]
        exact ENat.toENNReal_zero
      simp [hpt]
    have hle := hT.2
    rw [hzero] at hle
    exact absurd hle (ENNReal.ofReal_pos.mpr hγ).not_ge

/-- Lorden's minimax worst-case conditional expected detection delay `𝒥_θ(A, T)` (`eq:Lorden_meas`),
evaluated in `ℝ≥0∞` via `ProbabilityTheory.lordenDelay`. -/
noncomputable def lordenCost [Nonempty 𝓧] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ)
    (A : ControlPolicy 𝓧 𝔸) (T : PathSpace 𝓧 → WithTop ℕ) : ℝ≥0∞ :=
  lordenDelay (obsFiltration 𝓧) (fun ν ↦ Ppost M ν θ A) T

/-- Definitional formula for `lordenCost`. -/
theorem lordenCost_def [Nonempty 𝓧] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ)
    (A : ControlPolicy 𝓧 𝔸) (T : PathSpace 𝓧 → WithTop ℕ) :
    lordenCost M θ A T = lordenDelay (obsFiltration 𝓧) (fun ν ↦ Ppost M ν θ A) T := by rfl

/-- Minimax optimal Lorden delay `inf_{(A, T) ∈ 𝒞_γ} 𝒥_θ(A, T)` (`eq:opt_prob`). -/
noncomputable def optDelay [Nonempty 𝓧] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (M : DensityModel lam 𝔸 Θ) (γ : ℝ) (θ : Θ) : ℝ≥0∞ :=
  ⨅ (A : ControlPolicy 𝓧 𝔸) (T : PathSpace 𝓧 → WithTop ℕ) (_ : inProcClass M γ A T),
    lordenCost M θ A T

/-- Definitional formula for `optDelay`. -/
theorem optDelay_def [Nonempty 𝓧] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (M : DensityModel lam 𝔸 Θ) (γ : ℝ) (θ : Θ) :
    optDelay M γ θ =
      ⨅ (A : ControlPolicy 𝓧 𝔸) (T : PathSpace 𝓧 → WithTop ℕ) (_ : inProcClass M γ A T),
        lordenCost M θ A T := by rfl

/-- Any procedure `(A, T) ∈ 𝒞_γ` gives an upper bound `optDelay M γ θ ≤ lordenCost M θ A T`. -/
theorem optDelay_le_of_inProcClass [Nonempty 𝓧] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    {M : DensityModel lam 𝔸 Θ} {γ : ℝ} (θ : Θ)
    {A : ControlPolicy 𝓧 𝔸} {T : PathSpace 𝓧 → WithTop ℕ}
    (hAT : inProcClass M γ A T) :
    optDelay M γ θ ≤ lordenCost M θ A T :=
  iInf₂_le_of_le A T (iInf_le _ hAT)

end ProblemFormulation

/-! ### KL divergences, optimal actions, cross-LLR means, and Assumptions A1–A3 -/

section InformationQuantities

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

/-- Step-wise Kullback–Leibler divergence `I_a^θ := D(f_a^θ || f_a^{θ₀})` (`eq:Iathetadef`). -/
noncomputable def klStep (M : DensityModel lam 𝔸 Θ) (θ : Θ) (a : 𝔸) : ℝ :=
  (klDiv (M.postStepMeasure θ a) (M.preStepMeasure a)).toReal

/-- Definitional formula for `klStep`. -/
theorem klStep_def (M : DensityModel lam 𝔸 Θ) (θ : Θ) (a : 𝔸) :
    klStep M θ a = (klDiv (M.postStepMeasure θ a) (M.preStepMeasure a)).toReal := by rfl

/-- `klStep` is always nonnegative. -/
theorem klStep_nonneg (M : DensityModel lam 𝔸 Θ) (θ : Θ) (a : 𝔸) : 0 ≤ klStep M θ a := by
  rw [klStep_def M θ a]
  exact ENNReal.toReal_nonneg

/-- Post-change pairwise Kullback–Leibler divergence `D(f_a^θ || f_a^u)`. -/
noncomputable def klPost (M : DensityModel lam 𝔸 Θ) (θ u : Θ) (a : 𝔸) : ℝ :=
  (klDiv (M.postStepMeasure θ a) (M.postStepMeasure u a)).toReal

/-- Definitional formula for `klPost`. -/
theorem klPost_def (M : DensityModel lam 𝔸 Θ) (θ u : Θ) (a : 𝔸) :
    klPost M θ u a = (klDiv (M.postStepMeasure θ a) (M.postStepMeasure u a)).toReal := by rfl

/-- `klPost` is always nonnegative. -/
theorem klPost_nonneg (M : DensityModel lam 𝔸 Θ) (θ u : Θ) (a : 𝔸) : 0 ≤ klPost M θ u a := by
  rw [klPost_def M θ u a]
  exact ENNReal.toReal_nonneg

/-- `klPost M θ θ a = 0`. -/
@[simp]
theorem klPost_self (M : DensityModel lam 𝔸 Θ) (θ : Θ) (a : 𝔸) : klPost M θ θ a = 0 := by
  simp [klPost_def M θ θ a]

/-- Optimal Kullback–Leibler divergence `I^θ := max_{a ∈ 𝔸} I_a^θ` (`paper.tex:273`). -/
noncomputable def maxKL (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸] [Nonempty 𝔸] (θ : Θ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a ↦ klStep M θ a)

/-- Definitional formula for `maxKL`. -/
theorem maxKL_def (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸] [Nonempty 𝔸] (θ : Θ) :
    maxKL M θ = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ klStep M θ a) := by rfl

/-- `klStep M θ a ≤ maxKL M θ` for every action `a`. -/
theorem klStep_le_maxKL (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸] [Nonempty 𝔸] (θ : Θ) (a : 𝔸) :
    klStep M θ a ≤ maxKL M θ :=
  Finset.le_sup' (fun a' ↦ klStep M θ a') (Finset.mem_univ a)

/-- `maxKL M θ` is nonnegative. -/
theorem maxKL_nonneg (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸] [Nonempty 𝔸] (θ : Θ) :
    0 ≤ maxKL M θ :=
  (klStep_nonneg M θ (Classical.arbitrary 𝔸)).trans (klStep_le_maxKL M θ _)

/-- Optimal control action `a^*(u) ∈ argmax_{a ∈ 𝔸} I_a^u` (`eq:astaru`). -/
noncomputable def optAction (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸] [Nonempty 𝔸] (u : Θ) : 𝔸 :=
  Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset 𝔸) (fun a ↦ klStep M u a) Finset.univ_nonempty)

/-- `optAction M u` attains `maxKL M u`. -/
@[simp]
theorem klStep_optAction (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸] [Nonempty 𝔸] (u : Θ) :
    klStep M u (optAction M u) = maxKL M u := by
  have hspec := Classical.choose_spec
    (Finset.exists_max_image (Finset.univ : Finset 𝔸) (fun a ↦ klStep M u a) Finset.univ_nonempty)
  exact le_antisymm (klStep_le_maxKL M u _)
    (Finset.sup'_le _ _ fun a _ ↦ hspec.2 a (Finset.mem_univ a))

/-- Cross log-likelihood mean `B_a(θ, u) := ∫ log(f_a^u / f_a^{θ₀}) f_a^θ dλ` (`eq: Badef`). -/
noncomputable def crossLLRMean (M : DensityModel lam 𝔸 Θ) (θ u : Θ) (a : 𝔸) : ℝ :=
  ∫ x, Real.log (M.fPost u a x / M.fPre a x) ∂(M.postStepMeasure θ a)

/-- Definitional formula for `crossLLRMean`. -/
theorem crossLLRMean_def (M : DensityModel lam 𝔸 Θ) (θ u : Θ) (a : 𝔸) :
    crossLLRMean M θ u a =
      ∫ x, Real.log (M.fPost u a x / M.fPre a x) ∂(M.postStepMeasure θ a) := by rfl

/-- Dominating-measure integral expression `B_a(θ, u) = ∫ f_a^θ(x) log(f_a^u(x)/f_a^{θ₀}(x)) dλ`.
-/
theorem crossLLRMean_eq_integral_lam (M : DensityModel lam 𝔸 Θ) (θ u : Θ) (a : 𝔸) :
    crossLLRMean M θ u a =
      ∫ x, M.fPost θ a x * Real.log (M.fPost u a x / M.fPre a x) ∂lam := by
  rw [crossLLRMean_def M θ u a, DensityModel.postStepMeasure_def M θ a,
    integral_withDensity_eq_integral_toReal_smul (M.measurable_fPost θ a).ennreal_ofReal
      (ae_of_all lam fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all lam fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (M.fPost_nonneg θ a x)]

/-- Assumption A2 (`ass:a2`): every post-change parameter `θ` is distinguishable from `θ₀` by at
least one action `a`, i.e., `0 < I_a^θ`. -/
def AssumpA2 (M : DensityModel lam 𝔸 Θ) : Prop :=
  ∀ θ : Θ, ∃ a : 𝔸, 0 < klStep M θ a

/-- Equivalences for `AssumpA2`. -/
theorem assumpA2_iff (M : DensityModel lam 𝔸 Θ) :
    AssumpA2 M ↔ ∀ θ : Θ, ∃ a : 𝔸, 0 < klStep M θ a := by rfl

/-- Under `AssumpA2`, `0 < maxKL M θ` for every `θ : Θ` (`paper.tex:273`). -/
theorem maxKL_pos_of_assumpA2 {M : DensityModel lam 𝔸 Θ} [Fintype 𝔸] [Nonempty 𝔸]
    (hA2 : AssumpA2 M) (θ : Θ) :
    0 < maxKL M θ := by
  obtain ⟨a, ha⟩ := hA2 θ
  exact ha.trans_le (klStep_le_maxKL M θ a)

/-- Assumption A1 (`ass:a1`): there exists a uniform finite bound `V` on the post-change second
moments `∫ (log (f_a^θ / f_a^{θ₀}))^2 f_a^θ dλ < V`. -/
def AssumpA1 (M : DensityModel lam 𝔸 Θ) : Prop :=
  ∃ V : ℝ, ∀ θ a,
    Integrable (fun x ↦ Real.log (M.fPost θ a x / M.fPre a x) ^ 2) (M.postStepMeasure θ a) ∧
    ∫ x, Real.log (M.fPost θ a x / M.fPre a x) ^ 2 ∂(M.postStepMeasure θ a) < V

/-- Equivalences for `AssumpA1`. -/
theorem assumpA1_iff (M : DensityModel lam 𝔸 Θ) :
    AssumpA1 M ↔ ∃ V : ℝ, ∀ θ a,
      Integrable (fun x ↦ Real.log (M.fPost θ a x / M.fPre a x) ^ 2) (M.postStepMeasure θ a) ∧
      ∫ x, Real.log (M.fPost θ a x / M.fPre a x) ^ 2 ∂(M.postStepMeasure θ a) < V := by rfl

/-- Cross-parameter second-moment regularity condition: for every `θ, u, a`,
`log (f_a^u / f_a^{θ₀}) ∈ L²(f_a^θ dλ)` with uniform bound `< V` (tacitly required by Lemma 4
and the adaptive CUSUM second-moment assumption in Theorem 2). -/
def AssumpA1Cross (M : DensityModel lam 𝔸 Θ) : Prop :=
  ∃ V : ℝ, ∀ θ u a,
    Integrable (fun x ↦ Real.log (M.fPost u a x / M.fPre a x) ^ 2) (M.postStepMeasure θ a) ∧
    ∫ x, Real.log (M.fPost u a x / M.fPre a x) ^ 2 ∂(M.postStepMeasure θ a) < V

/-- Equivalences for `AssumpA1Cross`. -/
theorem assumpA1Cross_iff (M : DensityModel lam 𝔸 Θ) :
    AssumpA1Cross M ↔ ∃ V : ℝ, ∀ θ u a,
      Integrable (fun x ↦ Real.log (M.fPost u a x / M.fPre a x) ^ 2) (M.postStepMeasure θ a) ∧
      ∫ x, Real.log (M.fPost u a x / M.fPre a x) ^ 2 ∂(M.postStepMeasure θ a) < V := by rfl

/-- `AssumpA1Cross M` implies `AssumpA1 M`. -/
theorem AssumpA1Cross.to_assumpA1 {M : DensityModel lam 𝔸 Θ} (hA1c : AssumpA1Cross M) :
    AssumpA1 M := by
  obtain ⟨V, hV⟩ := hA1c
  exact ⟨V, fun θ a ↦ hV θ θ a⟩

/-- Any bound `V` witnessing `AssumpA1` is strictly positive whenever `𝔸` and `Θ` are nonempty. -/
theorem pos_of_assumpA1_bound {M : DensityModel lam 𝔸 Θ} [Nonempty 𝔸] [Nonempty Θ] {V : ℝ}
    (hV : ∀ θ a,
      Integrable (fun x ↦ Real.log (M.fPost θ a x / M.fPre a x) ^ 2) (M.postStepMeasure θ a) ∧
      ∫ x, Real.log (M.fPost θ a x / M.fPre a x) ^ 2 ∂(M.postStepMeasure θ a) < V) :
    0 < V := by
  have hnn : 0 ≤ ∫ x, Real.log
      (M.fPost (Classical.arbitrary Θ) (Classical.arbitrary 𝔸) x /
        M.fPre (Classical.arbitrary 𝔸) x) ^ 2
      ∂(M.postStepMeasure (Classical.arbitrary Θ) (Classical.arbitrary 𝔸)) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  exact hnn.trans_lt (hV _ _).2

/-- Assumption A3 (`ass:a3`): distinct post-change parameters `θ ≠ θ'` are distinguishable by at
least one action `a`, i.e., `0 < D(f_a^θ || f_a^{θ'})`. -/
def AssumpA3 (M : DensityModel lam 𝔸 Θ) : Prop :=
  ∀ θ θ' : Θ, θ ≠ θ' → ∃ a : 𝔸, 0 < klPost M θ θ' a

/-- Equivalences for `AssumpA3`. -/
theorem assumpA3_iff (M : DensityModel lam 𝔸 Θ) :
    AssumpA3 M ↔ ∀ θ θ' : Θ, θ ≠ θ' → ∃ a : 𝔸, 0 < klPost M θ θ' a := by rfl

private lemma rnDeriv_postStepMeasure_preStepMeasure_ae (M : DensityModel lam 𝔸 Θ)
    (hsupp : M.SupportEquiv) (θ : Θ) (a : 𝔸) :
    (M.postStepMeasure θ a).rnDeriv (M.preStepMeasure a) =ᵐ[M.preStepMeasure a]
      fun x ↦ ENNReal.ofReal (M.fPost θ a x / M.fPre a x) := by
  have hm : Measurable (fun x ↦
      ENNReal.ofReal (Real.exp (Real.log (M.fPost θ a x / M.fPre a x)))) :=
    (((M.measurable_fPost θ a).div (M.measurable_fPre a)).log.exp).ennreal_ofReal
  have hrn := Measure.rnDeriv_withDensity (M.preStepMeasure a) hm
  rw [← M.postStepMeasure_eq_withDensity_preStepMeasure hsupp θ a] at hrn
  filter_upwards [hrn, M.ae_pos_preStepMeasure a] with x hx hxpos
  rw [hx]
  have hpost_pos : 0 < M.fPost θ a x := (M.supportEquiv_iff.mp hsupp θ a x).mp hxpos
  rw [Real.exp_log (div_pos hpost_pos hxpos)]

/-- Under `SupportEquiv`, the log-likelihood ratio `llr (postStepMeasure θ a) (preStepMeasure a)`
equals `log (fPost θ a / fPre a)` almost surely under `postStepMeasure θ a`. -/
theorem llr_postStepMeasure_preStepMeasure_ae (M : DensityModel lam 𝔸 Θ)
    (hsupp : M.SupportEquiv) (θ : Θ) (a : 𝔸) :
    llr (M.postStepMeasure θ a) (M.preStepMeasure a) =ᵐ[M.postStepMeasure θ a]
      fun x ↦ Real.log (M.fPost θ a x / M.fPre a x) := by
  have hac := M.postStepMeasure_ac_preStepMeasure hsupp θ a
  filter_upwards [hac (rnDeriv_postStepMeasure_preStepMeasure_ae M hsupp θ a),
    hac (M.ae_pos_preStepMeasure a), M.ae_pos_postStepMeasure θ a] with x hx hxpre hxpost
  rw [llr_def]
  dsimp only
  rw [hx, ENNReal.toReal_ofReal (div_pos hxpost hxpre).le]

/-- Under `SupportEquiv`, the log-likelihood ratio `llr (postStepMeasure θ a) (postStepMeasure u a)`
equals `log (fPost θ a / fPre a) - log (fPost u a / fPre a)` almost surely under
`postStepMeasure θ a`. -/
theorem llr_postStepMeasure_postStepMeasure_ae (M : DensityModel lam 𝔸 Θ)
    (hsupp : M.SupportEquiv) (θ u : Θ) (a : 𝔸) :
    llr (M.postStepMeasure θ a) (M.postStepMeasure u a) =ᵐ[M.postStepMeasure θ a]
      fun x ↦ Real.log (M.fPost θ a x / M.fPre a x) - Real.log (M.fPost u a x / M.fPre a x) := by
  have hac_θ : M.postStepMeasure θ a ≪ M.preStepMeasure a :=
    M.postStepMeasure_ac_preStepMeasure hsupp θ a
  have hac_u : M.postStepMeasure u a ≪ M.preStepMeasure a :=
    M.postStepMeasure_ac_preStepMeasure hsupp u a
  have hac_θu : M.postStepMeasure θ a ≪ M.postStepMeasure u a :=
    M.postStepMeasure_ac_postStepMeasure hsupp θ u a
  have hdiv := hac_θu (Measure.rnDeriv_eq_div (ξ := M.preStepMeasure a) hac_θ hac_u)
  filter_upwards [hdiv,
    hac_θ (rnDeriv_postStepMeasure_preStepMeasure_ae M hsupp θ a),
    hac_θ (rnDeriv_postStepMeasure_preStepMeasure_ae M hsupp u a),
    hac_θ (M.ae_pos_preStepMeasure a),
    M.ae_pos_postStepMeasure θ a] with x hdx hxθ hxu hxpre hxpostθ
  have hxpostu : 0 < M.fPost u a x := (M.supportEquiv_iff.mp hsupp u a x).mp hxpre
  have hqθ : 0 < M.fPost θ a x / M.fPre a x := div_pos hxpostθ hxpre
  have hqu : 0 < M.fPost u a x / M.fPre a x := div_pos hxpostu hxpre
  rw [llr_def]
  dsimp only
  rw [hdx]
  change Real.log
      ((M.postStepMeasure θ a).rnDeriv (M.preStepMeasure a) x /
        (M.postStepMeasure u a).rnDeriv (M.preStepMeasure a) x).toReal = _
  rw [ENNReal.toReal_div, hxθ, hxu, ENNReal.toReal_ofReal hqθ.le, ENNReal.toReal_ofReal hqu.le,
    Real.log_div hqθ.ne' hqu.ne']

/-- Under `AssumpA1 M`, `x ↦ log (M.fPost θ a x / M.fPre a x)` belongs to `L²(postStepMeasure θ a)`
and hence is `L¹(postStepMeasure θ a)`-integrable. -/
theorem memLp_and_integrable_log_of_assumpA1 {M : DensityModel lam 𝔸 Θ} (hA1 : AssumpA1 M)
    (θ : Θ) (a : 𝔸) :
    MemLp (fun x ↦ Real.log (M.fPost θ a x / M.fPre a x)) 2 (M.postStepMeasure θ a) ∧
      Integrable (fun x ↦ Real.log (M.fPost θ a x / M.fPre a x)) (M.postStepMeasure θ a) := by
  obtain ⟨V, hV⟩ := hA1
  have hm : AEStronglyMeasurable (fun x ↦ Real.log (M.fPost θ a x / M.fPre a x))
      (M.postStepMeasure θ a) :=
    (((M.measurable_fPost θ a).div (M.measurable_fPre a)).log).aestronglyMeasurable
  have hL2 : MemLp (fun x ↦ Real.log (M.fPost θ a x / M.fPre a x)) 2 (M.postStepMeasure θ a) :=
    (memLp_two_iff_integrable_sq hm).mpr (hV θ a).1
  exact ⟨hL2, hL2.integrable one_le_two⟩

/-- Under `AssumpA1Cross M`, `x ↦ log (M.fPost u a x / M.fPre a x)` belongs to
`L²(postStepMeasure θ a)` and is `L¹(postStepMeasure θ a)`-integrable for every `θ, u, a`. -/
theorem memLp_and_integrable_log_of_assumpA1Cross {M : DensityModel lam 𝔸 Θ}
    (hA1c : AssumpA1Cross M) (θ u : Θ) (a : 𝔸) :
    MemLp (fun x ↦ Real.log (M.fPost u a x / M.fPre a x)) 2 (M.postStepMeasure θ a) ∧
      Integrable (fun x ↦ Real.log (M.fPost u a x / M.fPre a x)) (M.postStepMeasure θ a) := by
  obtain ⟨V, hV⟩ := hA1c
  have hm : AEStronglyMeasurable (fun x ↦ Real.log (M.fPost u a x / M.fPre a x))
      (M.postStepMeasure θ a) :=
    (((M.measurable_fPost u a).div (M.measurable_fPre a)).log).aestronglyMeasurable
  have hL2 : MemLp (fun x ↦ Real.log (M.fPost u a x / M.fPre a x)) 2 (M.postStepMeasure θ a) :=
    (memLp_two_iff_integrable_sq hm).mpr (hV θ u a).1
  exact ⟨hL2, hL2.integrable one_le_two⟩

/-- Under `SupportEquiv` and `AssumpA1`, `klDiv (M.postStepMeasure θ a) (M.preStepMeasure a)` is
finite and `klStep M θ a = ∫ x, log (fPost θ a x / fPre a x) ∂(postStepMeasure θ a)`. -/
theorem klStep_ne_top_and_eq_integral {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv)
    (hA1 : AssumpA1 M) (θ : Θ) (a : 𝔸) :
    klDiv (M.postStepMeasure θ a) (M.preStepMeasure a) ≠ ∞ ∧
      klStep M θ a = ∫ x, Real.log (M.fPost θ a x / M.fPre a x) ∂(M.postStepMeasure θ a) := by
  have hac := M.postStepMeasure_ac_preStepMeasure hsupp θ a
  have hint_log := (memLp_and_integrable_log_of_assumpA1 hA1 θ a).2
  have hae := llr_postStepMeasure_preStepMeasure_ae M hsupp θ a
  have hint_llr : Integrable (llr (M.postStepMeasure θ a) (M.preStepMeasure a))
      (M.postStepMeasure θ a) := hint_log.congr hae.symm
  refine ⟨klDiv_ne_top hac hint_llr, ?_⟩
  rw [klStep_def, toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hae]

/-- Integral of `(log (fPost θ a / fPre a) - klStep M θ a)^2` under `postStepMeasure θ a` is
strictly bounded by the `AssumpA1` constant `V`. -/
theorem integral_sub_klStep_sq_lt_of_assumpA1 {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv)
    {V : ℝ} (hV : ∀ θ a,
      Integrable (fun x ↦ Real.log (M.fPost θ a x / M.fPre a x) ^ 2) (M.postStepMeasure θ a) ∧
      ∫ x, Real.log (M.fPost θ a x / M.fPre a x) ^ 2 ∂(M.postStepMeasure θ a) < V)
    (θ : Θ) (a : 𝔸) :
    Integrable (fun x ↦ (Real.log (M.fPost θ a x / M.fPre a x) - klStep M θ a) ^ 2)
        (M.postStepMeasure θ a) ∧
      ∫ x, (Real.log (M.fPost θ a x / M.fPre a x) - klStep M θ a) ^ 2
        ∂(M.postStepMeasure θ a) < V := by
  have hA1 : AssumpA1 M := ⟨V, hV⟩
  have hL2 := (memLp_and_integrable_log_of_assumpA1 hA1 θ a).1
  have hint := (memLp_and_integrable_log_of_assumpA1 hA1 θ a).2
  have hkl := (klStep_ne_top_and_eq_integral hsupp hA1 θ a).2
  have hsub_L2 : MemLp (fun x ↦ Real.log (M.fPost θ a x / M.fPre a x) - klStep M θ a) 2
      (M.postStepMeasure θ a) :=
    hL2.sub (memLp_const _)
  have hsub_int_sq : Integrable
      (fun x ↦ (Real.log (M.fPost θ a x / M.fPre a x) - klStep M θ a) ^ 2)
      (M.postStepMeasure θ a) := hsub_L2.integrable_sq
  have hsq_exp :
      (fun x ↦ (Real.log (M.fPost θ a x / M.fPre a x) - klStep M θ a) ^ 2) =
        fun x ↦ Real.log (M.fPost θ a x / M.fPre a x) ^ 2 -
          2 * klStep M θ a * Real.log (M.fPost θ a x / M.fPre a x) + klStep M θ a ^ 2 := by
    ext x; ring
  have h2_int : Integrable
      (fun x ↦ 2 * klStep M θ a * Real.log (M.fPost θ a x / M.fPre a x))
      (M.postStepMeasure θ a) := hint.const_mul _
  have hsub_int : Integrable
      (fun x ↦ Real.log (M.fPost θ a x / M.fPre a x) ^ 2 -
        2 * klStep M θ a * Real.log (M.fPost θ a x / M.fPre a x))
      (M.postStepMeasure θ a) := (hV θ a).1.sub h2_int
  have h_eq : ∫ x, (Real.log (M.fPost θ a x / M.fPre a x) - klStep M θ a) ^ 2
        ∂(M.postStepMeasure θ a) =
      ∫ x, Real.log (M.fPost θ a x / M.fPre a x) ^ 2 ∂(M.postStepMeasure θ a) -
        klStep M θ a ^ 2 := by
    rw [hsq_exp]
    have hadd_eq :
        ∫ x, (Real.log (M.fPost θ a x / M.fPre a x) ^ 2 -
            2 * klStep M θ a * Real.log (M.fPost θ a x / M.fPre a x)) +
            klStep M θ a ^ 2 ∂(M.postStepMeasure θ a) =
          ∫ x, (Real.log (M.fPost θ a x / M.fPre a x) ^ 2 -
              2 * klStep M θ a * Real.log (M.fPost θ a x / M.fPre a x)) ∂(M.postStepMeasure θ a) +
            ∫ _ : 𝓧, klStep M θ a ^ 2 ∂(M.postStepMeasure θ a) :=
      integral_add hsub_int (integrable_const _)
    rw [hadd_eq, integral_sub (hV θ a).1 h2_int, integral_const_mul, ← hkl,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  refine ⟨hsub_int_sq, ?_⟩
  rw [h_eq]
  linarith [(hV θ a).2, sq_nonneg (klStep M θ a)]

/-- Under `SupportEquiv` and `AssumpA1Cross`,
`klDiv (M.postStepMeasure θ a) (M.postStepMeasure u a)` is finite and
`crossLLRMean M θ u a = klStep M θ a - klPost M θ u a` (`eq: Badef`). -/
theorem klPost_ne_top_and_crossLLRMean_eq {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv)
    (hA1c : AssumpA1Cross M) (θ u : Θ) (a : 𝔸) :
    klDiv (M.postStepMeasure θ a) (M.postStepMeasure u a) ≠ ∞ ∧
      crossLLRMean M θ u a = klStep M θ a - klPost M θ u a := by
  have hac_θu := M.postStepMeasure_ac_postStepMeasure hsupp θ u a
  have hint_θ := (memLp_and_integrable_log_of_assumpA1Cross hA1c θ θ a).2
  have hint_u := (memLp_and_integrable_log_of_assumpA1Cross hA1c θ u a).2
  have hae := llr_postStepMeasure_postStepMeasure_ae M hsupp θ u a
  have hint_llr : Integrable (llr (M.postStepMeasure θ a) (M.postStepMeasure u a))
      (M.postStepMeasure θ a) :=
    (hint_θ.sub hint_u).congr hae.symm
  have hfin : klDiv (M.postStepMeasure θ a) (M.postStepMeasure u a) ≠ ∞ :=
    klDiv_ne_top hac_θu hint_llr
  have hklθ := (klStep_ne_top_and_eq_integral hsupp hA1c.to_assumpA1 θ a).2
  have hklpost : klPost M θ u a = klStep M θ a - crossLLRMean M θ u a := by
    rw [klPost_def, toReal_klDiv_of_measure_eq hac_θu (by simp), integral_congr_ae hae,
      integral_sub hint_θ hint_u, ← hklθ, ← crossLLRMean_def]
  exact ⟨hfin, by linarith⟩

/-- Under `SupportEquiv` and `AssumpA1`, `crossLLRMean M θ θ a = klStep M θ a`. -/
theorem crossLLRMean_self {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv)
    (hA1 : AssumpA1 M) (θ : Θ) (a : 𝔸) :
    crossLLRMean M θ θ a = klStep M θ a :=
  (klStep_ne_top_and_eq_integral hsupp hA1 θ a).2.symm

/-- Under `SupportEquiv` and `AssumpA1Cross`, `crossLLRMean M θ u a ≤ klStep M θ a`. -/
theorem crossLLRMean_le_klStep {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv)
    (hA1c : AssumpA1Cross M) (θ u : Θ) (a : 𝔸) :
    crossLLRMean M θ u a ≤ klStep M θ a := by
  rw [(klPost_ne_top_and_crossLLRMean_eq hsupp hA1c θ u a).2]
  linarith [klPost_nonneg M θ u a]

/-- Under `SupportEquiv` and `AssumpA1Cross`, `crossLLRMean M θ (optAction M u) ≤ maxKL M θ`. -/
theorem crossLLRMean_optAction_le_maxKL {M : DensityModel lam 𝔸 Θ} [Fintype 𝔸] [Nonempty 𝔸]
    (hsupp : M.SupportEquiv) (hA1c : AssumpA1Cross M) (θ u : Θ) :
    crossLLRMean M θ u (optAction M u) ≤ maxKL M θ :=
  (crossLLRMean_le_klStep hsupp hA1c θ u _).trans (klStep_le_maxKL M θ _)

end InformationQuantities

/-! ### Bhattacharyya coefficients (`bhat`, `bhat_average`, `max_Bhat`) -/

section Bhattacharyya

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

/-- Bhattacharyya coefficient `ρ(θ, θ', a) := ∫ √(f_a^θ f_a^{θ'}) dλ` (`bhat`), defined via
the dominating-measure-invariant Hellinger affinity `hellingerAffinity`. -/
noncomputable def bhatCoeff (M : DensityModel lam 𝔸 Θ) (θ θ' : Θ) (a : 𝔸) : ℝ :=
  hellingerAffinity (M.postStepMeasure θ a) (M.postStepMeasure θ' a)

/-- Definitional formula for `bhatCoeff`. -/
theorem bhatCoeff_def (M : DensityModel lam 𝔸 Θ) (θ θ' : Θ) (a : 𝔸) :
    bhatCoeff M θ θ' a =
      hellingerAffinity (M.postStepMeasure θ a) (M.postStepMeasure θ' a) := by rfl

/-- `bhatCoeff` is nonnegative. -/
theorem bhatCoeff_nonneg (M : DensityModel lam 𝔸 Θ) (θ θ' : Θ) (a : 𝔸) :
    0 ≤ bhatCoeff M θ θ' a := by
  rw [bhatCoeff_def M θ θ' a]
  exact hellingerAffinity_nonneg _ _

/-- `bhatCoeff` is at most `1`. -/
theorem bhatCoeff_le_one (M : DensityModel lam 𝔸 Θ) (θ θ' : Θ) (a : 𝔸) :
    bhatCoeff M θ θ' a ≤ 1 := by
  rw [bhatCoeff_def M θ θ' a]
  exact hellingerAffinity_le_one _ _

/-- Under `SupportEquiv`, `bhatCoeff M θ θ' a` equals `∫ x, √(fPost θ a x * fPost θ' a x) ∂lam`. -/
theorem bhatCoeff_eq_integral_lam (M : DensityModel lam 𝔸 Θ) (hsupp : M.SupportEquiv)
    (θ θ' : Θ) (a : 𝔸) :
    bhatCoeff M θ θ' a = ∫ x, Real.sqrt (M.fPost θ a x * M.fPost θ' a x) ∂lam := by
  have hac1 := M.postStepMeasure_ac_preStepMeasure hsupp θ a
  have hac2 := M.postStepMeasure_ac_preStepMeasure hsupp θ' a
  rw [bhatCoeff_def, hellingerAffinity_eq_integral_of_ac hac1 hac2]
  have hae : (fun x ↦ Real.sqrt
      (((M.postStepMeasure θ a).rnDeriv (M.preStepMeasure a) x).toReal *
        ((M.postStepMeasure θ' a).rnDeriv (M.preStepMeasure a) x).toReal)) =ᵐ[M.preStepMeasure a]
      fun x ↦ Real.sqrt ((M.fPost θ a x / M.fPre a x) * (M.fPost θ' a x / M.fPre a x)) := by
    filter_upwards [rnDeriv_postStepMeasure_preStepMeasure_ae M hsupp θ a,
      rnDeriv_postStepMeasure_preStepMeasure_ae M hsupp θ' a,
      M.ae_pos_preStepMeasure a] with x hx1 hx2 hxpre
    have hnn1 : 0 ≤ M.fPost θ a x / M.fPre a x :=
      div_nonneg (M.fPost_nonneg θ a x) (M.fPre_nonneg a x)
    have hnn2 : 0 ≤ M.fPost θ' a x / M.fPre a x :=
      div_nonneg (M.fPost_nonneg θ' a x) (M.fPre_nonneg a x)
    rw [hx1, hx2, ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2]
  rw [integral_congr_ae hae, DensityModel.preStepMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal (M.measurable_fPre a).aemeasurable
      (ae_of_all lam (M.fPre_nonneg a))]
  refine integral_congr_ae (ae_of_all lam fun x ↦ ?_)
  change M.fPre a x * Real.sqrt ((M.fPost θ a x / M.fPre a x) * (M.fPost θ' a x / M.fPre a x)) =
    Real.sqrt (M.fPost θ a x * M.fPost θ' a x)
  by_cases hpre : 0 < M.fPre a x
  · calc M.fPre a x * Real.sqrt ((M.fPost θ a x / M.fPre a x) * (M.fPost θ' a x / M.fPre a x))
        = Real.sqrt (M.fPre a x ^ 2) *
            Real.sqrt ((M.fPost θ a x * M.fPost θ' a x) / M.fPre a x ^ 2) := by
          rw [Real.sqrt_sq hpre.le, div_mul_div_comm, sq]
      _ = Real.sqrt (M.fPre a x ^ 2 *
            ((M.fPost θ a x * M.fPost θ' a x) / M.fPre a x ^ 2)) :=
          (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (M.fPost θ a x * M.fPost θ' a x) := by
          rw [mul_div_cancel₀ _ (pow_ne_zero 2 hpre.ne')]
  · have hpre0 : M.fPre a x = 0 := le_antisymm (not_lt.mp hpre) (M.fPre_nonneg a x)
    have hpost1 : M.fPost θ a x = 0 :=
      le_antisymm (not_lt.mp ((M.supportEquiv_iff.mp hsupp θ a x).not.mp hpre))
        (M.fPost_nonneg θ a x)
    have hpost2 : M.fPost θ' a x = 0 :=
      le_antisymm (not_lt.mp ((M.supportEquiv_iff.mp hsupp θ' a x).not.mp hpre))
        (M.fPost_nonneg θ' a x)
    simp [hpre0, hpost1, hpost2]

/-- Under `SupportEquiv`, every `bhatCoeff M θ θ' a` is strictly positive. -/
theorem bhatCoeff_pos_of_supportEquiv {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv)
    (θ θ' : Θ) (a : 𝔸) :
    0 < bhatCoeff M θ θ' a := by
  have hint_post (ϑ : Θ) : Integrable (M.fPost ϑ a) lam :=
    ⟨(M.measurable_fPost ϑ a).aestronglyMeasurable, by
      simp [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (M.fPost_nonneg ϑ a _),
        M.lintegral_fPost ϑ a]⟩
  have hint : Integrable (fun x ↦ Real.sqrt (M.fPost θ a x * M.fPost θ' a x)) lam := by
    refine (((hint_post θ).add (hint_post θ')).div_const 2).mono'
      (((M.measurable_fPost θ a).mul (M.measurable_fPost θ' a)).sqrt.aestronglyMeasurable)
      (ae_of_all lam fun x ↦ ?_)
    have h1 : 0 ≤ M.fPost θ a x := M.fPost_nonneg θ a x
    have h2 : 0 ≤ M.fPost θ' a x := M.fPost_nonneg θ' a x
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul h1]
    change Real.sqrt (M.fPost θ a x) * Real.sqrt (M.fPost θ' a x) ≤
      (M.fPost θ a x + M.fPost θ' a x) / 2
    nlinarith [sq_nonneg (Real.sqrt (M.fPost θ a x) - Real.sqrt (M.fPost θ' a x)),
      Real.mul_self_sqrt h1, Real.mul_self_sqrt h2]
  rw [bhatCoeff_eq_integral_lam M hsupp θ θ' a,
    integral_pos_iff_support_of_nonneg_ae (ae_of_all lam fun x ↦ Real.sqrt_nonneg _) hint]
  by_contra h0
  have hzero_le : lam (Function.support fun x ↦ Real.sqrt (M.fPost θ a x * M.fPost θ' a x)) = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have hae : ∀ᵐ x ∂lam, M.fPost θ a x = 0 := by
    have hsup : ∀ᵐ x ∂lam,
        Real.sqrt (M.fPost θ a x * M.fPost θ' a x) = 0 :=
      ae_iff.mpr (by simpa [Function.support] using hzero_le)
    filter_upwards [hsup] with x hx
    have hmul : M.fPost θ a x * M.fPost θ' a x = 0 := by
      have := congrArg (· ^ 2) hx
      rw [Real.sq_sqrt (mul_nonneg (M.fPost_nonneg θ a x) (M.fPost_nonneg θ' a x)), sq,
        mul_zero] at this
      exact this
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · by_contra hne
      have hpos1 : 0 < M.fPost θ a x := lt_of_le_of_ne (M.fPost_nonneg θ a x) (Ne.symm hne)
      have hpre : 0 < M.fPre a x := (M.supportEquiv_iff.mp hsupp θ a x).mpr hpos1
      have hpos2 : 0 < M.fPost θ' a x := (M.supportEquiv_iff.mp hsupp θ' a x).mp hpre
      exact hpos2.ne' h
  have hlin : ∫⁻ x, ENNReal.ofReal (M.fPost θ a x) ∂lam = 0 := by
    refine lintegral_eq_zero_iff' (M.measurable_fPost θ a).ennreal_ofReal.aemeasurable |>.mpr ?_
    filter_upwards [hae] with x hx
    simp [hx]
  have h1 := M.lintegral_fPost θ a
  rw [hlin] at h1
  exact zero_ne_one h1

/-- Under `SupportEquiv` and `AssumpA1Cross`, every `bhatCoeff M θ θ' a` is strictly positive. -/
theorem bhatCoeff_pos_of_assumpA1Cross {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv)
    (_hA1c : AssumpA1Cross M) (θ θ' : Θ) (a : 𝔸) :
    0 < bhatCoeff M θ θ' a :=
  bhatCoeff_pos_of_supportEquiv hsupp θ θ' a

/-- Whenever `0 < klPost M θ θ' a`, the Bhattacharyya coefficient satisfies
`bhatCoeff M θ θ' a < 1`. -/
theorem bhatCoeff_lt_one_of_klPost_pos {M : DensityModel lam 𝔸 Θ} {θ θ' : Θ} {a : 𝔸}
    (hpos : 0 < klPost M θ θ' a) :
    bhatCoeff M θ θ' a < 1 := by
  have hne : M.postStepMeasure θ a ≠ M.postStepMeasure θ' a := by
    intro heq
    rw [klPost_def, heq, klDiv_self, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have hsq_pos : 0 < hellingerSq (M.postStepMeasure θ a) (M.postStepMeasure θ' a) :=
    lt_of_le_of_ne (hellingerSq_nonneg _ _)
      (fun h0 ↦ hne (hellingerSq_eq_zero_iff.mp h0.symm))
  rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity] at hsq_pos
  linarith [bhatCoeff_def M θ θ' a]

/-- Action-averaged Bhattacharyya coefficient `ρ(θ, θ') := |𝔸|⁻¹ ∑_{a ∈ 𝔸} ρ(θ, θ', a)`
(`bhat_average`). -/
noncomputable def avgBhatCoeff (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸]
    (θ θ' : Θ) : ℝ :=
  (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸, bhatCoeff M θ θ' a

/-- Definitional formula for `avgBhatCoeff`. -/
theorem avgBhatCoeff_def (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸] (θ θ' : Θ) :
    avgBhatCoeff M θ θ' = (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸, bhatCoeff M θ θ' a := by rfl

/-- `avgBhatCoeff` is nonnegative. -/
theorem avgBhatCoeff_nonneg (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸] (θ θ' : Θ) :
    0 ≤ avgBhatCoeff M θ θ' := by
  rw [avgBhatCoeff_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ bhatCoeff_nonneg M θ θ' a)

/-- `avgBhatCoeff` is at most `1`. -/
theorem avgBhatCoeff_le_one (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸] [Nonempty 𝔸] (θ θ' : Θ) :
    avgBhatCoeff M θ θ' ≤ 1 := by
  rw [avgBhatCoeff_def]
  have hcard : (0 : ℝ) < Fintype.card 𝔸 := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ a : 𝔸, bhatCoeff M θ θ' a ≤ Fintype.card 𝔸 := by
    calc ∑ a : 𝔸, bhatCoeff M θ θ' a ≤ ∑ _a : 𝔸, (1 : ℝ) :=
          Finset.sum_le_sum fun a _ ↦ bhatCoeff_le_one M θ θ' a
      _ = Fintype.card 𝔸 := by simp
  calc (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸, bhatCoeff M θ θ' a
      ≤ (Fintype.card 𝔸 : ℝ)⁻¹ * Fintype.card 𝔸 :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)
    _ = 1 := inv_mul_cancel₀ hcard.ne'

/-- Under `SupportEquiv`, `0 < avgBhatCoeff M θ θ'`. -/
theorem avgBhatCoeff_pos_of_supportEquiv {M : DensityModel lam 𝔸 Θ} [Fintype 𝔸] [Nonempty 𝔸]
    (hsupp : M.SupportEquiv) (θ θ' : Θ) :
    0 < avgBhatCoeff M θ θ' := by
  rw [avgBhatCoeff_def]
  have hcard : (0 : ℝ) < Fintype.card 𝔸 := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_pos : 0 < ∑ a : 𝔸, bhatCoeff M θ θ' a :=
    Finset.sum_pos (fun a _ ↦ bhatCoeff_pos_of_supportEquiv hsupp θ θ' a) Finset.univ_nonempty
  exact mul_pos (inv_pos.mpr hcard) hsum_pos

/-- Under `SupportEquiv` and `AssumpA1Cross`, `0 < avgBhatCoeff M θ θ'`. -/
theorem avgBhatCoeff_pos_of_assumpA1Cross {M : DensityModel lam 𝔸 Θ} [Fintype 𝔸] [Nonempty 𝔸]
    (hsupp : M.SupportEquiv) (_hA1c : AssumpA1Cross M) (θ θ' : Θ) :
    0 < avgBhatCoeff M θ θ' :=
  avgBhatCoeff_pos_of_supportEquiv hsupp θ θ'

/-- Under `AssumpA3`, for any `θ ≠ θ'`, `avgBhatCoeff M θ θ' < 1` (`paper.tex:319`). -/
theorem avgBhatCoeff_lt_one_of_assumpA3 {M : DensityModel lam 𝔸 Θ} [Fintype 𝔸] [Nonempty 𝔸]
    (hA3 : AssumpA3 M) {θ θ' : Θ} (hne : θ ≠ θ') :
    avgBhatCoeff M θ θ' < 1 := by
  obtain ⟨a₀, ha₀⟩ := hA3 θ θ' hne
  have hlt : bhatCoeff M θ θ' a₀ < 1 := bhatCoeff_lt_one_of_klPost_pos ha₀
  have hsum_lt : ∑ a : 𝔸, bhatCoeff M θ θ' a < Fintype.card 𝔸 := by
    calc ∑ a : 𝔸, bhatCoeff M θ θ' a
        < ∑ _a : 𝔸, (1 : ℝ) :=
          Finset.sum_lt_sum (fun a _ ↦ bhatCoeff_le_one M θ θ' a) ⟨a₀, Finset.mem_univ a₀, hlt⟩
      _ = Fintype.card 𝔸 := by simp
  have hcard : (0 : ℝ) < Fintype.card 𝔸 := Nat.cast_pos.mpr Fintype.card_pos
  rw [avgBhatCoeff_def]
  calc (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸, bhatCoeff M θ θ' a
      < (Fintype.card 𝔸 : ℝ)⁻¹ * Fintype.card 𝔸 :=
        mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hcard)
    _ = 1 := inv_mul_cancel₀ hcard.ne'

private def offDiagParams (Θ : Type w) [Fintype Θ] [DecidableEq Θ] : Finset (Θ × Θ) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p : Θ × Θ ↦ p.1 ≠ p.2)

private lemma offDiagParams_nonempty (Θ : Type w) [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ] :
    (offDiagParams Θ).Nonempty := by
  obtain ⟨θ₁, θ₂, hne⟩ := exists_pair_ne Θ
  exact ⟨(θ₁, θ₂), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩⟩

/-- Maximal off-diagonal Bhattacharyya coefficient `ρ := max_{θ' ≠ θ} ρ(θ, θ')` (`max_Bhat`). -/
noncomputable def maxBhatCoeff (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ] : ℝ :=
  (offDiagParams Θ).sup' (offDiagParams_nonempty Θ) (fun p ↦ avgBhatCoeff M p.1 p.2)

/-- Definitional formula for `maxBhatCoeff`. -/
theorem maxBhatCoeff_def (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ] :
    maxBhatCoeff M =
      ((Finset.univ ×ˢ Finset.univ).filter (fun p : Θ × Θ ↦ p.1 ≠ p.2)).sup'
        (by
          obtain ⟨θ₁, θ₂, hne⟩ := exists_pair_ne Θ
          exact ⟨(θ₁, θ₂), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩⟩)
        (fun p ↦ avgBhatCoeff M p.1 p.2) := by
  unfold maxBhatCoeff offDiagParams
  rfl

/-- Every off-diagonal `avgBhatCoeff M θ θ'` is bounded above by `maxBhatCoeff M`. -/
theorem avgBhatCoeff_le_maxBhatCoeff (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ] {θ θ' : Θ} (hne : θ ≠ θ') :
    avgBhatCoeff M θ θ' ≤ maxBhatCoeff M := by
  have hmem : (θ, θ') ∈ offDiagParams Θ :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩
  rw [maxBhatCoeff]
  exact Finset.le_sup' (fun p : Θ × Θ ↦ avgBhatCoeff M p.1 p.2) hmem

/-- Under `SupportEquiv`, `0 < maxBhatCoeff M`. -/
theorem maxBhatCoeff_pos {M : DensityModel lam 𝔸 Θ} [Fintype 𝔸] [Nonempty 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    (hsupp : M.SupportEquiv) :
    0 < maxBhatCoeff M := by
  obtain ⟨θ₁, θ₂, hne⟩ := exists_pair_ne Θ
  exact (avgBhatCoeff_pos_of_supportEquiv hsupp θ₁ θ₂).trans_le
    (avgBhatCoeff_le_maxBhatCoeff M hne)

/-- Under `AssumpA3`, `maxBhatCoeff M < 1`. -/
theorem maxBhatCoeff_lt_one {M : DensityModel lam 𝔸 Θ} [Fintype 𝔸] [Nonempty 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ] (hA3 : AssumpA3 M) :
    maxBhatCoeff M < 1 := by
  obtain ⟨p, hp, hp_eq⟩ := Finset.exists_mem_eq_sup' (offDiagParams_nonempty Θ)
    (fun p : Θ × Θ ↦ avgBhatCoeff M p.1 p.2)
  rw [maxBhatCoeff, hp_eq]
  exact avgBhatCoeff_lt_one_of_assumpA3 hA3 (Finset.mem_filter.mp hp).2

end Bhattacharyya

/-! ### Remark 1 (`rem:a3`): Multichannel Witness and Joint Non-Vacuity -/

section MultichannelWitness

/-- Concrete `3`-channel Bernoulli sensing model on `𝓧 = Bool`, `lam = Measure.count`,
`𝔸 = Fin 3`, `Θ = Fin 3`: pre-change observations on every channel are `Bernoulli(1/2)`, while
under hypothesis `θ`, channel `a = θ` changes to `Bernoulli(3/4)` and channels `a ≠ θ` remain
`Bernoulli(1/2)`. -/
noncomputable def multichannelBernoulliWitness :
    DensityModel (Measure.count : Measure Bool) (Fin 3) (Fin 3) where
  fPre _ _ := (2⁻¹ : ℝ)
  fPost θ a x := if a = θ then (if x then (3 / 4 : ℝ) else (1 / 4 : ℝ)) else (2⁻¹ : ℝ)
  measurable_fPre _ := measurable_const
  measurable_fPost _ _ := measurable_of_finite _
  fPre_nonneg _ _ := by norm_num
  fPost_nonneg θ a x := by split_ifs <;> norm_num
  lintegral_fPre a := by
    rw [lintegral_fintype, Fintype.sum_bool]
    simp only [Measure.count_singleton, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  lintegral_fPost θ a := by
    rw [lintegral_fintype, Fintype.sum_bool]
    simp only [Measure.count_singleton, mul_one]
    by_cases ha : a = θ
    · simp only [ha, ↓reduceIte]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · simp only [ha, ↓reduceIte]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

private lemma log_sq_bound_two {t : ℝ} (h1 : (1 / 2 : ℝ) ≤ t) (h2 : t ≤ (3 / 2 : ℝ)) :
    Real.log t ^ 2 ≤ (2 : ℝ) := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) h1
  have hlog_hi : Real.log t ≤ (1 : ℝ) :=
    (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
  have hlog_lo : (-1 : ℝ) ≤ Real.log t := by
    have hinv : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
    have hinv_le : t⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ ht_pos]
      linarith
    rw [Real.log_inv] at hinv
    linarith
  have habs : |Real.log t| ≤ 1 := abs_le.mpr ⟨hlog_lo, hlog_hi⟩
  nlinarith [sq_abs (Real.log t)]

private lemma multichannel_post_ne_pre (θ : Fin 3) :
    multichannelBernoulliWitness.postStepMeasure θ θ ≠
      multichannelBernoulliWitness.preStepMeasure θ := by
  intro heq
  have htrue := congrArg (fun μ : Measure Bool ↦ μ {true}) heq
  rw [DensityModel.postStepMeasure_def, DensityModel.preStepMeasure_def,
    withDensity_apply _ (measurableSet_singleton true),
    withDensity_apply _ (measurableSet_singleton true),
    Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac,
    lintegral_dirac] at htrue
  simp only [multichannelBernoulliWitness, ↓reduceIte] at htrue
  have hreal := congrArg ENNReal.toReal htrue
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at hreal
  norm_num at hreal

private lemma multichannel_post_ne_post {θ θ' : Fin 3} (hne : θ ≠ θ') :
    multichannelBernoulliWitness.postStepMeasure θ θ ≠
      multichannelBernoulliWitness.postStepMeasure θ' θ := by
  intro heq
  have htrue := congrArg (fun μ : Measure Bool ↦ μ {true}) heq
  rw [DensityModel.postStepMeasure_def, DensityModel.postStepMeasure_def,
    withDensity_apply _ (measurableSet_singleton true),
    withDensity_apply _ (measurableSet_singleton true),
    Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac,
    lintegral_dirac] at htrue
  simp only [multichannelBernoulliWitness, ↓reduceIte, hne] at htrue
  have hreal := congrArg ENNReal.toReal htrue
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at hreal
  norm_num at hreal

private lemma multichannel_post_1_0_eq_2_0 :
    multichannelBernoulliWitness.postStepMeasure 1 0 =
      multichannelBernoulliWitness.postStepMeasure 2 0 := by
  rw [DensityModel.postStepMeasure_def, DensityModel.postStepMeasure_def]
  congr 1

/-- **Remark 1 (`rem:a3`) and joint non-vacuity witness**: the concrete `3`-channel model
`multichannelBernoulliWitness` jointly satisfies `SupportEquiv`, `AssumpA1Cross`, `AssumpA1`,
`AssumpA2`, and `AssumpA3` (with `3 = |𝔸| ≥ 2` and `3 = |Θ| ≥ 2`), while the naive strengthened
form of Assumption A3 (`∀ θ ≠ θ' ∀ a, D(f_a^θ || f_a^{θ'}) > 0`) fails at `(θ, θ', a) = (1, 2, 0)`.
-/
theorem exists_joint_assumptions_multichannel :
    multichannelBernoulliWitness.SupportEquiv ∧
      AssumpA1Cross multichannelBernoulliWitness ∧
      AssumpA1 multichannelBernoulliWitness ∧
      AssumpA2 multichannelBernoulliWitness ∧
      AssumpA3 multichannelBernoulliWitness ∧
      ¬ (∀ θ θ' : Fin 3, θ ≠ θ' → ∀ a : Fin 3,
        0 < klPost multichannelBernoulliWitness θ θ' a) := by
  let M := multichannelBernoulliWitness
  have hsupp : M.SupportEquiv := by
    rw [DensityModel.supportEquiv_iff]
    intro θ a x
    dsimp [M, multichannelBernoulliWitness]
    split_ifs <;> norm_num
  have hA1c : AssumpA1Cross M := by
    refine ⟨3, fun θ u a ↦ ?_⟩
    have hint : Integrable
        (fun x : Bool ↦ Real.log (M.fPost u a x / M.fPre a x) ^ 2)
        (M.postStepMeasure θ a) :=
      Integrable.of_finite
    have hpt : ∀ x : Bool, Real.log (M.fPost u a x / M.fPre a x) ^ 2 ≤ 2 := fun x ↦ by
      refine log_sq_bound_two ?_ ?_ <;>
      · dsimp [M, multichannelBernoulliWitness]; split_ifs <;> norm_num
    have hle : ∫ x, Real.log (M.fPost u a x / M.fPre a x) ^ 2 ∂(M.postStepMeasure θ a) ≤ 2 := by
      calc ∫ x, Real.log (M.fPost u a x / M.fPre a x) ^ 2 ∂(M.postStepMeasure θ a)
          ≤ ∫ _ : Bool, (2 : ℝ) ∂(M.postStepMeasure θ a) :=
            integral_mono hint (integrable_const _) hpt
        _ = 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact ⟨hint, hle.trans_lt (by norm_num)⟩
  have hA1 : AssumpA1 M := hA1c.to_assumpA1
  have hA2 : AssumpA2 M := fun θ ↦ by
    refine ⟨θ, ?_⟩
    have hfin := (klStep_ne_top_and_eq_integral hsupp hA1 θ θ).1
    have hne0 : klDiv (M.postStepMeasure θ θ) (M.preStepMeasure θ) ≠ 0 := by
      rw [ne_eq, klDiv_eq_zero_iff]
      exact multichannel_post_ne_pre θ
    rw [klStep_def]
    exact ENNReal.toReal_pos hne0 hfin
  have hA3 : AssumpA3 M := fun θ θ' hne ↦ by
    refine ⟨θ, ?_⟩
    have hfin := (klPost_ne_top_and_crossLLRMean_eq hsupp hA1c θ θ' θ).1
    have hne0 : klDiv (M.postStepMeasure θ θ) (M.postStepMeasure θ' θ) ≠ 0 := by
      rw [ne_eq, klDiv_eq_zero_iff]
      exact multichannel_post_ne_post hne
    rw [klPost_def]
    exact ENNReal.toReal_pos hne0 hfin
  have hnot_strong : ¬ (∀ θ θ' : Fin 3, θ ≠ θ' → ∀ a : Fin 3,
      0 < klPost M θ θ' a) := by
    intro hstrong
    have h0 := hstrong 1 2 (by decide) 0
    rw [klPost_def, multichannel_post_1_0_eq_2_0, klDiv_self, ENNReal.toReal_zero] at h0
    exact lt_irrefl 0 h0
  exact ⟨hsupp, hA1c, hA1, hA2, hA3, hnot_strong⟩

end MultichannelWitness

end Papers.arxiv_2310_17223
