module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joris van de Klundert, Roberto Cominetti,
   Yun Liu, Qingxia Kong, "The interdependence between hospital choice and waiting time -- with
   a case study in urban China", arXiv:2306.16256, https://arxiv.org/abs/2306.16256v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.DiscreteChoice.Logit
public import Papers.arxiv_2306_16256.Equilibrium

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multinomial Logit and Queuing Examples for Endogenous Choice–Waiting Equilibria

Formalization of Example 1 (Multinomial Logit with centered Gumbel shocks) and Example 2
(`M/M/1` and `M/M/s` Erlang-C queuing delay functions) from Section 2 of arXiv:2306.16256,
together with concrete exact equilibrium witnesses illustrating Theorems 2 and 3 and the
zero-flow boundary remark, using standard Lean axioms.

## Main declarations

- **Example 1 (Multinomial Logit)**: `mnlNoise`, `mnlMeasure`, `mnlSurplusWithOptOut`,
  `mnlChoiceProbWithOptOut`, `mnlChoiceProbWithOptOut_some_eq_div`,
  `mnlChoiceProbWithOptOut_none_eq_div`, `mnlSurplusNoOptOut`,
  `mnlChoiceProbNoOptOut`, `theorem_2_mnl_equilibrium`, `theorem_3_mnl_equilibrium`.
- **Example 2 (`M/M/1` and `M/M/s` queuing delay maps)**: `mm1Wait`, `isDelayMap_mm1`,
  `isDelayMap_const_mul`, `isDelayMap_div_const`, `mm1WaitInv`, `delayInv_mm1_eq`,
  `erlangCWaitRatio`, `mmsWait`, `isDelayMap_mms`.
- **Exact equilibrium witnesses**: `fin1_mnl_mm1_equilibrium_witness`,
  `remark_zero_flow_boundary_witness`, `fin2_noOptOut_symmetric_equilibrium_witness`.

## Source correspondence

Read against `choiceandwaiting.tex` (up to `\end{document}` at
line 937):

- Section 2, Example 1 (Multinomial Logit, lines 230–240) and Section 3.2 (line 334):
  `mnlSurplusWithOptOut`, `mnlChoiceProbWithOptOut`, `mnlChoiceProbWithOptOut_some_eq_div`,
  `mnlChoiceProbWithOptOut_none_eq_div`, `mnlSurplusNoOptOut`, `mnlChoiceProbNoOptOut`,
  `theorem_2_mnl_equilibrium`, `theorem_3_mnl_equilibrium`.
- Section 2, Example 2 (Queuing models `M/M/1` and `M/M/s`, lines 242–248):
  `mm1Wait`, `isDelayMap_mm1`, `isDelayMap_const_mul`, `isDelayMap_div_const`, `mm1WaitInv`,
  `delayInv_mm1_eq`, `erlangCWaitRatio`, `mmsWait`, `isDelayMap_mms`.
- Section 2, Remark (`x_i = 0`, `w_i = θ_i(0)` boundary equilibrium, lines 190–196):
  `remark_zero_flow_boundary_witness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2306_16256

/-! ### 1. Example 1 — Multinomial Logit (MNL) Specialization -/

section MNL

/-- Canonical coordinate noise process on `(ι → ℝ)` for an i.i.d. centered Gumbel MNL model. -/
def mnlNoise (ι : Type*) : ι → (ι → ℝ) → ℝ := fun j ε ↦ ε j

/-- Canonical product measure `Measure.pi (fun _ : ι ↦ centeredGumbelMeasure β)` on `(ι → ℝ)`. -/
def mnlMeasure (ι : Type*) [Fintype ι] (β : ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ centeredGumbelMeasure β

theorem isProbabilityMeasure_mnlMeasure (ι : Type*) [Fintype ι] {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (mnlMeasure ι β) := by
  have : IsProbabilityMeasure (centeredGumbelMeasure β) :=
    isProbabilityMeasure_centeredGumbelMeasure hβ
  unfold mnlMeasure
  infer_instance

theorem integrable_mnlNoise (ι : Type*) [Fintype ι] {β : ℝ} (hβ : 0 < β) (j : ι) :
    Integrable (mnlNoise ι j) (mnlMeasure ι β) := by
  have : IsProbabilityMeasure (centeredGumbelMeasure β) :=
    isProbabilityMeasure_centeredGumbelMeasure hβ
  exact (measurePreserving_eval (fun _ : ι ↦ centeredGumbelMeasure β) j).hasLaw.integrable
    (integrable_id_centeredGumbelMeasure β)

theorem isTieFree_mnlNoise (ι : Type*) [Fintype ι] {β : ℝ} (hβ : 0 < β) :
    IsTieFree (mnlNoise ι) (mnlMeasure ι β) := by
  have : IsProbabilityMeasure (centeredGumbelMeasure β) :=
    isProbabilityMeasure_centeredGumbelMeasure hβ
  exact isTieFree_of_centeredGumbelMeasure
    (iIndepFun_pi (X := fun _ : ι ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id)
    fun j ↦ (measurePreserving_eval (fun _ : ι ↦ centeredGumbelMeasure β) j).hasLaw

/-- Closed-form MNL expected surplus with opt-out (`Example 1`):
`β⁻¹ * logSumExp (j ↦ β * u_j)` over `Option I`. -/
def mnlSurplusWithOptOut {I : Type*} [Fintype I] (β uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ)
    (w : I → ℝ) : ℝ :=
  β⁻¹ * Finset.univ.logSumExp (fun j : Option I ↦ β * waitUtilityWithOptOut uBar₀ uBar α w j)

/-- Closed-form MNL choice probability with opt-out (`Example 1`):
`softmax (j ↦ β * u_j) j` over `Option I`. -/
def mnlChoiceProbWithOptOut {I : Type*} [Fintype I] (β uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ)
    (w : I → ℝ) (j : Option I) : ℝ :=
  Finset.univ.softmax (fun j' : Option I ↦ β * waitUtilityWithOptOut uBar₀ uBar α w j') j

/-- Closed-form MNL expected surplus without opt-out (`Example 1` / `Theorem 3`). -/
def mnlSurplusNoOptOut {I : Type*} [Fintype I] (β : ℝ) (uBar : I → ℝ) (α : ℝ)
    (w : I → ℝ) : ℝ :=
  β⁻¹ * Finset.univ.logSumExp (fun i : I ↦ β * waitUtilityNoOptOut uBar α w i)

/-- Closed-form MNL choice probability without opt-out (`Example 1` / `Theorem 3`). -/
def mnlChoiceProbNoOptOut {I : Type*} [Fintype I] (β : ℝ) (uBar : I → ℝ) (α : ℝ)
    (w : I → ℝ) (i : I) : ℝ :=
  Finset.univ.softmax (fun i' : I ↦ β * waitUtilityNoOptOut uBar α w i') i

theorem surplusFun_mnlWithOptOut {I : Type*} [Fintype I] {β : ℝ} (hβ : 0 < β)
    (uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) :
    surplusFun (mnlNoise (Option I)) (mnlMeasure (Option I) β)
        (waitUtilityWithOptOut uBar₀ uBar α w) =
      mnlSurplusWithOptOut β uBar₀ uBar α w :=
  surplusFun_pi_centeredGumbelMeasure hβ _

theorem choiceProb_mnlWithOptOut {I : Type*} [Fintype I] {β : ℝ} (hβ : 0 < β)
    (uBar₀ : ℝ) (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) (j : Option I) :
    choiceProb (mnlNoise (Option I)) (mnlMeasure (Option I) β)
        (waitUtilityWithOptOut uBar₀ uBar α w) j =
      mnlChoiceProbWithOptOut β uBar₀ uBar α w j :=
  choiceProb_pi_centeredGumbelMeasure hβ _ j

theorem surplusFun_mnlNoOptOut {I : Type*} [Fintype I] [Nonempty I] {β : ℝ} (hβ : 0 < β)
    (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) :
    surplusFun (mnlNoise I) (mnlMeasure I β) (waitUtilityNoOptOut uBar α w) =
      mnlSurplusNoOptOut β uBar α w :=
  surplusFun_pi_centeredGumbelMeasure hβ _

theorem choiceProb_mnlNoOptOut {I : Type*} [Fintype I] [Nonempty I] {β : ℝ} (hβ : 0 < β)
    (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) (i : I) :
    choiceProb (mnlNoise I) (mnlMeasure I β) (waitUtilityNoOptOut uBar α w) i =
      mnlChoiceProbNoOptOut β uBar α w i :=
  choiceProb_pi_centeredGumbelMeasure hβ _ i

/-- Explicit fraction formula for MNL facility choice probabilities with opt-out (Section 3.2):
`exp(β (uBar_i - α w_i)) / (exp(β uBar₀) + ∑_{j ∈ I} exp(β (uBar_j - α w_j)))`. -/
theorem mnlChoiceProbWithOptOut_some_eq_div {I : Type*} [Fintype I] (β uBar₀ : ℝ)
    (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) (i : I) :
    mnlChoiceProbWithOptOut β uBar₀ uBar α w (some i) =
      Real.exp (β * (uBar i - α * w i)) /
        (Real.exp (β * uBar₀) + ∑ j : I, Real.exp (β * (uBar j - α * w j))) := by
  unfold mnlChoiceProbWithOptOut
  rw [Finset.softmax_apply, Fintype.sum_option]
  simp only [waitUtilityWithOptOut_none, waitUtilityWithOptOut_some]

/-- Explicit fraction formula for MNL opt-out probability:
`exp(β uBar₀) / (exp(β uBar₀) + ∑_{j ∈ I} exp(β (uBar_j - α w_j)))`. -/
theorem mnlChoiceProbWithOptOut_none_eq_div {I : Type*} [Fintype I] (β uBar₀ : ℝ)
    (uBar : I → ℝ) (α : ℝ) (w : I → ℝ) :
    mnlChoiceProbWithOptOut β uBar₀ uBar α w none =
      Real.exp (β * uBar₀) /
        (Real.exp (β * uBar₀) + ∑ j : I, Real.exp (β * (uBar j - α * w j))) := by
  unfold mnlChoiceProbWithOptOut
  rw [Finset.softmax_apply, Fintype.sum_option]
  simp only [waitUtilityWithOptOut_none, waitUtilityWithOptOut_some]

/-- **Theorem 2 specialized to Multinomial Logit (`Example 1`)**: for `β_k > 0`, `α_k > 0`,
`I^k > 0`, and delay maps `θ_i`, the MNL equilibrium system with opt-out has a unique solution
`(w*, x*)`, and `w*` uniquely minimizes the closed-form MNL potential objective. -/
theorem theorem_2_mnl_equilibrium {I K : Type*} [Fintype I] [Fintype K]
    {β : K → ℝ} (hβ : ∀ k, 0 < β k) (uBar₀ : K → ℝ) (uBar : K → I → ℝ)
    {α Irate : K → ℝ} (hα : ∀ k, 0 < α k) (hI : ∀ k, 0 < Irate k)
    {xBar : I → WithTop ℝ≥0} {θ : I → (ℝ → ℝ)} (hθ : ∀ i, IsDelayMap (xBar i) (θ i)) :
    let choiceProbFn := fun k w j ↦ mnlChoiceProbWithOptOut (β k) (uBar₀ k) (uBar k) (α k) w j
    let obj := fun w : I → ℝ ↦
      (∑ i : I, delayPotential (xBar i) (θ i) (w i)) +
        ∑ k : K, (Irate k / α k) * mnlSurplusWithOptOut (β k) (uBar₀ k) (uBar k) (α k) w
    (∃! p : (I → ℝ) × (I → ℝ), IsEquilibriumWithOptOut choiceProbFn Irate xBar θ p.1 p.2) ∧
      (∃! w : I → ℝ, IsMinOn obj univ w) ∧
      ∀ w x : I → ℝ, IsEquilibriumWithOptOut choiceProbFn Irate xBar θ w x ↔
        IsMinOn obj univ w ∧ ∀ i : I, x i = delayInv (xBar i) (θ i) (w i) := by
  have : ∀ k, IsProbabilityMeasure (mnlMeasure (Option I) (β k)) :=
    fun k ↦ isProbabilityMeasure_mnlMeasure (Option I) (hβ k)
  have hraw := theorem_2_equilibrium_withOptOut
    (fun k j ↦ integrable_mnlNoise (Option I) (hβ k) j)
    (fun k ↦ isTieFree_mnlNoise (Option I) (hβ k))
    uBar₀ uBar hα hI hθ
  have hcp : (fun k w j ↦ choiceProb (mnlNoise (Option I)) (mnlMeasure (Option I) (β k))
      (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) w) j) =
      fun k w j ↦ mnlChoiceProbWithOptOut (β k) (uBar₀ k) (uBar k) (α k) w j := by
    ext k w j
    exact choiceProb_mnlWithOptOut (hβ k) _ _ _ w j
  have hobj : objWithOptOut (fun _ ↦ mnlNoise (Option I)) (fun k ↦ mnlMeasure (Option I) (β k))
      uBar₀ uBar α Irate xBar θ = fun w : I → ℝ ↦
        (∑ i : I, delayPotential (xBar i) (θ i) (w i)) +
          ∑ k : K, (Irate k / α k) * mnlSurplusWithOptOut (β k) (uBar₀ k) (uBar k) (α k) w := by
    ext w
    rw [objWithOptOut_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [surplusFun_mnlWithOptOut (hβ k)]
  dsimp only
  rwa [hcp, hobj] at hraw

/-- **Theorem 3 specialized to Multinomial Logit (`Example 1`)**: without an opt-out option,
under `NonSaturation xBar Irate`, the MNL equilibrium system has a unique solution `(w*, x*)`. -/
theorem theorem_3_mnl_equilibrium {I K : Type*} [Fintype I] [Nonempty I] [Fintype K]
    {β : K → ℝ} (hβ : ∀ k, 0 < β k) (uBar : K → I → ℝ)
    {α Irate : K → ℝ} (hα : ∀ k, 0 < α k) (hI : ∀ k, 0 < Irate k)
    {xBar : I → WithTop ℝ≥0} (hns : NonSaturation xBar Irate)
    {θ : I → (ℝ → ℝ)} (hθ : ∀ i, IsDelayMap (xBar i) (θ i)) :
    let choiceProbFn := fun k w i ↦ mnlChoiceProbNoOptOut (β k) (uBar k) (α k) w i
    let obj := fun w : I → ℝ ↦
      (∑ i : I, delayPotential (xBar i) (θ i) (w i)) +
        ∑ k : K, (Irate k / α k) * mnlSurplusNoOptOut (β k) (uBar k) (α k) w
    (∃! p : (I → ℝ) × (I → ℝ), IsEquilibriumNoOptOut choiceProbFn Irate xBar θ p.1 p.2) ∧
      (∃! w : I → ℝ, IsMinOn obj univ w) ∧
      ∀ w x : I → ℝ, IsEquilibriumNoOptOut choiceProbFn Irate xBar θ w x ↔
        IsMinOn obj univ w ∧ ∀ i : I, x i = delayInv (xBar i) (θ i) (w i) := by
  have : ∀ k, IsProbabilityMeasure (mnlMeasure I (β k)) :=
    fun k ↦ isProbabilityMeasure_mnlMeasure I (hβ k)
  have hraw := theorem_3_equilibrium_noOptOut
    (fun k j ↦ integrable_mnlNoise I (hβ k) j)
    (fun k ↦ isTieFree_mnlNoise I (hβ k))
    uBar hα hI hns hθ
  have hcp : (fun k w i ↦ choiceProb (mnlNoise I) (mnlMeasure I (β k))
      (waitUtilityNoOptOut (uBar k) (α k) w) i) =
      fun k w i ↦ mnlChoiceProbNoOptOut (β k) (uBar k) (α k) w i := by
    ext k w i
    exact choiceProb_mnlNoOptOut (hβ k) _ _ w i
  have hobj : objNoOptOut (fun _ ↦ mnlNoise I) (fun k ↦ mnlMeasure I (β k))
      uBar α Irate xBar θ = fun w : I → ℝ ↦
        (∑ i : I, delayPotential (xBar i) (θ i) (w i)) +
          ∑ k : K, (Irate k / α k) * mnlSurplusNoOptOut (β k) (uBar k) (α k) w := by
    ext w
    rw [objNoOptOut_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [surplusFun_mnlNoOptOut (hβ k)]
  dsimp only
  rwa [hcp, hobj] at hraw

end MNL

/-! ### 2. Example 2 — `M/M/1` and `M/M/s` Queuing Delay Functions -/

section MM1Queue

/-- Expected queueing waiting time in an `M/M/1` queue with service rate `μ` and arrival rate `x`:
`w(x) = x / (μ * (μ - x))` (`Example 2`, line 243). -/
def mm1Wait (μ x : ℝ) : ℝ := x / (μ * (μ - x))

@[simp]
theorem mm1Wait_zero (μ : ℝ) : mm1Wait μ 0 = 0 := by
  simp [mm1Wait]

theorem mm1Wait_sub_mm1Wait {μ x₁ x₂ : ℝ} (hμ : μ ≠ 0) (hx₁ : μ - x₁ ≠ 0) (hx₂ : μ - x₂ ≠ 0) :
    mm1Wait μ x₂ - mm1Wait μ x₁ = (x₂ - x₁) / ((μ - x₂) * (μ - x₁)) := by
  unfold mm1Wait
  field_simp [hμ, hx₁, hx₂]
  ring

theorem mm1Wait_strictMonoOn {μ : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (mm1Wait μ) (Set.Ico 0 μ) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  rw [← sub_pos, mm1Wait_sub_mm1Wait hμ.ne' (sub_pos.mpr hx₁.2).ne' (sub_pos.mpr hx₂.2).ne']
  exact div_pos (sub_pos.mpr hlt) (mul_pos (sub_pos.mpr hx₂.2) (sub_pos.mpr hx₁.2))

theorem mm1Wait_continuousOn {μ : ℝ} (hμ : 0 < μ) :
    ContinuousOn (mm1Wait μ) (Set.Ico 0 μ) := by
  refine ContinuousOn.div continuousOn_id
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) fun x hx ↦ ?_
  exact mul_ne_zero hμ.ne' (sub_pos.mpr hx.2).ne'

theorem tendsto_mm1Wait_nhdsLT {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (mm1Wait μ) (𝓝[<] μ) atTop := by
  have hnum : Tendsto (fun x : ℝ ↦ x) (𝓝[<] μ) (𝓝 μ) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hden0 : Tendsto (fun x : ℝ ↦ μ * (μ - x)) (𝓝[<] μ) (𝓝 0) := by
    have hsub : Tendsto (fun x : ℝ ↦ μ - x) (𝓝[<] μ) (𝓝 0) := by
      simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun x : ℝ ↦ μ - x) (𝓝[<] μ) (𝓝 (μ - μ)))
    simpa using tendsto_const_nhds.mul hsub
  have hden_pos : ∀ᶠ x in 𝓝[<] μ, 0 < μ * (μ - x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos hμ (sub_pos.mpr hx)
  have hden_gt : Tendsto (fun x : ℝ ↦ μ * (μ - x)) (𝓝[<] μ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hden0, hden_pos⟩
  have hinv : Tendsto (fun x : ℝ ↦ (μ * (μ - x))⁻¹) (𝓝[<] μ) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_gt
  have hprod := Tendsto.pos_mul_atTop hμ hnum hinv
  refine hprod.congr fun x ↦ ?_
  simp only [mm1Wait, div_eq_mul_inv]

/-- For any positive service rate `μ > 0`, the `M/M/1` waiting-time function `mm1Wait μ` satisfies
`IsDelayMap (μ : WithTop ℝ≥0) (mm1Wait μ)`. -/
theorem isDelayMap_mm1 {μ : ℝ≥0} (hμ : 0 < μ) :
    IsDelayMap (μ : WithTop ℝ≥0) (mm1Wait μ) := by
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.mpr hμ
  rw [isDelayMap_coe_iff]
  exact ⟨hμ, mm1Wait_continuousOn hμ_pos, mm1Wait_strictMonoOn hμ_pos,
    tendsto_mm1Wait_nhdsLT hμ_pos⟩

/-- Scaling a delay map by a positive constant `c > 0` preserves `IsDelayMap` with the same
capacity `xBar`. -/
theorem isDelayMap_const_mul {c : ℝ} (hc : 0 < c) {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ}
    (hθ : IsDelayMap xBar θ) :
    IsDelayMap xBar (fun x ↦ c * θ x) := by
  cases xBar with
  | top =>
    rw [isDelayMap_top_iff] at hθ ⊢
    exact ⟨continuousOn_const.mul hθ.1,
      fun x hx y hy hxy ↦ mul_lt_mul_of_pos_left (hθ.2.1 hx hy hxy) hc,
      Tendsto.const_mul_atTop hc hθ.2.2⟩
  | coe b =>
    rw [isDelayMap_coe_iff] at hθ ⊢
    exact ⟨hθ.1, continuousOn_const.mul hθ.2.1,
      fun x hx y hy hxy ↦ mul_lt_mul_of_pos_left (hθ.2.2.1 hx hy hxy) hc,
      Tendsto.const_mul_atTop hc hθ.2.2.2⟩

/-- Scaling the input of a delay map by `1 / S` (`S > 0`) preserves `IsDelayMap` with scaled
capacity `S * xBar` (used when total level flow `x` is divided across `S` parallel servers). -/
theorem isDelayMap_div_const {S : ℝ≥0} (hS : 0 < S) {b : ℝ≥0} {θ : ℝ → ℝ}
    (hθ : IsDelayMap (b : WithTop ℝ≥0) θ) :
    IsDelayMap ((S * b : ℝ≥0) : WithTop ℝ≥0) (fun x ↦ θ (x / S)) := by
  have hS_pos : (0 : ℝ) < S := NNReal.coe_pos.mpr hS
  rw [isDelayMap_coe_iff] at hθ ⊢
  have hmap : MapsTo (fun x : ℝ ↦ x / S) (Set.Ico (0 : ℝ) (S * b)) (Set.Ico (0 : ℝ) b) := by
    intro x hx
    refine ⟨div_nonneg hx.1 hS_pos.le, ?_⟩
    rw [div_lt_iff₀ hS_pos]
    linarith [hx.2]
  refine ⟨mul_pos hS hθ.1, ?_, ?_, ?_⟩
  · rw [NNReal.coe_mul]
    exact hθ.2.1.comp (continuousOn_id.div_const (S : ℝ)) hmap
  · intro x hx y hy hxy
    rw [NNReal.coe_mul] at hx hy
    exact hθ.2.2.1 (hmap hx) (hmap hy) (div_lt_div_of_pos_right hxy hS_pos)
  · have hdiv_tendsto : Tendsto (fun x : ℝ ↦ x / (S : ℝ))
        (𝓝[<] ((S : ℝ) * (b : ℝ))) (𝓝[<] (b : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h1 := (tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto (fun x : ℝ ↦ x) (𝓝[<] ((S : ℝ) * (b : ℝ))) (𝓝 ((S : ℝ) * (b : ℝ)))).div_const
          (S : ℝ)
        rwa [mul_div_cancel_left₀ _ hS_pos.ne'] at h1
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hlt : x < (S : ℝ) * (b : ℝ) := hx
        change x / (S : ℝ) < (b : ℝ)
        rw [div_lt_iff₀ hS_pos]
        linarith
    rw [NNReal.coe_mul]
    exact hθ.2.2.2.comp hdiv_tendsto

/-- Closed-form inverse `M/M/1` delay function on `[0, ∞)`:
`θ⁻¹(w) = μ² w / (1 + μ w)`. -/
def mm1WaitInv (μ w : ℝ) : ℝ := μ ^ 2 * w / (1 + μ * w)

/-- For `μ > 0` and `w ≥ 0`, `delayInv (μ : WithTop ℝ≥0) (mm1Wait μ) w = μ² w / (1 + μ w)`. -/
theorem delayInv_mm1_eq {μ : ℝ≥0} (hμ : 0 < μ) {w : ℝ} (hw : 0 ≤ w) :
    delayInv (μ : WithTop ℝ≥0) (mm1Wait μ) w = mm1WaitInv μ w := by
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.mpr hμ
  have hden_pos : 0 < 1 + (μ : ℝ) * w := by positivity
  have hinv_mem : mm1WaitInv μ w ∈ capInterval (μ : WithTop ℝ≥0) := by
    rw [capInterval_coe, Set.mem_Ico]
    refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) hw) hden_pos.le, ?_⟩
    unfold mm1WaitInv
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have happly : mm1Wait μ (mm1WaitInv μ w) = w := by
    unfold mm1Wait mm1WaitInv
    have hsub : (μ : ℝ) - (μ : ℝ) ^ 2 * w / (1 + (μ : ℝ) * w) =
        (μ : ℝ) / (1 + (μ : ℝ) * w) := by
      field_simp [hden_pos.ne']
      ring
    rw [hsub]
    field_simp [hμ_pos.ne', hden_pos.ne']
  calc delayInv (μ : WithTop ℝ≥0) (mm1Wait μ) w
      = delayInv (μ : WithTop ℝ≥0) (mm1Wait μ) (mm1Wait μ (mm1WaitInv μ w)) := by rw [happly]
    _ = mm1WaitInv μ w := delayInv_apply (isDelayMap_mm1 hμ) hinv_mem

end MM1Queue

/-! ### 3. Example 2 — `M/M/s` Erlang-C Queuing Delay Function -/

section MMSQueue

/-- Truncated exponential sum `A_s(z) = ∑_{k=0}^{s-1} z^k / k!` in the Erlang-C denominator. -/
def erlangCPrefixSum (s : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range s, z ^ k / (Nat.factorial k : ℝ)

/-- Erlang-C delay ratio `Q_s(z)` for an `M/M/s` queue at offered load `z = x / μ ∈ [0, s)`
(`Example 2`, line 246):
`Q_s(z) = (∑_{k=0}^{s-1} z^k / k! + (z^s / s!) * (s / (s - z)))⁻¹ * (z^s / s!) * (s / (s - z)^2)`.
-/
def erlangCWaitRatio (s : ℕ) (z : ℝ) : ℝ :=
  (erlangCPrefixSum s z + (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z)))⁻¹ *
    (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z) ^ 2)

/-- Expected queueing waiting time `w(x) = (1 / μ) Q_s(x / μ)` in an `M/M/s` queue (`s ≥ 1`,
service rate `μ > 0`, saturation capacity `s * μ`). -/
def mmsWait (s : ℕ) (μ x : ℝ) : ℝ :=
  (1 / μ) * erlangCWaitRatio s (x / μ)

@[simp]
theorem erlangCWaitRatio_zero {s : ℕ} (hs : 1 ≤ s) :
    erlangCWaitRatio s 0 = 0 := by
  have hs0 : s ≠ 0 := Nat.one_le_iff_ne_zero.mp hs
  simp [erlangCWaitRatio, zero_pow hs0]

theorem erlangCPrefixSum_pos {s : ℕ} (hs : 1 ≤ s) {z : ℝ} (hz : 0 ≤ z) :
    0 < erlangCPrefixSum s z := by
  unfold erlangCPrefixSum
  have h0_mem : 0 ∈ Finset.range s := Finset.mem_range.mpr hs
  calc (0 : ℝ) < 1 := zero_lt_one
    _ = z ^ 0 / (Nat.factorial 0 : ℝ) := by simp
    _ ≤ ∑ k ∈ Finset.range s, z ^ k / (Nat.factorial k : ℝ) :=
      Finset.single_le_sum (fun k _ ↦ div_nonneg (pow_nonneg hz k) (Nat.cast_nonneg _)) h0_mem

theorem erlangCWaitRatio_pos {s : ℕ} (hs : 1 ≤ s) {z : ℝ} (hz0 : 0 < z) (hzs : z < s) :
    0 < erlangCWaitRatio s z := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsz_pos : 0 < (s : ℝ) - z := sub_pos.mpr hzs
  have hfac_pos : (0 : ℝ) < Nat.factorial s := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have hpref_pos : 0 < erlangCPrefixSum s z := erlangCPrefixSum_pos hs hz0.le
  have hB_pos : 0 < (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z)) :=
    mul_pos (div_pos (pow_pos hz0 s) hfac_pos) (div_pos hs_pos hsz_pos)
  unfold erlangCWaitRatio
  exact mul_pos (mul_pos (inv_pos.mpr (add_pos hpref_pos hB_pos))
    (div_pos (pow_pos hz0 s) hfac_pos)) (div_pos hs_pos (sq_pos_of_pos hsz_pos))

theorem erlangCWaitRatio_eq_frac {s : ℕ} (hs : 1 ≤ s) {z : ℝ} (hz0 : 0 < z) (hzs : z < s) :
    erlangCWaitRatio s z =
      (1 / (((s : ℝ) - z) / (s : ℝ) *
        ∑ k ∈ Finset.range s,
          ((Nat.factorial s : ℝ) / (Nat.factorial k : ℝ)) * z⁻¹ ^ (s - k) + 1)) *
      (1 / ((s : ℝ) - z)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsz_pos : 0 < (s : ℝ) - z := sub_pos.mpr hzs
  have hfac_pos : (0 : ℝ) < Nat.factorial s := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have hpref_pos : 0 < erlangCPrefixSum s z := erlangCPrefixSum_pos hs hz0.le
  let B : ℝ := (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z))
  have hB_pos : 0 < B := mul_pos (div_pos (pow_pos hz0 s) hfac_pos) (div_pos hs_pos hsz_pos)
  have hratio_eq : erlangCPrefixSum s z / B =
      ((s : ℝ) - z) / (s : ℝ) *
        ∑ k ∈ Finset.range s,
          ((Nat.factorial s : ℝ) / (Nat.factorial k : ℝ)) * z⁻¹ ^ (s - k) := by
    rw [Finset.mul_sum]
    unfold erlangCPrefixSum
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < s := Finset.mem_range.mp hk
    have hk_fac : (Nat.factorial k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
    have hpow : z ^ k / z ^ s = z⁻¹ ^ (s - k) := by
      have hsub : z ^ s = z ^ k * z ^ (s - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hk_lt.le]
      rw [hsub, inv_pow]
      field_simp [hz0.ne']
    dsimp only [B]
    calc (z ^ k / (Nat.factorial k : ℝ)) /
          ((z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z)))
        = (((s : ℝ) - z) / (s : ℝ)) *
            (((Nat.factorial s : ℝ) / (Nat.factorial k : ℝ)) * (z ^ k / z ^ s)) := by
          field_simp [hs_pos.ne', hsz_pos.ne', hfac_pos.ne', hk_fac, hz0.ne']
      _ = ((s : ℝ) - z) / (s : ℝ) *
            (((Nat.factorial s : ℝ) / (Nat.factorial k : ℝ)) * z⁻¹ ^ (s - k)) := by
          rw [hpow]
  have hB_factor : (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z) ^ 2) =
      B * (1 / ((s : ℝ) - z)) := by
    dsimp only [B]
    field_simp [hsz_pos.ne', hfac_pos.ne']
  rw [← hratio_eq]
  unfold erlangCWaitRatio
  calc (erlangCPrefixSum s z +
          (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z)))⁻¹ *
        (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z) ^ 2)
      = (erlangCPrefixSum s z + B)⁻¹ *
          ((z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z) ^ 2)) := by
        dsimp only [B]; ring
    _ = (erlangCPrefixSum s z + B)⁻¹ * (B * (1 / ((s : ℝ) - z))) := by
        rw [hB_factor]
    _ = (1 / (erlangCPrefixSum s z / B + 1)) * (1 / ((s : ℝ) - z)) := by
        field_simp [hB_pos.ne', hsz_pos.ne', (add_pos hpref_pos hB_pos).ne']

theorem erlangCWaitRatio_strictMonoOn {s : ℕ} (hs : 1 ≤ s) :
    StrictMonoOn (erlangCWaitRatio s) (Set.Ico 0 (s : ℝ)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  rcases eq_or_lt_of_le hz₁.1 with rfl | hz₁_pos
  · rw [erlangCWaitRatio_zero hs]
    exact erlangCWaitRatio_pos hs hlt hz₂.2
  · have hz₂_pos : 0 < z₂ := lt_trans hz₁_pos hlt
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hsz₁ : 0 < (s : ℝ) - z₁ := sub_pos.mpr hz₁.2
    have hsz₂ : 0 < (s : ℝ) - z₂ := sub_pos.mpr hz₂.2
    rw [erlangCWaitRatio_eq_frac hs hz₁_pos hz₁.2, erlangCWaitRatio_eq_frac hs hz₂_pos hz₂.2]
    let g : ℝ → ℝ := fun z ↦
      ((s : ℝ) - z) / (s : ℝ) *
        ∑ k ∈ Finset.range s,
          ((Nat.factorial s : ℝ) / (Nat.factorial k : ℝ)) * z⁻¹ ^ (s - k)
    have hg_pos : ∀ z : ℝ, 0 < z → z < s → 0 < g z := by
      intro z hz0 hzs
      refine mul_pos (div_pos (sub_pos.mpr hzs) hs_pos) ?_
      refine Finset.sum_pos (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr hs⟩
      exact mul_pos
        (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos s)) (Nat.cast_pos.mpr (Nat.factorial_pos k)))
        (pow_pos (inv_pos.mpr hz0) _)
    have hg_lt : g z₂ < g z₁ := by
      dsimp only [g]
      refine mul_lt_mul'' ?_ ?_ (div_nonneg hsz₂.le hs_pos.le) ?_
      · exact div_lt_div_of_pos_right (by linarith) hs_pos
      · refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr hs, ?_⟩
        · have hcoeff_pos : 0 < (Nat.factorial s : ℝ) / (Nat.factorial k : ℝ) :=
            div_pos (Nat.cast_pos.mpr (Nat.factorial_pos s))
              (Nat.cast_pos.mpr (Nat.factorial_pos k))
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (inv_nonneg.mpr hz₂_pos.le)
              (inv_anti₀ hz₁_pos hlt.le) (s - k)) hcoeff_pos.le
        · have hcoeff0 : 0 < (Nat.factorial s : ℝ) / (Nat.factorial 0 : ℝ) :=
            div_pos (Nat.cast_pos.mpr (Nat.factorial_pos s))
              (Nat.cast_pos.mpr (Nat.factorial_pos 0))
          exact mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ ((inv_lt_inv₀ hz₂_pos hz₁_pos).mpr hlt) (inv_nonneg.mpr hz₂_pos.le)
              (Nat.sub_ne_zero_of_lt hs)) hcoeff0
      · exact Finset.sum_nonneg fun k _ ↦ mul_nonneg
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (pow_nonneg (inv_nonneg.mpr hz₂_pos.le) _)
    have h1_lt : 1 / (g z₁ + 1) < 1 / (g z₂ + 1) :=
      one_div_lt_one_div_of_lt (add_pos (hg_pos z₂ hz₂_pos hz₂.2) zero_lt_one) (by linarith)
    have h2_lt : 1 / ((s : ℝ) - z₁) < 1 / ((s : ℝ) - z₂) :=
      one_div_lt_one_div_of_lt hsz₂ (by linarith)
    exact mul_lt_mul'' h1_lt h2_lt
      (one_div_nonneg.mpr (add_pos (hg_pos z₁ hz₁_pos hz₁.2) zero_lt_one).le)
      (one_div_nonneg.mpr hsz₁.le)

theorem erlangCWaitRatio_continuousOn {s : ℕ} (hs : 1 ≤ s) :
    ContinuousOn (erlangCWaitRatio s) (Set.Ico 0 (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hfac_pos : (0 : ℝ) < Nat.factorial s := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have hpref_cont : Continuous (erlangCPrefixSum s) := by
    unfold erlangCPrefixSum
    fun_prop
  have hB_cont : ContinuousOn
      (fun z : ℝ ↦ (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z)))
      (Set.Ico 0 (s : ℝ)) := by
    refine (Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun z hz ↦
        (sub_pos.mpr hz.2).ne')
  have hden_ne : ∀ z ∈ Set.Ico (0 : ℝ) s,
      erlangCPrefixSum s z + (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z)) ≠ 0 := by
    intro z hz
    have hpref := erlangCPrefixSum_pos hs hz.1
    have hB : 0 ≤ (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z)) :=
      mul_nonneg (div_nonneg (pow_nonneg hz.1 s) hfac_pos.le)
        (div_nonneg hs_pos.le (sub_pos.mpr hz.2).le)
    linarith
  unfold erlangCWaitRatio
  refine ((hpref_cont.continuousOn.add hB_cont).inv₀ hden_ne).mul
    (Continuous.continuousOn (by fun_prop)) |>.mul
    (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) fun z hz ↦
      pow_ne_zero 2 (sub_pos.mpr hz.2).ne')

theorem tendsto_erlangCWaitRatio_nhdsLT {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (erlangCWaitRatio s) (𝓝[<] (s : ℝ)) atTop := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hfac_pos : (0 : ℝ) < Nat.factorial s := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have hpref_cont : Continuous (erlangCPrefixSum s) := by
    unfold erlangCPrefixSum
    fun_prop
  have hpref_lim : Tendsto (erlangCPrefixSum s) (𝓝[<] (s : ℝ)) (𝓝 (erlangCPrefixSum s s)) :=
    (hpref_cont.tendsto (s : ℝ)).mono_left nhdsWithin_le_nhds
  have hsz_lim : Tendsto (fun z : ℝ ↦ (s : ℝ) - z) (𝓝[<] (s : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun z : ℝ ↦ (s : ℝ) - z) (𝓝[<] (s : ℝ)) (𝓝 ((s : ℝ) - (s : ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact sub_pos.mpr hz
  have hinv_sz : Tendsto (fun z : ℝ ↦ ((s : ℝ) - z)⁻¹) (𝓝[<] (s : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsz_lim
  have hB_lim : Tendsto
      (fun z : ℝ ↦ (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z)))
      (𝓝[<] (s : ℝ)) atTop := by
    have hconst_pos : 0 < ((s : ℝ) ^ s / (Nat.factorial s : ℝ)) * (s : ℝ) :=
      mul_pos (div_pos (pow_pos hs_pos s) hfac_pos) hs_pos
    have hfront : Tendsto (fun z : ℝ ↦ (z ^ s / (Nat.factorial s : ℝ)) * (s : ℝ))
        (𝓝[<] (s : ℝ)) (𝓝 (((s : ℝ) ^ s / (Nat.factorial s : ℝ)) * (s : ℝ))) :=
      (((tendsto_id.pow s).div_const _).mul_const _).mono_left nhdsWithin_le_nhds
    have hprod := Tendsto.pos_mul_atTop hconst_pos hfront hinv_sz
    refine hprod.congr fun z ↦ ?_
    ring
  have hden_lim : Tendsto
      (fun z : ℝ ↦ erlangCPrefixSum s z +
        (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z)))
      (𝓝[<] (s : ℝ)) atTop :=
    Tendsto.atTop_add hB_lim hpref_lim |>.congr fun z ↦ add_comm _ _
  have hratio_lim : Tendsto
      (fun z : ℝ ↦ (erlangCPrefixSum s z +
        (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z)))⁻¹ *
        (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z)))
      (𝓝[<] (s : ℝ)) (𝓝 1) := by
    have h1 : Tendsto
        (fun z : ℝ ↦ 1 - erlangCPrefixSum s z *
          (erlangCPrefixSum s z +
            (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z)))⁻¹)
        (𝓝[<] (s : ℝ)) (𝓝 1) := by
      have hmul : Tendsto
          (fun z : ℝ ↦ erlangCPrefixSum s z *
            (erlangCPrefixSum s z +
              (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z)))⁻¹)
          (𝓝[<] (s : ℝ)) (𝓝 0) := by
        simpa [div_eq_mul_inv] using hpref_lim.mul (tendsto_inv_atTop_zero.comp hden_lim)
      simpa using tendsto_const_nhds.sub hmul
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hden_lim.eventually_gt_atTop 0] with z _ hden_pos
    let A : ℝ := erlangCPrefixSum s z
    let Bz : ℝ := (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z))
    have hden_ne : A + Bz ≠ 0 := hden_pos.ne'
    calc 1 - A * (A + Bz)⁻¹
        = (A + Bz)⁻¹ * Bz := by
          field_simp [hden_ne]
          ring
      _ = (A + Bz)⁻¹ * (z ^ s / (Nat.factorial s : ℝ)) * ((s : ℝ) / ((s : ℝ) - z)) := by
          dsimp only [Bz]; ring
  have htot := Tendsto.pos_mul_atTop zero_lt_one hratio_lim hinv_sz
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hsz_ne : (s : ℝ) - z ≠ 0 := (sub_pos.mpr hz).ne'
  unfold erlangCWaitRatio
  field_simp [hsz_ne]

/-- For `s ≥ 1` and `μ > 0`, the `M/M/s` Erlang-C waiting-time function
`mmsWait s μ x = (1 / μ) Q_s(x / μ)` satisfies
`IsDelayMap (((s : ℝ≥0) * μ : ℝ≥0) : WithTop ℝ≥0) (mmsWait s μ)`. -/
theorem isDelayMap_mms {s : ℕ} (hs : 1 ≤ s) {μ : ℝ≥0} (hμ : 0 < μ) :
    IsDelayMap (((s : ℝ≥0) * μ : ℝ≥0) : WithTop ℝ≥0) (mmsWait s μ) := by
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.mpr hμ
  have hs_pos : (0 : ℝ≥0) < (s : ℝ≥0) := Nat.cast_pos.mpr hs
  have hQ : IsDelayMap ((s : ℝ≥0) : WithTop ℝ≥0) (erlangCWaitRatio s) := by
    rw [isDelayMap_coe_iff]
    exact ⟨hs_pos, erlangCWaitRatio_continuousOn hs, erlangCWaitRatio_strictMonoOn hs,
      tendsto_erlangCWaitRatio_nhdsLT hs⟩
  have hdiv := isDelayMap_div_const hμ hQ
  have hscaled := isDelayMap_const_mul (one_div_pos.mpr hμ_pos) hdiv
  have hcap : μ * (s : ℝ≥0) = (s : ℝ≥0) * μ := mul_comm _ _
  rwa [hcap] at hscaled

end MMSQueue

/-! ### 4. Exact Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Closed-form MNL + M/M/1 equilibrium witness**: for a single facility (`I = Unit`, `K = Unit`)
with service rate `μ = 2`, arrival rate `I = 2`, Gumbel precision `β = 1`, waiting-time
sensitivity `α = 1`, opt-out utility `uBar₀ = 0`, and facility zero-wait utility `uBar = 1 / 2`,
the unique equilibrium is `(w*, x*) = (1 / 2, 1)` with choice probabilities
`π(opt-out) = π(facility) = 1 / 2`. -/
theorem fin1_mnl_mm1_equilibrium_witness :
    let choiceProbFn : Unit → (Unit → ℝ) → Option Unit → ℝ :=
      fun _ w j ↦ mnlChoiceProbWithOptOut 1 0 (fun _ ↦ 1 / 2) 1 w j
    let xBar : Unit → WithTop ℝ≥0 := fun _ ↦ ((2 : ℝ≥0) : WithTop ℝ≥0)
    let θ : Unit → (ℝ → ℝ) := fun _ ↦ mm1Wait 2
    IsEquilibriumWithOptOut choiceProbFn (fun _ ↦ 2) xBar θ (fun _ ↦ 1 / 2) (fun _ ↦ 1) := by
  intro choiceProbFn xBar θ
  have hprob : choiceProbFn () (fun _ ↦ 1 / 2) (some ()) = 1 / 2 := by
    dsimp only [choiceProbFn]
    rw [mnlChoiceProbWithOptOut_some_eq_div]
    norm_num
  rw [isEquilibriumWithOptOut_def]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hprob]
    norm_num
  · rw [capInterval_coe, Set.mem_Ico]
    norm_num
  · simp only [θ, mm1Wait]
    norm_num

/-- **Boundary zero-flow equilibrium witness (`Remark 1`, lines 190–196)**: when random shocks are
bounded (i.i.d. uniform on `(-1, 1]`) and opt-out utility dominates (`uBar₀ = 5`, `uBar = 0`,
`α = 1`, `θ = mm1Wait 2`), the unique equilibrium realizes the lower boundary `x* = 0` and
`w* = θ(0) = 0`. -/
theorem remark_zero_flow_boundary_witness :
    let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
    let P : Measure (Option Unit → ℝ) := Measure.pi fun _ ↦ ν
    let ε : Option Unit → (Option Unit → ℝ) → ℝ := fun j ω ↦ ω j
    let choiceProbFn : Unit → (Unit → ℝ) → Option Unit → ℝ :=
      fun _ w j ↦ choiceProb ε P (waitUtilityWithOptOut 5 (fun _ ↦ 0) 1 w) j
    let xBar : Unit → WithTop ℝ≥0 := fun _ ↦ ((2 : ℝ≥0) : WithTop ℝ≥0)
    let θ : Unit → (ℝ → ℝ) := fun _ ↦ mm1Wait 2
    IsEquilibriumWithOptOut choiceProbFn (fun _ ↦ 1) xBar θ (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro ν P ε choiceProbFn xBar θ
  have hν_prob : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hP_prob : IsProbabilityMeasure P := by
    dsimp only [P]; infer_instance
  have hmp : ∀ j : Option Unit, MeasurePreserving (ε j) P ν := fun j ↦
    measurePreserving_eval (fun _ : Option Unit ↦ ν) j
  have hbound : ∀ᵐ ω ∂P, ∀ j : Option Unit, |ε j ω| ≤ 1 := by
    rw [ae_all_iff]
    intro j
    exact (hmp j).quasiMeasurePreserving.ae (by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with y hy
      exact abs_le.2 ⟨by linarith [hy.1], hy.2⟩)
  have hprob0 : choiceProbFn () (fun _ ↦ 0) (some ()) = 0 :=
    remark_zero_choiceProb_waitWithOptOut
      (I := Unit) (ε := ε) (P := P) (uBar₀ := 5) (uBar := fun _ ↦ 0) (α := 1)
      (w := fun _ ↦ 0) (M := (1 : ℝ)) hbound (i := ()) (Or.inl (by norm_num))
  rw [isEquilibriumWithOptOut_def]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp [hprob0]
  · rw [capInterval_coe, Set.mem_Ico]
    norm_num
  · simp [θ]

/-- **No-opt-out (`Theorem 3`) symmetric equilibrium witness**: for two symmetric `M/M/1`
facilities (`I = Fin 2`, `μ = 2`, total capacity `4 > 2 = Irate`), `NonSaturation` holds and the
unique equilibrium is `(w*, x*) = (1/2, 1)` on both facilities. -/
theorem fin2_noOptOut_symmetric_equilibrium_witness :
    let choiceProbFn : Unit → (Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun _ w i ↦ mnlChoiceProbNoOptOut 1 (fun _ ↦ 0) 1 w i
    let xBar : Fin 2 → WithTop ℝ≥0 := fun _ ↦ ((2 : ℝ≥0) : WithTop ℝ≥0)
    let θ : Fin 2 → (ℝ → ℝ) := fun _ ↦ mm1Wait 2
    NonSaturation xBar (fun _ : Unit ↦ 2) ∧
      IsEquilibriumNoOptOut choiceProbFn (fun _ ↦ 2) xBar θ (fun _ ↦ 1 / 2) (fun _ ↦ 1) := by
  intro choiceProbFn xBar θ
  have hns : NonSaturation xBar (fun _ : Unit ↦ 2) := by
    rw [nonSaturation_def]
    simp only [xBar, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Fin.sum_univ_two, NNReal.coe_ofNat]
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    norm_num
  rw [isEquilibriumNoOptOut_def]
  refine ⟨hns, ⟨fun (i : Fin 2) ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
  · have hprob : choiceProbFn () (fun _ ↦ 1 / 2) i = 1 / 2 := by
      dsimp only [choiceProbFn, mnlChoiceProbNoOptOut]
      rw [Finset.softmax_apply, Fin.sum_univ_two]
      fin_cases i <;>
        · norm_num
          field_simp [Real.exp_ne_zero _]
          ring
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hprob]
    norm_num
  · rw [capInterval_coe, Set.mem_Ico]
    norm_num
  · simp only [θ, mm1Wait]
    norm_num

end Witnesses

end Papers.arxiv_2306_16256
