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

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2310_17223.ProblemFormulation

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Universal Asymptotic Lower Bound on Detection Delay

This module formalizes Section 3 (`sec:ULB`) of *Quickest Change Detection with Controlled
Sensing*: the per-step log-likelihood ratio `llrStep` (`Λ_{m, A}^θ`, `eq:Lambda`), cumulative
log-likelihood ratios `llrPartialSum` (`∑_{m=ν}^{ν+t} Λ_{m, A}^θ`), the shifted filtration
`shiftFiltration`, the centered `L²` martingale `centeredLLRSum` (`Y_{ν:k, A}^θ`), uniform-in-
`(A, ν)` conditional Doob `L²` tail bounds, and Theorem 1 (`th:LB`: `th_LB_proc` and `th_LB`)
showing that for every `ε > 0`, there exists `γ₀ > 1` independent of `(A, T)` such that every
admissible procedure `(A, T) ∈ 𝒞_γ` (`γ ≥ γ₀`) satisfies
`(1 - ε) * (log γ / I^θ) ≤ 𝒥_θ(A, T)`.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2310.17223».llrStep`: single-step log-likelihood ratio `Λ_{m, A}^θ` (`Lambda`).
* `Papers.«arxiv-2310.17223».llrPartialSum`: post-change cumulative log-likelihood ratio sum
  `∑_{m=ν}^{ν+t} Λ_{m, A}^θ`.
* `Papers.«arxiv-2310.17223».shiftFiltration`, `Papers.«arxiv-2310.17223».centeredLLRSum`:
  post-change shifted filtration `ℱ_{ν-1+k}` and centered martingale
  `∑_{m=ν}^{ν+k-1} (Λ_{m, A}^θ - I_{A_m}^θ)`.
* `Papers.«arxiv-2310.17223».condTail_llrPartialSum_le`,
  `Papers.«arxiv-2310.17223».tendsto_iSup_condTail_llrPartialSum`: uniform-in-`(A, ν)`
  conditional Doob maximal tail bound `≤ V / ((I^θ δ)^2 n)`.
* `Papers.«arxiv-2310.17223».th_LB_proc`, `Papers.«arxiv-2310.17223».th_LB`: Theorem 1 (`th:LB`)
  universal minimax lower bound with threshold `γ₀` independent of `(A, T)`.
-/

open Filter Function MeasureTheory PaperLib.MeasureTheory PaperLib.ProbabilityTheory Preorder
  ProbabilityTheory Set
open scoped ENNReal NNReal Topology

universe u v w

public section

namespace Papers.arxiv_2310_17223

/-! ### Helper measurability lemmas without ambient `MeasurableSpace` shadowing -/

section MeasurabilityHelpers

private lemma measurable_uncurry_of_discrete {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Countable α] [DiscreteMeasurableSpace α]
    {g : α → β → γ} (hg : ∀ a, Measurable (g a)) :
    Measurable (fun q : α × β ↦ g q.1 q.2) := by
  intro s hs
  have heq : (fun q : α × β ↦ g q.1 q.2) ⁻¹' s = ⋃ a : α, {a} ×ˢ (g a ⁻¹' s) := by
    ext ⟨a, x⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.of_discrete.prod (hg a hs)

private lemma measurable_comp_discrete_pair {Ω α β γ : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Countable α] [DiscreteMeasurableSpace α]
    {g : α → β → γ} (hg : ∀ a, Measurable (g a))
    {f₁ : Ω → α} {f₂ : Ω → β}
    (hf₁ : Measurable[mΩ] f₁) (hf₂ : Measurable[mΩ] f₂) :
    Measurable[mΩ] (fun ω ↦ g (f₁ ω) (f₂ ω)) := by
  let _ : MeasurableSpace Ω := mΩ
  exact (measurable_uncurry_of_discrete hg).comp (hf₁.prodMk hf₂)

private lemma measurable_finset_sum_wrt {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable[mΩ] (f i)) :
    Measurable[mΩ] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  let _ : MeasurableSpace Ω := mΩ
  exact Finset.measurable_sum s hf

private lemma measurableSet_le_const_wrt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (c : ℝ) {f : Ω → ℝ} (hf : Measurable[mΩ] f) :
    MeasurableSet[mΩ] {ω | f ω ≤ c} := by
  let _ : MeasurableSpace Ω := mΩ
  exact hf measurableSet_Iic

private lemma measurableSet_iUnion_range_lt {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℝ} (hZ : ∀ t, Measurable (Z t)) (c : ℝ) (n : ℕ) :
    MeasurableSet {ω : Ω | ∃ t < n, c < Z t ω} := by
  have heq : {ω : Ω | ∃ t < n, c < Z t ω} = ⋃ t ∈ Finset.range n, {ω | c < Z t ω} := by
    ext ω
    simp
  rw [heq]
  exact Finset.measurableSet_biUnion (Finset.range n) fun t _ ↦ (hZ t) measurableSet_Ioi

end MeasurabilityHelpers

/-! ### Step log-likelihood ratio `llrStep` and partial sums `llrPartialSum` -/

section LogLikelihoodRatio

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

/-- Single-step log-likelihood ratio `Λ_{m, A}^θ := log (f_{A_m}^θ(X_m) / f_{A_m}^{θ₀}(X_m))`
(`Lambda`, `paper.tex:336`). -/
noncomputable def llrStep [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸)
    (m : ℕ) (ω : PathSpace 𝓧) : ℝ :=
  Real.log (M.fPost θ (A.act m ω) (obs m ω) / M.fPre (A.act m ω) (obs m ω))

/-- Definitional formula for `llrStep`. -/
theorem llrStep_def [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸) (m : ℕ) :
    llrStep M θ A m = fun ω ↦
      Real.log (M.fPost θ (A.act m ω) (obs m ω) / M.fPre (A.act m ω) (obs m ω)) := by rfl

/-- Pointwise evaluation of `llrStep`. -/
@[simp]
theorem llrStep_apply [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸) (m : ℕ) (ω : PathSpace 𝓧) :
    llrStep M θ A m ω =
      Real.log (M.fPost θ (A.act m ω) (obs m ω) / M.fPre (A.act m ω) (obs m ω)) := by rfl

/-- For `1 ≤ m`, `llrStep M θ A m` is measurable with respect to `obsFiltration 𝓧 m`. -/
theorem measurable_llrStep_obsFiltration [Countable 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸) {m : ℕ} (hm : 1 ≤ m) :
    Measurable[obsFiltration 𝓧 m] (llrStep M θ A m) := by
  rw [llrStep_def]
  refine measurable_comp_discrete_pair
    (fun a ↦ ((M.measurable_fPost θ a).div (M.measurable_fPre a)).log)
    (A.measurable_act_of_le hm le_rfl) (measurable_obs_of_le le_rfl hm)

/-- Under `AssumpA1 M`, `llrStep M θ A m` belongs to `L²(Ppost M ν θ A)` for every `1 ≤ ν ≤ m`.
-/
theorem memLp_llrStep_Ppost [Nonempty 𝓧] [Finite 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    {M : DensityModel lam 𝔸 Θ} (hA1 : AssumpA1 M) (θ : Θ) (A : ControlPolicy 𝓧 𝔸)
    {ν m : ℕ} (hν : 1 ≤ ν) (hm : ν ≤ m) :
    MemLp (llrStep M θ A m) 2 (Ppost M ν θ A) := by
  rw [assumpA1_iff] at hA1
  obtain ⟨V, hV⟩ := hA1
  have hm1 : 1 ≤ m := hν.trans hm
  have hm_amb : Measurable (llrStep M θ A m) :=
    (measurable_llrStep_obsFiltration M θ A hm1).mono ((obsFiltration 𝓧).le m) le_rfl
  refine (memLp_two_iff_integrable_sq hm_amb.aestronglyMeasurable).mpr ?_
  have hk_eq : m - 1 + 1 = m := by omega
  let φ : 𝔸 → 𝓧 → ℝ := fun a x ↦ Real.log (M.fPost θ a x / M.fPre a x) ^ 2
  have hφ_meas : ∀ a, Measurable (φ a) := fun a ↦
    (((M.measurable_fPost θ a).div (M.measurable_fPre a)).log).pow_const 2
  have hφ_int : ∀ a, Integrable (φ a) (M.postStepLaw ν θ (m - 1 + 1) a) := fun a ↦ by
    have hnot : ¬ (m - 1 + 1 < ν) := by omega
    rw [DensityModel.postStepLaw_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    exact (hV θ a).1
  have hint := integrable_step_trajMeasure (M.postStepLaw ν θ) A (m - 1) φ hφ_meas hφ_int
  rw [← Ppost_def] at hint
  have hfun : (fun ω ↦ llrStep M θ A m ω ^ 2) =
      fun ω ↦ φ (A.act (m - 1 + 1) ω) (obs (m - 1 + 1) ω) := by
    ext ω
    simp [φ, hk_eq]
  rwa [hfun]

/-- Under `AssumpA1 M`, `llrStep M θ A m` is `Ppost M ν θ A`-integrable for every `1 ≤ ν ≤ m`. -/
theorem integrable_llrStep_Ppost [Nonempty 𝓧] [Finite 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    {M : DensityModel lam 𝔸 Θ} (hA1 : AssumpA1 M) (θ : Θ) (A : ControlPolicy 𝓧 𝔸)
    {ν m : ℕ} (hν : 1 ≤ ν) (hm : ν ≤ m) :
    Integrable (llrStep M θ A m) (Ppost M ν θ A) :=
  (memLp_llrStep_Ppost hA1 θ A hν hm).integrable one_le_two

/-- Cumulative post-change log-likelihood ratio sum `∑_{m=ν}^{ν+t} Λ_{m, A}^θ`
(`paper.tex:340`). -/
noncomputable def llrPartialSum [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸)
    (ν t : ℕ) (ω : PathSpace 𝓧) : ℝ :=
  ∑ m ∈ Finset.Icc ν (ν + t), llrStep M θ A m ω

/-- Definitional formula for `llrPartialSum`. -/
theorem llrPartialSum_def [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸) (ν t : ℕ) :
    llrPartialSum M θ A ν t = fun ω ↦ ∑ m ∈ Finset.Icc ν (ν + t), llrStep M θ A m ω := by rfl

/-- Pointwise evaluation of `llrPartialSum`. -/
@[simp]
theorem llrPartialSum_apply [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸)
    (ν t : ℕ) (ω : PathSpace 𝓧) :
    llrPartialSum M θ A ν t ω = ∑ m ∈ Finset.Icc ν (ν + t), llrStep M θ A m ω := by rfl

/-- For `1 ≤ ν`, `llrPartialSum M θ A ν t` is measurable with respect to
`obsFiltration 𝓧 (ν + t)`. -/
theorem measurable_llrPartialSum [Countable 𝔸] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    [Nonempty 𝔸] (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸)
    {ν : ℕ} (hν : 1 ≤ ν) (t : ℕ) :
    Measurable[obsFiltration 𝓧 (ν + t)] (llrPartialSum M θ A ν t) := by
  rw [llrPartialSum_def]
  refine measurable_finset_sum_wrt (Finset.Icc ν (ν + t)) fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  exact (measurable_llrStep_obsFiltration M θ A (hν.trans hm.1)).mono
    ((obsFiltration 𝓧).mono hm.2) le_rfl

/-- Post-change Radon–Nikodym likelihood-ratio identity on `obsFiltration 𝓧 (ν + t)` expressed in
terms of `llrPartialSum` (`paper.tex:338-341`). -/
theorem Ppost_eq_lintegral_exp_llrPartialSum [Nonempty 𝓧] [Countable 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Nonempty 𝔸] {M : DensityModel lam 𝔸 Θ}
    (hsupp : M.SupportEquiv) (θ : Θ) (A : ControlPolicy 𝓧 𝔸) {ν : ℕ} (hν : 1 ≤ ν) (t : ℕ)
    {E : Set (PathSpace 𝓧)} (hE : MeasurableSet[obsFiltration 𝓧 (ν + t)] E) :
    Ppost M ν θ A E =
      ∫⁻ ω in E, ENNReal.ofReal (Real.exp (llrPartialSum M θ A ν t ω)) ∂(Pinf M A) := by
  simpa only [llrPartialSum_apply, llrStep_apply] using
    Ppost_eq_lintegral_exp_llr hsupp θ A hν t hE

end LogLikelihoodRatio

/-! ### Shifted filtration, centered LLR martingale, and uniform conditional tail bound -/

section CenteredMartingale

/-- Shifted observation filtration `k ↦ obsFiltration 𝓧 (ν - 1 + k)`. -/
def shiftFiltration (𝓧 : Type u) [MeasurableSpace 𝓧] (ν : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (PathSpace 𝓧)) where
  seq k := obsFiltration 𝓧 (ν - 1 + k)
  mono' _ _ hij := (obsFiltration 𝓧).mono (Nat.add_le_add_left hij (ν - 1))
  le' k := (obsFiltration 𝓧).le (ν - 1 + k)

/-- Definitional evaluation of `shiftFiltration`. -/
@[simp]
theorem shiftFiltration_apply (𝓧 : Type u) [MeasurableSpace 𝓧] (ν k : ℕ) :
    shiftFiltration 𝓧 ν k = obsFiltration 𝓧 (ν - 1 + k) := by
  rfl

/-- At `k = 0`, `shiftFiltration 𝓧 ν 0` equals `obsFiltration 𝓧 (ν - 1)`. -/
theorem shiftFiltration_zero (𝓧 : Type u) [MeasurableSpace 𝓧] (ν : ℕ) :
    shiftFiltration 𝓧 ν 0 = obsFiltration 𝓧 (ν - 1) := by
  rfl

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

/-- Centered log-likelihood ratio martingale `Y_{ν:k, A}^θ` (`paper.tex:364`):
`∑_{m=ν}^{ν+k-1} (Λ_{m, A}^θ - I_{A_m}^θ)` with `Y_{ν:0, A}^θ = 0`. -/
noncomputable def centeredLLRSum [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸)
    (ν k : ℕ) (ω : PathSpace 𝓧) : ℝ :=
  ∑ m ∈ Finset.Ico ν (ν + k), (llrStep M θ A m ω - klStep M θ (A.act m ω))

/-- Definitional formula for `centeredLLRSum`. -/
theorem centeredLLRSum_def [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸) (ν k : ℕ) :
    centeredLLRSum M θ A ν k = fun ω ↦
      ∑ m ∈ Finset.Ico ν (ν + k), (llrStep M θ A m ω - klStep M θ (A.act m ω)) := by rfl

/-- Pointwise evaluation of `centeredLLRSum`. -/
@[simp]
theorem centeredLLRSum_apply [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸)
    (ν k : ℕ) (ω : PathSpace 𝓧) :
    centeredLLRSum M θ A ν k ω =
      ∑ m ∈ Finset.Ico ν (ν + k), (llrStep M θ A m ω - klStep M θ (A.act m ω)) := by rfl

/-- At `k = 0`, `centeredLLRSum M θ A ν 0 = 0`. -/
theorem centeredLLRSum_zero [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸) (ν : ℕ) :
    centeredLLRSum M θ A ν 0 = 0 := by
  ext ω
  rw [centeredLLRSum_apply M θ A]
  simp

/-- One-step increment of `centeredLLRSum`. -/
theorem centeredLLRSum_succ_sub [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸) (ν k : ℕ) (ω : PathSpace 𝓧) :
    centeredLLRSum M θ A ν (k + 1) ω - centeredLLRSum M θ A ν k ω =
      llrStep M θ A (ν + k) ω - klStep M θ (A.act (ν + k) ω) := by
  rw [centeredLLRSum_apply M θ A, centeredLLRSum_apply M θ A, ← add_assoc,
    Finset.sum_Ico_succ_top (Nat.le_add_right ν k), add_sub_cancel_left]

private lemma obsFiltration_le_piLE (n : ℕ) :
    obsFiltration 𝓧 n ≤ Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) n := by
  cases n with
  | zero => rw [obsFiltration_zero]; exact bot_le
  | succ r => rw [obsFiltration_succ]

private lemma measurable_act_succ_piLE [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (A : ControlPolicy 𝓧 𝔸) (n : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) n] (A.act (n + 1)) := by
  cases n with
  | zero =>
    rw [Filtration.piLE_eq_comap_frestrictLe]
    have hproj : A.act 1 = fun ω : PathSpace 𝓧 ↦
        A.initAct (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) 0 ω
          ⟨0, Finset.mem_Iic.2 le_rfl⟩).2 := by
      ext ω
      rw [A.act_one, randVar_apply, frestrictLe_apply]
    rw [hproj]
    exact A.measurable_initAct.comp
      (measurable_snd.comp ((measurable_pi_apply _).comp (comap_measurable _)))
  | succ r =>
    rw [← obsFiltration_succ]
    exact A.measurable_act_add_two r

private lemma stronglyMeasurable_klStep_act_wrt [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    [Nonempty 𝔸] (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸)
    {mΩ : MeasurableSpace (PathSpace 𝓧)} {m : ℕ}
    (hact : Measurable[mΩ] (A.act m)) :
    StronglyMeasurable[mΩ] (fun ω ↦ klStep M θ (A.act m ω)) := by
  let _ : MeasurableSpace (PathSpace 𝓧) := mΩ
  exact ((Measurable.of_discrete (f := klStep M θ)).comp hact).stronglyMeasurable

private lemma integrable_klStep_act_Ppost [Nonempty 𝓧] [Finite 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸) (ν : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    Integrable (fun ω ↦ klStep M θ (A.act m ω)) (Ppost M ν θ A) := by
  have : Fintype 𝔸 := Fintype.ofFinite 𝔸
  have hm_amb : StronglyMeasurable (fun ω ↦ klStep M θ (A.act m ω)) :=
    (stronglyMeasurable_klStep_act_wrt M θ A (A.measurable_act_of_le hm le_rfl)).mono
      ((obsFiltration 𝓧).le m)
  refine Integrable.of_bound hm_amb.aestronglyMeasurable (maxKL M θ)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (klStep_nonneg M θ _)]
  exact klStep_le_maxKL M θ _

/-- For `1 ≤ ν`, `centeredLLRSum M θ A ν` is strongly adapted to `shiftFiltration 𝓧 ν`. -/
theorem stronglyAdapted_centeredLLRSum [Countable 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (θ : Θ) (A : ControlPolicy 𝓧 𝔸) {ν : ℕ} (hν : 1 ≤ ν) :
    StronglyAdapted (shiftFiltration 𝓧 ν) (centeredLLRSum M θ A ν) := by
  intro k
  rw [centeredLLRSum_def]
  refine (measurable_finset_sum_wrt (Finset.Ico ν (ν + k)) fun m hm ↦ ?_).stronglyMeasurable
  rw [Finset.mem_Ico] at hm
  have hm1 : 1 ≤ m := hν.trans hm.1
  have hmk : m ≤ ν - 1 + k := by omega
  have h1 : Measurable[shiftFiltration 𝓧 ν k] (llrStep M θ A m) :=
    (measurable_llrStep_obsFiltration M θ A hm1).mono
      ((obsFiltration 𝓧).mono hmk) le_rfl
  have h2 : Measurable[shiftFiltration 𝓧 ν k] (fun ω ↦ klStep M θ (A.act m ω)) :=
    (stronglyMeasurable_klStep_act_wrt M θ A (A.measurable_act_of_le hm1 hmk)).measurable
  let _ : MeasurableSpace (PathSpace 𝓧) := shiftFiltration 𝓧 ν k
  exact h1.sub h2

/-- For `1 ≤ ν`, every `centeredLLRSum M θ A ν k` lies in `L²(Ppost M ν θ A)`. -/
theorem memLp_centeredLLRSum_Ppost [Nonempty 𝓧] [Finite 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    {M : DensityModel lam 𝔸 Θ} (hA1 : AssumpA1 M) (θ : Θ) (A : ControlPolicy 𝓧 𝔸)
    {ν : ℕ} (hν : 1 ≤ ν) (k : ℕ) :
    MemLp (centeredLLRSum M θ A ν k) 2 (Ppost M ν θ A) := by
  have : Fintype 𝔸 := Fintype.ofFinite 𝔸
  rw [centeredLLRSum_def]
  refine memLp_finsetSum (Finset.Ico ν (ν + k)) fun m hm ↦ ?_
  rw [Finset.mem_Ico] at hm
  have h1 : MemLp (llrStep M θ A m) 2 (Ppost M ν θ A) :=
    memLp_llrStep_Ppost hA1 θ A hν hm.1
  have hkl_int : Integrable (fun ω ↦ klStep M θ (A.act m ω) ^ 2) (Ppost M ν θ A) := by
    have hm_amb : StronglyMeasurable (fun ω ↦ klStep M θ (A.act m ω) ^ 2) :=
      ((stronglyMeasurable_klStep_act_wrt M θ A
        (A.measurable_act_of_le (hν.trans hm.1) le_rfl)).mono
          ((obsFiltration 𝓧).le m)).pow 2
    refine Integrable.of_bound hm_amb.aestronglyMeasurable (maxKL M θ ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (klStep_nonneg M θ _) (klStep_le_maxKL M θ _) 2
  have hkl_aesm : AEStronglyMeasurable (fun ω ↦ klStep M θ (A.act m ω)) (Ppost M ν θ A) :=
    ((stronglyMeasurable_klStep_act_wrt M θ A
      (A.measurable_act_of_le (hν.trans hm.1) le_rfl)).mono
        ((obsFiltration 𝓧).le m)).aestronglyMeasurable
  exact h1.sub ((memLp_two_iff_integrable_sq hkl_aesm).mpr hkl_int)

/-- Martingale difference property of the centered log-likelihood increment at step `ν + k`
(`paper.tex:364`):
`E_{ν, A}^θ[Λ_{ν+k, A}^θ - I_{A_{ν+k}}^θ | ℱ_{ν-1+k}] = 0`. -/
theorem condExp_llrStep_sub_klStep [Nonempty 𝓧] [Finite 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (hA1 : AssumpA1 M)
    (θ : Θ) (A : ControlPolicy 𝓧 𝔸) {ν : ℕ} (hν : 1 ≤ ν) (k : ℕ) :
    (Ppost M ν θ A)[fun ω ↦ llrStep M θ A (ν + k) ω - klStep M θ (A.act (ν + k) ω) |
        obsFiltration 𝓧 (ν - 1 + k)] =ᵐ[Ppost M ν θ A] 0 := by
  set P := Ppost M ν θ A
  set n : ℕ := ν - 1 + k
  have hn1 : n + 1 = ν + k := by omega
  let φ : 𝔸 → 𝓧 → ℝ := fun a x ↦ Real.log (M.fPost θ a x / M.fPre a x)
  have hφ_meas : ∀ a, Measurable (φ a) := fun a ↦
    ((M.measurable_fPost θ a).div (M.measurable_fPre a)).log
  have hφ_int : ∀ a, Integrable (φ a) (M.postStepLaw ν θ (n + 1) a) := fun a ↦ by
    have hnot : ¬ (n + 1 < ν) := by omega
    rw [DensityModel.postStepLaw_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    exact (memLp_and_integrable_log_of_assumpA1 hA1 θ a).2
  have hce_pi := condExp_piLE_step_trajMeasure (M.postStepLaw ν θ) A n φ hφ_meas hφ_int
  rw [← Ppost_def] at hce_pi
  have hce_llr : P[fun ω ↦ llrStep M θ A (ν + k) ω |
        Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) n] =ᵐ[P]
      fun ω ↦ klStep M θ (A.act (ν + k) ω) := by
    have hfn_eq : (fun ω ↦ llrStep M θ A (ν + k) ω) =
        fun ω ↦ φ (A.act (n + 1) ω) (obs (n + 1) ω) := by
      ext ω; simp [φ, hn1]
    rw [hfn_eq]
    filter_upwards [hce_pi] with ω hω
    rw [hω, hn1]
    have hnot : ¬ (ν + k < ν) := by omega
    rw [DensityModel.postStepLaw_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    exact (klStep_ne_top_and_eq_integral hsupp hA1 θ _).2.symm
  have hkl_sm : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) n]
      (fun ω ↦ klStep M θ (A.act (ν + k) ω)) := by
    rw [← hn1]
    exact stronglyMeasurable_klStep_act_wrt M θ A (measurable_act_succ_piLE A n)
  have hkl_int : Integrable (fun ω ↦ klStep M θ (A.act (ν + k) ω)) P :=
    integrable_klStep_act_Ppost M θ A ν (by omega)
  have hllr_int : Integrable (fun ω ↦ llrStep M θ A (ν + k) ω) P :=
    integrable_llrStep_Ppost hA1 θ A hν (Nat.le_add_right ν k)
  have hce_pi_sub : P[fun ω ↦ llrStep M θ A (ν + k) ω - klStep M θ (A.act (ν + k) ω) |
        Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) n] =ᵐ[P] 0 := by
    have hsub := condExp_sub hllr_int hkl_int (Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) n)
    have hkl_self : P[fun ω ↦ klStep M θ (A.act (ν + k) ω) |
          Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) n] =
        fun ω ↦ klStep M θ (A.act (ν + k) ω) :=
      condExp_of_stronglyMeasurable (Filtration.le _ n) hkl_sm hkl_int
    filter_upwards [hsub, hce_llr] with ω h1 h2
    change P[(fun ω' ↦ llrStep M θ A (ν + k) ω') -
      (fun ω' ↦ klStep M θ (A.act (ν + k) ω')) |
      Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) n] ω = 0
    rw [h1, Pi.sub_apply, h2, hkl_self, sub_self]
  have htower : P[fun ω ↦ llrStep M θ A (ν + k) ω - klStep M θ (A.act (ν + k) ω) |
        obsFiltration 𝓧 n] =ᵐ[P]
      P[P[fun ω ↦ llrStep M θ A (ν + k) ω - klStep M θ (A.act (ν + k) ω) |
          Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) n] | obsFiltration 𝓧 n] :=
    (condExp_condExp_of_le (obsFiltration_le_piLE n) (Filtration.le _ n)).symm
  filter_upwards [htower, condExp_congr_ae hce_pi_sub (m := obsFiltration 𝓧 n)] with ω ht hc
  rw [ht, hc, condExp_zero]

/-- For `1 ≤ ν`, `centeredLLRSum M θ A ν` is a `Ppost M ν θ A`-martingale with respect to
`shiftFiltration 𝓧 ν` (`paper.tex:364`). -/
theorem martingale_centeredLLRSum [Nonempty 𝓧] [Finite 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (hA1 : AssumpA1 M)
    (θ : Θ) (A : ControlPolicy 𝓧 𝔸) {ν : ℕ} (hν : 1 ≤ ν) :
    Martingale (centeredLLRSum M θ A ν) (shiftFiltration 𝓧 ν) (Ppost M ν θ A) := by
  refine martingale_of_condExp_sub_eq_zero_nat
    (stronglyAdapted_centeredLLRSum M θ A hν)
    (fun k ↦ (memLp_centeredLLRSum_Ppost hA1 θ A hν k).integrable one_le_two)
    fun k ↦ ?_
  have hsub_eq : centeredLLRSum M θ A ν (k + 1) - centeredLLRSum M θ A ν k =
      fun ω ↦ llrStep M θ A (ν + k) ω - klStep M θ (A.act (ν + k) ω) := by
    ext ω
    exact centeredLLRSum_succ_sub M θ A ν k ω
  rw [hsub_eq, shiftFiltration_apply]
  exact condExp_llrStep_sub_klStep hsupp hA1 θ A hν k

/-- Conditional second-moment bound on centered increments under `AssumpA1` (`paper.tex:366`):
`E_{ν, A}^θ[(Λ_{ν+k, A}^θ - I_{A_{ν+k}}^θ)^2 | ℱ_{ν-1+k}] ≤ V`. -/
theorem condExp_llrStep_sub_klStep_sq_le [Nonempty 𝓧] [Finite 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv)
    {V : ℝ} (hV : ∀ θ a,
      Integrable (fun x ↦ Real.log (M.fPost θ a x / M.fPre a x) ^ 2) (M.postStepMeasure θ a) ∧
      ∫ x, Real.log (M.fPost θ a x / M.fPre a x) ^ 2 ∂(M.postStepMeasure θ a) < V)
    (θ : Θ) (A : ControlPolicy 𝓧 𝔸) {ν : ℕ} (hν : 1 ≤ ν) (k : ℕ) :
    (Ppost M ν θ A)[fun ω ↦ (llrStep M θ A (ν + k) ω - klStep M θ (A.act (ν + k) ω)) ^ 2 |
        obsFiltration 𝓧 (ν - 1 + k)] ≤ᵐ[Ppost M ν θ A] fun _ ↦ V := by
  set P := Ppost M ν θ A
  set n : ℕ := ν - 1 + k
  have hn1 : n + 1 = ν + k := by omega
  let φ₂ : 𝔸 → 𝓧 → ℝ := fun a x ↦ (Real.log (M.fPost θ a x / M.fPre a x) - klStep M θ a) ^ 2
  have hφ₂_meas : ∀ a, Measurable (φ₂ a) := fun a ↦
    ((((M.measurable_fPost θ a).div (M.measurable_fPre a)).log).sub_const _).pow_const 2
  have hφ₂_int : ∀ a, Integrable (φ₂ a) (M.postStepLaw ν θ (n + 1) a) := fun a ↦ by
    have hnot : ¬ (n + 1 < ν) := by omega
    rw [DensityModel.postStepLaw_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    exact (integral_sub_klStep_sq_lt_of_assumpA1 hsupp hV θ a).1
  have hce_pi := condExp_piLE_step_trajMeasure (M.postStepLaw ν θ) A n φ₂ hφ₂_meas hφ₂_int
  rw [← Ppost_def] at hce_pi
  have hfn_eq : (fun ω ↦ (llrStep M θ A (ν + k) ω - klStep M θ (A.act (ν + k) ω)) ^ 2) =
      fun ω ↦ φ₂ (A.act (n + 1) ω) (obs (n + 1) ω) := by
    ext ω; simp [φ₂, hn1]
  rw [hfn_eq]
  have hle_pi : P[fun ω ↦ φ₂ (A.act (n + 1) ω) (obs (n + 1) ω) |
        Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) n] ≤ᵐ[P] fun _ ↦ V := by
    filter_upwards [hce_pi] with ω hω
    rw [hω]
    have hnot : ¬ (n + 1 < ν) := by omega
    rw [DensityModel.postStepLaw_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    exact (integral_sub_klStep_sq_lt_of_assumpA1 hsupp hV θ _).2.le
  have htower : P[fun ω ↦ φ₂ (A.act (n + 1) ω) (obs (n + 1) ω) | obsFiltration 𝓧 n] =ᵐ[P]
      P[P[fun ω ↦ φ₂ (A.act (n + 1) ω) (obs (n + 1) ω) |
          Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) n] | obsFiltration 𝓧 n] :=
    (condExp_condExp_of_le (obsFiltration_le_piLE n) (Filtration.le _ n)).symm
  have hmono := condExp_mono integrable_condExp (integrable_const V) hle_pi (m := obsFiltration 𝓧 n)
  rw [condExp_const ((obsFiltration 𝓧).le n)] at hmono
  exact htower.trans_le hmono

/-- **Uniform-in-`(A, ν)` conditional Doob tail bound** (`paper.tex:356-366`):
for every policy `A`, change-point `ν ≥ 1`, horizon `n ≥ 1`, and `δ > 0`,
`essSup P_{ν, A}^θ(max_{t < n} ∑_{m=ν}^{ν+t} Λ_{m, A}^θ > I^θ (1 + δ) n | ℱ_{ν-1})` is at
most `V / ((I^θ δ)^2 n)`. -/
theorem condTail_llrPartialSum_le [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (hA2 : AssumpA2 M)
    {V : ℝ} (hV : ∀ θ a,
      Integrable (fun x ↦ Real.log (M.fPost θ a x / M.fPre a x) ^ 2) (M.postStepMeasure θ a) ∧
      ∫ x, Real.log (M.fPost θ a x / M.fPre a x) ^ 2 ∂(M.postStepMeasure θ a) < V)
    (θ : Θ) (A : ControlPolicy 𝓧 𝔸) {ν : ℕ} (hν : 1 ≤ ν) {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) :
    essSup (Ppost M ν θ A)⁻[
        {ω | ∃ t < n, maxKL M θ * (1 + δ) * n < llrPartialSum M θ A ν t ω}.indicator 1 |
        obsFiltration 𝓧 (ν - 1)] (Ppost M ν θ A) ≤
      ENNReal.ofReal (V / ((maxKL M θ * δ) ^ 2 * n)) := by
  set P := Ppost M ν θ A
  have hA1 : AssumpA1 M := (assumpA1_iff M).mpr ⟨V, hV⟩
  have hI : 0 < maxKL M θ := maxKL_pos_of_assumpA2 hA2 θ
  set r : ℝ := maxKL M θ * δ * n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r := by positivity
  have hM : Martingale (centeredLLRSum M θ A ν) (shiftFiltration 𝓧 ν) P :=
    martingale_centeredLLRSum hsupp hA1 θ A hν
  have hM0 : centeredLLRSum M θ A ν 0 = 0 := centeredLLRSum_zero M θ A ν
  have hLp : ∀ k, MemLp (centeredLLRSum M θ A ν k) 2 P :=
    memLp_centeredLLRSum_Ppost hA1 θ A hν
  have hinc : ∀ k, P[fun ω ↦
        (centeredLLRSum M θ A ν (k + 1) ω - centeredLLRSum M θ A ν k ω) ^ 2 |
        shiftFiltration 𝓧 ν k] ≤ᵐ[P] fun _ ↦ V := fun k ↦ by
    have hsq_eq : (fun ω ↦
          (centeredLLRSum M θ A ν (k + 1) ω - centeredLLRSum M θ A ν k ω) ^ 2) =
        fun ω ↦ (llrStep M θ A (ν + k) ω - klStep M θ (A.act (ν + k) ω)) ^ 2 := by
      ext ω
      rw [centeredLLRSum_succ_sub]
    rw [hsq_eq, shiftFiltration_apply]
    exact condExp_llrStep_sub_klStep_sq_le hsupp hV θ A hν k
  have hsq :=
    PaperLib.MeasureTheory.Martingale.condExp_sq_le_mul_of_condExp_sub_sq_le hM hM0 hLp hinc n
  have hdoob :=
    PaperLib.MeasureTheory.Martingale.ae_condExp_partialSups_sq_ge_le hM hLp hr_pos n
  let R : Set (PathSpace 𝓧) :=
    {ω' | r ≤ partialSups (fun k ω ↦ |centeredLLRSum M θ A ν k ω|) n ω'}
  let S : Set (PathSpace 𝓧) :=
    {ω | ∃ t < n, maxKL M θ * (1 + δ) * n < llrPartialSum M θ A ν t ω}
  have hSR : S ⊆ R := fun ω ⟨t, ht, hlt⟩ ↦ by
    have hIcc : Finset.Icc ν (ν + t) = Finset.Ico ν (ν + (t + 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hsplit : llrPartialSum M θ A ν t ω =
        centeredLLRSum M θ A ν (t + 1) ω +
          ∑ m ∈ Finset.Ico ν (ν + (t + 1)), klStep M θ (A.act m ω) := by
      rw [llrPartialSum_apply, hIcc, centeredLLRSum_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hkl_sum : ∑ m ∈ Finset.Ico ν (ν + (t + 1)), klStep M θ (A.act m ω) ≤
        maxKL M θ * n := by
      calc ∑ m ∈ Finset.Ico ν (ν + (t + 1)), klStep M θ (A.act m ω)
          ≤ ∑ _m ∈ Finset.Ico ν (ν + (t + 1)), maxKL M θ :=
            Finset.sum_le_sum fun m _ ↦ klStep_le_maxKL M θ _
        _ = (t + 1 : ℕ) * maxKL M θ := by
            rw [Finset.sum_const, Nat.card_Ico, show ν + (t + 1) - ν = t + 1 by omega, nsmul_eq_mul]
        _ ≤ (n : ℝ) * maxKL M θ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t + 1 ≤ n)) hI.le
        _ = maxKL M θ * n := mul_comm _ _
    have hY_gt : r < centeredLLRSum M θ A ν (t + 1) ω := by
      have h1 : maxKL M θ * (1 + δ) * n = maxKL M θ * n + r := by dsimp [r]; ring
      linarith
    have h_abs : r ≤ |centeredLLRSum M θ A ν (t + 1) ω| :=
      hY_gt.le.trans (le_abs_self _)
    have h_sup : |centeredLLRSum M θ A ν (t + 1) ω| ≤
        partialSups (fun k ω' ↦ |centeredLLRSum M θ A ν k ω'|) n ω := by
      rw [Pi.partialSups_apply, partialSups_apply]
      exact Finset.le_sup' (fun k ↦ |centeredLLRSum M θ A ν k ω|)
        (Finset.mem_Iic.mpr (by omega : t + 1 ≤ n))
    exact h_abs.trans h_sup
  have hS_meas : MeasurableSet S :=
    measurableSet_iUnion_range_lt (fun t ↦
      (measurable_llrPartialSum M θ A hν t).mono ((obsFiltration 𝓧).le (ν + t)) le_rfl) _ n
  have hR_meas : MeasurableSet R := by
    have hsup_meas : Measurable (partialSups (fun k ω' ↦ |centeredLLRSum M θ A ν k ω'|) n) := by
      have heq : partialSups (fun k ω' ↦ |centeredLLRSum M θ A ν k ω'|) n =
          (Finset.Iic n).sup' Finset.nonempty_Iic (fun k ω' ↦ |centeredLLRSum M θ A ν k ω'|) :=
        rfl
      rw [heq]
      exact Finset.measurable_sup' Finset.nonempty_Iic fun k _ ↦
        continuous_abs.measurable.comp
          ((stronglyAdapted_centeredLLRSum M θ A hν k).measurable.le
            ((shiftFiltration 𝓧 ν).le k))
    exact measurableSet_le measurable_const hsup_meas
  have hS_int : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have hR_int : Integrable (R.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hR_meas
  have hSR_ind : S.indicator (fun _ ↦ (1 : ℝ)) ≤ R.indicator (fun _ ↦ (1 : ℝ)) :=
    Set.indicator_le_indicator_of_subset hSR fun _ ↦ zero_le_one
  have hce_S_le_R := condExp_mono hS_int hR_int (ae_of_all P hSR_ind) (m := obsFiltration 𝓧 (ν - 1))
  have hce_S_le : P[S.indicator (fun _ ↦ (1 : ℝ)) | obsFiltration 𝓧 (ν - 1)] ≤ᵐ[P]
      fun _ ↦ V / ((maxKL M θ * δ) ^ 2 * n) := by
    rw [← shiftFiltration_zero (𝓧 := 𝓧) ν] at hce_S_le_R ⊢
    filter_upwards [hce_S_le_R, hdoob, hsq] with ω hsr hdb hsq_ω
    have hdiv_eq : (n : ℝ) * V / r ^ 2 = V / ((maxKL M θ * δ) ^ 2 * n) := by
      dsimp [r]
      field_simp
    calc P[S.indicator (fun _ ↦ (1 : ℝ)) | shiftFiltration 𝓧 ν 0] ω
        ≤ P[R.indicator (fun _ ↦ (1 : ℝ)) | shiftFiltration 𝓧 ν 0] ω := hsr
      _ ≤ P[fun ω' ↦ centeredLLRSum M θ A ν n ω' ^ 2 | shiftFiltration 𝓧 ν 0] ω / r ^ 2 := hdb
      _ ≤ (n : ℝ) * V / r ^ 2 := div_le_div_of_nonneg_right hsq_ω (sq_nonneg r)
      _ = V / ((maxKL M θ * δ) ^ 2 * n) := hdiv_eq
  have hbridge := condLExp_ofReal_ae_eq_ofReal_condExp ((obsFiltration 𝓧).le (ν - 1))
    (ae_of_all P fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) hS_int
  have h_ind_eq : S.indicator (1 : PathSpace 𝓧 → ℝ≥0∞) =
      fun ω ↦ ENNReal.ofReal (S.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω
    by_cases hω : ω ∈ S <;> simp [hω]
  rw [h_ind_eq]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hbridge, hce_S_le] with ω hbr hle
  rw [hbr]
  exact ENNReal.ofReal_le_ofReal hle

/-- Uniform convergence to `0` of the worst-case conditional tail probability over all policies
`A` and change-points `ν ≥ 1` (`paper.tex:352-356`). -/
theorem tendsto_iSup_condTail_llrPartialSum [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (hA1 : AssumpA1 M) (hA2 : AssumpA2 M)
    (θ : Θ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
        ⨆ (A : ControlPolicy 𝓧 𝔸) (ν : ℕ) (_ : 1 ≤ ν),
          essSup (Ppost M ν θ A)⁻[
              {ω | ∃ t < n, maxKL M θ * (1 + δ) * n < llrPartialSum M θ A ν t ω}.indicator 1 |
              obsFiltration 𝓧 (ν - 1)] (Ppost M ν θ A))
      atTop (𝓝 0) := by
  rw [assumpA1_iff] at hA1
  obtain ⟨V, hV⟩ := hA1
  have hbound : ∀ᶠ n : ℕ in atTop,
      (⨆ (A : ControlPolicy 𝓧 𝔸) (ν : ℕ) (_ : 1 ≤ ν),
        essSup (Ppost M ν θ A)⁻[
            {ω | ∃ t < n, maxKL M θ * (1 + δ) * n < llrPartialSum M θ A ν t ω}.indicator 1 |
            obsFiltration 𝓧 (ν - 1)] (Ppost M ν θ A)) ≤
        ENNReal.ofReal (V / ((maxKL M θ * δ) ^ 2 * n)) := by
    rw [eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    exact iSup_le fun A ↦ iSup_le fun ν ↦ iSup_le fun hν ↦
      condTail_llrPartialSum_le hsupp hA2 hV θ A hν hn hδ
  have htend_real : Tendsto (fun n : ℕ ↦ V / ((maxKL M θ * δ) ^ 2 * n)) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ ↦ V / (maxKL M θ * δ) ^ 2) atTop
        (𝓝 (V / (maxKL M θ * δ) ^ 2)) := tendsto_const_nhds
    have hdiv := hconst.div_atTop tendsto_natCast_atTop_atTop
    simpa [div_div, mul_zero] using hdiv
  have htend_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (V / ((maxKL M θ * δ) ^ 2 * n)))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal htend_real
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_enn
    (Eventually.of_forall fun _ ↦ zero_le) hbound

end CenteredMartingale

/-! ### Window-counting lower bound and Theorem 1 (`th:LB`) -/

section UniversalLowerBound

private lemma natCast_withTop_eq_some : ∀ m : ℕ, ((m : ℕ) : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_withTop_eq_some m]; rfl

private lemma enat_toENNReal_eq_tsum_indicator (t : WithTop ℕ) :
    ENat.toENNReal t = ∑' m : ℕ, if (m : WithTop ℕ) < t then (1 : ℝ≥0∞) else 0 := by
  cases t with
  | top =>
    have hlt : ∀ m : ℕ, (m : WithTop ℕ) < (⊤ : WithTop ℕ) := fun _ ↦ WithTop.coe_lt_top _
    simp only [hlt, ↓reduceIte]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe k =>
    have hcoe : ENat.toENNReal (WithTop.some k) = (k : ℝ≥0∞) := ENat.toENNReal_coe k
    rw [hcoe, tsum_eq_sum (s := Finset.range k)]
    · have hsum : ∑ m ∈ Finset.range k, (if (m : WithTop ℕ) < WithTop.some k then (1 : ℝ≥0∞)
          else 0) = ∑ _ ∈ Finset.range k, (1 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm]
      rw [hsum]; simp
    · intro m hm
      simp [Nat.le_of_not_lt (Finset.mem_range.not.mp hm)]

private lemma lintegral_enat_toENNReal_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {τ : Ω → WithTop ℕ} (hτ : Measurable τ) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂P = ∑' m : ℕ, P {ω | (m : WithTop ℕ) < τ ω} := by
  have hmeas (m : ℕ) : MeasurableSet {ω | (m : WithTop ℕ) < τ ω} :=
    measurableSet_lt measurable_const hτ
  have hpt : ∀ ω, ENat.toENNReal (τ ω) =
      ∑' m : ℕ, {x | (m : WithTop ℕ) < τ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := fun ω ↦ by
    rw [enat_toENNReal_eq_tsum_indicator]
    congr 1 with m
    by_cases h : (m : WithTop ℕ) < τ ω <;> simp [h]
  simp_rw [hpt]
  rw [lintegral_tsum fun m ↦ (measurable_const.indicator (hmeas m)).aemeasurable]
  refine tsum_congr fun m ↦ ?_
  rw [lintegral_indicator (hmeas m), setLIntegral_const, one_mul]

private lemma exists_changePoint_le_prob_window {Ω : Type*} [MeasurableSpace Ω]
    (Pinf : Measure Ω) [IsProbabilityMeasure Pinf]
    {T : Ω → WithTop ℕ} (hT_meas : Measurable T) {γ : ℝ} (hγ : 0 < γ)
    (hARL : ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂Pinf) (n : ℕ) :
    ∃ ν : ℕ, 1 ≤ ν ∧
      0 < Pinf {ω | (ν : WithTop ℕ) ≤ T ω} ∧
      Pinf {ω | (ν : WithTop ℕ) ≤ T ω ∧ T ω < ((ν + n : ℕ) : WithTop ℕ)} ≤
        (n : ℝ≥0∞) / ENNReal.ofReal γ * Pinf {ω | (ν : WithTop ℕ) ≤ T ω} := by
  by_contra hcontra
  push Not at hcontra
  let A (ν : ℕ) : Set Ω := {ω | (ν : WithTop ℕ) ≤ T ω}
  let B (ν : ℕ) : Set Ω := {ω | (ν : WithTop ℕ) ≤ T ω ∧ T ω < ((ν + n : ℕ) : WithTop ℕ)}
  have hB_meas (ν : ℕ) : MeasurableSet (B ν) :=
    (hT_meas measurableSet_Ici).inter (hT_meas measurableSet_Iio)
  have hARL_eq : ∫⁻ ω, ENat.toENNReal (T ω) ∂Pinf = ∑' k : ℕ, Pinf (A (k + 1)) := by
    rw [lintegral_enat_toENNReal_eq_tsum hT_meas]
    refine tsum_congr fun k ↦ congrArg Pinf ?_
    ext ω
    simp only [A, Set.mem_ofPred_eq, natCast_withTop_eq_some]
    cases hτ : T ω with
    | top => simp
    | coe m => simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe]; omega
  have hB_sum_le : (∑' ν : ℕ, Pinf (B (ν + 1))) ≤ (n : ℝ≥0∞) := by
    have hpt : ∀ ω, (∑' ν : ℕ, (B (ν + 1)).indicator (1 : Ω → ℝ≥0∞) ω) ≤ n := fun ω ↦ by
      cases hτ : T ω with
      | top =>
        have h0 : ∀ ν, (B (ν + 1)).indicator (1 : Ω → ℝ≥0∞) ω = 0 := fun ν ↦ by
          simp [B, hτ]
        simp_rw [h0]
        simp
      | coe m =>
        have hsupp : ∀ ν ∉ Finset.range m,
            (B (ν + 1)).indicator (1 : Ω → ℝ≥0∞) ω = 0 := fun ν hν ↦ by
          have hmν : m ≤ ν := Nat.le_of_not_lt (Finset.mem_range.not.mp hν)
          apply Set.indicator_of_notMem
          simp only [B, Set.mem_ofPred_eq, hτ, not_and]
          intro hle _
          have hle' : ν + 1 ≤ m := WithTop.coe_le_coe.mp hle
          omega
        rw [tsum_eq_sum (s := Finset.range m) hsupp]
        have hsub : (Finset.range m).filter (fun ν ↦ ν + 1 ≤ m ∧ m < ν + 1 + n) ⊆
            Finset.Ico (m - n) m := by
          intro ν hν
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hν ⊢
          omega
        calc ∑ ν ∈ Finset.range m, (B (ν + 1)).indicator (1 : Ω → ℝ≥0∞) ω
            = ∑ ν ∈ (Finset.range m).filter (fun ν ↦ ν + 1 ≤ m ∧ m < ν + 1 + n),
                (1 : ℝ≥0∞) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun ν _ ↦ ?_
              by_cases hcond : ν + 1 ≤ m ∧ m < ν + 1 + n
              · have hmem : ω ∈ B (ν + 1) := by
                  simp only [B, Set.mem_ofPred_eq, hτ]
                  exact ⟨WithTop.coe_le_coe.mpr hcond.1, WithTop.coe_lt_coe.mpr hcond.2⟩
                rw [Set.indicator_apply, ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
                  ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
                rfl
              · have hmem : ω ∉ B (ν + 1) := by
                  simp only [B, Set.mem_ofPred_eq, hτ, not_and]
                  intro h1 h2
                  exact hcond ⟨WithTop.coe_le_coe.mp h1, WithTop.coe_lt_coe.mp h2⟩
                rw [Set.indicator_of_notMem hmem]
                exact (ite_eq_right_iff.mpr fun h ↦ absurd h hcond).symm
          _ = (((Finset.range m).filter (fun ν ↦ ν + 1 ≤ m ∧ m < ν + 1 + n)).card : ℝ≥0∞) := by
              simp
          _ ≤ ((Finset.Ico (m - n) m).card : ℝ≥0∞) := Nat.cast_le.mpr (Finset.card_le_card hsub)
          _ ≤ (n : ℝ≥0∞) := by rw [Nat.card_Ico]; exact Nat.cast_le.mpr (by omega)
    calc ∑' ν : ℕ, Pinf (B (ν + 1))
        = ∑' ν : ℕ, ∫⁻ ω, (B (ν + 1)).indicator (1 : Ω → ℝ≥0∞) ω ∂Pinf :=
          tsum_congr fun ν ↦ (lintegral_indicator_one (hB_meas (ν + 1))).symm
      _ = ∫⁻ ω, ∑' ν : ℕ, (B (ν + 1)).indicator (1 : Ω → ℝ≥0∞) ω ∂Pinf := by
          rw [← lintegral_tsum fun ν ↦ (measurable_one.indicator (hB_meas (ν + 1))).aemeasurable]
      _ ≤ ∫⁻ _ : Ω, (n : ℝ≥0∞) ∂Pinf := lintegral_mono fun ω ↦ hpt ω
      _ = n := by simp
  have hstrict : ∀ ν : ℕ, Pinf (A (ν + 1)) > 0 →
      (n : ℝ≥0∞) / ENNReal.ofReal γ * Pinf (A (ν + 1)) < Pinf (B (ν + 1)) := fun ν hpos ↦
    hcontra (ν + 1) (Nat.le_add_left 1 ν) hpos
  have hn0 : n ≠ 0 := by
    intro hn
    subst hn
    have h1_pos : 0 < Pinf (A 1) := by
      by_contra h0
      have hA1_zero : Pinf (A 1) = 0 := le_zero_iff.mp (not_lt.mp h0)
      have hAk_zero : ∀ k, Pinf (A (k + 1)) = 0 := fun k ↦
        measure_mono_null (fun ω (hω : _ ≤ _) ↦
          (WithTop.coe_le_coe.mpr (Nat.le_add_left 1 k)).trans hω) hA1_zero
      have h0_le : ENNReal.ofReal γ ≤ 0 := by
        calc ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂Pinf := hARL
          _ = ∑' k : ℕ, Pinf (A (k + 1)) := hARL_eq
          _ = 0 := by simp [hAk_zero]
      exact (ENNReal.ofReal_pos.mpr hγ).not_ge h0_le
    have hlt := hstrict 0 h1_pos
    have hB_empty : B 1 = ∅ := by
      ext ω
      simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      cases hτ : T ω with
      | top => rw [hτ] at h2; exact not_top_lt h2
      | coe m =>
        rw [hτ] at h1 h2
        have h1' := WithTop.coe_le_coe.mp h1
        have h2' := WithTop.coe_lt_coe.mp h2
        omega
    rw [hB_empty, measure_empty] at hlt
    exact not_lt_zero hlt
  have hle_all : ∀ ν : ℕ,
      (n : ℝ≥0∞) / ENNReal.ofReal γ * Pinf (A (ν + 1)) ≤ Pinf (B (ν + 1)) := fun ν ↦ by
    by_cases hpos : 0 < Pinf (A (ν + 1))
    · exact (hstrict ν hpos).le
    · have h0 : Pinf (A (ν + 1)) = 0 := le_zero_iff.mp (not_lt.mp hpos)
      simp [h0]
  rcases eq_or_lt_of_le (le_top : ∫⁻ ω, ENat.toENNReal (T ω) ∂Pinf ≤ ⊤) with htop | _
  · have hsum_top : ∑' k : ℕ, Pinf (A (k + 1)) = ⊤ := hARL_eq ▸ htop
    have hc_pos : (n : ℝ≥0∞) / ENNReal.ofReal γ ≠ 0 :=
      (ENNReal.div_pos (Nat.cast_ne_zero.mpr hn0) ENNReal.ofReal_ne_top).ne'
    have hmul_top : (n : ℝ≥0∞) / ENNReal.ofReal γ * ∑' ν : ℕ, Pinf (A (ν + 1)) = ⊤ := by
      rw [hsum_top, ENNReal.mul_top hc_pos]
    have hcontra_top : (⊤ : ℝ≥0∞) ≤ n := by
      calc (⊤ : ℝ≥0∞) = (n : ℝ≥0∞) / ENNReal.ofReal γ * ∑' ν : ℕ, Pinf (A (ν + 1)) := hmul_top.symm
        _ = ∑' ν : ℕ, ((n : ℝ≥0∞) / ENNReal.ofReal γ * Pinf (A (ν + 1))) :=
            ENNReal.tsum_mul_left.symm
        _ ≤ ∑' ν : ℕ, Pinf (B (ν + 1)) := tsum_le_tsum hle_all
        _ ≤ n := hB_sum_le
    exact not_le_of_gt (ENNReal.natCast_lt_top n) hcontra_top
  · have hpos_ex : ∃ ν : ℕ, 0 < Pinf (A (ν + 1)) := by
      by_contra hnone
      push Not at hnone
      have h0 : ∀ ν, Pinf (A (ν + 1)) = 0 := fun ν ↦ le_zero_iff.mp (hnone ν)
      have h0_le : ENNReal.ofReal γ ≤ 0 := by
        calc ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂Pinf := hARL
          _ = ∑' k : ℕ, Pinf (A (k + 1)) := hARL_eq
          _ = 0 := by simp [h0]
      exact (ENNReal.ofReal_pos.mpr hγ).not_ge h0_le
    obtain ⟨ν₀, hν₀⟩ := hpos_ex
    have hlt₀ := hstrict ν₀ hν₀
    let c : ℝ≥0∞ := (n : ℝ≥0∞) / ENNReal.ofReal γ
    have hc_mul_ARL : (n : ℝ≥0∞) ≤ ∑' ν : ℕ, c * Pinf (A (ν + 1)) := by
      rw [ENNReal.tsum_mul_left, ← hARL_eq]
      calc (n : ℝ≥0∞) = c * ENNReal.ofReal γ := by
            dsimp [c]
            rw [ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hγ).ne' ENNReal.ofReal_ne_top]
        _ ≤ c * ∫⁻ ω, ENat.toENNReal (T ω) ∂Pinf := by gcongr
    have hlt_sum : ∑' ν : ℕ, c * Pinf (A (ν + 1)) < ∑' ν : ℕ, Pinf (B (ν + 1)) := by
      rw [tsum_eq_add_tsum_ite ν₀, tsum_eq_add_tsum_ite (f := fun ν ↦ Pinf (B (ν + 1))) ν₀]
      refine ENNReal.add_lt_add_of_lt_of_le ?_ hlt₀ ?_
      · refine ne_of_lt (lt_of_le_of_lt ?_ (lt_of_le_of_lt hB_sum_le (ENNReal.natCast_lt_top n)))
        refine tsum_le_tsum fun ν ↦ ?_
        split_ifs
        · simp
        · exact hle_all ν
      · refine tsum_le_tsum fun ν ↦ ?_
        split_ifs <;> [exact le_rfl; exact hle_all ν]
    exact lt_irrefl (n : ℝ≥0∞) (lt_of_le_of_lt hc_mul_ARL (lt_of_lt_of_le hlt_sum hB_sum_le))

private lemma lordenDelay_window_step {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ₀}
    {Pinf : Measure Ω} [IsProbabilityMeasure Pinf]
    {Pν : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (Pν ν)]
    {Z : ℕ → ℕ → Ω → ℝ} {I δ p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hγ_pos : 0 < γ)
    {n : ℕ}
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hARL : ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂Pinf)
    (hZ_meas : ∀ ν t, 1 ≤ ν → Measurable[ℱ (ν + t)] (Z ν t))
    (hagree : ∀ ν, 1 ≤ ν → ∀ E, MeasurableSet[ℱ (ν - 1)] E → Pν ν E = Pinf E)
    (hrn : ∀ ν t, 1 ≤ ν → ∀ C, MeasurableSet[ℱ (ν + t)] C →
      Pν ν C ≤ ∫⁻ ω in C, ENNReal.ofReal (Real.exp (Z ν t ω)) ∂Pinf)
    (hexp_bound : Real.exp (I * (1 + δ) * n) * n / γ ≤ (1 - p) / 2)
    (htail_n : ∀ ν, 1 ≤ ν →
      essSup (Pν ν)⁻[{ω | ∃ t < n, I * (1 + δ) * n < Z ν t ω}.indicator 1 | ℱ (ν - 1)]
        (Pν ν) ≤ ENNReal.ofReal ((1 - p) / 2)) :
    ENNReal.ofReal ((n : ℝ) * p) ≤ lordenDelay ℱ Pν T := by
  obtain ⟨ν, hν, hPinf_pos, hPinf_win⟩ :=
    exists_changePoint_le_prob_window Pinf hT.measurable' hγ_pos hARL n
  let E : Set Ω := {ω | (ν : WithTop ℕ) ≤ T ω}
  have hE_meas : MeasurableSet[ℱ (ν - 1)] E := by
    have hE_eq : E = ({ω | T ω ≤ ((ν - 1 : ℕ) : WithTop ℕ)})ᶜ := by
      ext ω
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, natCast_withTop_eq_some]
      cases hτ : T ω with
      | top => exact iff_of_true le_top (WithTop.coe_lt_top _)
      | coe m => simp only [WithTop.coe_le_coe, WithTop.coe_lt_coe]; omega
    rw [hE_eq]
    exact (hT (ν - 1)).compl
  have hPE_eq : Pν ν E = Pinf E := hagree ν hν E hE_meas
  have hPE_pos : 0 < Pν ν E := hPE_eq ▸ hPinf_pos
  have hPE_ne_top : Pν ν E ≠ ⊤ := measure_ne_top (Pν ν) E
  let C : ℕ → Set Ω := fun t ↦
    {ω | T ω = ((ν + t : ℕ) : WithTop ℕ) ∧ Z ν t ω ≤ I * (1 + δ) * n}
  have hC_meas (t : ℕ) : MeasurableSet[ℱ (ν + t)] (C t) := by
    have hTeq : MeasurableSet[ℱ (ν + t)] {ω | T ω = ((ν + t : ℕ) : WithTop ℕ)} := by
      have hpos_vt : 1 ≤ ν + t := by omega
      have h_eq : {ω | T ω = ((ν + t : ℕ) : WithTop ℕ)} =
          {ω | T ω ≤ ((ν + t : ℕ) : WithTop ℕ)} \
            {ω | T ω ≤ ((ν + t - 1 : ℕ) : WithTop ℕ)} := by
        ext ω
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, natCast_withTop_eq_some]
        cases hτ : T ω with
        | top =>
          exact ⟨fun h ↦ absurd h WithTop.top_ne_coe,
            fun h ↦ absurd (top_le_iff.mp h.1).symm WithTop.top_ne_coe⟩
        | coe m => simp only [WithTop.coe_eq_coe, WithTop.coe_le_coe]; omega
      rw [h_eq]
      exact (hT (ν + t)).diff (ℱ.mono (by omega) _ (hT (ν + t - 1)))
    exact hTeq.inter (measurableSet_le_const_wrt _ (hZ_meas ν t hν))
  have hC_disj : Pairwise (Disjoint on C) := fun t₁ t₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    have h1' : T ω = ((ν + t₁ : ℕ) : WithTop ℕ) := h1.1
    have h2' : T ω = ((ν + t₂ : ℕ) : WithTop ℕ) := h2.1
    rw [h1'] at h2'
    have hnat : ν + t₁ = ν + t₂ := by exact_mod_cast h2'
    exact hne (Nat.add_left_cancel hnat)
  let B₁ : Set Ω := ⋃ t ∈ Finset.range n, C t
  have hB₁_le : Pν ν B₁ ≤
      ENNReal.ofReal (Real.exp (I * (1 + δ) * n) * n / γ) * Pν ν E := by
    have hC_mΩ (t : ℕ) : MeasurableSet (C t) := ℱ.le (ν + t) _ (hC_meas t)
    have hB₁_sum : Pν ν B₁ = ∑ t ∈ Finset.range n, Pν ν (C t) := by
      dsimp [B₁]
      exact measure_biUnion_finset (fun t₁ _ t₂ _ hne ↦ hC_disj hne) fun t _ ↦ hC_mΩ t
    have hC_bound (t : ℕ) : Pν ν (C t) ≤
        ENNReal.ofReal (Real.exp (I * (1 + δ) * n)) * Pinf (C t) := by
      calc Pν ν (C t) ≤ ∫⁻ ω in C t, ENNReal.ofReal (Real.exp (Z ν t ω)) ∂Pinf :=
            hrn ν t hν (C t) (hC_meas t)
        _ ≤ ∫⁻ _ in C t, ENNReal.ofReal (Real.exp (I * (1 + δ) * n)) ∂Pinf := by
            refine setLIntegral_mono_ae' (hC_mΩ t) (ae_of_all Pinf fun ω hω ↦ ?_)
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hω.2)
        _ = ENNReal.ofReal (Real.exp (I * (1 + δ) * n)) * Pinf (C t) := setLIntegral_const _ _
    have hB₁_sub : B₁ ⊆ {ω | (ν : WithTop ℕ) ≤ T ω ∧ T ω < ((ν + n : ℕ) : WithTop ℕ)} := by
      intro ω hω
      simp only [B₁, Set.mem_iUnion, Finset.mem_range] at hω
      rcases hω with ⟨t, ht, hCt⟩
      have hT : T ω = ((ν + t : ℕ) : WithTop ℕ) := hCt.1
      simp only [Set.mem_ofPred_eq, hT]
      exact ⟨by exact_mod_cast (Nat.le_add_right ν t), by exact_mod_cast (Nat.add_lt_add_left ht ν)⟩
    have hPinf_sum : ∑ t ∈ Finset.range n, Pinf (C t) = Pinf B₁ := by
      dsimp [B₁]
      exact (measure_biUnion_finset (fun t₁ _ t₂ _ hne ↦ hC_disj hne) fun t _ ↦ hC_mΩ t).symm
    calc Pν ν B₁ = ∑ t ∈ Finset.range n, Pν ν (C t) := hB₁_sum
      _ ≤ ∑ t ∈ Finset.range n, ENNReal.ofReal (Real.exp (I * (1 + δ) * n)) * Pinf (C t) :=
          Finset.sum_le_sum fun t _ ↦ hC_bound t
      _ = ENNReal.ofReal (Real.exp (I * (1 + δ) * n)) * ∑ t ∈ Finset.range n, Pinf (C t) :=
          (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal (Real.exp (I * (1 + δ) * n)) * Pinf B₁ := by rw [hPinf_sum]
      _ ≤ ENNReal.ofReal (Real.exp (I * (1 + δ) * n)) *
            Pinf {ω | (ν : WithTop ℕ) ≤ T ω ∧ T ω < ((ν + n : ℕ) : WithTop ℕ)} := by
          gcongr
      _ ≤ ENNReal.ofReal (Real.exp (I * (1 + δ) * n)) *
            ((n : ℝ≥0∞) / ENNReal.ofReal γ * Pinf E) := by gcongr
      _ = ENNReal.ofReal (Real.exp (I * (1 + δ) * n) * n / γ) * Pν ν E := by
          rw [← hPE_eq, ← mul_assoc, ENNReal.ofReal_div_of_pos hγ_pos,
            ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_natCast, mul_div_assoc]
  let Tail : Set Ω := {ω | ∃ t < n, I * (1 + δ) * n < Z ν t ω}
  have hTail_meas : MeasurableSet Tail :=
    measurableSet_iUnion_range_lt (fun t ↦ (hZ_meas ν t hν).mono (ℱ.le (ν + t)) le_rfl) _ n
  have hTail_le : Pν ν (E ∩ Tail) ≤ ENNReal.ofReal ((1 - p) / 2) * Pν ν E := by
    have h_int : Pν ν (E ∩ Tail) = ∫⁻ ω in E, Tail.indicator 1 ω ∂(Pν ν) := by
      rw [setLIntegral_indicator hTail_meas]
      simp only [Pi.one_apply, setLIntegral_const, one_mul, Set.inter_comm]
    rw [h_int]
    refine (le_essSup_condLExp (ℱ.le (ν - 1)) (Tail.indicator 1) hE_meas).trans ?_
    gcongr
    exact htail_n ν hν
  let F : Set Ω := {ω | ((ν + n : ℕ) : WithTop ℕ) ≤ T ω}
  have hF_le : (n : ℝ≥0∞) * Pν ν F ≤ lordenDelay ℱ Pν T * Pν ν E := by
    have hFE : F ⊆ E := fun ω (hω : _ ≤ _) ↦
      (WithTop.coe_le_coe.mpr (Nat.le_add_right ν n)).trans hω
    calc (n : ℝ≥0∞) * Pν ν F = ∫⁻ _ in F, (n : ℝ≥0∞) ∂(Pν ν) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ω in F, (ENat.toENNReal (T ω) - ((ν - 1 : ℕ) : ℝ≥0∞)) ∂(Pν ν) := by
          refine setLIntegral_mono_ae' (hT.measurable' measurableSet_Ici)
            (ae_of_all (Pν ν) fun ω hω ↦ ?_)
          cases hτ : T ω with
          | top =>
            have htop : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ := ENat.toENNReal_top
            rw [htop, ENNReal.top_sub (ENNReal.natCast_ne_top (ν - 1))]
            exact le_top
          | coe m =>
            have hω' : ((ν + n : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ) := by
              simpa [F, hτ] using hω
            rw [natCast_withTop_eq_some] at hω'
            have hm : ν + n ≤ m := WithTop.coe_le_coe.mp hω'
            have hm_eq : ((m - (ν - 1) : ℕ) : ℝ≥0∞) + ((ν - 1 : ℕ) : ℝ≥0∞) = (m : ℝ≥0∞) := by
              exact_mod_cast (show m - (ν - 1) + (ν - 1) = m by omega)
            have hsub_eq : (m : ℝ≥0∞) - ((ν - 1 : ℕ) : ℝ≥0∞) = ((m - (ν - 1) : ℕ) : ℝ≥0∞) := by
              rw [← hm_eq, ENNReal.add_sub_cancel_right (ENNReal.natCast_ne_top (ν - 1))]
            have hcoe_m : ENat.toENNReal (WithTop.some m) = (m : ℝ≥0∞) := ENat.toENNReal_coe m
            rw [hcoe_m, hsub_eq]
            exact Nat.cast_le.mpr (by omega)
      _ ≤ ∫⁻ ω in E, (ENat.toENNReal (T ω) - ((ν - 1 : ℕ) : ℝ≥0∞)) ∂(Pν ν) :=
          lintegral_mono_set hFE
      _ ≤ essSup (Pν ν)⁻[fun ω ↦ ENat.toENNReal (T ω) - ((ν - 1 : ℕ) : ℝ≥0∞) | ℱ (ν - 1)]
            (Pν ν) * Pν ν E :=
          le_essSup_condLExp (ℱ.le (ν - 1))
            (fun ω ↦ ENat.toENNReal (T ω) - ((ν - 1 : ℕ) : ℝ≥0∞)) hE_meas
      _ ≤ lordenDelay ℱ Pν T * Pν ν E := by
          gcongr
          rw [lordenDelay_def]
          exact le_iSup_of_le ν (le_iSup_of_le hν le_rfl)
  have hE_cover : E ⊆ B₁ ∪ (E ∩ Tail) ∪ F := by
    intro ω hω
    by_cases hF : ω ∈ F
    · exact Or.inr hF
    · have hlt : T ω < ((ν + n : ℕ) : WithTop ℕ) := not_le.mp hF
      cases hτ : T ω with
      | top => rw [hτ] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      | coe m =>
        have hω' : (ν : WithTop ℕ) ≤ (m : WithTop ℕ) := by simpa [E, hτ] using hω
        have hlt' : (m : WithTop ℕ) < ((ν + n : ℕ) : WithTop ℕ) := by simpa [hτ] using hlt
        have hm1 : ν ≤ m := by exact_mod_cast hω'
        have hm2 : m < ν + n := by exact_mod_cast hlt'
        set t : ℕ := m - ν
        have ht : t < n := by omega
        by_cases hZ : Z ν t ω ≤ I * (1 + δ) * n
        · refine Or.inl (Or.inl ?_)
          simp only [B₁, Set.mem_iUnion, Finset.mem_range]
          refine ⟨t, ht, ?_, hZ⟩
          have hm_eq : m = ν + t := by omega
          rw [hτ, ← hm_eq]
          rfl
        · refine Or.inl (Or.inr ⟨hω, t, ht, not_le.mp hZ⟩)
  have hE_sum : Pν ν E ≤ Pν ν B₁ + Pν ν (E ∩ Tail) + Pν ν F :=
    (measure_mono hE_cover).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))
  let a : ℝ≥0∞ := ENNReal.ofReal ((1 - p) / 2)
  have h_n_mul_E : (n : ℝ≥0∞) * Pν ν E ≤
      ((n : ℝ≥0∞) * a + (n : ℝ≥0∞) * a + lordenDelay ℱ Pν T) * Pν ν E := by
    have hB₁_a : Pν ν B₁ ≤ a * Pν ν E := by
      refine hB₁_le.trans ?_
      have := ENNReal.ofReal_le_ofReal hexp_bound
      gcongr
    calc (n : ℝ≥0∞) * Pν ν E
        ≤ (n : ℝ≥0∞) * (Pν ν B₁ + Pν ν (E ∩ Tail) + Pν ν F) := by gcongr
      _ = (n : ℝ≥0∞) * Pν ν B₁ + (n : ℝ≥0∞) * Pν ν (E ∩ Tail) + (n : ℝ≥0∞) * Pν ν F := by ring
      _ ≤ (n : ℝ≥0∞) * (a * Pν ν E) + (n : ℝ≥0∞) * (a * Pν ν E) +
            lordenDelay ℱ Pν T * Pν ν E := by gcongr
      _ = ((n : ℝ≥0∞) * a + (n : ℝ≥0∞) * a + lordenDelay ℱ Pν T) * Pν ν E := by ring
  have h_cancel : (n : ℝ≥0∞) ≤ (n : ℝ≥0∞) * a + (n : ℝ≥0∞) * a + lordenDelay ℱ Pν T :=
    (ENNReal.mul_le_mul_iff_left hPE_pos.ne' hPE_ne_top).mp h_n_mul_E
  have h1mp_nn : 0 ≤ (1 - p) / 2 := by linarith
  have h_split : (n : ℝ≥0∞) =
      ((n : ℝ≥0∞) * a + (n : ℝ≥0∞) * a) + ENNReal.ofReal (n * p) := by
    have hreal : (n : ℝ) = ((n : ℝ) * ((1 - p) / 2) + (n : ℝ) * ((1 - p) / 2)) + n * p := by
      ring
    calc (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast (n := n)).symm
      _ = ENNReal.ofReal (((n : ℝ) * ((1 - p) / 2) + (n : ℝ) * ((1 - p) / 2)) + n * p) := by
          rw [← hreal]
      _ = ENNReal.ofReal ((n : ℝ) * ((1 - p) / 2)) + ENNReal.ofReal ((n : ℝ) * ((1 - p) / 2)) +
            ENNReal.ofReal (n * p) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ((n : ℝ≥0∞) * a + (n : ℝ≥0∞) * a) + ENNReal.ofReal (n * p) := by
          simp [a, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  conv_lhs at h_cancel => rw [h_split]
  have hfin_left : (n : ℝ≥0∞) * a + (n : ℝ≥0∞) * a ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top⟩
  exact (ENNReal.add_le_add_iff_left hfin_left).mp h_cancel

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

/-- **Theorem 1 (`th:LB`, procedure-wise uniform version, `paper.tex:345`)**:
under `SupportEquiv`, `AssumpA1`, and `AssumpA2`, for every `θ : Θ` and `ε > 0`, there exists
`γ₀ > 1` **independent of `(A, T)`** such that every admissible procedure `(A, T) ∈ 𝒞_γ`
(`γ ≥ γ₀`) satisfies `(1 - ε) * (log γ / I^θ) ≤ 𝒥_θ(A, T)`. -/
theorem th_LB_proc
    [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv)
    (hA1 : AssumpA1 M) (hA2 : AssumpA2 M) (θ : Θ) :
    ∀ ε > 0, ∃ γ₀ > 1, ∀ γ ≥ γ₀,
      ∀ (A : ControlPolicy 𝓧 𝔸) (T : PathSpace 𝓧 → WithTop ℕ),
        inProcClass M γ A T →
        ENNReal.ofReal ((1 - ε) * (Real.log γ / maxKL M θ)) ≤ lordenCost M θ A T := by
  intro ε hε
  set I : ℝ := maxKL M θ
  have hI : 0 < I := maxKL_pos_of_assumpA2 hA2 θ
  by_cases hε1 : 1 ≤ ε
  · refine ⟨2, by norm_num, fun γ hγ A T _ ↦ ?_⟩
    have hlog_nn : 0 ≤ Real.log γ / I := div_nonneg (Real.log_nonneg (by linarith)) hI.le
    have hle0 : (1 - ε) * (Real.log γ / I) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog_nn
    rw [ENNReal.ofReal_eq_zero.mpr hle0]
    exact bot_le
  push Not at hε1
  rw [assumpA1_iff] at hA1
  obtain ⟨V, hV⟩ := hA1
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  set r : ℝ := (1 - ε) * (1 + δ)
  have hr_pos : 0 < r := mul_pos (sub_pos.mpr hε1) (by positivity)
  have hr_lt1 : r < 1 := by dsimp [r, δ]; nlinarith [sq_nonneg ε]
  set s : ℝ := (1 + r) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hs_pos : 0 < s := by dsimp [s]; linarith
  set p : ℝ := (1 + r / s) / 2
  have hrs1 : r / s < 1 := (div_lt_one hs_pos).mpr hrs
  have hrsp : r / s < p := by dsimp [p]; linarith
  have hp1 : p < 1 := by dsimp [p]; linarith
  have hp_pos : 0 < p := by
    have : 0 < r / s := div_pos hr_pos hs_pos
    dsimp [p]; linarith
  have h1mp_pos : 0 < (1 - p) / 2 := by linarith
  set N₀ : ℕ := Nat.ceil (V / ((I * δ) ^ 2 * ((1 - p) / 2))) + 1
  have h_exp_tendsto : Tendsto
      (fun x : ℝ ↦ s / (I * (1 + δ)) * (x * Real.exp (-(1 - s) * x))) atTop (𝓝 0) := by
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
    have hpow : Tendsto (fun x : ℝ ↦ (1 - s) * (x * Real.exp (-(1 - s) * x))) atTop (𝓝 0) := by
      refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop h1s_pos)).congr fun x ↦ ?_
      simp only [Function.comp_apply, id_eq, pow_one, mul_assoc, neg_mul]
    have hmul := (hpow.const_mul (s / (I * (1 + δ)) / (1 - s))).congr fun x ↦ by
      rw [← mul_assoc, div_mul_cancel₀ _ h1s_pos.ne']
    simpa using hmul
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp h_exp_tendsto ((1 - p) / 2) h1mp_pos
  set c_den : ℝ := I * (1 + δ)
  have hc_den_pos : 0 < c_den := by positivity
  have hdiff_pos : 0 < (p * s - r) / c_den := by
    have : 0 < p * s - r := by
      have : r = (r / s) * s := (div_mul_cancel₀ r hs_pos.ne').symm
      nlinarith
    exact div_pos this hc_den_pos
  set X₀ : ℝ := max (max M₀ ((N₀ + 1 : ℝ) * c_den / s))
    (max (p / ((p * s - r) / c_den)) 1)
  have hX₀_pos : 0 < X₀ :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Real.exp X₀, Real.one_lt_exp_iff.mpr hX₀_pos, fun γ hγ A T hAT ↦ ?_⟩
  have hγ_pos : 0 < γ := lt_of_lt_of_le (Real.exp_pos X₀) hγ
  have hlog_ge : X₀ ≤ Real.log γ := (Real.le_log_iff_exp_le hγ_pos).mpr hγ
  have hM₀_le : M₀ ≤ Real.log γ := (le_max_left _ _).trans ((le_max_left _ _).trans hlog_ge)
  have hN₀_le : (N₀ + 1 : ℝ) * c_den / s ≤ Real.log γ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hlog_ge)
  have hp_le : p / ((p * s - r) / c_den) ≤ Real.log γ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlog_ge)
  have h1_le_log : 1 ≤ Real.log γ := (le_max_right _ _).trans ((le_max_right _ _).trans hlog_ge)
  set n : ℕ := Nat.floor (s * Real.log γ / c_den)
  have hn_ge_N₀ : N₀ ≤ n := by
    have h1 : (N₀ : ℝ) + 1 ≤ s * Real.log γ / c_den := by
      rw [le_div_iff₀ hc_den_pos]
      have h2 := mul_le_mul_of_nonneg_left hN₀_le hs_pos.le
      rw [mul_div_cancel₀ _ hs_pos.ne'] at h2
      linarith
    have hlt : (N₀ : ℝ) < (n : ℝ) := lt_of_le_of_lt (by linarith) (Nat.sub_one_lt_floor _)
    exact_mod_cast hlt.le
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn_ge_N₀
  have hn_le_real : (n : ℝ) ≤ s * Real.log γ / c_den := Nat.floor_le (by positivity)
  have hn_ge_real : s * Real.log γ / c_den - 1 ≤ (n : ℝ) := (Nat.sub_one_lt_floor _).le
  have hexp_bound : Real.exp (I * (1 + δ) * n) * n / γ ≤ (1 - p) / 2 := by
    have h1 : I * (1 + δ) * n ≤ s * Real.log γ := by
      calc I * (1 + δ) * n = c_den * n := rfl
        _ ≤ c_den * (s * Real.log γ / c_den) := mul_le_mul_of_nonneg_left hn_le_real hc_den_pos.le
        _ = s * Real.log γ := mul_div_cancel₀ _ hc_den_pos.ne'
    have hγ_eq : γ = Real.exp (Real.log γ) := (Real.exp_log hγ_pos).symm
    have hlog_nn : 0 ≤ Real.log γ := zero_le_one.trans h1_le_log
    have h3 : Real.exp (I * (1 + δ) * n) * n / γ ≤
        s / c_den * (Real.log γ * Real.exp (-(1 - s) * Real.log γ)) := by
      calc Real.exp (I * (1 + δ) * n) * n / γ
          ≤ Real.exp (s * Real.log γ) * (s * Real.log γ / c_den) / Real.exp (Real.log γ) := by
            conv_rhs => rw [← hγ_eq]
            gcongr
        _ = s / c_den * (Real.log γ * (Real.exp (s * Real.log γ) / Real.exp (Real.log γ))) := by
            ring
        _ = s / c_den * (Real.log γ * Real.exp (-(1 - s) * Real.log γ)) := by
            rw [← Real.exp_sub]; congr 3; ring
    have hdist := hM₀ (Real.log γ) hM₀_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact h3.trans hdist.le
  have htail_n : ∀ ν, 1 ≤ ν →
      essSup (Ppost M ν θ A)⁻[
          {ω | ∃ t < n, I * (1 + δ) * n < llrPartialSum M θ A ν t ω}.indicator 1 |
          obsFiltration 𝓧 (ν - 1)] (Ppost M ν θ A) ≤
        ENNReal.ofReal ((1 - p) / 2) := fun ν hν ↦ by
    refine (condTail_llrPartialSum_le hsupp hA2 hV θ A hν hn1 hδ).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hId_pos : 0 < (I * δ) ^ 2 := sq_pos_of_pos (mul_pos hI hδ)
    have h_ceil : V / ((I * δ) ^ 2 * ((1 - p) / 2)) ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_add_right _ 1) hn_ge_N₀))
    rw [div_le_iff₀ (mul_pos hId_pos hn_pos)]
    have h_mul := mul_le_mul_of_nonneg_left h_ceil (mul_pos hId_pos h1mp_pos).le
    have h_eq : (I * δ) ^ 2 * ((1 - p) / 2) * (V / ((I * δ) ^ 2 * ((1 - p) / 2))) = V := by
      field_simp
    linarith
  have hnp_le : ENNReal.ofReal ((n : ℝ) * p) ≤ lordenCost M θ A T := by
    rw [inProcClass_def] at hAT
    rw [lordenCost_def]
    exact lordenDelay_window_step hp_pos.le hp1 hγ_pos hAT.1 hAT.2
      (fun ν t hν ↦ measurable_llrPartialSum M θ A hν t)
      (fun ν hν E hE ↦ Ppost_eq_Pinf_on_obsFiltration M θ A hν hE)
      (fun ν t hν C hC ↦ (Ppost_eq_lintegral_exp_llrPartialSum hsupp θ A hν t hC).le)
      hexp_bound htail_n
  have htarget_le_np : (1 - ε) * (Real.log γ / I) ≤ (n : ℝ) * p := by
    have h1 : (1 - ε) * (Real.log γ / I) = r * Real.log γ / c_den := by
      dsimp [r, c_den]; field_simp
    have h2 : p ≤ (p * s - r) / c_den * Real.log γ := by
      have := mul_le_mul_of_nonneg_left hp_le hdiff_pos.le
      rwa [mul_div_cancel₀ _ hdiff_pos.ne'] at this
    have h3 : (p * s - r) / c_den * Real.log γ - p =
        (s * Real.log γ / c_den - 1) * p - r * Real.log γ / c_den := by
      ring
    calc (1 - ε) * (Real.log γ / I)
        = r * Real.log γ / c_den := h1
      _ ≤ (s * Real.log γ / c_den - 1) * p := by linarith
      _ ≤ (n : ℝ) * p := mul_le_mul_of_nonneg_right hn_ge_real hp_pos.le
  exact (ENNReal.ofReal_le_ofReal htarget_le_np).trans hnp_le

/-- **Theorem 1 (`th:LB`, `paper.tex:345`)**:
under `SupportEquiv`, `AssumpA1`, and `AssumpA2`, for every `θ : Θ`,
`inf_{(A, T) ∈ 𝒞_γ} 𝒥_θ(A, T) ≥ (1 - o(1)) log γ / I^θ` as `γ → ∞`. -/
theorem th_LB
    [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv)
    (hA1 : AssumpA1 M) (hA2 : AssumpA2 M) (θ : Θ) :
    ∀ ε > 0, ∃ γ₀ > 1, ∀ γ ≥ γ₀,
      ENNReal.ofReal ((1 - ε) * (Real.log γ / maxKL M θ)) ≤ optDelay M γ θ := by
  intro ε hε
  obtain ⟨γ₀, hγ₀, hbound⟩ := th_LB_proc hsupp hA1 hA2 θ ε hε
  refine ⟨γ₀, hγ₀, fun γ hγ ↦ ?_⟩
  rw [optDelay_def]
  exact le_iInf fun A ↦ le_iInf fun T ↦ le_iInf fun hAT ↦ hbound γ hγ A T hAT

end UniversalLowerBound

end Papers.arxiv_2310_17223
