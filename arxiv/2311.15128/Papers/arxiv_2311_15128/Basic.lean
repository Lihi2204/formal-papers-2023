module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection With Post-Change Density Estimation", arXiv:2311.15128,
   https://arxiv.org/abs/2311.15128, DOI: https://doi.org/10.1109/tit.2024.3418379. Original
   paper copyright (c) 2024 Yuchen Liang, Venugopal V. Veeravalli, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Salicru
public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Independence.InfinitePi

import TauCeti.Probability.Density

/-!
# Observation Spaces, Filtrations, Sequence Laws, and KL Divergence for Quickest Detection

Foundational probability spaces on $\mathbb{R}^d$, canonical observation filtrations
$(\mathcal{F}_n)_{n \ge 0}$, probability density measures, i.i.d. and change-point product laws
$\mathbb{P}_\infty$ and $\mathbb{P}_\nu$, shift operators, Kullback–Leibler divergence
$D(p \Vert q)$, and extended log-likelihood ratios for non-parametric quickest change detection.

## Main declarations

* `Papers.arxiv_2311_15128.seqObs`, `Papers.arxiv_2311_15128.obsFiltration`,
  `Papers.arxiv_2311_15128.seqShift`.
* `Papers.arxiv_2311_15128.IsProbDensity`, `Papers.arxiv_2311_15128.densityMeasure`,
  `Papers.arxiv_2311_15128.ae_pos_of_isProbDensity`,
  `Papers.arxiv_2311_15128.iidSeqMeasure`,
  `Papers.arxiv_2311_15128.changePointMeasure`.
* `Papers.arxiv_2311_15128.densityKLDiv`,
  `Papers.arxiv_2311_15128.toReal_densityKLDiv_eq_setIntegral_support`,
  `Papers.arxiv_2311_15128.erealLogRatio`, `Papers.arxiv_2311_15128.exp_erealLogRatio`.

## Source correspondence

From `main.tex`:

* `\label{sec:de_property}` (lines 148–151): `IsProbDensity`, `densityMeasure`, `iidSeqMeasure`,
  `densityKLDiv`, `toReal_densityKLDiv_eq_setIntegral_support`, `erealLogRatio`.
* `\label{sec:qcd_loo}` (lines 303–306): `seqObs`, `obsFiltration`, `changePointMeasure`,
  `seqShift`, pre-change filtration trim coincidence, and post-change shift independence.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)

/-! ### 1. Canonical observation space, filtrations, densities, and sequence laws -/

section ObservationSpace

/-- Paper-1-indexed coordinate observation `X_n(ω) = ω (n - 1)` on `ℕ → ℝ^d`. -/
def seqObs (d : ℕ) (n : ℕ) (ω : TrajSpace d) : ObsSpace d := ω (n - 1)

theorem seqObs_def (d n : ℕ) (ω : TrajSpace d) : seqObs d n ω = ω (n - 1) := rfl

@[simp, grind =] theorem seqObs_zero (d : ℕ) (ω : TrajSpace d) : seqObs d 0 ω = ω 0 := rfl
@[simp, grind =] theorem seqObs_one (d : ℕ) (ω : TrajSpace d) : seqObs d 1 ω = ω 0 := rfl
@[simp, grind =] theorem seqObs_succ (d k : ℕ) (ω : TrajSpace d) : seqObs d (k + 1) ω = ω k := rfl

/-- Coordinate projection `seqObs d n` is measurable for every `d, n : ℕ`. -/
@[fun_prop] theorem measurable_seqObs (d n : ℕ) : Measurable (seqObs d n) :=
  measurable_pi_apply (n - 1)

/-- Canonical observation filtration `ℱ_n = σ(X_1, …, X_n)` with `ℱ_0 = ⊥`. -/
def obsFiltration (d : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (TrajSpace d)) :=
  prefixFiltration (fun k (ω : TrajSpace d) ↦ ω k) measurable_pi_apply

theorem obsFiltration_def (d : ℕ) :
    obsFiltration d = prefixFiltration (fun k (ω : TrajSpace d) ↦ ω k) measurable_pi_apply := rfl

@[simp, grind =] theorem obsFiltration_zero (d : ℕ) : obsFiltration d 0 = ⊥ :=
  prefixFiltration_zero _ _

/-- Coordinate `ω k` is measurable with respect to `obsFiltration d n` whenever `k < n`. -/
theorem measurable_eval_obsFiltration {d k n : ℕ} (hk : k < n) :
    Measurable[obsFiltration d n] (fun ω : TrajSpace d ↦ ω k) :=
  measurable_prefixFiltration_of_lt _ _ hk

/-- `seqObs d ℓ` is measurable with respect to `obsFiltration d n` whenever `1 ≤ ℓ ≤ n`. -/
theorem measurable_seqObs_obsFiltration {d ℓ n : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    Measurable[obsFiltration d n] (seqObs d ℓ) :=
  measurable_eval_obsFiltration (by omega)

/-- The supremum `⨆ n, obsFiltration d n` equals the full product `σ`-algebra `ℱ_∞`. -/
theorem iSup_obsFiltration_eq_top (d : ℕ) :
    (⨆ n, obsFiltration d n) = (inferInstance : MeasurableSpace (TrajSpace d)) := by
  refine le_antisymm (iSup_le (obsFiltration d).le) (iSup_le fun k ↦ ?_)
  exact (measurable_prefixFiltration_succ _ _ k).comap_le.trans (le_iSup (obsFiltration d) (k + 1))

/-- Sequence shift `(seqShift s ω) k = ω (s + k)` advancing a trajectory by `s` steps. -/
def seqShift {α : Type*} (s : ℕ) (ω : ℕ → α) (k : ℕ) : α := ω (s + k)

theorem seqShift_def {α : Type*} (s : ℕ) (ω : ℕ → α) (k : ℕ) : seqShift s ω k = ω (s + k) := rfl

@[simp, grind =] theorem seqShift_apply {α : Type*} (s : ℕ) (ω : ℕ → α) (k : ℕ) :
    seqShift s ω k = ω (s + k) := rfl

@[simp, grind =] theorem seqShift_zero {α : Type*} (ω : ℕ → α) : seqShift 0 ω = ω := by
  ext k; simp

/-- `seqShift s` is measurable with respect to the product `σ`-algebra. -/
@[fun_prop] theorem measurable_seqShift {α : Type*} [MeasurableSpace α] (s : ℕ) :
    Measurable (seqShift (α := α) s) :=
  Measurable.of_eval fun k ↦ measurable_pi_apply (s + k)

private lemma measurable_pi_of_eval {α ι : Type*} {π : ι → Type*} (mα : MeasurableSpace α)
    [∀ i, MeasurableSpace (π i)] {g : α → ∀ i, π i}
    (hg : ∀ i, Measurable[mα] (fun a ↦ g a i)) : Measurable[mα] g :=
  @Measurable.of_eval α ι π mα _ g hg

private lemma obsFiltration_eq_comap_restrict (d m : ℕ) :
    obsFiltration d m = MeasurableSpace.comap (Finset.range m).restrict inferInstance := by
  refine le_antisymm ?_ ?_
  · rw [obsFiltration_def, prefixFiltration_def]; refine iSup₂_le fun k hk ↦ ?_
    have heq : (fun ω : TrajSpace d ↦ ω k) =
        (fun g : Finset.range m → ObsSpace d ↦ g ⟨k, Finset.mem_range.mpr hk⟩) ∘
          (Finset.range m).restrict := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  · exact (measurable_pi_of_eval (obsFiltration d m) fun i : Finset.range m ↦
      measurable_eval_obsFiltration (Finset.mem_range.mp i.2)).comap_le

end ObservationSpace

section DensitiesAndSequenceLaws

/-- A real-valued function `p : α → ℝ` is a probability density with respect to `μ` if it is
measurable, everywhere nonnegative, `μ`-integrable, and integrates to `1`. -/
def IsProbDensity {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : α → ℝ) : Prop :=
  Measurable p ∧ (∀ x, 0 ≤ p x) ∧ Integrable p μ ∧ ∫ x, p x ∂μ = 1

theorem isProbDensity_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : α → ℝ) :
    IsProbDensity μ p = (Measurable p ∧ (∀ x, 0 ≤ p x) ∧ Integrable p μ ∧ ∫ x, p x ∂μ = 1) := rfl

@[simp, grind =] theorem isProbDensity_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : α → ℝ} :
    IsProbDensity μ p ↔ Measurable p ∧ (∀ x, 0 ≤ p x) ∧ Integrable p μ ∧ ∫ x, p x ∂μ = 1 :=
  Iff.rfl

/-- Measurability projection of `IsProbDensity`. -/
theorem IsProbDensity.measurable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    (hp : IsProbDensity μ p) : Measurable p := hp.1

/-- Pointwise nonnegativity projection of `IsProbDensity`. -/
theorem IsProbDensity.nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    (hp : IsProbDensity μ p) (x : α) : 0 ≤ p x := hp.2.1 x

/-- Integrability projection of `IsProbDensity`. -/
theorem IsProbDensity.integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    (hp : IsProbDensity μ p) : Integrable p μ := hp.2.2.1

/-- Unit-integral projection of `IsProbDensity`. -/
theorem IsProbDensity.integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    (hp : IsProbDensity μ p) : ∫ x, p x ∂μ = 1 := hp.2.2.2

/-- Every `IsProbDensity μ p` induces an upstream `InformationTheory.IsProbDensity μ p`. -/
theorem IsProbDensity.toInformationTheory {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → ℝ} (hp : IsProbDensity μ p) : InformationTheory.IsProbDensity μ p :=
  InformationTheory.isProbDensity_iff.mpr
    ⟨hp.measurable.aemeasurable, Eventually.of_forall hp.nonneg, hp.integrable, hp.integral_eq_one⟩

/-- Equivalence between `IsProbDensity μ p` and upstream `InformationTheory.IsProbDensity μ p`
strengthened by global measurability and pointwise nonnegativity. -/
theorem isProbDensity_iff_informationTheory {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → ℝ} :
    IsProbDensity μ p ↔ InformationTheory.IsProbDensity μ p ∧ Measurable p ∧ ∀ x, 0 ≤ p x :=
  ⟨fun hp ↦ ⟨hp.toInformationTheory, hp.measurable, hp.nonneg⟩,
    fun ⟨hinfo, hm, hnn⟩ ↦ ⟨hm, hnn, hinfo.integrable, hinfo.integral_eq_one⟩⟩

/-- The measure `μ.withDensity (fun x ↦ ENNReal.ofReal (p x))` with density `p` relative to `μ`. -/
noncomputable def densityMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : α → ℝ) :
    Measure α := μ.withDensity (fun x ↦ ENNReal.ofReal (p x))

theorem densityMeasure_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : α → ℝ) :
    densityMeasure μ p = μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) := rfl

/-- `densityMeasure μ p` is absolutely continuous with respect to `μ`. -/
theorem densityMeasure_absolutelyContinuous {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : α → ℝ) : densityMeasure μ p ≪ μ := withDensity_absolutelyContinuous _ _

/-- If `IsProbDensity μ p` holds, then `densityMeasure μ p` is a probability measure. -/
theorem IsProbDensity.isProbabilityMeasure_densityMeasure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : α → ℝ} (hp : IsProbDensity μ p) :
    IsProbabilityMeasure (densityMeasure μ p) where
  measure_univ := by
    rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp.integrable (ae_of_all _ hp.nonneg),
      hp.integral_eq_one, ENNReal.ofReal_one]

/-- Under `densityMeasure μ p`, a probability density `p` is almost everywhere strictly positive. -/
theorem ae_pos_of_isProbDensity {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    (hp : IsProbDensity μ p) : ∀ᵐ x ∂densityMeasure μ p, 0 < p x := by
  rw [ae_iff]
  have hs : MeasurableSet {x : α | ¬ 0 < p x} := by
    simp_rw [not_lt]; exact measurableSet_le hp.measurable measurable_const
  rw [densityMeasure_def, withDensity_apply _ hs]
  exact (setLIntegral_congr_fun hs fun _ hx ↦ ENNReal.ofReal_eq_zero.mpr (not_lt.mp hx)).trans
    lintegral_zero

/-- Lebesgue integral against `densityMeasure μ p` for measurable `p` and `f`. -/
theorem lintegral_densityMeasure {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    (hp : Measurable p) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂densityMeasure μ p = ∫⁻ x, ENNReal.ofReal (p x) * f x ∂μ :=
  lintegral_withDensity_eq_lintegral_mul _ hp.ennreal_ofReal hf

/-- Integrability characterization under `densityMeasure μ p`. -/
theorem integrable_densityMeasure_iff {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure α} {p : α → ℝ}
    (hp : IsProbDensity μ p) {g : α → F} :
    Integrable g (densityMeasure μ p) ↔ Integrable (fun x ↦ p x • g x) μ :=
  TauCeti.Probability.integrable_withDensity_ofReal_iff hp.measurable.aemeasurable
    (ae_of_all _ hp.nonneg)

/-- Bochner integral rewrite under `densityMeasure μ p`. -/
theorem integral_densityMeasure {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure α} {p : α → ℝ}
    (hp : IsProbDensity μ p) (g : α → F) :
    ∫ x, g x ∂densityMeasure μ p = ∫ x, p x • g x ∂μ :=
  TauCeti.Probability.integral_withDensity_ofReal hp.measurable.aemeasurable
    (ae_of_all _ hp.nonneg) g

variable {d : ℕ} {μ : Measure (ObsSpace d)}

/-- Infinite i.i.d. sequence law on `ℕ → ℝ^d` with marginal density `p`. -/
noncomputable def iidSeqMeasure (μ : Measure (ObsSpace d)) (p : ObsSpace d → ℝ) :
    Measure (TrajSpace d) := Measure.infinitePi (fun _ : ℕ ↦ densityMeasure μ p)

theorem iidSeqMeasure_def (μ : Measure (ObsSpace d)) (p : ObsSpace d → ℝ) :
    iidSeqMeasure μ p = Measure.infinitePi (fun _ : ℕ ↦ densityMeasure μ p) := rfl

/-- If `IsProbDensity μ p` holds, then `iidSeqMeasure μ p` is a probability measure. -/
theorem IsProbDensity.isProbabilityMeasure_iidSeqMeasure {p : ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) : IsProbabilityMeasure (iidSeqMeasure μ p) := by
  let _ := hp.isProbabilityMeasure_densityMeasure; rw [iidSeqMeasure_def]; infer_instance

/-- Under `iidSeqMeasure μ p`, the coordinates `fun k ω ↦ ω k` are mutually independent. -/
theorem iIndepFun_iidSeqMeasure {p : ObsSpace d → ℝ} (hp : IsProbDensity μ p) :
    iIndepFun (fun k (ω : TrajSpace d) ↦ ω k) (iidSeqMeasure μ p) := by
  let _ := hp.isProbabilityMeasure_densityMeasure
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ densityMeasure μ p)
    (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

/-- Marginal distribution of coordinate `ω k` under `iidSeqMeasure μ p`. -/
theorem map_eval_iidSeqMeasure {p : ObsSpace d → ℝ} (hp : IsProbDensity μ p) (k : ℕ) :
    (iidSeqMeasure μ p).map (fun ω ↦ ω k) = densityMeasure μ p := by
  let _ := hp.isProbabilityMeasure_densityMeasure
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ densityMeasure μ p) k

/-- Marginal distribution of `seqObs d n` under `iidSeqMeasure μ p`. -/
theorem map_seqObs_iidSeqMeasure {p : ObsSpace d → ℝ} (hp : IsProbDensity μ p) (n : ℕ) :
    (iidSeqMeasure μ p).map (seqObs d n) = densityMeasure μ p :=
  map_eval_iidSeqMeasure hp (n - 1)

/-- Change-point sequence law `ℙ_ν`: pre-change observations `X_1, …, X_{ν-1}` follow
`densityMeasure μ p₀` and post-change `X_ν, X_{ν+1}, …` follow `densityMeasure μ p₁`. -/
noncomputable def changePointMeasure (μ : Measure (ObsSpace d)) (p₀ p₁ : ObsSpace d → ℝ)
    (ν : ℕ) : Measure (TrajSpace d) :=
  Measure.infinitePi (fun k : ℕ ↦ if k + 1 < ν then densityMeasure μ p₀ else densityMeasure μ p₁)

theorem changePointMeasure_def (μ : Measure (ObsSpace d)) (p₀ p₁ : ObsSpace d → ℝ) (ν : ℕ) :
    changePointMeasure μ p₀ p₁ ν = Measure.infinitePi
      (fun k : ℕ ↦ if k + 1 < ν then densityMeasure μ p₀ else densityMeasure μ p₁) := rfl

@[simp, grind =] theorem changePointMeasure_zero (μ : Measure (ObsSpace d))
    (p₀ p₁ : ObsSpace d → ℝ) : changePointMeasure μ p₀ p₁ 0 = iidSeqMeasure μ p₁ := by
  simp [changePointMeasure, iidSeqMeasure]

/-- At change-point `ν = 1`, `changePointMeasure μ p₀ p₁ 1` equals `iidSeqMeasure μ p₁`. -/
@[simp, grind =] theorem changePointMeasure_one (μ : Measure (ObsSpace d))
    (p₀ p₁ : ObsSpace d → ℝ) : changePointMeasure μ p₀ p₁ 1 = iidSeqMeasure μ p₁ := by
  simp [changePointMeasure, iidSeqMeasure]

private lemma isProbabilityMeasure_changePointFactor {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (ν k : ℕ) :
    IsProbabilityMeasure (if k + 1 < ν then densityMeasure μ p₀ else densityMeasure μ p₁) := by
  split_ifs <;> [exact hp₀.isProbabilityMeasure_densityMeasure;
    exact hp₁.isProbabilityMeasure_densityMeasure]

/-- `changePointMeasure μ p₀ p₁ ν` is a probability measure when `p₀, p₁` are probability
densities. -/
theorem isProbabilityMeasure_changePointMeasure {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (ν : ℕ) :
    IsProbabilityMeasure (changePointMeasure μ p₀ p₁ ν) := by
  let _ := isProbabilityMeasure_changePointFactor hp₀ hp₁ ν
  rw [changePointMeasure_def]; infer_instance

/-- Under `changePointMeasure μ p₀ p₁ ν`, coordinates `fun k ω ↦ ω k` are mutually independent. -/
theorem iIndepFun_changePointMeasure {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (ν : ℕ) :
    iIndepFun (fun k (ω : TrajSpace d) ↦ ω k) (changePointMeasure μ p₀ p₁ ν) := by
  let _ := isProbabilityMeasure_changePointFactor hp₀ hp₁ ν
  exact iIndepFun_infinitePi
    (P := fun k : ℕ ↦ if k + 1 < ν then densityMeasure μ p₀ else densityMeasure μ p₁)
    (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

/-- Marginal distribution of coordinate `ω k` under `changePointMeasure μ p₀ p₁ ν`. -/
theorem map_eval_changePointMeasure {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (ν k : ℕ) :
    (changePointMeasure μ p₀ p₁ ν).map (fun ω ↦ ω k) =
      if k + 1 < ν then densityMeasure μ p₀ else densityMeasure μ p₁ := by
  let _ := isProbabilityMeasure_changePointFactor hp₀ hp₁ ν
  exact Measure.infinitePi_map_eval _ k

/-- Pre-change marginal law: for `1 ≤ n < ν`, `seqObs d n` has law `densityMeasure μ p₀`. -/
theorem map_seqObs_changePointMeasure_of_lt {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) {n ν : ℕ} (hn1 : 1 ≤ n) (hnν : n < ν) :
    (changePointMeasure μ p₀ p₁ ν).map (seqObs d n) = densityMeasure μ p₀ := by
  change (changePointMeasure μ p₀ p₁ ν).map (fun ω ↦ ω (n - 1)) = densityMeasure μ p₀
  rw [map_eval_changePointMeasure hp₀ hp₁ ν (n - 1)]
  split_ifs with h
  · rfl
  · omega

/-- Post-change marginal law: for `ν ≤ n`, `seqObs d n` has law `densityMeasure μ p₁`. -/
theorem map_seqObs_changePointMeasure_of_ge {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) {n ν : ℕ} (hνn : ν ≤ n) :
    (changePointMeasure μ p₀ p₁ ν).map (seqObs d n) = densityMeasure μ p₁ := by
  change (changePointMeasure μ p₀ p₁ ν).map (fun ω ↦ ω (n - 1)) = densityMeasure μ p₁
  rw [map_eval_changePointMeasure hp₀ hp₁ ν (n - 1)]
  split_ifs with h
  · omega
  · rfl

/-- Pre-change event coincidence on `obsFiltration d (ν - 1)`-measurable events. -/
theorem changePointMeasure_eq_iidSeqMeasure_of_measurableSet {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (ν : ℕ) {A : Set (TrajSpace d)}
    (hA : MeasurableSet[obsFiltration d (ν - 1)] A) :
    changePointMeasure μ p₀ p₁ ν A = iidSeqMeasure μ p₀ A := by
  let _ := hp₀.isProbabilityMeasure_densityMeasure
  let _ := isProbabilityMeasure_changePointFactor hp₀ hp₁ ν
  rw [obsFiltration_eq_comap_restrict] at hA; obtain ⟨S, hS, rfl⟩ := hA
  rw [← Measure.map_apply (Finset.measurable_restrict _) hS,
    ← Measure.map_apply (Finset.measurable_restrict _) hS,
    changePointMeasure_def, iidSeqMeasure_def,
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  have hfun : (fun i : Finset.range (ν - 1) ↦
      if (i : ℕ) + 1 < ν then densityMeasure μ p₀ else densityMeasure μ p₁) =
      fun _ ↦ densityMeasure μ p₀ := by
    ext i : 1; have hi : (i : ℕ) < ν - 1 := Finset.mem_range.mp i.2
    split_ifs with h
    · rfl
    · omega
  rw [hfun]

/-- Pre-change filtration trim coincidence on `obsFiltration d (ν - 1)`. -/
theorem trim_changePointMeasure_obsFiltration {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (ν : ℕ) :
    (changePointMeasure μ p₀ p₁ ν).trim ((obsFiltration d).le (ν - 1)) =
      (iidSeqMeasure μ p₀).trim ((obsFiltration d).le (ν - 1)) := by
  refine @Measure.ext _ (obsFiltration d (ν - 1)) _ _ fun A hA ↦ ?_
  rw [trim_measurableSet_eq ((obsFiltration d).le (ν - 1)) hA,
    trim_measurableSet_eq ((obsFiltration d).le (ν - 1)) hA]
  exact changePointMeasure_eq_iidSeqMeasure_of_measurableSet hp₀ hp₁ ν hA

/-- Post-change shift law: for `ν ≤ m`, `seqShift (m - 1)` has law `iidSeqMeasure μ p₁`. -/
theorem map_seqShift_changePointMeasure {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) {ν m : ℕ} (hνm : ν ≤ m) :
    (changePointMeasure μ p₀ p₁ ν).map (seqShift (m - 1)) = iidSeqMeasure μ p₁ := by
  let _ := isProbabilityMeasure_changePointFactor hp₀ hp₁ ν
  change (changePointMeasure μ p₀ p₁ ν).map (fun ω k ↦ ω (m - 1 + k)) = iidSeqMeasure μ p₁
  rw [changePointMeasure_def,
    Measure.map_infinitePi_infinitePi_of_inj (add_right_injective (m - 1))]
  have hfun :
      (fun k : ℕ ↦ if m - 1 + k + 1 < ν then densityMeasure μ p₀ else densityMeasure μ p₁) =
        fun _ ↦ densityMeasure μ p₁ := by
    ext k : 1
    split_ifs with h
    · omega
    · rfl
  rw [hfun, iidSeqMeasure_def]

/-- Shift invariance of `iidSeqMeasure μ p` under `seqShift s`. -/
theorem map_seqShift_iidSeqMeasure {p : ObsSpace d → ℝ} (hp : IsProbDensity μ p) (s : ℕ) :
    (iidSeqMeasure μ p).map (seqShift s) = iidSeqMeasure μ p := by
  let _ := hp.isProbabilityMeasure_densityMeasure
  change (iidSeqMeasure μ p).map (fun ω k ↦ ω (s + k)) = iidSeqMeasure μ p
  rw [iidSeqMeasure_def, Measure.map_infinitePi_infinitePi_of_inj (add_right_injective s)]

/-- Prefix–tail independence whenever coordinates `fun k ω ↦ ω k` are mutually independent. -/
theorem indep_obsFiltration_seqShift_of_iIndepFun {P : Measure (TrajSpace d)}
    (hind : iIndepFun (fun k (ω : TrajSpace d) ↦ ω k) P) (s : ℕ) :
    Indep (obsFiltration d s) (MeasurableSpace.comap (seqShift s) inferInstance) P := by
  let mc : ℕ → MeasurableSpace (TrajSpace d) :=
    fun k ↦ MeasurableSpace.comap (fun ω ↦ ω k) inferInstance
  have hind_sup := indep_iSup_of_disjoint (fun k ↦ (measurable_pi_apply k).comap_le)
    hind.iIndep (Set.Iio_disjoint_Ici (le_rfl : s ≤ s))
  refine indep_of_indep_of_le hind_sup ?_ ?_
  · rw [obsFiltration_def, prefixFiltration_def]
    exact iSup₂_le fun k hk ↦ le_iSup₂_of_le k hk le_rfl
  · exact (measurable_pi_of_eval (⨆ k ∈ Set.Ici s, mc k)
      (g := seqShift (α := ObsSpace d) s) fun j ↦ Measurable.mono
        (comap_measurable (fun ω : TrajSpace d ↦ ω (s + j)))
        (le_iSup₂_of_le (s + j) (Nat.le_add_right s j) le_rfl) le_rfl).comap_le

/-- Under `changePointMeasure μ p₀ p₁ ν`, `seqShift (m - 1)` is independent of
`obsFiltration d (m - 1)`. -/
theorem indep_obsFiltration_seqShift_changePointMeasure {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (ν m : ℕ) :
    Indep (obsFiltration d (m - 1)) (MeasurableSpace.comap (seqShift (m - 1)) inferInstance)
      (changePointMeasure μ p₀ p₁ ν) :=
  indep_obsFiltration_seqShift_of_iIndepFun (iIndepFun_changePointMeasure hp₀ hp₁ ν) (m - 1)

/-- Under `iidSeqMeasure μ p`, `seqShift s` is independent of `obsFiltration d s`. -/
theorem indep_obsFiltration_seqShift_iidSeqMeasure {p : ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) (s : ℕ) :
    Indep (obsFiltration d s) (MeasurableSpace.comap (seqShift s) inferInstance)
      (iidSeqMeasure μ p) :=
  indep_obsFiltration_seqShift_of_iIndepFun (iIndepFun_iidSeqMeasure hp) s

end DensitiesAndSequenceLaws

/-! ### 2. Kullback–Leibler divergence and extended log-likelihood ratios -/

section KLAndLogRatio

/-- Measure-theoretic KL divergence `D(p ‖ q) ∈ ℝ≥0∞` between densities `p` and `q` over `μ`. -/
noncomputable def densityKLDiv {α : Type*} [MeasurableSpace α] (μ : Measure α) (p q : α → ℝ) :
    ℝ≥0∞ := InformationTheory.klDiv (densityMeasure μ p) (densityMeasure μ q)

theorem densityKLDiv_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (p q : α → ℝ) :
    densityKLDiv μ p q = InformationTheory.klDiv (densityMeasure μ p) (densityMeasure μ q) := rfl

/-- `(densityKLDiv μ p q).toReal` is nonnegative. -/
theorem toReal_densityKLDiv_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α) (p q : α → ℝ) :
    0 ≤ (densityKLDiv μ p q).toReal := ENNReal.toReal_nonneg

/-- Diagonal vanishing `densityKLDiv μ p p = 0` for any probability density `p`. -/
theorem IsProbDensity.densityKLDiv_self {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → ℝ} (hp : IsProbDensity μ p) : densityKLDiv μ p p = 0 := by
  let _ := hp.isProbabilityMeasure_densityMeasure; exact InformationTheory.klDiv_self _

/-- For probability densities `p, q`, `densityKLDiv μ p q = 0` iff their density measures match. -/
theorem densityKLDiv_eq_zero_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : α → ℝ}
    (hp : IsProbDensity μ p) (hq : IsProbDensity μ q) :
    densityKLDiv μ p q = 0 ↔ densityMeasure μ p = densityMeasure μ q := by
  let _ := hp.isProbabilityMeasure_densityMeasure
  let _ := hq.isProbabilityMeasure_densityMeasure
  exact InformationTheory.klDiv_eq_zero_iff

/-- Over `σ`-finite `μ`, `densityKLDiv μ p q = 0` for densities `p, q` iff `p =ᵐ[μ] q`. -/
theorem densityKLDiv_eq_zero_iff_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {p q : α → ℝ} (hp : IsProbDensity μ p) (hq : IsProbDensity μ q) :
    densityKLDiv μ p q = 0 ↔ p =ᵐ[μ] q := by
  rw [densityKLDiv_eq_zero_iff hp hq, densityMeasure_def, densityMeasure_def,
    withDensity_eq_iff_of_sigmaFinite hp.measurable.ennreal_ofReal.aemeasurable
      hq.measurable.ennreal_ofReal.aemeasurable]
  refine ⟨fun h ↦ h.mono fun x hx ↦ ?_, fun h ↦ h.mono fun x hx ↦ by dsimp only; rw [hx]⟩
  simpa [ENNReal.toReal_ofReal (hp.nonneg x), ENNReal.toReal_ofReal (hq.nonneg x)] using
    congrArg ENNReal.toReal hx

/-- Finiteness of `densityKLDiv μ p q` implies `densityMeasure μ p ≪ densityMeasure μ q`. -/
theorem absolutelyContinuous_of_densityKLDiv_ne_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : α → ℝ} (hfin : densityKLDiv μ p q ≠ ⊤) :
    densityMeasure μ p ≪ densityMeasure μ q :=
  (InformationTheory.klDiv_ne_top_iff.mp hfin).1

/-- Finiteness of `densityKLDiv μ p q` for probability density `q` implies `0 < q x` almost
everywhere under `densityMeasure μ p`. -/
theorem ae_pos_right_of_densityKLDiv_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ} (hq : IsProbDensity μ q) (hfin : densityKLDiv μ p q ≠ ⊤) :
    ∀ᵐ x ∂densityMeasure μ p, 0 < q x :=
  (absolutelyContinuous_of_densityKLDiv_ne_top hfin).ae_le (ae_pos_of_isProbDensity hq)

private lemma llr_densityMeasure_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {p q : α → ℝ} (hp : IsProbDensity μ p) (hq : IsProbDensity μ q)
    (hac : densityMeasure μ p ≪ densityMeasure μ q) :
    llr (densityMeasure μ p) (densityMeasure μ q) =ᵐ[densityMeasure μ p]
      fun x ↦ Real.log (p x / q x) := by
  let P := densityMeasure μ p; let Q := densityMeasure μ q
  let _ := hp.isProbabilityMeasure_densityMeasure
  let _ := hq.isProbabilityMeasure_densityMeasure
  have hPμ : P ≪ μ := densityMeasure_absolutelyContinuous μ p
  filter_upwards [hPμ.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := μ) hac),
    hPμ.ae_le (Measure.rnDeriv_withDensity μ hp.measurable.ennreal_ofReal),
    hPμ.ae_le (Measure.rnDeriv_withDensity μ hq.measurable.ennreal_ofReal),
    ae_pos_of_isProbDensity hp, hac.ae_le (ae_pos_of_isProbDensity hq)] with
    x hmul hpx hqx hp_pos hq_pos
  change P.rnDeriv Q x * Q.rnDeriv μ x = P.rnDeriv μ x at hmul
  rw [show Q.rnDeriv μ x = ENNReal.ofReal (q x) from hqx,
    show P.rnDeriv μ x = ENNReal.ofReal (p x) from hpx, mul_comm] at hmul
  have hrn : P.rnDeriv Q x = ENNReal.ofReal (p x / q x) := by
    rw [ENNReal.ofReal_div_of_pos hq_pos,
      ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top]
    exact hmul
  rw [llr_def]; dsimp only; rw [hrn, ENNReal.toReal_ofReal (div_pos hp_pos hq_pos).le]

/-- When `densityKLDiv μ p q ≠ ⊤` over `σ`-finite `μ`, `x ↦ Real.log (p x / q x)` is integrable
under `densityMeasure μ p` and `(densityKLDiv μ p q).toReal` equals its expectation. -/
theorem toReal_densityKLDiv_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {p q : α → ℝ} (hp : IsProbDensity μ p) (hq : IsProbDensity μ q)
    (hfin : densityKLDiv μ p q ≠ ⊤) :
    Integrable (fun x ↦ Real.log (p x / q x)) (densityMeasure μ p) ∧
      (densityKLDiv μ p q).toReal = ∫ x, Real.log (p x / q x) ∂densityMeasure μ p := by
  let _ := hp.isProbabilityMeasure_densityMeasure
  let _ := hq.isProbabilityMeasure_densityMeasure
  obtain ⟨hac, hint⟩ := InformationTheory.klDiv_ne_top_iff.mp hfin
  have hllr := llr_densityMeasure_ae_eq hp hq hac
  refine ⟨hint.congr hllr, ?_⟩
  rw [densityKLDiv_def, InformationTheory.toReal_klDiv_of_measure_eq hac (by simp)]
  exact integral_congr_ae hllr

/-- Integral representation of `(densityKLDiv μ p q).toReal` over `Function.support p`. -/
theorem toReal_densityKLDiv_eq_setIntegral_support {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {p q : α → ℝ} (hp : IsProbDensity μ p) (hq : IsProbDensity μ q)
    (hfin : densityKLDiv μ p q ≠ ⊤) :
    (densityKLDiv μ p q).toReal = ∫ x in Function.support p, Real.log (p x / q x) * p x ∂μ := by
  rw [(toReal_densityKLDiv_eq_integral hp hq hfin).2, integral_densityMeasure hp]
  simp_rw [smul_eq_mul, mul_comm (p _)]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [Function.notMem_support.mp hx, mul_zero]).symm

/-- Extended log-likelihood ratio `ENNReal.log (ENNReal.ofReal num / ENNReal.ofReal den)`. -/
noncomputable def erealLogRatio (num den : ℝ) : EReal :=
  ENNReal.log (ENNReal.ofReal num / ENNReal.ofReal den)

theorem erealLogRatio_def (num den : ℝ) :
    erealLogRatio num den = ENNReal.log (ENNReal.ofReal num / ENNReal.ofReal den) := rfl

/-- For `0 < num` and `0 < den`, `erealLogRatio num den` coerces `Real.log (num / den)`. -/
theorem erealLogRatio_of_pos {num den : ℝ} (hnum : 0 < num) (hden : 0 < den) :
    erealLogRatio num den = ((Real.log (num / den) : ℝ) : EReal) := by
  rw [erealLogRatio_def, ← ENNReal.ofReal_div_of_pos hden,
    ENNReal.log_ofReal_of_pos (div_pos hnum hden)]

/-- Whenever `num ≤ 0`, `erealLogRatio num den = ⊥`. -/
theorem erealLogRatio_of_nonpos {num : ℝ} (hnum : num ≤ 0) (den : ℝ) :
    erealLogRatio num den = ⊥ := by simp [erealLogRatio, ENNReal.ofReal_eq_zero.mpr hnum]

/-- Whenever `0 < num` and `den ≤ 0`, `erealLogRatio num den = ⊤`. -/
theorem erealLogRatio_of_den_nonpos {num den : ℝ} (hnum : 0 < num) (hden : den ≤ 0) :
    erealLogRatio num den = ⊤ := by
  rw [erealLogRatio_def, ENNReal.ofReal_eq_zero.mpr hden,
    ENNReal.div_zero (ENNReal.ofReal_pos.mpr hnum).ne', ENNReal.log_top]

/-- For `0 < den`, `EReal.exp (erealLogRatio num den) = ENNReal.ofReal (num / den)`. -/
theorem exp_erealLogRatio (num : ℝ) {den : ℝ} (hden : 0 < den) :
    EReal.exp (erealLogRatio num den) = ENNReal.ofReal (num / den) := by
  rw [erealLogRatio_def, ENNReal.exp_log, ENNReal.ofReal_div_of_pos hden]

/-- Joint Borel measurability of `(num, den) ↦ erealLogRatio num den`. -/
@[fun_prop] theorem measurable_erealLogRatio :
    Measurable (fun p : ℝ × ℝ ↦ erealLogRatio p.1 p.2) :=
  ENNReal.measurable_log.comp (measurable_fst.ennreal_ofReal.div measurable_snd.ennreal_ofReal)

/-- Exponential of a finite sum of `EReal` values factors as the product of exponentials. -/
theorem exp_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → EReal) :
    EReal.exp (∑ i ∈ s, f i) = ∏ i ∈ s, EReal.exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, EReal.exp_add, ih, Finset.prod_insert ha]

end KLAndLogRatio

end Papers.arxiv_2311_15128

end
