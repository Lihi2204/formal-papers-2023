module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "Series
   representations for the characteristic function of the multidimensional Markov random
   flight", arXiv:2311.08102 (v1), https://arxiv.org/abs/2311.08102, DOI:
   https://doi.org/10.1007/s10955-024-03290-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_08102/README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2311_08102.LaplaceKernel

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Symmetric Multidimensional Markov Random Flight Process and Renewal Equations

Canonical probability space, Poisson switching times and counts, broken-line trajectories, law,
characteristic function, renewal Volterra equation, and hypergeometric Fourier–Laplace transform for
A. D. Kolesnik (`arXiv:2311.08102v1`).

## Main declarations

* `MarkovFlightSampleSpace`, `markovFlightSampleMeasure`, `markovFlightShift`,
  `map_zero_shift_markovFlightSampleMeasure`, `markovFlightInterarrival`, `markovFlightSwitchTime`,
  `markovFlightPoissonCount`, `hasLaw_markovFlightPoissonCount_poissonMeasure`,
  `markovFlightSegmentDuration`, `markovRandomFlight`, `continuous_markovRandomFlight`,
  `ae_differentiableAt_and_norm_deriv_markovRandomFlight`, `markovRandomFlightLaw`,
  `markovFlightCharFun`, `markovFlightCharFun_eq_volterra`,
  `integral_exp_neg_mul_markovFlightCharFun`, `integral_exp_neg_mul_exp_mul_markovFlightCharFun`.

## Source correspondence

* `main.tex` (`arXiv:2311.08102v1`), Section 2, lines 94–143
  (`\label{3.1.1}`–`\label{3.1.3}`) and lines 187–241 (`\label{3.2.3}`, `\label{eq01}`,
  `\label{eq001}`).
-/

public section
noncomputable section
namespace Papers.arxiv_2311_08102

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Real InnerProductSpace

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev Sph (m : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1

/-! ### 1. Sample space, product probability measure, and renewal shift -/

section SampleSpace

/-- Canonical sample space `(ℕ → ℝ) × (ℕ → Metric.sphere 0 1)` of interarrivals and directions. -/
abbrev MarkovFlightSampleSpace (m : ℕ) : Type :=
  (ℕ → ℝ) × (ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)

/-- Canonical product probability measure on `MarkovFlightSampleSpace m`. -/
def markovFlightSampleMeasure (m : ℕ) (lam : ℝ) : Measure (MarkovFlightSampleSpace m) :=
  (Measure.infinitePi fun _ : ℕ ↦ expMeasure lam).prod (Measure.infinitePi fun _ : ℕ ↦
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)))
theorem markovFlightSampleMeasure_def (m : ℕ) (lam : ℝ) :
    markovFlightSampleMeasure m lam = (Measure.infinitePi fun _ : ℕ ↦ expMeasure lam).prod
      (Measure.infinitePi fun _ : ℕ ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))) := by rfl
private lemma norm_dir {m : ℕ} (ω : MarkovFlightSampleSpace m) (j : ℕ) :
    ‖(ω.2 j : Euc m)‖ = 1 := mem_sphere_zero_iff_norm.mp (ω.2 j).prop
private lemma nontrivial_euc {m : ℕ} (hm : 1 ≤ m) : Nontrivial (Euc m) :=
  ⟨EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ), 0, fun h ↦ by
    simpa using congrArg (fun v : Euc m ↦ v ⟨0, hm⟩) h⟩
/-- For `1 ≤ m` and `0 < lam`, `markovFlightSampleMeasure m lam` is a probability measure. -/
theorem isProbabilityMeasure_markovFlightSampleMeasure {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam : 0 < lam) : IsProbabilityMeasure (markovFlightSampleMeasure m lam) := by
  have := isProbabilityMeasure_expMeasure hlam; have := nontrivial_euc hm
  rw [markovFlightSampleMeasure_def]; infer_instance

/-- One-step renewal shift `(fun k ↦ ω.1 (k + 1), fun k ↦ ω.2 (k + 1))`. -/
def markovFlightShift {m : ℕ} (ω : MarkovFlightSampleSpace m) : MarkovFlightSampleSpace m :=
  (fun k ↦ ω.1 (k + 1), fun k ↦ ω.2 (k + 1))
theorem markovFlightShift_def {m : ℕ} (ω : MarkovFlightSampleSpace m) :
    markovFlightShift ω = (fun k ↦ ω.1 (k + 1), fun k ↦ ω.2 (k + 1)) := by rfl
@[simp, grind =]
theorem markovFlightShift_fst {m : ℕ} (ω : MarkovFlightSampleSpace m) (k : ℕ) :
    (markovFlightShift ω).1 k = ω.1 (k + 1) := by rfl
@[simp, grind =]
theorem markovFlightShift_snd {m : ℕ} (ω : MarkovFlightSampleSpace m) (k : ℕ) :
    (markovFlightShift ω).2 k = ω.2 (k + 1) := by rfl
@[fun_prop]
theorem measurable_markovFlightShift {m : ℕ} : Measurable (@markovFlightShift m) :=
  (Measurable.of_eval fun k ↦ (measurable_pi_apply (k + 1)).comp measurable_fst).prodMk
    (Measurable.of_eval fun k ↦ (measurable_pi_apply (k + 1)).comp measurable_snd)

private def seqShift {α : Type*} (x : ℕ → α) : α × (ℕ → α) := (x 0, fun k ↦ x (k + 1))
private lemma measurable_seqShift {α : Type*} [MeasurableSpace α] : Measurable (@seqShift α) :=
  (measurable_pi_apply 0).prodMk (Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1))
private lemma infinitePi_map_seqShift {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] : (Measure.infinitePi fun _ : ℕ ↦ ν).map seqShift =
      ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  have heg : Disjoint (range fun _ : Unit ↦ 0) (range fun k : ℕ ↦ k + 1) := by
    rw [disjoint_left]; rintro _ ⟨⟨⟩, rfl⟩ ⟨k, hk⟩; exact Nat.succ_ne_zero k hk
  have h1 : Measurable (fun f : Unit → α ↦ f ()) := measurable_pi_apply ()
  have h0 : Measurable (fun x : ℕ → α ↦ fun _ : Unit ↦ x 0) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply 0
  have hmap := congrArg (Measure.map (Prod.map (fun f : Unit → α ↦ f ()) id))
    (TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ ν) (add_left_injective 1) heg)
  rw [Measure.map_map (h1.prodMap measurable_id)
    (h0.prodMk (Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1))),
    ← Measure.map_prod_map _ _ h1 measurable_id, Measure.map_id, Measure.map_map h1 h0] at hmap
  exact hmap.trans (congrArg (fun ρ : Measure α ↦ ρ.prod _)
    (Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) 0))

/-- Exact one-step renewal pushforward factorization of `markovFlightSampleMeasure m lam` (`1 ≤ m`,
`0 < lam`). -/
theorem map_zero_shift_markovFlightSampleMeasure {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 < lam) :
    (markovFlightSampleMeasure m lam).map (fun ω ↦ (ω.1 0, (ω.2 0, markovFlightShift ω))) =
      (expMeasure lam).prod ((TauCeti.Probability.uniformSphereMeasure
        (EuclideanSpace ℝ (Fin m))).prod (markovFlightSampleMeasure m lam)) := by
  have := isProbabilityMeasure_expMeasure hlam; have := nontrivial_euc hm
  let ν₁ := expMeasure lam; let ν₂ := TauCeti.Probability.uniformSphereMeasure (Euc m)
  let μ₁ := Measure.infinitePi fun _ : ℕ ↦ ν₁; let μ₂ := Measure.infinitePi fun _ : ℕ ↦ ν₂
  have hre : MeasurePreserving (fun p : (ℝ × (ℕ → ℝ)) × (Sph m × (ℕ → Sph m)) ↦
      (p.1.1, (p.2.1, (p.1.2, p.2.2)))) ((ν₁.prod μ₁).prod (ν₂.prod μ₂))
      (ν₁.prod (ν₂.prod (μ₁.prod μ₂))) :=
    ((MeasurePreserving.id ν₁).prod (((measurePreserving_prodAssoc ν₂ μ₁ μ₂).comp
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id μ₂))).comp
      (measurePreserving_prodAssoc μ₁ ν₂ μ₂).symm)).comp (measurePreserving_prodAssoc ν₁ μ₁ _)
  have hcomp : (fun ω : MarkovFlightSampleSpace m ↦ (ω.1 0, (ω.2 0, markovFlightShift ω))) =
      (fun p ↦ (p.1.1, (p.2.1, (p.1.2, p.2.2)))) ∘ Prod.map seqShift seqShift := rfl
  rw [markovFlightSampleMeasure_def, hcomp, ← Measure.map_map (by fun_prop)
    (measurable_seqShift.prodMap measurable_seqShift),
    ← Measure.map_prod_map μ₁ μ₂ measurable_seqShift measurable_seqShift,
    infinitePi_map_seqShift ν₁, infinitePi_map_seqShift ν₂, hre.map_eq]

private lemma hasLaw_eval_fst {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    HasLaw (fun ω : MarkovFlightSampleSpace m ↦ ω.1 k) (expMeasure lam)
      (markovFlightSampleMeasure m lam) := by
  have := isProbabilityMeasure_expMeasure hlam; have := nontrivial_euc hm
  refine ⟨((measurable_pi_apply k).comp measurable_fst).aemeasurable, ?_⟩
  rw [show (fun ω : MarkovFlightSampleSpace m ↦ ω.1 k) = (fun x : ℕ → ℝ ↦ x k) ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply k) measurable_fst, markovFlightSampleMeasure_def,
    Measure.map_fst_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]
/-- Almost surely under `markovFlightSampleMeasure m lam` (`1 ≤ m`, `0 < lam`), all raw
interarrivals `ω.1 k` are strictly positive. -/
theorem ae_all_pos_markovFlightSampleMeasure {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ ω ∂markovFlightSampleMeasure m lam, ∀ k : ℕ, 0 < ω.1 k := by
  rw [ae_all_iff]; intro k
  have hae : ∀ᵐ x ∂expMeasure lam, 0 < x := TauCeti.Probability.ae_pos_expMeasure lam
  rw [← (hasLaw_eval_fst hm hlam k).map_eq] at hae
  exact ae_of_ae_map ((measurable_pi_apply k).comp measurable_fst).aemeasurable hae

end SampleSpace

/-! ### 2. Interarrivals, switching times, Poisson counts, and broken-line trajectories -/

section Trajectories

/-- Nonnegative `k`-th interarrival duration `max (ω.1 k) 0`. -/
def markovFlightInterarrival {m : ℕ} (ω : MarkovFlightSampleSpace m) (k : ℕ) : ℝ := max (ω.1 k) 0
theorem markovFlightInterarrival_def {m : ℕ} (ω : MarkovFlightSampleSpace m) (k : ℕ) :
    markovFlightInterarrival ω k = max (ω.1 k) 0 := by rfl
theorem markovFlightInterarrival_nonneg {m : ℕ} (ω : MarkovFlightSampleSpace m) (k : ℕ) :
    0 ≤ markovFlightInterarrival ω k := le_max_right _ _
@[fun_prop]
theorem measurable_markovFlightInterarrival {m : ℕ} (k : ℕ) :
    Measurable (fun ω : MarkovFlightSampleSpace m ↦ markovFlightInterarrival ω k) :=
  ((measurable_pi_apply k).comp measurable_fst).max measurable_const

/-- Switching time `S_n(ω) = ∑_{j < n} markovFlightInterarrival ω j` of the `n`-th switch. -/
def markovFlightSwitchTime {m : ℕ} (ω : MarkovFlightSampleSpace m) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, markovFlightInterarrival ω j
theorem markovFlightSwitchTime_def {m : ℕ} (ω : MarkovFlightSampleSpace m) (n : ℕ) :
    markovFlightSwitchTime ω n = ∑ j ∈ Finset.range n, markovFlightInterarrival ω j := by rfl
@[simp, grind =]
theorem markovFlightSwitchTime_zero {m : ℕ} (ω : MarkovFlightSampleSpace m) :
    markovFlightSwitchTime ω 0 = 0 := by simp [markovFlightSwitchTime_def]
/-- One-step recurrence `S_{n+1}(ω) = S_n(ω) + τ_n(ω)`. -/
theorem markovFlightSwitchTime_succ {m : ℕ} (ω : MarkovFlightSampleSpace m) (n : ℕ) :
    markovFlightSwitchTime ω (n + 1) =
      markovFlightSwitchTime ω n + markovFlightInterarrival ω n := by
  rw [markovFlightSwitchTime_def, Finset.sum_range_succ, ← markovFlightSwitchTime_def]
@[simp, grind =]
theorem markovFlightSwitchTime_one {m : ℕ} (ω : MarkovFlightSampleSpace m) :
    markovFlightSwitchTime ω 1 = markovFlightInterarrival ω 0 := by
  rw [markovFlightSwitchTime_succ, markovFlightSwitchTime_zero, zero_add]
/-- Monotonicity of `n ↦ markovFlightSwitchTime ω n`. -/
theorem monotone_markovFlightSwitchTime {m : ℕ} (ω : MarkovFlightSampleSpace m) :
    Monotone (markovFlightSwitchTime ω) := monotone_nat_of_le_succ fun n ↦ by
  rw [markovFlightSwitchTime_succ]
  exact le_add_of_nonneg_right (markovFlightInterarrival_nonneg ω n)
@[fun_prop]
theorem measurable_markovFlightSwitchTime {m : ℕ} (n : ℕ) :
    Measurable (fun ω : MarkovFlightSampleSpace m ↦ markovFlightSwitchTime ω n) := by
  rw [funext fun ω ↦ markovFlightSwitchTime_def ω n]
  exact Finset.measurable_fun_sum _ fun j _ ↦ measurable_markovFlightInterarrival j

private abbrev nnrealInterarrival {m : ℕ} (k : ℕ) (ω : MarkovFlightSampleSpace m) : ℝ≥0 :=
  Real.toNNReal (ω.1 k)
private lemma coe_arrival_nnreal {m : ℕ} (n : ℕ) (ω : MarkovFlightSampleSpace m) :
    (TauCeti.Probability.arrival nnrealInterarrival n ω : ℝ) = markovFlightSwitchTime ω n := by
  rw [TauCeti.Probability.arrival_def, NNReal.coe_sum, markovFlightSwitchTime_def]
  exact Finset.sum_congr rfl fun j _ ↦ Real.coe_toNNReal' (ω.1 j)
private lemma iIndepFun_and_hasLaw_nnreal {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 < lam) :
    iIndepFun (nnrealInterarrival (m := m)) (markovFlightSampleMeasure m lam) ∧
      ∀ n : ℕ, HasLaw (fun ω : MarkovFlightSampleSpace m ↦ (nnrealInterarrival n ω : ℝ))
        (expMeasure (Real.toNNReal lam)) (markovFlightSampleMeasure m lam) := by
  have := isProbabilityMeasure_expMeasure hlam; have := nontrivial_euc hm
  have := isProbabilityMeasure_markovFlightSampleMeasure hm hlam
  have hm_k : ∀ k, Measurable (fun ω : MarkovFlightSampleSpace m ↦ ω.1 k) :=
    fun k ↦ (measurable_pi_apply k).comp measurable_fst
  have hindep_fst := (iIndepFun_iff_map_fun_eq_infinitePi_map hm_k).mpr <| by
    change (markovFlightSampleMeasure m lam).map Prod.fst = _
    rw [markovFlightSampleMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
    congr 1; funext k; exact (hasLaw_eval_fst hm hlam k).map_eq.symm
  refine ⟨hindep_fst.comp (fun _ ↦ Real.toNNReal) (fun _ ↦ measurable_real_toNNReal), fun n ↦ ?_⟩
  rw [Real.coe_toNNReal lam hlam.le]; refine (hasLaw_eval_fst hm hlam n).congr ?_
  filter_upwards [ae_all_pos_markovFlightSampleMeasure hm hlam] with ω hω
  exact (Real.coe_toNNReal' (ω.1 n)).trans (max_eq_left (hω n).le)
/-- Nonexplosion of switching times: `markovFlightSwitchTime ω n → ∞` a.s. (`1 ≤ m`, `0 < lam`). -/
theorem ae_tendsto_markovFlightSwitchTime_atTop {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ ω ∂markovFlightSampleMeasure m lam, Tendsto (markovFlightSwitchTime ω) atTop atTop := by
  obtain ⟨hindep, hlaw⟩ := iIndepFun_and_hasLaw_nnreal hm hlam
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw] with ω hω
  simpa [funext fun n ↦ coe_arrival_nnreal n ω] using NNReal.tendsto_coe_atTop.mpr hω

/-- Poisson counting process `N(t)(ω) = sSup {n : ℕ | markovFlightSwitchTime ω n ≤ t}`. -/
def markovFlightPoissonCount {m : ℕ} (t : ℝ) (ω : MarkovFlightSampleSpace m) : ℕ :=
  sSup {n : ℕ | markovFlightSwitchTime ω n ≤ t}
theorem markovFlightPoissonCount_def {m : ℕ} (t : ℝ) (ω : MarkovFlightSampleSpace m) :
    markovFlightPoissonCount t ω = sSup {n : ℕ | markovFlightSwitchTime ω n ≤ t} := by rfl
/-- Exact interval characterization `N(t)(ω) = n ↔ S_n(ω) ≤ t ∧ t < S_{n+1}(ω)` (`0 ≤ t`). -/
theorem markovFlightPoissonCount_eq_iff {m : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {ω : MarkovFlightSampleSpace m} (htend : Tendsto (markovFlightSwitchTime ω) atTop atTop)
    (n : ℕ) : markovFlightPoissonCount t ω = n ↔
      markovFlightSwitchTime ω n ≤ t ∧ t < markovFlightSwitchTime ω (n + 1) := by
  let S := markovFlightSwitchTime ω
  have hbdd : BddAbove {k : ℕ | S k ≤ t} := by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp htend (t + 1); refine ⟨N, fun k hk ↦ ?_⟩; by_contra h
    linarith [hN k (Nat.le_of_lt (Nat.lt_of_not_ge h)), Set.mem_ofPred.mp hk]
  refine ⟨?_, fun ⟨hle, hlt⟩ ↦ ?_⟩
  · rintro rfl; refine ⟨Nat.sSup_mem ⟨0, by simpa [S] using ht⟩ hbdd, ?_⟩
    by_contra hge; push Not at hge
    have hsup := le_csSup hbdd (show _ ∈ {k | S k ≤ t} from hge)
    rw [← markovFlightPoissonCount_def] at hsup; omega
  · have hsub : {k : ℕ | S k ≤ t} = Iic n := Set.ext fun k ↦
      ⟨fun hk ↦ by by_contra hkn; linarith [Set.mem_ofPred.mp hk,
        monotone_markovFlightSwitchTime ω (Nat.succ_le_of_lt (Nat.lt_of_not_ge hkn))],
       fun hkn ↦ (monotone_markovFlightSwitchTime ω hkn).trans hle⟩
    rw [markovFlightPoissonCount_def, hsub, csSup_Iic]
/-- Almost-sure zero-count characterization `0 < ω.1 0 ∧ (N(t)(ω) = 0 ↔ t < ω.1 0)`. -/
theorem ae_markovFlightPoissonCount_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) {lam t : ℝ} (hlam : 0 < lam)
    (ht : 0 ≤ t) : ∀ᵐ ω ∂markovFlightSampleMeasure m lam,
      0 < ω.1 0 ∧ (markovFlightPoissonCount t ω = 0 ↔ t < ω.1 0) := by
  filter_upwards [ae_all_pos_markovFlightSampleMeasure hm hlam,
    ae_tendsto_markovFlightSwitchTime_atTop hm hlam] with ω hpos htend
  rw [markovFlightPoissonCount_eq_iff ht htend 0, markovFlightSwitchTime_zero,
    markovFlightSwitchTime_one, markovFlightInterarrival_def, max_eq_left (hpos 0).le]
  exact ⟨hpos 0, And.right, fun h ↦ ⟨ht, h⟩⟩
/-- Survival probability `P(τ_0 > t) = exp (-lam * t)` (`1 ≤ m`, `0 < lam`, `0 ≤ t`). -/
theorem measure_markovFlightInterarrival_zero_gt {m : ℕ} (hm : 1 ≤ m) {lam t : ℝ} (hlam : 0 < lam)
    (ht : 0 ≤ t) : (markovFlightSampleMeasure m lam) {ω | t < markovFlightInterarrival ω 0} =
      ENNReal.ofReal (Real.exp (-lam * t)) := by
  let f : MarkovFlightSampleSpace m → ℝ := fun ω ↦ ω.1 0
  have hf : Measurable f := (measurable_pi_apply 0).comp measurable_fst
  have hset : {ω : MarkovFlightSampleSpace m | t < markovFlightInterarrival ω 0} = f ⁻¹' Ioi t :=
    Set.ext fun _ ↦ ⟨fun h ↦ (lt_max_iff.mp h).resolve_right (not_lt.mpr ht), lt_max_of_lt_left⟩
  rw [hset, ← Measure.map_apply hf measurableSet_Ioi, (hasLaw_eval_fst hm hlam 0).map_eq,
    TauCeti.Probability.measure_Ioi_expMeasure hlam t]; simp [ht, neg_mul]
/-- Zero-switch probability `P(N(t) = 0) = exp (-lam * t)` (`1 ≤ m`, `0 < lam`, `0 ≤ t`). -/
theorem measure_markovFlightPoissonCount_eq_zero {m : ℕ} (hm : 1 ≤ m) {lam t : ℝ} (hlam : 0 < lam)
    (ht : 0 ≤ t) : (markovFlightSampleMeasure m lam) {ω | markovFlightPoissonCount t ω = 0} =
      ENNReal.ofReal (Real.exp (-lam * t)) := by
  have hae : ({ω : MarkovFlightSampleSpace m | markovFlightPoissonCount t ω = 0} : Set _) =ᵐ[
      markovFlightSampleMeasure m lam] {ω | t < markovFlightInterarrival ω 0} := by
    filter_upwards [ae_markovFlightPoissonCount_eq_zero_iff hm hlam ht] with ω ⟨hpos, hiff⟩
    simp only [markovFlightInterarrival_def, max_eq_left hpos.le]; exact hiff
  rw [measure_congr hae, measure_markovFlightInterarrival_zero_gt hm hlam ht]
/-- Poisson distribution of `markovFlightPoissonCount t` with parameter `lam * t` (`1 ≤ m`,
`0 < lam`, `0 ≤ t`). -/
theorem hasLaw_markovFlightPoissonCount_poissonMeasure {m : ℕ} (hm : 1 ≤ m) {lam t : ℝ}
    (hlam : 0 < lam) (ht : 0 ≤ t) : HasLaw (markovFlightPoissonCount (m := m) t)
      (poissonMeasure (Real.toNNReal (lam * t))) (markovFlightSampleMeasure m lam) := by
  obtain ⟨hindep, hlaw⟩ := iIndepFun_and_hasLaw_nnreal hm hlam
  have hpois := TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure
    hindep hlaw (Real.toNNReal t)
  rw [← Real.toNNReal_mul hlam.le] at hpois; refine hpois.congr ?_
  filter_upwards [ae_tendsto_markovFlightSwitchTime_atTop hm hlam] with ω htend
  have htend' : Tendsto (fun n ↦ TauCeti.Probability.arrival nnrealInterarrival n ω) atTop atTop :=
    NNReal.tendsto_coe_atTop.mp (by simpa [funext fun n ↦ coe_arrival_nnreal n ω] using htend)
  set n := TauCeti.Probability.renewalCountNat nnrealInterarrival (Real.toNNReal t) ω
  obtain ⟨hc1, hc2⟩ := (TauCeti.Probability.renewalCountNat_eq_iff htend'
    (t := Real.toNNReal t) (n := n)).mp rfl
  exact (markovFlightPoissonCount_eq_iff ht htend n).mpr
    ⟨by simpa [coe_arrival_nnreal, Real.coe_toNNReal t ht] using NNReal.coe_le_coe.mpr hc1,
     by simpa [coe_arrival_nnreal, Real.coe_toNNReal t ht] using NNReal.coe_lt_coe.mpr hc2⟩

/-- Duration `max 0 (min t S_{j+1}(ω) - min t S_j(ω))` spent on the `j`-th segment up to `t`. -/
def markovFlightSegmentDuration {m : ℕ} (t : ℝ) (ω : MarkovFlightSampleSpace m) (j : ℕ) : ℝ :=
  max 0 (min t (markovFlightSwitchTime ω (j + 1)) - min t (markovFlightSwitchTime ω j))
theorem markovFlightSegmentDuration_def {m : ℕ} (t : ℝ) (ω : MarkovFlightSampleSpace m) (j : ℕ) :
    markovFlightSegmentDuration t ω j =
      max 0 (min t (markovFlightSwitchTime ω (j + 1)) - min t (markovFlightSwitchTime ω j)) := by
  rfl
/-- Unconditional identity `markovFlightSegmentDuration t ω j = min t S_{j+1}(ω) - min t S_j(ω)`. -/
theorem markovFlightSegmentDuration_eq_min_sub_min {m : ℕ} (t : ℝ) (ω : MarkovFlightSampleSpace m)
    (j : ℕ) : markovFlightSegmentDuration t ω j =
      min t (markovFlightSwitchTime ω (j + 1)) - min t (markovFlightSwitchTime ω j) := by
  rw [markovFlightSegmentDuration_def, max_eq_right]
  exact sub_nonneg.mpr (min_le_min_left t (monotone_markovFlightSwitchTime ω (Nat.le_succ j)))
theorem markovFlightSegmentDuration_nonneg {m : ℕ} (t : ℝ) (ω : MarkovFlightSampleSpace m)
    (j : ℕ) : 0 ≤ markovFlightSegmentDuration t ω j := le_max_left _ _
private lemma segmentDuration_eq_zero_of_le {m : ℕ} {t : ℝ} {ω : MarkovFlightSampleSpace m} {j : ℕ}
    (hj : t ≤ markovFlightSwitchTime ω j) : markovFlightSegmentDuration t ω j = 0 := by
  rw [markovFlightSegmentDuration_eq_min_sub_min,
    min_eq_left (hj.trans (monotone_markovFlightSwitchTime ω (Nat.le_succ j))),
    min_eq_left hj, sub_self]
/-- Telescoping partial-sum identity `∑_{j < N} Δ_j(t, ω) = min t (S_N(ω))` for `0 ≤ t`. -/
theorem sum_range_markovFlightSegmentDuration {m : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (ω : MarkovFlightSampleSpace m) (N : ℕ) :
    ∑ j ∈ Finset.range N, markovFlightSegmentDuration t ω j =
      min t (markovFlightSwitchTime ω N) := by
  simp_rw [markovFlightSegmentDuration_eq_min_sub_min]
  rw [Finset.sum_range_sub (fun j ↦ min t (markovFlightSwitchTime ω j)) N,
    markovFlightSwitchTime_zero, min_eq_right ht, sub_zero]
/-- Unconditional summability of `j ↦ markovFlightSegmentDuration t ω j` for every `t` and `ω`. -/
theorem summable_markovFlightSegmentDuration {m : ℕ} (t : ℝ) (ω : MarkovFlightSampleSpace m) :
    Summable (markovFlightSegmentDuration t ω) := by
  by_cases ht : 0 ≤ t
  · refine summable_of_sum_range_le (c := t) (markovFlightSegmentDuration_nonneg t ω) fun N ↦ ?_
    rw [sum_range_markovFlightSegmentDuration ht ω N]; exact min_le_left t _
  · have h0 : markovFlightSegmentDuration t ω = 0 := funext fun j ↦
      segmentDuration_eq_zero_of_le ((le_of_not_ge ht).trans
        (Finset.sum_nonneg fun i _ ↦ markovFlightInterarrival_nonneg ω i))
    rw [h0]; exact summable_zero
/-- Total segment duration up to time `t ≥ 0` is at most `t` for every sample path `ω`. -/
theorem tsum_markovFlightSegmentDuration_le {m : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (ω : MarkovFlightSampleSpace m) : ∑' j : ℕ, markovFlightSegmentDuration t ω j ≤ t := by
  refine (summable_markovFlightSegmentDuration t ω).tsum_le_of_sum_range_le fun N ↦ ?_
  rw [sum_range_markovFlightSegmentDuration ht ω N]; exact min_le_left t _
/-- Almost surely under `markovFlightSampleMeasure m lam` (`1 ≤ m`, `0 < lam`), the segment
durations sum to `t` for every `t ≥ 0`. -/
theorem ae_tsum_markovFlightSegmentDuration {m : ℕ} (hm : 1 ≤ m) {lam t : ℝ} (hlam : 0 < lam)
    (ht : 0 ≤ t) :
    ∀ᵐ ω ∂markovFlightSampleMeasure m lam, ∑' j : ℕ, markovFlightSegmentDuration t ω j = t := by
  filter_upwards [ae_tendsto_markovFlightSwitchTime_atTop hm hlam] with ω htend
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp htend t; have hle := hN N le_rfl
  rw [tsum_eq_sum (s := Finset.range N) fun j hj ↦ segmentDuration_eq_zero_of_le
    (hle.trans (monotone_markovFlightSwitchTime ω (Nat.le_of_not_lt (Finset.mem_range.not.mp hj)))),
    sum_range_markovFlightSegmentDuration ht ω N, min_eq_left hle]

/-- Position `X(t)(ω) = ∑'_{j=0}^∞ (c * Δ_j(t, ω)) • U_j(ω)` of the `m`-dimensional symmetric
Markov random flight with speed `c` at time `t`. -/
def markovRandomFlight (m : ℕ) (c t : ℝ) (ω : MarkovFlightSampleSpace m) :
    EuclideanSpace ℝ (Fin m) :=
  ∑' j : ℕ, (c * markovFlightSegmentDuration t ω j) • (ω.2 j : EuclideanSpace ℝ (Fin m))
theorem markovRandomFlight_def (m : ℕ) (c t : ℝ) (ω : MarkovFlightSampleSpace m) :
    markovRandomFlight m c t ω =
      ∑' j : ℕ, (c * markovFlightSegmentDuration t ω j) • (ω.2 j : EuclideanSpace ℝ (Fin m)) := by
  rfl
private lemma summable_flight_term (m : ℕ) (c t : ℝ) (ω : MarkovFlightSampleSpace m) :
    Summable (fun j : ℕ ↦ (c * markovFlightSegmentDuration t ω j) • (ω.2 j : Euc m)) :=
  Summable.of_norm <| by
    simpa [norm_smul, abs_mul, abs_of_nonneg (markovFlightSegmentDuration_nonneg t ω _),
      norm_dir ω] using (summable_markovFlightSegmentDuration t ω).mul_left |c|
private lemma flight_eq_sum_range {m : ℕ} (c : ℝ) {t : ℝ} {ω : MarkovFlightSampleSpace m} {N : ℕ}
    (hN : t ≤ markovFlightSwitchTime ω N) : markovRandomFlight m c t ω =
      ∑ j ∈ Finset.range N, (c * markovFlightSegmentDuration t ω j) • (ω.2 j : Euc m) := by
  rw [markovRandomFlight_def]; refine tsum_eq_sum fun j hj ↦ ?_
  rw [segmentDuration_eq_zero_of_le
    (hN.trans (monotone_markovFlightSwitchTime ω (Nat.le_of_not_lt (Finset.mem_range.not.mp hj)))),
    mul_zero, zero_smul]

end Trajectories

/-! ### 3. Sample-path regularity and deterministic one-step renewal shift -/

section SamplePathRegularity

/-- For `t ≤ 0`, `markovRandomFlight m c t ω = 0`. -/
theorem markovRandomFlight_of_nonpos {m : ℕ} (c : ℝ) {t : ℝ} (ht : t ≤ 0)
    (ω : MarkovFlightSampleSpace m) : markovRandomFlight m c t ω = 0 := by
  simpa using flight_eq_sum_range c (N := 0) (by simpa using ht)
@[simp, grind =]
theorem markovRandomFlight_zero (m : ℕ) (c : ℝ) (ω : MarkovFlightSampleSpace m) :
    markovRandomFlight m c 0 ω = 0 := markovRandomFlight_of_nonpos c le_rfl ω
/-- Ball confinement `‖X(t)(ω)‖ ≤ c * t` for `0 ≤ c`, `0 ≤ t`, and every sample path `ω`. -/
theorem norm_markovRandomFlight_le {m : ℕ} {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (ω : MarkovFlightSampleSpace m) : ‖markovRandomFlight m c t ω‖ ≤ c * t := by
  rw [markovRandomFlight_def]
  refine (norm_tsum_le_tsum_norm (summable_flight_term m c t ω).norm).trans ?_
  have heq : (fun j : ℕ ↦ ‖(c * markovFlightSegmentDuration t ω j) • (ω.2 j : Euc m)‖) =
      fun j : ℕ ↦ c * markovFlightSegmentDuration t ω j := funext fun j ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc,
      abs_of_nonneg (markovFlightSegmentDuration_nonneg t ω j), norm_dir ω j, mul_one]
  rw [heq, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_markovFlightSegmentDuration_le ht ω) hc
/-- Every sample path of `markovRandomFlight` lies in `Metric.closedBall 0 (c * t)` (`0 ≤ c`,
`0 ≤ t`). -/
theorem markovRandomFlight_mem_closedBall {m : ℕ} {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (ω : MarkovFlightSampleSpace m) :
    markovRandomFlight m c t ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (c * t) := by
  rw [Metric.mem_closedBall, dist_zero_right]; exact norm_markovRandomFlight_le hc ht ω

private lemma norm_flight_sub_le_abs {m : ℕ} (c t₁ t₂ : ℝ) (ω : MarkovFlightSampleSpace m) :
    ‖markovRandomFlight m c t₂ ω - markovRandomFlight m c t₁ ω‖ ≤ |c| * |t₂ - t₁| := by
  wlog ht : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [norm_sub_rev, abs_sub_comm]; exact this t₂ t₁ (le_of_not_ge ht)
  let S := markovFlightSwitchTime ω; have hS : markovFlightSwitchTime ω = S := rfl
  let Δ := fun t ↦ markovFlightSegmentDuration t ω
  have hnn : ∀ j, 0 ≤ Δ t₂ j - Δ t₁ j := fun j ↦ by
    have := monotone_markovFlightSwitchTime ω (Nat.le_succ j)
    simp only [Δ, markovFlightSegmentDuration_eq_min_sub_min, min_def]; split_ifs <;> linarith
  have hsum : ∀ N, ∑ j ∈ Finset.range N, (Δ t₂ j - Δ t₁ j) ≤ t₂ - t₁ := fun N ↦ by
    dsimp only [Δ]; simp_rw [markovFlightSegmentDuration_eq_min_sub_min, hS, show ∀ j,
      (min t₂ (S (j + 1)) - min t₂ (S j)) - (min t₁ (S (j + 1)) - min t₁ (S j)) =
      (min t₂ (S (j + 1)) - min t₁ (S (j + 1))) - (min t₂ (S j) - min t₁ (S j)) from
        fun _ ↦ by ring]
    rw [Finset.sum_range_sub (fun j ↦ min t₂ (S j) - min t₁ (S j)) N, ← hS,
      markovFlightSwitchTime_zero]; simp only [min_def]; split_ifs <;> linarith
  have hdur : ∑' j, |Δ t₂ j - Δ t₁ j| ≤ t₂ - t₁ := by
    simp_rw [abs_of_nonneg (hnn _)]
    exact (summable_of_sum_range_le hnn hsum).tsum_le_of_sum_range_le hsum
  have hs₂ := summable_flight_term m c t₂ ω; have hs₁ := summable_flight_term m c t₁ ω
  rw [markovRandomFlight_def, markovRandomFlight_def, ← hs₂.tsum_sub hs₁,
    abs_of_nonneg (sub_nonneg.mpr ht)]
  refine (norm_tsum_le_tsum_norm (hs₂.sub hs₁).norm).trans ?_
  have hterm : (fun j : ℕ ↦ ‖(c * Δ t₂ j) • (ω.2 j : Euc m) - (c * Δ t₁ j) • (ω.2 j : Euc m)‖) =
      fun j : ℕ ↦ |c| * |Δ t₂ j - Δ t₁ j| := funext fun j ↦ by
    rw [← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul, norm_dir ω j, mul_one]
  rw [hterm, tsum_mul_left]; exact mul_le_mul_of_nonneg_left hdur (abs_nonneg c)
/-- Speed-`c` Lipschitz continuity bound on sample paths of `markovRandomFlight` for `0 ≤ c`. -/
theorem norm_markovRandomFlight_sub_le {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (t₁ t₂ : ℝ)
    (ω : MarkovFlightSampleSpace m) :
    ‖markovRandomFlight m c t₂ ω - markovRandomFlight m c t₁ ω‖ ≤ c * |t₂ - t₁| := by
  simpa [abs_of_nonneg hc] using norm_flight_sub_le_abs c t₁ t₂ ω
/-- Continuity of every sample path `t ↦ markovRandomFlight m c t ω` on `ℝ`. -/
@[fun_prop]
theorem continuous_markovRandomFlight (m : ℕ) (c : ℝ) (ω : MarkovFlightSampleSpace m) :
    Continuous (fun t : ℝ ↦ markovRandomFlight m c t ω) := by
  refine Metric.continuous_iff.mpr fun t₁ ε hε ↦ ⟨ε / (|c| + 1), div_pos hε (by positivity), ?_⟩
  intro t₂ ht₂; rw [dist_eq_norm]; rw [Real.dist_eq] at ht₂; have hp : 0 < |c| + 1 := by positivity
  exact ((norm_flight_sub_le_abs c t₁ t₂ ω).trans
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))).trans_lt
    ((mul_lt_mul_of_pos_left ht₂ hp).trans_eq (mul_div_cancel₀ ε hp.ne'))
@[fun_prop]
private lemma measurable_uncurry_flight (m : ℕ) (c : ℝ) :
    Measurable (fun p : ℝ × MarkovFlightSampleSpace m ↦ markovRandomFlight m c p.1 p.2) := by
  have hF : ∀ N : ℕ, Measurable (fun p : ℝ × MarkovFlightSampleSpace m ↦ ∑ j ∈ Finset.range N,
      (c * markovFlightSegmentDuration p.1 p.2 j) • (p.2.2 j : Euc m)) := fun N ↦
    Finset.measurable_fun_sum _ fun j _ ↦ by
      have hd : Measurable (fun p : ℝ × MarkovFlightSampleSpace m ↦
          markovFlightSegmentDuration p.1 p.2 j) := by
        simp only [markovFlightSegmentDuration_def]; fun_prop
      exact (measurable_const.mul hd).smul (by fun_prop)
  exact measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.mpr fun p ↦
    (summable_flight_term m c p.1 p.2).hasSum.tendsto_sum_nat)
@[fun_prop]
theorem measurable_markovRandomFlight (m : ℕ) (c t : ℝ) : Measurable (markovRandomFlight m c t) :=
  (measurable_uncurry_flight m c).comp (measurable_const.prodMk measurable_id)
/-- Almost-everywhere differentiability of sample paths with constant speed `c` (`1 ≤ m`, `0 ≤ c`,
`0 < lam`). -/
theorem ae_differentiableAt_and_norm_deriv_markovRandomFlight {m : ℕ} (hm : 1 ≤ m) {c : ℝ}
    (hc : 0 ≤ c) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ ω ∂markovFlightSampleMeasure m lam, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      DifferentiableAt ℝ (fun s ↦ markovRandomFlight m c s ω) t ∧
        ‖deriv (fun s ↦ markovRandomFlight m c s ω) t‖ = c := by
  filter_upwards [ae_tendsto_markovFlightSwitchTime_atTop hm hlam] with ω htend
  let S := markovFlightSwitchTime ω
  have hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ∈ Ioi (0 : ℝ) ∧ t ∉ range S :=
    (ae_restrict_mem measurableSet_Ioi).and <| by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
      exact measure_mono_null (fun _ ht ↦ by simpa using ht.1) ((countable_range S).measure_zero _)
  filter_upwards [hae] with t ⟨ht_pos, ht_notMem⟩
  set k := markovFlightPoissonCount t ω
  obtain ⟨hSk_le, hlt_Sk1⟩ := (markovFlightPoissonCount_eq_iff ht_pos.le htend k).mp rfl
  let V : Euc m := ∑ j ∈ Finset.range k, (c * markovFlightInterarrival ω j) • (ω.2 j : Euc m)
  let u : Euc m := c • (ω.2 k : Euc m)
  have heq : (fun s ↦ markovRandomFlight m c s ω) =ᶠ[𝓝 t] fun s ↦ V + (s - S k) • u := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne hSk_le fun h ↦ ht_notMem ⟨k, h⟩, hlt_Sk1⟩]
      with s ⟨hs_gt, hs_lt⟩
    rw [flight_eq_sum_range c hs_lt.le, Finset.sum_range_succ]; congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 := monotone_markovFlightSwitchTime ω (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      have hj0 := monotone_markovFlightSwitchTime ω (Nat.le_succ j)
      rw [markovFlightSegmentDuration_eq_min_sub_min, min_eq_right (hj1.trans hs_gt.le),
        min_eq_right ((hj0.trans hj1).trans hs_gt.le), markovFlightSwitchTime_succ,
        add_sub_cancel_left]
    · rw [markovFlightSegmentDuration_eq_min_sub_min, min_eq_left hs_lt.le, min_eq_right hs_gt.le,
        smul_smul, mul_comm]
  have haff : HasDerivAt (fun s : ℝ ↦ V + (s - S k) • u) u t := by
    simpa [one_smul] using (((hasDerivAt_id t).sub_const (S k)).smul_const u).const_add V
  have hderiv := haff.congr_of_eventuallyEq heq
  exact ⟨hderiv.differentiableAt, by
    rw [hderiv.deriv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, norm_dir ω k, mul_one]⟩
/-- Deterministic ballistic trajectory `X(t)(ω) = (c * t) • U_0(ω)` for `0 ≤ t ≤ τ_0(ω)`. -/
theorem markovRandomFlight_of_lt_interarrival {m : ℕ} (c : ℝ) {t : ℝ}
    {ω : MarkovFlightSampleSpace m} (ht0 : 0 ≤ t) (ht : t ≤ markovFlightInterarrival ω 0) :
    markovRandomFlight m c t ω = (c * t) • (ω.2 0 : EuclideanSpace ℝ (Fin m)) := by
  have h1 : t ≤ markovFlightSwitchTime ω 1 := by rwa [markovFlightSwitchTime_one]
  rw [flight_eq_sum_range c h1, Finset.sum_range_one, markovFlightSegmentDuration_eq_min_sub_min,
    markovFlightSwitchTime_one, markovFlightSwitchTime_zero, min_eq_left ht, min_eq_right ht0,
    sub_zero]
/-- Deterministic one-step renewal shift equation for `τ_0(ω) ≤ t`. -/
theorem markovRandomFlight_of_interarrival_le {m : ℕ} (c : ℝ) {t : ℝ}
    {ω : MarkovFlightSampleSpace m} (ht : markovFlightInterarrival ω 0 ≤ t) :
    markovRandomFlight m c t ω =
      (c * markovFlightInterarrival ω 0) • (ω.2 0 : EuclideanSpace ℝ (Fin m)) +
        markovRandomFlight m c (t - markovFlightInterarrival ω 0) (markovFlightShift ω) := by
  have hsh : ∀ n, markovFlightSwitchTime ω (n + 1) =
      markovFlightInterarrival ω 0 + markovFlightSwitchTime (markovFlightShift ω) n := fun n ↦ by
    rw [markovFlightSwitchTime_def, Finset.sum_range_succ', add_comm, markovFlightSwitchTime_def]
    rfl
  have hmin : ∀ a : ℝ, min t (markovFlightInterarrival ω 0 + a) =
      markovFlightInterarrival ω 0 + min (t - markovFlightInterarrival ω 0) a := fun a ↦ by
    simp only [min_def]; split_ifs <;> linarith
  rw [markovRandomFlight_def, (summable_flight_term m c t ω).tsum_eq_zero_add]; congr 1
  · rw [markovFlightSegmentDuration_eq_min_sub_min, markovFlightSwitchTime_one,
      markovFlightSwitchTime_zero, min_eq_right ht,
      min_eq_right ((markovFlightInterarrival_nonneg ω 0).trans ht), sub_zero]
  · rw [markovRandomFlight_def]; refine tsum_congr fun j ↦ ?_; congr 2
    rw [markovFlightSegmentDuration_eq_min_sub_min, markovFlightSegmentDuration_eq_min_sub_min,
      hsh (j + 1), hsh j, hmin, hmin]; ring
private lemma flight_eq_min_add_shift {m : ℕ} (c : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ω : MarkovFlightSampleSpace m) : markovRandomFlight m c t ω =
      (c * min t (markovFlightInterarrival ω 0)) • (ω.2 0 : Euc m) +
        markovRandomFlight m c (t - min t (markovFlightInterarrival ω 0))
          (markovFlightShift ω) := by
  by_cases hle : markovFlightInterarrival ω 0 ≤ t
  · rw [min_eq_right hle, markovRandomFlight_of_interarrival_le c hle]
  · rw [min_eq_left (le_of_not_ge hle), sub_self, markovRandomFlight_zero, add_zero,
      markovRandomFlight_of_lt_interarrival c ht (le_of_not_ge hle)]
end SamplePathRegularity

/-! ### 4. Law, orthogonal invariance, characteristic function, Volterra & Laplace formulas -/
section LawAndCharFun
/-- Probability law of `markovRandomFlight m c t` on `EuclideanSpace ℝ (Fin m)`. -/
def markovRandomFlightLaw (m : ℕ) (c lam t : ℝ) : Measure (EuclideanSpace ℝ (Fin m)) :=
  (markovFlightSampleMeasure m lam).map (markovRandomFlight m c t)
theorem markovRandomFlightLaw_def (m : ℕ) (c lam t : ℝ) :
    markovRandomFlightLaw m c lam t =
      (markovFlightSampleMeasure m lam).map (markovRandomFlight m c t) := by rfl
/-- For `1 ≤ m` and `0 < lam`, `markovRandomFlightLaw m c lam t` is a probability measure. -/
theorem isProbabilityMeasure_markovRandomFlightLaw {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (t : ℝ) : IsProbabilityMeasure (markovRandomFlightLaw m c lam t) := by
  have := isProbabilityMeasure_markovFlightSampleMeasure hm hlam
  exact ⟨by rw [markovRandomFlightLaw_def,
    Measure.map_apply (measurable_markovRandomFlight m c t) .univ, preimage_univ, measure_univ]⟩
/-- Full mass `markovRandomFlightLaw m c lam t (Metric.closedBall 0 (c * t)) = 1` (`1 ≤ m`,
`0 ≤ c`, `0 < lam`, `0 ≤ t`). -/
theorem markovRandomFlightLaw_closedBall {m : ℕ} (hm : 1 ≤ m) {c lam t : ℝ} (hc : 0 ≤ c)
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    markovRandomFlightLaw m c lam t (Metric.closedBall 0 (c * t)) = 1 := by
  have := isProbabilityMeasure_markovFlightSampleMeasure hm hlam
  have hpre : markovRandomFlight m c t ⁻¹' Metric.closedBall 0 (c * t) = univ :=
    eq_univ_of_forall fun ω ↦ markovRandomFlight_mem_closedBall hc ht ω
  rw [markovRandomFlightLaw_def, Measure.map_apply (measurable_markovRandomFlight m c t)
    Metric.isClosed_closedBall.measurableSet, hpre, measure_univ]
/-- Orthogonal invariance of `markovRandomFlightLaw` under any linear isometric equivalence `U`. -/
theorem map_linearIsometryEquiv_markovRandomFlightLaw {m : ℕ} (c lam t : ℝ)
    (U : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    (markovRandomFlightLaw m c lam t).map U = markovRandomFlightLaw m c lam t := by
  by_cases hm : 1 ≤ m
  · have := nontrivial_euc hm
    let g : Sph m → Sph m := Subtype.map U fun x hx ↦ by simpa using hx
    have hg : Measurable g := U.continuous.measurable.subtype_map _
    have hg_pi : Measurable (fun (y : ℕ → Sph m) k ↦ g (y k)) :=
      Measurable.of_eval fun k ↦ hg.comp (measurable_pi_apply k)
    let G : MarkovFlightSampleSpace m → MarkovFlightSampleSpace m := Prod.map id fun y k ↦ g (y k)
    have hP : (markovFlightSampleMeasure m lam).map G = markovFlightSampleMeasure m lam := by
      rw [markovFlightSampleMeasure_def, ← Measure.map_prod_map _ _ measurable_id hg_pi,
        Measure.map_id, Measure.infinitePi_map_pi _ fun _ ↦ hg]
      simp only [g, LinearIsometryEquiv.map_uniformSphereMeasure]
    have hcomm : (U ∘ markovRandomFlight m c t) = markovRandomFlight m c t ∘ G := funext fun ω ↦ by
      simp only [Function.comp_apply, markovRandomFlight_def]
      have hU : U (∑' j, (c * markovFlightSegmentDuration t ω j) • (ω.2 j : Euc m)) =
          ∑' j, U ((c * markovFlightSegmentDuration t ω j) • (ω.2 j : Euc m)) :=
        U.toContinuousLinearMap.map_tsum (summable_flight_term m c t ω)
      rw [hU]; exact tsum_congr fun j ↦ by rw [map_smul]; rfl
    rw [markovRandomFlightLaw_def,
      Measure.map_map U.continuous.measurable (measurable_markovRandomFlight m c t), hcomm,
      ← Measure.map_map (measurable_markovRandomFlight m c t) (measurable_id.prodMap hg_pi), hP]
  · obtain rfl : m = 0 := by omega
    have : IsEmpty (MarkovFlightSampleSpace 0) := ⟨fun ω ↦ (zero_ne_one (α := ℝ)) <| by
      simpa [Subsingleton.elim (ω.2 0 : Euc 0) 0] using norm_dir ω 0⟩
    simp [markovRandomFlightLaw_def, Measure.eq_zero_of_isEmpty (markovFlightSampleMeasure 0 lam)]

/-- Real-valued characteristic function `H(α, t) = Re E[exp (i ⟪X(t), α⟫)]`. -/
def markovFlightCharFun (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℝ :=
  (charFun (markovRandomFlightLaw m c lam t) α).re
theorem markovFlightCharFun_def (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    markovFlightCharFun m c lam α t = (charFun (markovRandomFlightLaw m c lam t) α).re := by rfl
/-- Complex coercion `(markovFlightCharFun m c lam α t : ℂ) = charFun (markovRandomFlightLaw ...)`.
-/
theorem ofReal_markovFlightCharFun (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    (markovFlightCharFun m c lam α t : ℂ) = charFun (markovRandomFlightLaw m c lam t) α := by
  let μ := markovRandomFlightLaw m c lam t
  have hneg := map_linearIsometryEquiv_markovRandomFlightLaw (m := m) c lam t
    (LinearIsometryEquiv.neg ℝ)
  have heven : charFun μ (-α) = charFun μ α := by
    conv_rhs => dsimp only [μ]; rw [← hneg]
    rw [charFun_apply, charFun_apply,
      integral_map (LinearIsometryEquiv.neg ℝ).continuous.measurable.aemeasurable (by fun_prop)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [inner_neg_left, inner_neg_right])
  exact Complex.conj_eq_iff_re.mp (by rw [← charFun_neg, heven])
/-- Cosine expectation representation `H(α, t) = ∫ ω, cos ⟪α, X(t)(ω)⟫ ∂P` (`1 ≤ m`, `0 < lam`). -/
theorem markovFlightCharFun_eq_integral_cos {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (α : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    markovFlightCharFun m c lam α t =
      ∫ ω, Real.cos ⟪α, markovRandomFlight m c t ω⟫_ℝ ∂markovFlightSampleMeasure m lam := by
  have := isProbabilityMeasure_markovFlightSampleMeasure hm hlam
  have hint : Integrable (fun ω ↦ Complex.exp (⟪markovRandomFlight m c t ω, α⟫_ℝ * Complex.I))
      (markovFlightSampleMeasure m lam) := Integrable.of_bound (by fun_prop) 1
    (Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  rw [markovFlightCharFun_def, markovRandomFlightLaw_def, charFun_apply,
    integral_map (measurable_markovRandomFlight m c t).aemeasurable (by fun_prop),
    show (∫ ω, Complex.exp (⟪markovRandomFlight m c t ω, α⟫_ℝ * Complex.I)
      ∂markovFlightSampleMeasure m lam).re = ∫ ω,
      (Complex.exp (⟪markovRandomFlight m c t ω, α⟫_ℝ * Complex.I)).re
      ∂markovFlightSampleMeasure m lam by simpa using (integral_re hint).symm]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [Complex.exp_ofReal_mul_I_re, real_inner_comm])
@[simp, grind =]
theorem markovFlightCharFun_zero_time {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (α : EuclideanSpace ℝ (Fin m)) : markovFlightCharFun m c lam α 0 = 1 := by
  have := isProbabilityMeasure_markovFlightSampleMeasure hm hlam
  simp [markovFlightCharFun_eq_integral_cos hm c hlam α 0]
@[simp, grind =]
theorem markovFlightCharFun_zero_freq {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (t : ℝ) : markovFlightCharFun m c lam 0 t = 1 := by
  have := isProbabilityMeasure_markovRandomFlightLaw hm c hlam t
  rw [markovFlightCharFun_def, charFun_zero]; simp
@[simp, grind =]
theorem markovFlightCharFun_comp_linearIsometryEquiv (m : ℕ) (c lam : ℝ)
    (U : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (α : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    markovFlightCharFun m c lam (U α) t = markovFlightCharFun m c lam α t := by
  have hU := map_linearIsometryEquiv_markovRandomFlightLaw c lam t U
  refine congrArg Complex.re ?_; conv_lhs => rw [← hU]
  rw [charFun_apply, charFun_apply, integral_map U.continuous.measurable.aemeasurable (by fun_prop)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [U.inner_map_map x α])
/-- Radial invariance: `markovFlightCharFun m c lam α t` depends on `α` only through `‖α‖`. -/
theorem markovFlightCharFun_eq_of_norm_eq {m : ℕ} (c lam : ℝ)
    {α β : EuclideanSpace ℝ (Fin m)} (h : ‖α‖ = ‖β‖) (t : ℝ) :
    markovFlightCharFun m c lam α t = markovFlightCharFun m c lam β t := by
  rw [← Submodule.reflection_sub h, markovFlightCharFun_comp_linearIsometryEquiv]
/-- Uniform amplitude bound `|markovFlightCharFun m c lam α t| ≤ 1` (`1 ≤ m`, `0 < lam`). -/
theorem abs_markovFlightCharFun_le_one {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (α : EuclideanSpace ℝ (Fin m)) (t : ℝ) : |markovFlightCharFun m c lam α t| ≤ 1 := by
  have := isProbabilityMeasure_markovRandomFlightLaw hm c hlam t
  exact (Complex.abs_re_le_norm _).trans (norm_charFun_le_one α)
/-- Continuity of `t ↦ markovFlightCharFun m c lam α t` on `ℝ` (`1 ≤ m`, `0 < lam`). -/
@[fun_prop]
theorem continuous_markovFlightCharFun {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (α : EuclideanSpace ℝ (Fin m)) : Continuous (markovFlightCharFun m c lam α) := by
  have := isProbabilityMeasure_markovFlightSampleMeasure hm hlam
  rw [funext (markovFlightCharFun_eq_integral_cos hm c hlam α)]
  exact continuous_of_dominated (fun _ ↦ by fun_prop)
    (fun _ ↦ Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _))
    (integrable_const (1 : ℝ)) (Eventually.of_forall fun _ ↦ by fun_prop)
/-- Continuity of `markovFlightCharFun m c lam α` on `[0, ∞)` (`1 ≤ m`, `0 < lam`). -/
theorem continuousOn_markovFlightCharFun {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (α : EuclideanSpace ℝ (Fin m)) : ContinuousOn (markovFlightCharFun m c lam α) (Ici 0) :=
  (continuous_markovFlightCharFun hm c hlam α).continuousOn

/-- Renewal Volterra integral equation for `markovFlightCharFun` (`1 ≤ m`, `0 < lam`, `0 ≤ t`). -/
theorem markovFlightCharFun_eq_volterra {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (α : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 ≤ t) :
    markovFlightCharFun m c lam α t = dampedSphereFourierKernel m c lam α t +
      lam * ∫ u in (0 : ℝ)..t, dampedSphereFourierKernel m c lam α u *
        markovFlightCharFun m c lam α (t - u) := by
  have := isProbabilityMeasure_expMeasure hlam; have := nontrivial_euc hm
  have := isProbabilityMeasure_markovFlightSampleMeasure hm hlam
  let ν := expMeasure lam; let σ := TauCeti.Probability.uniformSphereMeasure (Euc m)
  let P := markovFlightSampleMeasure m lam; let H := markovFlightCharFun m c lam α
  let Φ : ℝ × (Sph m × MarkovFlightSampleSpace m) → ℂ := fun p ↦
    Complex.exp (⟪(c * min t (max p.1 0)) • (p.2.1 : Euc m) +
      markovRandomFlight m c (t - min t (max p.1 0)) p.2.2, α⟫_ℝ * Complex.I)
  have hΦ_meas : Measurable Φ := by fun_prop
  have hΦ_int : Integrable Φ (ν.prod (σ.prod P)) := Integrable.of_bound
    hΦ_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ by dsimp only [Φ]; rw [Complex.norm_exp_ofReal_mul_I])
  have hchar_P : ∀ s : ℝ, ∫ ω', Complex.exp (⟪markovRandomFlight m c s ω', α⟫_ℝ * Complex.I) ∂P =
      (H s : ℂ) := fun s ↦ by
    rw [ofReal_markovFlightCharFun, markovRandomFlightLaw_def, charFun_apply,
      integral_map (measurable_markovRandomFlight m c s).aemeasurable (by fun_prop)]
  have hsphere : ∀ s : ℝ, ∫ y : Sph m, Complex.exp (⟪(c * s) • (y : Euc m), α⟫_ℝ * Complex.I) ∂σ =
      sphereMeasureFourier m ((c * s / (2 * Real.pi)) • α) := fun s ↦ by
    rw [← sphereMeasureFourier_neg, sphereMeasureFourier_def]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only; congr 1
    simp only [inner_neg_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_comm α]; push_cast; field_simp [Real.pi_ne_zero]
  let J₀ : ℝ → ℂ := fun u ↦ sphereMeasureFourier m ((c * min t u / (2 * Real.pi)) • α) *
    (H (t - min t u) : ℂ)
  have hJ_ae : (fun u : ℝ ↦ ∫ q, Φ (u, q) ∂(σ.prod P)) =ᵐ[ν] J₀ := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam] with u hu0
    let f₁ : Sph m → ℂ := fun y ↦ Complex.exp (⟪(c * min t u) • (y : Euc m), α⟫_ℝ * Complex.I)
    let f₂ : MarkovFlightSampleSpace m → ℂ := fun ω' ↦
      Complex.exp (⟪markovRandomFlight m c (t - min t u) ω', α⟫_ℝ * Complex.I)
    have hc : (fun q ↦ Φ (u, q)) = fun q ↦ f₁ q.1 * f₂ q.2 := funext fun q ↦ by
      simp only [Φ, f₁, f₂, max_eq_left hu0.le, inner_add_left, Complex.ofReal_add, add_mul,
        Complex.exp_add]
    rw [hc, integral_prod_mul (μ := σ) (ν := P) f₁ f₂, hsphere, hchar_P]
  have hJ₀_cont : Continuous J₀ := by dsimp only [J₀, H]; fun_prop
  have hInt : IntegrableOn (fun u : ℝ ↦ (lam * Real.exp (-(lam * u))) • J₀ u) (Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul lam).mono'
      (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hlam, abs_of_pos (Real.exp_pos _),
          neg_mul]; refine mul_le_of_le_one_right (by positivity) ?_
        dsimp only [J₀, H]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (abs_markovFlightCharFun_le_one hm c hlam α _)).trans
          (norm_sphereMeasureFourier_le_one _ _))
  have hexp_tail : ∫ u in Ioi t, lam * Real.exp (-(lam * u)) = Real.exp (-lam * t) := by
    simp_rw [← neg_mul]; rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) t]
    field_simp [hlam.ne']
  apply Complex.ofReal_injective
  calc (H t : ℂ) = ∫ ω, Φ (ω.1 0, (ω.2 0, markovFlightShift ω)) ∂P := by
        rw [← hchar_P t]; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Φ]; rw [← markovFlightInterarrival_def, ← flight_eq_min_add_shift c ht ω]
    _ = ∫ u : ℝ, (∫ q, Φ (u, q) ∂(σ.prod P)) ∂ν := by
        rw [← integral_map (by fun_prop) hΦ_meas.aestronglyMeasurable,
          map_zero_shift_markovFlightSampleMeasure hm hlam, integral_prod Φ hΦ_int]
    _ = ∫ u in Ioi (0 : ℝ), (lam * Real.exp (-(lam * u))) • J₀ u :=
        (integral_congr_ae hJ_ae).trans
          (TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam J₀)
    _ = _ := by
        rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hInt.mono_set Ioc_subset_Ioi_self) (hInt.mono_set (Ioi_subset_Ioi ht))]
        have hc₁ : ∀ u ∈ Ioc (0 : ℝ) t, (lam * Real.exp (-(lam * u))) • J₀ u = (lam : ℂ) *
            ((dampedSphereFourierKernel m c lam α u * H (t - u) : ℝ) : ℂ) := fun u hu ↦ by
          dsimp only [J₀]; simp only [min_eq_right hu.2, Complex.real_smul, Complex.ofReal_mul,
            ofReal_dampedSphereFourierKernel, neg_mul]; ring
        have hc₂ : ∀ u ∈ Ioi t, (lam * Real.exp (-(lam * u))) • J₀ u = (lam * Real.exp
            (-(lam * u))) • sphereMeasureFourier m ((c * t / (2 * Real.pi)) • α) := fun u hu ↦ by
          dsimp only [J₀, H]
          simp [min_eq_left (le_of_lt hu), markovFlightCharFun_zero_time hm c hlam]
        rw [setIntegral_congr_fun measurableSet_Ioc hc₁, integral_const_mul,
          ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_ofReal,
          setIntegral_congr_fun measurableSet_Ioi hc₂, integral_smul_const, hexp_tail,
          Complex.real_smul, ← ofReal_dampedSphereFourierKernel]; push_cast; ring

/-- Right-half-plane holomorphy of the complex Fourier–Laplace transform (`1 ≤ m`, `0 < lam`). -/
theorem differentiableOn_integral_cexp_neg_mul_markovFlightCharFun {m : ℕ} (hm : 1 ≤ m) (c : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (α : EuclideanSpace ℝ (Fin m)) : DifferentiableOn ℂ (fun s : ℂ ↦
      ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (markovFlightCharFun m c lam α t : ℂ))
      {s : ℂ | 0 < s.re} :=
  differentiableOn_integral_cexp_neg_mul_of_bound fun t _ ↦
    abs_markovFlightCharFun_le_one hm c hlam α t
/-- Complex right-half-plane Volterra resolvent formula (`1 ≤ m`, `0 < lam`, `0 < s.re`). -/
theorem integral_cexp_neg_mul_markovFlightCharFun {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (α : EuclideanSpace ℝ (Fin m)) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (markovFlightCharFun m c lam α t : ℂ) =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (dampedSphereFourierKernel m c lam α t : ℂ)) /
        (1 - (lam : ℂ) * ∫ t in Ioi (0 : ℝ),
          Complex.exp (-s * t) * (dampedSphereFourierKernel m c lam α t : ℂ)) :=
  integral_cexp_neg_mul_eq_of_volterra m c hlam α (continuousOn_markovFlightCharFun hm c hlam α)
    (fun t _ ↦ abs_markovFlightCharFun_le_one hm c hlam α t)
    (fun _ ht ↦ markovFlightCharFun_eq_volterra hm c hlam α ht) hs
/-- Exact Gauss hypergeometric Laplace transform formula (`2 ≤ m`, `0 < lam`, `0 < s`). -/
theorem integral_exp_neg_mul_markovFlightCharFun {m : ℕ} (hm : 2 ≤ m) (c : ℝ) {lam s : ℝ}
    (hlam : 0 < lam) (hs : 0 < s) (α : EuclideanSpace ℝ (Fin m)) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * markovFlightCharFun m c lam α t =
      ordinaryHypergeometric (1 / 2) (((m : ℝ) - 2) / 2) ((m : ℝ) / 2)
          ((c * ‖α‖) ^ 2 / ((s + lam) ^ 2 + (c * ‖α‖) ^ 2)) /
        (Real.sqrt ((s + lam) ^ 2 + (c * ‖α‖) ^ 2) - lam * ordinaryHypergeometric (1 / 2)
          (((m : ℝ) - 2) / 2) ((m : ℝ) / 2) ((c * ‖α‖) ^ 2 / ((s + lam) ^ 2 + (c * ‖α‖) ^ 2))) :=
  integral_exp_neg_mul_eq_ordinaryHypergeometric_div_of_volterra hm c hlam hs α
    (continuousOn_markovFlightCharFun (by omega) c hlam α)
    (fun t _ ↦ abs_markovFlightCharFun_le_one (by omega) c hlam α t)
    (fun _ ht ↦ markovFlightCharFun_eq_volterra (by omega) c hlam α ht)
/-- Shifted Gauss hypergeometric Laplace transform formula (`2 ≤ m`, `0 < lam`, `lam < s`). -/
theorem integral_exp_neg_mul_exp_mul_markovFlightCharFun {m : ℕ} (hm : 2 ≤ m) (c : ℝ) {lam s : ℝ}
    (hlam : 0 < lam) (hs : lam < s) (α : EuclideanSpace ℝ (Fin m)) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) *
        (Real.exp (lam * t) * markovFlightCharFun m c lam α t) =
      ordinaryHypergeometric (1 / 2) (((m : ℝ) - 2) / 2) ((m : ℝ) / 2)
          ((c * ‖α‖) ^ 2 / (s ^ 2 + (c * ‖α‖) ^ 2)) /
        (Real.sqrt (s ^ 2 + (c * ‖α‖) ^ 2) - lam * ordinaryHypergeometric (1 / 2)
          (((m : ℝ) - 2) / 2) ((m : ℝ) / 2) ((c * ‖α‖) ^ 2 / (s ^ 2 + (c * ‖α‖) ^ 2))) := by
  have hc : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-(s * t)) * (Real.exp (lam * t) *
      markovFlightCharFun m c lam α t) = Real.exp (-((s - lam) * t)) *
        markovFlightCharFun m c lam α t := fun t _ ↦ by rw [← mul_assoc, ← Real.exp_add]; ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hc,
    integral_exp_neg_mul_markovFlightCharFun hm c hlam (sub_pos.mpr hs) α, sub_add_cancel]

end LawAndCharFun
end Papers.arxiv_2311_08102
