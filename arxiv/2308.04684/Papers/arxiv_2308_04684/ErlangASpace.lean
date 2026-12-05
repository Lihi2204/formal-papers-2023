module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Myoung Ko, Jamol Pender, Jin Xu, "The
   Number of Overlapping Customers in Erlang-A Queues: An Asymptotic Approach",
   arXiv:2308.04684 (v1), https://arxiv.org/abs/2308.04684v1, DOI:
   https://doi.org/10.1017/S0269964824000251. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2308_04684.PathwiseWait
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.PointProcess.ArrivalTimeChange
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.Renewal.ArrivalMeasure
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Canonical Halfin–Whitt Erlang-A Probability Space and Scaled Processes

Constructs, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the canonical
probability space `(ErlangASpace, erlangAMeasure mu)` carrying three independent unit-rate Poisson
random measures $(\Pi_1, \Pi_2, \Pi_3)$ and an independent $\mathrm{Exp}(\mu)$ virtual customer
service time $\mathcal{S}$, defines the Halfin–Whitt scaled queue length $Q^\eta(t)$ and virtual
waiting time $W^\eta(t)$ for `arXiv:2308.04684v1`, and proves joint measurability and post-$t$
arrival independence.

## Main declarations

- `Papers.arxiv_2308_04684.ErlangASpace`, `erlangAMeasure`, `arrivalPRM`, `servicePRM`,
  `abandonPRM`, `virtualServiceTime`
- `Papers.arxiv_2308_04684.scaledQueueLength`, `scaledVirtualWait`, `postArrivalPRM`,
  `scaledOverlapProcess`, `overlapProcess`
- `Papers.arxiv_2308_04684.indepFun_arrivalPRM_restrict_Ioi_queue_wait_service`,
  `indepFun_postArrivalPRM_service_wait_queue`

## Source correspondence

- Time-changed Poisson stochastic queueing model and scaled processes (`arXiv:2308.04684v1`,
  `mainArxiv0809.tex:155-185`)
- Virtual customer overlap process `\eqref{overlap_process}` and scaled process `\eqref{eq:3-3}`
  (`mainArxiv0809.tex:457-465, 494-496`)

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_04684

/-! ### 1. Canonical Erlang-A probability space and unit-rate PRM laws -/

/-- Canonical sample space carrying $(\Pi_1, \Pi_2, \Pi_3)$ on $\mathbb{R}_{\ge 0}$ and the
virtual customer's service time $\mathcal{S} \in \mathbb{R}$. -/
abbrev ErlangASpace : Type := Measure ℝ≥0 × Measure ℝ≥0 × Measure ℝ≥0 × ℝ

/-- Product probability measure on `ErlangASpace` making $\Pi_1, \Pi_2, \Pi_3$ independent
unit-rate Poisson random measures and $\mathcal{S} \sim \mathrm{Exp}(\mu)$ independent of them. -/
def erlangAMeasure (mu : ℝ) : Measure ErlangASpace :=
  nnvolume.poissonLaw.prod (nnvolume.poissonLaw.prod (nnvolume.poissonLaw.prod (expMeasure mu)))
/-- Defining equation for `erlangAMeasure`. -/
theorem erlangAMeasure_def (mu : ℝ) : erlangAMeasure mu = nnvolume.poissonLaw.prod
    (nnvolume.poissonLaw.prod (nnvolume.poissonLaw.prod (expMeasure mu))) := by rfl

/-- Unit arrival Poisson random measure $\Pi_1$ on `ErlangASpace`. -/
def arrivalPRM (ω : ErlangASpace) : Measure ℝ≥0 := ω.1
/-- Defining equation for `arrivalPRM`. -/
theorem arrivalPRM_def : arrivalPRM = fun ω : ErlangASpace ↦ ω.1 := by rfl
/-- Evaluation formula for `arrivalPRM`. -/
@[simp] theorem arrivalPRM_apply (ω : ErlangASpace) : arrivalPRM ω = ω.1 := by rfl

/-- Unit service-completion Poisson random measure $\Pi_2$ on `ErlangASpace`. -/
def servicePRM (ω : ErlangASpace) : Measure ℝ≥0 := ω.2.1
/-- Defining equation for `servicePRM`. -/
theorem servicePRM_def : servicePRM = fun ω : ErlangASpace ↦ ω.2.1 := by rfl
/-- Evaluation formula for `servicePRM`. -/
@[simp] theorem servicePRM_apply (ω : ErlangASpace) : servicePRM ω = ω.2.1 := by rfl

/-- Unit abandonment Poisson random measure $\Pi_3$ on `ErlangASpace`. -/
def abandonPRM (ω : ErlangASpace) : Measure ℝ≥0 := ω.2.2.1
/-- Defining equation for `abandonPRM`. -/
theorem abandonPRM_def : abandonPRM = fun ω : ErlangASpace ↦ ω.2.2.1 := by rfl
/-- Evaluation formula for `abandonPRM`. -/
@[simp] theorem abandonPRM_apply (ω : ErlangASpace) : abandonPRM ω = ω.2.2.1 := by rfl

/-- Virtual customer's service time $\mathcal{S}$ on `ErlangASpace`. -/
def virtualServiceTime (ω : ErlangASpace) : ℝ := ω.2.2.2
/-- Defining equation for `virtualServiceTime`. -/
theorem virtualServiceTime_def : virtualServiceTime = fun ω : ErlangASpace ↦ ω.2.2.2 := by rfl
/-- Evaluation formula for `virtualServiceTime`. -/
@[simp] theorem virtualServiceTime_apply (ω : ErlangASpace) : virtualServiceTime ω = ω.2.2.2 := by
  rfl

/-- Measurability of `arrivalPRM`. -/
theorem measurable_arrivalPRM : Measurable arrivalPRM := measurable_fst
/-- Measurability of `servicePRM`. -/
theorem measurable_servicePRM : Measurable servicePRM := measurable_fst.comp measurable_snd
/-- Measurability of `abandonPRM`. -/
theorem measurable_abandonPRM : Measurable abandonPRM :=
  measurable_fst.comp (measurable_snd.comp measurable_snd)
/-- Measurability of `virtualServiceTime`. -/
theorem measurable_virtualServiceTime : Measurable virtualServiceTime :=
  measurable_snd.comp (measurable_snd.comp measurable_snd)

/-- For $\mu > 0$, `erlangAMeasure mu` is a probability measure. -/
theorem isProbabilityMeasure_erlangAMeasure {mu : ℝ} (hmu : 0 < mu) :
    IsProbabilityMeasure (erlangAMeasure mu) := by
  have := isProbabilityMeasure_expMeasure hmu; rw [erlangAMeasure_def]; infer_instance

private theorem isPoissonRandomMeasure_id_poissonLaw :
    IsPoissonRandomMeasure nnvolume.poissonLaw id ((1 : ℝ≥0∞) • nnvolume) := by
  rw [one_smul]
  exact isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun _ hf ↦ nnvolume.laplaceFunctional_poissonLaw hf

private theorem map_snd_snd_erlangAMeasure {mu : ℝ} (hmu : 0 < mu) :
    (erlangAMeasure mu).map (fun ω ↦ ω.2.2) = nnvolume.poissonLaw.prod (expMeasure mu) := by
  have := isProbabilityMeasure_expMeasure hmu
  rw [show (fun ω : ErlangASpace ↦ ω.2.2) = Prod.snd ∘ Prod.snd from rfl,
    ← Measure.map_map measurable_snd measurable_snd, erlangAMeasure_def, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]

/-- Under `erlangAMeasure mu` ($\mu > 0$), `arrivalPRM` is a unit-rate Poisson random measure. -/
theorem isPoissonRandomMeasure_arrivalPRM {mu : ℝ} (hmu : 0 < mu) :
    IsPoissonRandomMeasure (erlangAMeasure mu) arrivalPRM ((1 : ℝ≥0∞) • nnvolume) := by
  have := isProbabilityMeasure_expMeasure hmu
  refine isPoissonRandomMeasure_id_poissonLaw.of_identDistrib measurable_arrivalPRM
    ⟨aemeasurable_id, measurable_arrivalPRM.aemeasurable, ?_⟩
  rw [Measure.map_id, erlangAMeasure_def, arrivalPRM_def, Measure.map_fst_prod, measure_univ,
    one_smul]

/-- Under `erlangAMeasure mu` ($\mu > 0$), `servicePRM` is a unit-rate Poisson random measure. -/
theorem isPoissonRandomMeasure_servicePRM {mu : ℝ} (hmu : 0 < mu) :
    IsPoissonRandomMeasure (erlangAMeasure mu) servicePRM ((1 : ℝ≥0∞) • nnvolume) := by
  have := isProbabilityMeasure_expMeasure hmu
  refine isPoissonRandomMeasure_id_poissonLaw.of_identDistrib measurable_servicePRM
    ⟨aemeasurable_id, measurable_servicePRM.aemeasurable, ?_⟩
  rw [Measure.map_id, servicePRM_def, show (fun ω : ErlangASpace ↦ ω.2.1) = Prod.fst ∘ Prod.snd
      from rfl, ← Measure.map_map measurable_fst measurable_snd, erlangAMeasure_def,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

/-- Under `erlangAMeasure mu` ($\mu > 0$), `abandonPRM` is a unit-rate Poisson random measure. -/
theorem isPoissonRandomMeasure_abandonPRM {mu : ℝ} (hmu : 0 < mu) :
    IsPoissonRandomMeasure (erlangAMeasure mu) abandonPRM ((1 : ℝ≥0∞) • nnvolume) := by
  have := isProbabilityMeasure_expMeasure hmu
  refine isPoissonRandomMeasure_id_poissonLaw.of_identDistrib measurable_abandonPRM
    ⟨aemeasurable_id, measurable_abandonPRM.aemeasurable, ?_⟩
  have hmap : (erlangAMeasure mu).map abandonPRM =
      ((erlangAMeasure mu).map (fun ω ↦ ω.2.2)).map Prod.fst :=
    (Measure.map_map measurable_fst (measurable_snd.comp measurable_snd)).symm
  rw [Measure.map_id, hmap, map_snd_snd_erlangAMeasure hmu, Measure.map_fst_prod, measure_univ,
    one_smul]

/-- Under `erlangAMeasure mu` ($\mu > 0$), `virtualServiceTime` has law `expMeasure mu`. -/
theorem hasLaw_virtualServiceTime {mu : ℝ} (hmu : 0 < mu) :
    HasLaw virtualServiceTime (expMeasure mu) (erlangAMeasure mu) := by
  have := isProbabilityMeasure_expMeasure hmu
  refine ⟨measurable_virtualServiceTime.aemeasurable, ?_⟩
  have hmap : (erlangAMeasure mu).map virtualServiceTime =
      ((erlangAMeasure mu).map (fun ω ↦ ω.2.2)).map Prod.snd :=
    (Measure.map_map measurable_snd (measurable_snd.comp measurable_snd)).symm
  rw [hmap, map_snd_snd_erlangAMeasure hmu, Measure.map_snd_prod, measure_univ, one_smul]

/-- Almost surely under `erlangAMeasure mu` ($\mu > 0$), `0 < virtualServiceTime ω`. -/
theorem ae_pos_virtualServiceTime {mu : ℝ} (hmu : 0 < mu) :
    ∀ᵐ ω ∂erlangAMeasure mu, 0 < virtualServiceTime ω :=
  ae_pos_of_hasLaw_expMeasure (hasLaw_virtualServiceTime hmu)

/-- `arrivalPRM` is independent of `(servicePRM, abandonPRM, virtualServiceTime)`. -/
theorem indepFun_arrivalPRM_rest {mu : ℝ} (hmu : 0 < mu) :
    IndepFun arrivalPRM (fun ω ↦ (servicePRM ω, abandonPRM ω, virtualServiceTime ω))
      (erlangAMeasure mu) := by
  have := isProbabilityMeasure_expMeasure hmu
  rw [erlangAMeasure_def]; exact indepFun_prod measurable_id measurable_id

/-- `virtualServiceTime` is independent of `(arrivalPRM, servicePRM, abandonPRM)`. -/
theorem indepFun_virtualServiceTime_prms {mu : ℝ} (hmu : 0 < mu) :
    IndepFun virtualServiceTime (fun ω ↦ (arrivalPRM ω, servicePRM ω, abandonPRM ω))
      (erlangAMeasure mu) := by
  have := isProbabilityMeasure_expMeasure hmu; have := isProbabilityMeasure_erlangAMeasure hmu
  let Q := ((nnvolume.poissonLaw.prod nnvolume.poissonLaw).prod nnvolume.poissonLaw).prod
    (expMeasure mu)
  let e : ((Measure ℝ≥0 × Measure ℝ≥0) × Measure ℝ≥0) × ℝ → ErlangASpace :=
    fun p ↦ (p.1.1.1, p.1.1.2, p.1.2, p.2)
  have he_eq : e =
      (MeasurableEquiv.prodAssoc : (Measure ℝ≥0 × Measure ℝ≥0) × (Measure ℝ≥0 × ℝ) ≃ᵐ _) ∘
      (MeasurableEquiv.prodAssoc :
        ((Measure ℝ≥0 × Measure ℝ≥0) × Measure ℝ≥0) × ℝ ≃ᵐ _) := by funext p; rfl
  have he_meas : Measurable e := by
    rw [he_eq]; exact MeasurableEquiv.prodAssoc.measurable.comp MeasurableEquiv.prodAssoc.measurable
  have hQ_map : Q.map e = erlangAMeasure mu := by
    rw [he_eq, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
      MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod, Measure.prodAssoc_prod,
      erlangAMeasure_def]
  have hindQ : IndepFun (fun p : ((Measure ℝ≥0 × Measure ℝ≥0) × Measure ℝ≥0) × ℝ ↦ p.2)
      (fun p ↦ (p.1.1.1, p.1.1.2, p.1.2)) Q :=
    (indepFun_prod (X := fun p : (Measure ℝ≥0 × Measure ℝ≥0) × Measure ℝ≥0 ↦ (p.1.1, p.1.2, p.2))
      (Y := id) ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) measurable_id).symm
  have hmP : Measurable (fun ω : ErlangASpace ↦ (arrivalPRM ω, servicePRM ω, abandonPRM ω)) :=
    measurable_arrivalPRM.prodMk (measurable_servicePRM.prodMk measurable_abandonPRM)
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_virtualServiceTime.aemeasurable
    hmP.aemeasurable, ← hQ_map, Measure.map_map (measurable_virtualServiceTime.prodMk hmP) he_meas,
    Measure.map_map measurable_virtualServiceTime he_meas, Measure.map_map hmP he_meas]
  exact (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
    (hmP.comp he_meas).aemeasurable).mp hindQ

private theorem indepFun_comp_left_with_indep {Ω α β₁ β₂ γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β₁] [MeasurableSpace β₂] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → γ} {f₁ : α → β₁} {f₂ : α → β₂}
    (hX : Measurable X) (hY : Measurable Y) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hXY : IndepFun X Y P) (h12 : IndepFun (fun ω ↦ f₁ (X ω)) (fun ω ↦ f₂ (X ω)) P) :
    IndepFun (fun ω ↦ f₁ (X ω)) (fun ω ↦ (f₂ (X ω), Y ω)) P := by
  have hm1 : Measurable (fun ω ↦ f₁ (X ω)) := hf₁.comp hX
  have hm2 : Measurable (fun ω ↦ f₂ (X ω)) := hf₂.comp hX
  have hm2Y : Measurable (fun ω ↦ (f₂ (X ω), Y ω)) := hm2.prodMk hY
  have h2Y : IndepFun (fun ω ↦ f₂ (X ω)) Y P := hXY.comp hf₂ measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2Y.aemeasurable]
  have hmapXY := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY
  have hmap12 := (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mp h12
  have hmap2Y := (indepFun_iff_map_prod_eq_prod_map_map hm2.aemeasurable hY.aemeasurable).mp h2Y
  rw [show (fun ω ↦ (f₁ (X ω), (f₂ (X ω), Y ω))) = MeasurableEquiv.prodAssoc ∘
        (Prod.map (fun x ↦ (f₁ x, f₂ x)) id) ∘ (fun ω ↦ (X ω, Y ω)) from rfl,
    ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
      (((hf₁.prodMk hf₂).prodMap measurable_id).comp (hX.prodMk hY)),
    ← Measure.map_map ((hf₁.prodMk hf₂).prodMap measurable_id) (hX.prodMk hY),
    hmapXY, ← Measure.map_prod_map _ _ (hf₁.prodMk hf₂) measurable_id, Measure.map_id,
    Measure.map_map (hf₁.prodMk hf₂) hX,
    show (fun a ↦ (f₁ a, f₂ a)) ∘ X = fun ω ↦ (f₁ (X ω), f₂ (X ω)) from rfl,
    hmap12, Measure.prodAssoc_prod, ← hmap2Y]

/-- Post-`a` arrival point process `(arrivalPRM ·).restrict (Ioi a)` is independent of
`((arrivalPRM ·).restrict (Iic a), servicePRM, abandonPRM, virtualServiceTime)`. -/
theorem indepFun_arrivalPRM_restrict_Ioi_past {mu : ℝ} (hmu : 0 < mu) (a : ℝ≥0) :
    IndepFun (fun ω ↦ (arrivalPRM ω).restrict (Ioi a))
      (fun ω ↦ ((arrivalPRM ω).restrict (Iic a), servicePRM ω, abandonPRM ω, virtualServiceTime ω))
      (erlangAMeasure mu) := by
  have := isProbabilityMeasure_erlangAMeasure hmu
  exact indepFun_comp_left_with_indep measurable_arrivalPRM
    (measurable_servicePRM.prodMk (measurable_abandonPRM.prodMk measurable_virtualServiceTime))
    (isPoissonRandomMeasure_id_poissonLaw.restrict measurableSet_Ioi).measurable
    (isPoissonRandomMeasure_id_poissonLaw.restrict measurableSet_Iic).measurable
    (indepFun_arrivalPRM_rest hmu)
    ((isPoissonRandomMeasure_arrivalPRM hmu).indepFun_restrict (s := Ioi a) (t := Iic a)
      measurableSet_Ioi measurableSet_Iic
      (Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hx hy))

/-- Every unit-rate Poisson random measure on $\mathbb{R}_{\ge 0}$ is almost surely a simple
counting measure AND satisfies $N((0, u]) / u \to 1$ as $u \to \infty$. -/
theorem ae_isSimpleCountingMeasure_and_tendsto_of_isPoissonRandomMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure ℝ≥0}
    (hN : IsPoissonRandomMeasure P N ((1 : ℝ≥0∞) • nnvolume)) :
    ∀ᵐ ω ∂P, IsSimpleCountingMeasure (N ω) ∧
      Tendsto (fun u : ℝ≥0 ↦ ((N ω (Ioc 0 u)).toNNReal : ℝ) / (u : ℝ)) atTop (𝓝 1) := by
  have hN0 : IsPoissonRandomMeasure P N nnvolume := by rwa [one_smul] at hN
  have hN1 : IsPoissonRandomMeasure P N (ENNReal.ofReal (1 : ℝ) • nnvolume) := by simpa using hN
  let T : ℕ → Ω → ℝ≥0 := fun n ω ↦ (N ω).interarrivalTime n
  have hindep := hN1.iIndepFun_interarrivalTime zero_lt_one
  have hlaw : ∀ n : ℕ, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ)) P := fun n ↦ by
    simpa [T] using hN1.hasLaw_coe_interarrivalTime zero_lt_one n
  have hae_pos : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < T n ω := ae_all_iff.mpr fun n ↦
    (ae_pos_of_hasLaw_expMeasure (hlaw n)).mono fun _ hω ↦ by exact_mod_cast hω
  filter_upwards [hN1.ae_eq_renewalArrivalMeasure_interarrivalTime zero_lt_one, hae_pos,
    ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw, hN0.ae_isIntegerValued,
    ae_renewalArrivalMeasure_Ioc_eq_of_expMeasure hindep hlaw,
    ae_tendsto_renewalCountNat_div_of_expMeasure (fun _ _ hij ↦ hindep.indepFun hij) hlaw] with
    ω hEq hpos harr hint hcnt hslln
  refine ⟨(isSimpleCountingMeasure_iff _).mpr ⟨?_, hint, ?_, ?_, ?_⟩, ?_⟩
  · rw [hEq, isLocallyFiniteMeasure_renewalArrivalMeasure_iff]; exact harr
  · rw [hEq]; exact renewalArrivalMeasure_singleton_zero T (hpos 0)
  · intro x; rw [hEq]; exact renewalArrivalMeasure_singleton_le_one T (fun n ↦ hpos (n + 1)) x
  · intro n; rw [hEq, occurrenceTime_renewalArrivalMeasure]; exact ENNReal.coe_lt_top
  · simpa only [NNReal.coe_one] using hslln.congr fun u ↦ by
      rw [hEq, hcnt u, ENNReal.toNNReal_natCast, NNReal.coe_natCast]

/-- Every unit-rate Poisson random measure is almost surely a `IsSimpleCountingMeasure`. -/
theorem ae_isSimpleCountingMeasure_of_isPoissonRandomMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure ℝ≥0}
    (hN : IsPoissonRandomMeasure P N ((1 : ℝ≥0∞) • nnvolume)) :
    ∀ᵐ ω ∂P, IsSimpleCountingMeasure (N ω) :=
  (ae_isSimpleCountingMeasure_and_tendsto_of_isPoissonRandomMeasure hN).mono fun _ h ↦ h.1

/-- Strong law of large numbers for a unit-rate Poisson random measure on $\mathbb{R}_{\ge 0}$. -/
theorem ae_tendsto_count_div_atTop_of_isPoissonRandomMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure ℝ≥0}
    (hN : IsPoissonRandomMeasure P N ((1 : ℝ≥0∞) • nnvolume)) :
    ∀ᵐ ω ∂P, Tendsto (fun u : ℝ≥0 ↦ ((N ω (Ioc 0 u)).toNNReal : ℝ) / (u : ℝ)) atTop (𝓝 1) :=
  (ae_isSimpleCountingMeasure_and_tendsto_of_isPoissonRandomMeasure hN).mono fun _ h ↦ h.2

/-! ### 2. Halfin–Whitt scaled queue and virtual waiting time processes on `ErlangASpace` -/

/-- Halfin–Whitt scaled pathwise tuple `(Q^η(t), A₁^η(t), A₂^η(t), A₃^η(t))` with initial
integer queue size `q₀Nat`. -/
def scaledQueueTupleWithInit (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) (ω : ErlangASpace) :
    ℕ × ℝ≥0 × ℝ≥0 × ℝ≥0 :=
  erlangAPath (cleanLocallyFinite (arrivalPRM ω)) (cleanLocallyFinite (servicePRM ω))
    (cleanLocallyFinite (abandonPRM ω)) q₀Nat (η * lam) mu theta (η * c) 0 0 0 t
/-- Defining equation for `scaledQueueTupleWithInit`. -/
theorem scaledQueueTupleWithInit_def (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) :
    scaledQueueTupleWithInit q₀Nat lam mu theta c η t = fun ω ↦
      erlangAPath (cleanLocallyFinite (arrivalPRM ω)) (cleanLocallyFinite (servicePRM ω))
        (cleanLocallyFinite (abandonPRM ω)) q₀Nat (η * lam) mu theta (η * c) 0 0 0 t := by rfl
/-- Evaluation formula for `scaledQueueTupleWithInit`. -/
@[simp] theorem scaledQueueTupleWithInit_apply (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0)
    (ω : ErlangASpace) : scaledQueueTupleWithInit q₀Nat lam mu theta c η t ω =
      erlangAPath (cleanLocallyFinite (arrivalPRM ω)) (cleanLocallyFinite (servicePRM ω))
        (cleanLocallyFinite (abandonPRM ω)) q₀Nat (η * lam) mu theta (η * c) 0 0 0 t := by rfl

/-- Halfin–Whitt scaled queue length `Q^η(t)` with integer initial queue `q₀Nat`. -/
def scaledQueueLengthWithInit (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) (ω : ErlangASpace) : ℕ :=
  erlangAPathCount (cleanLocallyFinite (arrivalPRM ω)) (cleanLocallyFinite (servicePRM ω))
    (cleanLocallyFinite (abandonPRM ω)) q₀Nat (η * lam) mu theta (η * c) 0 0 0 t
/-- Defining equation for `scaledQueueLengthWithInit`. -/
theorem scaledQueueLengthWithInit_def (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) :
    scaledQueueLengthWithInit q₀Nat lam mu theta c η t = fun ω ↦
      erlangAPathCount (cleanLocallyFinite (arrivalPRM ω)) (cleanLocallyFinite (servicePRM ω))
        (cleanLocallyFinite (abandonPRM ω)) q₀Nat (η * lam) mu theta (η * c) 0 0 0 t := by rfl
/-- Evaluation formula for `scaledQueueLengthWithInit`. -/
@[simp] theorem scaledQueueLengthWithInit_apply (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0)
    (ω : ErlangASpace) : scaledQueueLengthWithInit q₀Nat lam mu theta c η t ω =
      erlangAPathCount (cleanLocallyFinite (arrivalPRM ω)) (cleanLocallyFinite (servicePRM ω))
        (cleanLocallyFinite (abandonPRM ω)) q₀Nat (η * lam) mu theta (η * c) 0 0 0 t := by rfl

/-- Halfin–Whitt scaled departure clock `A₂^η(t)` with integer initial queue `q₀Nat`. -/
def scaledDepClockWithInit (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) (ω : ErlangASpace) : ℝ≥0 :=
  erlangAPathClock₂ (cleanLocallyFinite (arrivalPRM ω)) (cleanLocallyFinite (servicePRM ω))
    (cleanLocallyFinite (abandonPRM ω)) q₀Nat (η * lam) mu theta (η * c) 0 0 0 t
/-- Defining equation for `scaledDepClockWithInit`. -/
theorem scaledDepClockWithInit_def (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) :
    scaledDepClockWithInit q₀Nat lam mu theta c η t = fun ω ↦
      erlangAPathClock₂ (cleanLocallyFinite (arrivalPRM ω)) (cleanLocallyFinite (servicePRM ω))
        (cleanLocallyFinite (abandonPRM ω)) q₀Nat (η * lam) mu theta (η * c) 0 0 0 t := by rfl
/-- Evaluation formula for `scaledDepClockWithInit`. -/
@[simp] theorem scaledDepClockWithInit_apply (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0)
    (ω : ErlangASpace) : scaledDepClockWithInit q₀Nat lam mu theta c η t ω =
      erlangAPathClock₂ (cleanLocallyFinite (arrivalPRM ω)) (cleanLocallyFinite (servicePRM ω))
        (cleanLocallyFinite (abandonPRM ω)) q₀Nat (η * lam) mu theta (η * c) 0 0 0 t := by rfl

/-- Halfin–Whitt scaled abandonment clock `A₃^η(t)` with integer initial queue `q₀Nat`. -/
def scaledAbClockWithInit (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) (ω : ErlangASpace) : ℝ≥0 :=
  erlangAPathClock₃ (cleanLocallyFinite (arrivalPRM ω)) (cleanLocallyFinite (servicePRM ω))
    (cleanLocallyFinite (abandonPRM ω)) q₀Nat (η * lam) mu theta (η * c) 0 0 0 t
/-- Defining equation for `scaledAbClockWithInit`. -/
theorem scaledAbClockWithInit_def (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) :
    scaledAbClockWithInit q₀Nat lam mu theta c η t = fun ω ↦
      erlangAPathClock₃ (cleanLocallyFinite (arrivalPRM ω)) (cleanLocallyFinite (servicePRM ω))
        (cleanLocallyFinite (abandonPRM ω)) q₀Nat (η * lam) mu theta (η * c) 0 0 0 t := by rfl
/-- Evaluation formula for `scaledAbClockWithInit`. -/
@[simp] theorem scaledAbClockWithInit_apply (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0)
    (ω : ErlangASpace) : scaledAbClockWithInit q₀Nat lam mu theta c η t ω =
      erlangAPathClock₃ (cleanLocallyFinite (arrivalPRM ω)) (cleanLocallyFinite (servicePRM ω))
        (cleanLocallyFinite (abandonPRM ω)) q₀Nat (η * lam) mu theta (η * c) 0 0 0 t := by rfl

/-- Halfin–Whitt scaled virtual waiting time `W^η(t)` with integer initial queue `q₀Nat`. -/
def scaledVirtualWaitWithInit (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) (ω : ErlangASpace) : ℝ≥0 :=
  virtualWaitPath (cleanLocallyFinite (servicePRM ω)) (cleanLocallyFinite (abandonPRM ω))
    (scaledQueueLengthWithInit q₀Nat lam mu theta c η t ω) ⌈(η * c : ℝ≥0)⌉₊ mu theta (η * c)
    (scaledDepClockWithInit q₀Nat lam mu theta c η t ω)
    (scaledAbClockWithInit q₀Nat lam mu theta c η t ω)
/-- Defining equation for `scaledVirtualWaitWithInit`. -/
theorem scaledVirtualWaitWithInit_def (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) :
    scaledVirtualWaitWithInit q₀Nat lam mu theta c η t = fun ω ↦
      virtualWaitPath (cleanLocallyFinite (servicePRM ω)) (cleanLocallyFinite (abandonPRM ω))
        (scaledQueueLengthWithInit q₀Nat lam mu theta c η t ω) ⌈(η * c : ℝ≥0)⌉₊ mu theta (η * c)
        (scaledDepClockWithInit q₀Nat lam mu theta c η t ω)
        (scaledAbClockWithInit q₀Nat lam mu theta c η t ω) := by rfl
/-- Evaluation formula for `scaledVirtualWaitWithInit`. -/
@[simp] theorem scaledVirtualWaitWithInit_apply (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0)
    (ω : ErlangASpace) : scaledVirtualWaitWithInit q₀Nat lam mu theta c η t ω =
      virtualWaitPath (cleanLocallyFinite (servicePRM ω)) (cleanLocallyFinite (abandonPRM ω))
        (scaledQueueLengthWithInit q₀Nat lam mu theta c η t ω) ⌈(η * c : ℝ≥0)⌉₊ mu theta (η * c)
        (scaledDepClockWithInit q₀Nat lam mu theta c η t ω)
        (scaledAbClockWithInit q₀Nat lam mu theta c η t ω) := by rfl

/-- Canonical Halfin–Whitt scaled queue length `Q^η(t)` starting from `⌊η * q₀⌋₊`. -/
def scaledQueueLength (q₀ lam mu theta c η t : ℝ≥0) (ω : ErlangASpace) : ℕ :=
  scaledQueueLengthWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu theta c η t ω
/-- Defining equation for `scaledQueueLength`. -/
theorem scaledQueueLength_def (q₀ lam mu theta c η t : ℝ≥0) :
    scaledQueueLength q₀ lam mu theta c η t =
      scaledQueueLengthWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu theta c η t := by rfl
/-- Evaluation formula for `scaledQueueLength`. -/
@[simp] theorem scaledQueueLength_apply (q₀ lam mu theta c η t : ℝ≥0) (ω : ErlangASpace) :
    scaledQueueLength q₀ lam mu theta c η t ω =
      scaledQueueLengthWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu theta c η t ω := by rfl

/-- Canonical Halfin–Whitt scaled departure clock `A₂^η(t)` starting from `⌊η * q₀⌋₊`. -/
def scaledDepClock (q₀ lam mu theta c η t : ℝ≥0) (ω : ErlangASpace) : ℝ≥0 :=
  scaledDepClockWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu theta c η t ω
/-- Defining equation for `scaledDepClock`. -/
theorem scaledDepClock_def (q₀ lam mu theta c η t : ℝ≥0) : scaledDepClock q₀ lam mu theta c η t =
    scaledDepClockWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu theta c η t := by rfl
/-- Evaluation formula for `scaledDepClock`. -/
@[simp] theorem scaledDepClock_apply (q₀ lam mu theta c η t : ℝ≥0) (ω : ErlangASpace) :
    scaledDepClock q₀ lam mu theta c η t ω =
      scaledDepClockWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu theta c η t ω := by rfl

/-- Canonical Halfin–Whitt scaled abandonment clock `A₃^η(t)` starting from `⌊η * q₀⌋₊`. -/
def scaledAbClock (q₀ lam mu theta c η t : ℝ≥0) (ω : ErlangASpace) : ℝ≥0 :=
  scaledAbClockWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu theta c η t ω
/-- Defining equation for `scaledAbClock`. -/
theorem scaledAbClock_def (q₀ lam mu theta c η t : ℝ≥0) : scaledAbClock q₀ lam mu theta c η t =
    scaledAbClockWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu theta c η t := by rfl
/-- Evaluation formula for `scaledAbClock`. -/
@[simp] theorem scaledAbClock_apply (q₀ lam mu theta c η t : ℝ≥0) (ω : ErlangASpace) :
    scaledAbClock q₀ lam mu theta c η t ω =
      scaledAbClockWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu theta c η t ω := by rfl

/-- Canonical Halfin–Whitt scaled virtual waiting time `W^η(t)` starting from `⌊η * q₀⌋₊`. -/
def scaledVirtualWait (q₀ lam mu theta c η t : ℝ≥0) (ω : ErlangASpace) : ℝ≥0 :=
  scaledVirtualWaitWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu theta c η t ω
/-- Defining equation for `scaledVirtualWait`. -/
theorem scaledVirtualWait_def (q₀ lam mu theta c η t : ℝ≥0) :
    scaledVirtualWait q₀ lam mu theta c η t =
      scaledVirtualWaitWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu theta c η t := by rfl
/-- Evaluation formula for `scaledVirtualWait`. -/
@[simp] theorem scaledVirtualWait_apply (q₀ lam mu theta c η t : ℝ≥0) (ω : ErlangASpace) :
    scaledVirtualWait q₀ lam mu theta c η t ω =
      scaledVirtualWaitWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu theta c η t ω := by rfl

private theorem measurable_prmsTuple :
    Measurable fun ω : ErlangASpace ↦ (arrivalPRM ω, servicePRM ω, abandonPRM ω) :=
  measurable_arrivalPRM.prodMk (measurable_servicePRM.prodMk measurable_abandonPRM)

private theorem measurable_pathMap (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) :
    Measurable fun p : Measure ℝ≥0 × Measure ℝ≥0 × Measure ℝ≥0 ↦
      erlangAPath (cleanLocallyFinite p.1) (cleanLocallyFinite p.2.1)
        (cleanLocallyFinite p.2.2) q₀Nat (η * lam) mu theta (η * c) 0 0 0 t :=
  measurable_erlangAPath_of_isLocallyFinite (Ω := Measure ℝ≥0 × Measure ℝ≥0 × Measure ℝ≥0)
    (μ₁ := fun p ↦ cleanLocallyFinite p.1) (μ₂ := fun p ↦ cleanLocallyFinite p.2.1)
    (μ₃ := fun p ↦ cleanLocallyFinite p.2.2)
    (measurable_cleanLocallyFinite.comp measurable_fst)
    (measurable_cleanLocallyFinite.comp (measurable_fst.comp measurable_snd))
    (measurable_cleanLocallyFinite.comp (measurable_snd.comp measurable_snd))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    measurable_const measurable_const measurable_const measurable_const measurable_const
    measurable_const measurable_const measurable_const measurable_const

private theorem measurable_queueWaitMap (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) :
    Measurable fun p : Measure ℝ≥0 × Measure ℝ≥0 × Measure ℝ≥0 ↦
      let tup := erlangAPath (cleanLocallyFinite p.1) (cleanLocallyFinite p.2.1)
        (cleanLocallyFinite p.2.2) q₀Nat (η * lam) mu theta (η * c) 0 0 0 t
      (tup.1, virtualWaitPath (cleanLocallyFinite p.2.1) (cleanLocallyFinite p.2.2)
        tup.1 ⌈(η * c : ℝ≥0)⌉₊ mu theta (η * c) tup.2.2.1 tup.2.2.2) := by
  have htup := measurable_pathMap q₀Nat lam mu theta c η t
  exact (measurable_fst.comp htup).prodMk (measurable_virtualWaitPath_of_isLocallyFinite
    (Ω := Measure ℝ≥0 × Measure ℝ≥0 × Measure ℝ≥0)
    (μ₂ := fun p ↦ cleanLocallyFinite p.2.1) (μ₃ := fun p ↦ cleanLocallyFinite p.2.2)
    (measurable_cleanLocallyFinite.comp (measurable_fst.comp measurable_snd))
    (measurable_cleanLocallyFinite.comp (measurable_snd.comp measurable_snd))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (measurable_fst.comp htup)
    measurable_const measurable_const measurable_const measurable_const
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp htup)))
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp htup))))

/-- Everywhere measurability of `scaledQueueTupleWithInit` on `ErlangASpace`. -/
theorem measurable_scaledQueueTupleWithInit (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) :
    Measurable (scaledQueueTupleWithInit q₀Nat lam mu theta c η t) :=
  (measurable_pathMap q₀Nat lam mu theta c η t).comp measurable_prmsTuple

/-- Everywhere measurability of `scaledQueueLengthWithInit` on `ErlangASpace`. -/
theorem measurable_scaledQueueLengthWithInit (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) :
    Measurable (scaledQueueLengthWithInit q₀Nat lam mu theta c η t) := by
  rw [show scaledQueueLengthWithInit q₀Nat lam mu theta c η t =
      fun ω ↦ (scaledQueueTupleWithInit q₀Nat lam mu theta c η t ω).1 from by
    ext ω; simp [erlangAPathCount_apply]]
  exact measurable_fst.comp (measurable_scaledQueueTupleWithInit q₀Nat lam mu theta c η t)

/-- Everywhere measurability of `scaledDepClockWithInit` on `ErlangASpace`. -/
theorem measurable_scaledDepClockWithInit (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) :
    Measurable (scaledDepClockWithInit q₀Nat lam mu theta c η t) := by
  rw [show scaledDepClockWithInit q₀Nat lam mu theta c η t =
      fun ω ↦ (scaledQueueTupleWithInit q₀Nat lam mu theta c η t ω).2.2.1 from by
    ext ω; simp [erlangAPathClock₂_apply]]
  exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_scaledQueueTupleWithInit q₀Nat lam mu theta c η t)))

/-- Everywhere measurability of `scaledAbClockWithInit` on `ErlangASpace`. -/
theorem measurable_scaledAbClockWithInit (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) :
    Measurable (scaledAbClockWithInit q₀Nat lam mu theta c η t) := by
  rw [show scaledAbClockWithInit q₀Nat lam mu theta c η t =
      fun ω ↦ (scaledQueueTupleWithInit q₀Nat lam mu theta c η t ω).2.2.2 from by
    ext ω; simp [erlangAPathClock₃_apply]]
  exact measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_scaledQueueTupleWithInit q₀Nat lam mu theta c η t)))

/-- Everywhere measurability of `scaledVirtualWaitWithInit` on `ErlangASpace`. -/
theorem measurable_scaledVirtualWaitWithInit (q₀Nat : ℕ) (lam mu theta c η t : ℝ≥0) :
    Measurable (scaledVirtualWaitWithInit q₀Nat lam mu theta c η t) := by
  rw [show scaledVirtualWaitWithInit q₀Nat lam mu theta c η t = fun ω ↦
      ((fun p : Measure ℝ≥0 × Measure ℝ≥0 × Measure ℝ≥0 ↦
        let tup := erlangAPath (cleanLocallyFinite p.1) (cleanLocallyFinite p.2.1)
          (cleanLocallyFinite p.2.2) q₀Nat (η * lam) mu theta (η * c) 0 0 0 t
        (tup.1, virtualWaitPath (cleanLocallyFinite p.2.1) (cleanLocallyFinite p.2.2)
          tup.1 ⌈(η * c : ℝ≥0)⌉₊ mu theta (η * c) tup.2.2.1 tup.2.2.2))
        (arrivalPRM ω, servicePRM ω, abandonPRM ω)).2 from by
    ext ω; simp [erlangAPathCount_apply, erlangAPathClock₂_apply, erlangAPathClock₃_apply]]
  exact measurable_snd.comp
    ((measurable_queueWaitMap q₀Nat lam mu theta c η t).comp measurable_prmsTuple)

/-- Everywhere measurability of `scaledQueueLength` on `ErlangASpace`. -/
theorem measurable_scaledQueueLength (q₀ lam mu theta c η t : ℝ≥0) :
    Measurable (scaledQueueLength q₀ lam mu theta c η t) :=
  measurable_scaledQueueLengthWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu theta c η t

/-- Everywhere measurability of `scaledVirtualWait` on `ErlangASpace`. -/
theorem measurable_scaledVirtualWait (q₀ lam mu theta c η t : ℝ≥0) :
    Measurable (scaledVirtualWait q₀ lam mu theta c η t) :=
  measurable_scaledVirtualWaitWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu theta c η t

/-- `virtualServiceTime` is independent of `(scaledQueueLengthWithInit, scaledVirtualWaitWithInit)`
at any time `t`. -/
theorem indepFun_virtualServiceTime_queue_wait_withInit {mu : ℝ} (hmu : 0 < mu)
    (q₀Nat : ℕ) (lam mu_nn theta c η t : ℝ≥0) :
    IndepFun virtualServiceTime
      (fun ω ↦ (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω,
        scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω)) (erlangAMeasure mu) := by
  rw [show (fun ω ↦ (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω,
      scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω)) =
      (fun p : Measure ℝ≥0 × Measure ℝ≥0 × Measure ℝ≥0 ↦
        let tup := erlangAPath (cleanLocallyFinite p.1) (cleanLocallyFinite p.2.1)
          (cleanLocallyFinite p.2.2) q₀Nat (η * lam) mu_nn theta (η * c) 0 0 0 t
        (tup.1, virtualWaitPath (cleanLocallyFinite p.2.1) (cleanLocallyFinite p.2.2)
          tup.1 ⌈(η * c : ℝ≥0)⌉₊ mu_nn theta (η * c) tup.2.2.1 tup.2.2.2)) ∘
        fun ω ↦ (arrivalPRM ω, servicePRM ω, abandonPRM ω) from by
    ext ω <;> simp [erlangAPathCount_apply, erlangAPathClock₂_apply, erlangAPathClock₃_apply]]
  exact (indepFun_virtualServiceTime_prms hmu).comp measurable_id
    (measurable_queueWaitMap q₀Nat lam mu_nn theta c η t)

/-- `virtualServiceTime` is independent of `(scaledQueueLength, scaledVirtualWait)` at time `t`. -/
theorem indepFun_virtualServiceTime_queue_wait {mu : ℝ} (hmu : 0 < mu)
    (q₀ lam mu_nn theta c η t : ℝ≥0) :
    IndepFun virtualServiceTime
      (fun ω ↦ (scaledQueueLength q₀ lam mu_nn theta c η t ω,
        scaledVirtualWait q₀ lam mu_nn theta c η t ω)) (erlangAMeasure mu) :=
  indepFun_virtualServiceTime_queue_wait_withInit hmu ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu_nn theta c η t

/-- Post-`t` arrival point process `(arrivalPRM ·).restrict (Ioi (η * lam * t))` is independent of
`(scaledQueueLengthWithInit ... t, scaledVirtualWaitWithInit ... t, virtualServiceTime)` whenever
`0 < mu` and `1 ≤ η * c`. -/
theorem indepFun_arrivalPRM_restrict_Ioi_queue_wait_service_withInit {mu : ℝ} (hmu : 0 < mu)
    (q₀Nat : ℕ) (lam mu_nn theta c η t : ℝ≥0) (hC : 1 ≤ η * c) :
    IndepFun (fun ω ↦ (arrivalPRM ω).restrict (Ioi (η * lam * t)))
      (fun ω ↦ (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω,
        scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω, virtualServiceTime ω))
      (erlangAMeasure mu) := by
  have := isProbabilityMeasure_erlangAMeasure hmu
  let g : Measure ℝ≥0 × Measure ℝ≥0 × Measure ℝ≥0 → ℕ × ℝ≥0 := fun p ↦
    let tup := erlangAPath (cleanLocallyFinite p.1) (cleanLocallyFinite p.2.1)
      (cleanLocallyFinite p.2.2) q₀Nat (η * lam) mu_nn theta (η * c) 0 0 0 t
    (tup.1, virtualWaitPath (cleanLocallyFinite p.2.1) (cleanLocallyFinite p.2.2)
      tup.1 ⌈(η * c : ℝ≥0)⌉₊ mu_nn theta (η * c) tup.2.2.1 tup.2.2.2)
  let φ : ErlangASpace → ℕ × ℝ≥0 × ℝ := fun z ↦
    let qw := g (z.1, z.2.1, z.2.2.1); (qw.1, qw.2, z.2.2.2)
  have hqw : Measurable fun z : ErlangASpace ↦ g (z.1, z.2.1, z.2.2.1) :=
    (measurable_queueWaitMap q₀Nat lam mu_nn theta c η t).comp measurable_prmsTuple
  have hφ : Measurable φ := (measurable_fst.comp hqw).prodMk
    ((measurable_snd.comp hqw).prodMk measurable_virtualServiceTime)
  refine ((indepFun_arrivalPRM_restrict_Ioi_past hmu (η * lam * t)).comp measurable_id hφ).congr
    Filter.EventuallyEq.rfl ?_
  filter_upwards [ae_isSimpleCountingMeasure_of_isPoissonRandomMeasure
      (isPoissonRandomMeasure_arrivalPRM hmu),
    ae_isSimpleCountingMeasure_of_isPoissonRandomMeasure (isPoissonRandomMeasure_servicePRM hmu),
    ae_isSimpleCountingMeasure_of_isPoissonRandomMeasure (isPoissonRandomMeasure_abandonPRM hmu)]
    with ω hπ₁ hπ₂ hπ₃
  have := hπ₁.isLocallyFiniteMeasure
  have htup : erlangAPath (cleanLocallyFinite ((arrivalPRM ω).restrict (Iic (η * lam * t))))
      (cleanLocallyFinite (servicePRM ω)) (cleanLocallyFinite (abandonPRM ω))
      q₀Nat (η * lam) mu_nn theta (η * c) 0 0 0 t =
      scaledQueueTupleWithInit q₀Nat lam mu_nn theta c η t ω := by
    rw [scaledQueueTupleWithInit_apply, cleanLocallyFinite_eq_self, hπ₁.cleanLocallyFinite_eq,
      hπ₂.cleanLocallyFinite_eq, hπ₃.cleanLocallyFinite_eq]
    exact (erlangAPath_restrict_Iic hπ₁ hπ₂ hπ₃ q₀Nat (η * lam) mu_nn theta (η * c) 0 0 hC
      (u := t) (t := t) le_rfl).symm
  dsimp only [φ, g, Function.comp_apply]; rw [htup]
  ext <;> simp [erlangAPathCount_apply, erlangAPathClock₂_apply, erlangAPathClock₃_apply]

/-- Post-`t` arrival point process `(arrivalPRM ·).restrict (Ioi (η * lam * t))` is independent of
`(scaledQueueLength ... t, scaledVirtualWait ... t, virtualServiceTime)` whenever `0 < mu` and
`1 ≤ η * c`. -/
theorem indepFun_arrivalPRM_restrict_Ioi_queue_wait_service {mu : ℝ} (hmu : 0 < mu)
    (q₀ lam mu_nn theta c η t : ℝ≥0) (hC : 1 ≤ η * c) :
    IndepFun (fun ω ↦ (arrivalPRM ω).restrict (Ioi (η * lam * t)))
      (fun ω ↦ (scaledQueueLength q₀ lam mu_nn theta c η t ω,
        scaledVirtualWait q₀ lam mu_nn theta c η t ω, virtualServiceTime ω))
      (erlangAMeasure mu) :=
  indepFun_arrivalPRM_restrict_Ioi_queue_wait_service_withInit hmu ⌊(η * q₀ : ℝ≥0)⌋₊
    lam mu_nn theta c η t hC

/-! ### 3. Post-`t` arrival PRM and scaled overlap process -/

private theorem map_sub_restrict_Ioi_nnvolume (a : ℝ≥0) :
    (nnvolume.restrict (Ioi a)).map (fun s : ℝ≥0 ↦ s - a) = nnvolume := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.restrict_apply (hs.preimage (by fun_prop)),
    nnvolume_apply, nnvolume_apply]
  have himg : ((↑) : ℝ≥0 → ℝ) '' (((fun x : ℝ≥0 ↦ x - a) ⁻¹' s) ∩ Ioi a) =
      ((fun y : ℝ ↦ y + (a : ℝ)) '' (((↑) : ℝ≥0 → ℝ) '' s)) \ {(a : ℝ)} := by
    ext z
    simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioi, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨x, ⟨hxs, hax⟩, rfl⟩
      refine ⟨⟨((x - a : ℝ≥0) : ℝ), ⟨x - a, hxs, rfl⟩, ?_⟩, ne_of_gt (by exact_mod_cast hax)⟩
      rw [NNReal.coe_sub hax.le, sub_add_cancel]
    · rintro ⟨⟨_, ⟨y, hys, rfl⟩, rfl⟩, hne⟩
      have hy_pos : 0 < y := pos_iff_ne_zero.mpr fun hy0 ↦ hne (by simp [hy0])
      refine ⟨y + a, ⟨by simpa using hys, lt_add_of_pos_left a hy_pos⟩, NNReal.coe_add y a⟩
  rw [himg, measure_sdiff_null (measure_singleton _), image_add_right, measure_preimage_add_right]

/-- Post-`a` shifted arrival point process `((arrivalPRM ω).restrict (Ioi a)).map (· - a)`. -/
def postArrivalPRM (a : ℝ≥0) (ω : ErlangASpace) : Measure ℝ≥0 :=
  ((arrivalPRM ω).restrict (Ioi a)).map (fun s : ℝ≥0 ↦ s - a)
/-- Defining equation for `postArrivalPRM`. -/
theorem postArrivalPRM_def (a : ℝ≥0) :
    postArrivalPRM a = fun ω : ErlangASpace ↦
      ((arrivalPRM ω).restrict (Ioi a)).map (fun s : ℝ≥0 ↦ s - a) := by rfl
/-- Evaluation formula for `postArrivalPRM`. -/
@[simp] theorem postArrivalPRM_apply (a : ℝ≥0) (ω : ErlangASpace) :
    postArrivalPRM a ω = ((arrivalPRM ω).restrict (Ioi a)).map (fun s : ℝ≥0 ↦ s - a) := by rfl

/-- `postArrivalPRM a` is a unit-rate Poisson random measure under `erlangAMeasure mu`. -/
theorem isPoissonRandomMeasure_postArrivalPRM {mu : ℝ} (hmu : 0 < mu) (a : ℝ≥0) :
    IsPoissonRandomMeasure (erlangAMeasure mu) (postArrivalPRM a) ((1 : ℝ≥0∞) • nnvolume) := by
  have h1 := ((isPoissonRandomMeasure_arrivalPRM hmu).restrict (s := Ioi a) measurableSet_Ioi).map
    (f := fun s : ℝ≥0 ↦ s - a) (by fun_prop)
  simpa only [postArrivalPRM_def, one_smul, map_sub_restrict_Ioi_nnvolume] using h1

/-- Interval count identity `postArrivalPRM a ω (Ioc u v) = arrivalPRM ω (Ioc (a + u) (a + v))`. -/
theorem postArrivalPRM_Ioc (a u v : ℝ≥0) (ω : ErlangASpace) :
    postArrivalPRM a ω (Ioc u v) = arrivalPRM ω (Ioc (a + u) (a + v)) := by
  rw [postArrivalPRM_apply, Measure.map_apply (by fun_prop) measurableSet_Ioc,
    Measure.restrict_apply (measurableSet_Ioc.preimage (by fun_prop))]
  congr 1; ext s; simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨⟨hu, hv⟩, ha⟩
    have h1 : a + u < s := by
      have := add_lt_add_right hu a; rwa [add_tsub_cancel_of_le ha.le] at this
    have h2 : s ≤ a + v := by
      have := add_le_add_right hv a; rwa [add_tsub_cancel_of_le ha.le] at this
    exact ⟨h1, h2⟩
  · rintro ⟨hau, hav⟩
    have ha : a < s := lt_of_le_of_lt le_self_add hau
    exact ⟨⟨lt_tsub_iff_left.mpr hau, tsub_le_iff_left.mpr hav⟩, ha⟩

/-- Real interval count identity `(postArrivalPRM a ω).real (Ioc u v) =
(arrivalPRM ω).real (Ioc (a + u) (a + v))`. -/
theorem postArrivalPRM_real_Ioc (a u v : ℝ≥0) (ω : ErlangASpace) :
    (postArrivalPRM a ω).real (Ioc u v) = (arrivalPRM ω).real (Ioc (a + u) (a + v)) := by
  simp only [measureReal_def, postArrivalPRM_Ioc]

/-- Independence of `postArrivalPRM (η * lam * t)` from `(virtualServiceTime, W^η(t), Q^η(t))`
with deterministic initial count `q₀Nat`. -/
theorem indepFun_postArrivalPRM_service_wait_queue_withInit {mu : ℝ} (hmu : 0 < mu)
    (q₀Nat : ℕ) (lam mu_nn theta c η t : ℝ≥0) (hC : 1 ≤ η * c) :
    IndepFun (postArrivalPRM (η * lam * t))
      (fun ω ↦ (virtualServiceTime ω,
        scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω,
        (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω : ℝ)))
      (erlangAMeasure mu) := by
  have hshift : Measurable fun ν : Measure ℝ≥0 ↦ ν.map (fun s : ℝ≥0 ↦ s - η * lam * t) :=
    (isPoissonRandomMeasure_id_poissonLaw.map (f := fun s : ℝ≥0 ↦ s - η * lam * t)
      (by fun_prop)).measurable
  have hperm : Measurable fun p : ℕ × ℝ≥0 × ℝ ↦ (p.2.2, p.2.1, (p.1 : ℝ)) :=
    (measurable_snd.comp measurable_snd).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp measurable_fst))
  exact (indepFun_arrivalPRM_restrict_Ioi_queue_wait_service_withInit hmu q₀Nat lam mu_nn theta
    c η t hC).comp hshift hperm

/-- Independence of `postArrivalPRM (η * lam * t)` from `(virtualServiceTime, W^η(t), Q^η(t))`. -/
theorem indepFun_postArrivalPRM_service_wait_queue {mu : ℝ} (hmu : 0 < mu)
    (q₀ lam mu_nn theta c η t : ℝ≥0) (hC : 1 ≤ η * c) :
    IndepFun (postArrivalPRM (η * lam * t))
      (fun ω ↦ (virtualServiceTime ω,
        scaledVirtualWait q₀ lam mu_nn theta c η t ω,
        (scaledQueueLength q₀ lam mu_nn theta c η t ω : ℝ)))
      (erlangAMeasure mu) :=
  indepFun_postArrivalPRM_service_wait_queue_withInit hmu ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu_nn theta c η t hC

/-- Halfin–Whitt scaled overlap process $O^\eta(t) = N^\eta(t + \mathcal{S} + W^\eta(t)) - N^\eta(t)
+ Q^\eta(t)$ with initial deterministic queue count `q₀Nat`. -/
def scaledOverlapProcessWithInit (q₀Nat : ℕ) (lam mu_nn theta c η t : ℝ≥0)
    (ω : ErlangASpace) : ℝ :=
  (arrivalPRM ω).real (Ioc (η * lam * t)
    (η * lam * (t + (virtualServiceTime ω).toNNReal +
      scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω))) +
    (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω : ℝ)
/-- Defining equation for `scaledOverlapProcessWithInit`. -/
theorem scaledOverlapProcessWithInit_def (q₀Nat : ℕ) (lam mu_nn theta c η t : ℝ≥0) :
    scaledOverlapProcessWithInit q₀Nat lam mu_nn theta c η t = fun ω ↦
      (arrivalPRM ω).real (Ioc (η * lam * t)
        (η * lam * (t + (virtualServiceTime ω).toNNReal +
          scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω))) +
        (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω : ℝ) := by rfl
/-- Evaluation formula for `scaledOverlapProcessWithInit`. -/
@[simp] theorem scaledOverlapProcessWithInit_apply (q₀Nat : ℕ) (lam mu_nn theta c η t : ℝ≥0)
    (ω : ErlangASpace) :
    scaledOverlapProcessWithInit q₀Nat lam mu_nn theta c η t ω =
      (arrivalPRM ω).real (Ioc (η * lam * t)
        (η * lam * (t + (virtualServiceTime ω).toNNReal +
          scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω))) +
        (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω : ℝ) := by rfl

/-- Halfin–Whitt scaled overlap process $O^\eta(t)$ with initial fluid level `q₀` (`Q^\eta(0) =
⌊η * q₀⌋₊`). -/
def scaledOverlapProcess (q₀ lam mu_nn theta c η t : ℝ≥0) (ω : ErlangASpace) : ℝ :=
  scaledOverlapProcessWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu_nn theta c η t ω
/-- Defining equation for `scaledOverlapProcess`. -/
theorem scaledOverlapProcess_def (q₀ lam mu_nn theta c η t : ℝ≥0) :
    scaledOverlapProcess q₀ lam mu_nn theta c η t =
      scaledOverlapProcessWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu_nn theta c η t := by rfl
/-- Evaluation formula for `scaledOverlapProcess`. -/
@[simp] theorem scaledOverlapProcess_apply (q₀ lam mu_nn theta c η t : ℝ≥0) (ω : ErlangASpace) :
    scaledOverlapProcess q₀ lam mu_nn theta c η t ω =
      scaledOverlapProcessWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu_nn theta c η t ω := by rfl

/-- Unscaled virtual overlap count $O(t)$ at scaling $\eta = 1$ and initial integer count `q₀Nat`.
-/
def overlapProcess (q₀Nat : ℕ) (lam mu_nn theta c t : ℝ≥0) (ω : ErlangASpace) : ℝ :=
  scaledOverlapProcessWithInit q₀Nat lam mu_nn theta c 1 t ω
/-- Defining equation for `overlapProcess`. -/
theorem overlapProcess_def (q₀Nat : ℕ) (lam mu_nn theta c t : ℝ≥0) :
    overlapProcess q₀Nat lam mu_nn theta c t =
      scaledOverlapProcessWithInit q₀Nat lam mu_nn theta c 1 t := by rfl
/-- Evaluation formula for `overlapProcess`. -/
@[simp] theorem overlapProcess_apply (q₀Nat : ℕ) (lam mu_nn theta c t : ℝ≥0) (ω : ErlangASpace) :
    overlapProcess q₀Nat lam mu_nn theta c t ω =
      scaledOverlapProcessWithInit q₀Nat lam mu_nn theta c 1 t ω := by rfl

/-- Representation of `scaledOverlapProcessWithInit` via `postArrivalPRM (η * lam * t)`. -/
theorem scaledOverlapProcessWithInit_eq_postArrivalPRM (q₀Nat : ℕ) (lam mu_nn theta c η t : ℝ≥0)
    (ω : ErlangASpace) :
    scaledOverlapProcessWithInit q₀Nat lam mu_nn theta c η t ω =
      (postArrivalPRM (η * lam * t) ω).real (Ioc 0 ((η * lam) *
        ((virtualServiceTime ω).toNNReal +
          scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω))) +
        (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω : ℝ) := by
  rw [scaledOverlapProcessWithInit_apply, postArrivalPRM_real_Ioc, add_zero]
  congr 3; ring

/-- Representation of `scaledOverlapProcess` via `postArrivalPRM (η * lam * t)`. -/
theorem scaledOverlapProcess_eq_postArrivalPRM (q₀ lam mu_nn theta c η t : ℝ≥0)
    (ω : ErlangASpace) :
    scaledOverlapProcess q₀ lam mu_nn theta c η t ω =
      (postArrivalPRM (η * lam * t) ω).real (Ioc 0 ((η * lam) *
        ((virtualServiceTime ω).toNNReal + scaledVirtualWait q₀ lam mu_nn theta c η t ω))) +
        (scaledQueueLength q₀ lam mu_nn theta c η t ω : ℝ) :=
  scaledOverlapProcessWithInit_eq_postArrivalPRM ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu_nn theta c η t ω

end Papers.arxiv_2308_04684
