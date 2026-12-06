module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikki Sonenberg, Victoria Volodina, Peter
   G. Challenor, Jim Q. Smith, "Using infinite server queues with partial information for
   occupancy prediction", arXiv:2302.11395 (v1), https://arxiv.org/abs/2302.11395v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.Renewal.Equilibrium

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# The $M_t/G/\infty$ Queue and Stationary Excess Distribution

This module formalizes the marked Poisson random measure model of an $M_t/G/\infty$
infinite-server queue, the stationary excess service-time distribution $G_e$, the arrival-service
plane regions `(1)`--`(5)`, and Eick--Massey--Whitt's transient Poisson characterization.

## Main declarations

- `Papers.arxiv_2302_11395.serviceMean`: expected service time $\mathbb{E}[S]$ for a service-time
  probability measure $G$ on $\mathbb{R}_{\ge 0}$.
- `Papers.arxiv_2302_11395.serviceCcdf` / `excessCdf` / `excessCcdf`: complementary service-time
  distribution $G^c(u) = 1 - G(u)$, stationary excess CDF $G_e(t)$ (`\eqref{defnexcessdistn}`),
  and stationary excess CCDF $G_e^c(t)$.
- `Papers.arxiv_2302_11395.arrivalServiceIntensity`: two-dimensional arrival-service intensity
  measure $\lambda(u)\,du \otimes G(dv)$ on $\mathbb{R} \times \mathbb{R}_{\ge 0}$.
- `Papers.arxiv_2302_11395.busyRegion`, `departureRegion`, `region1`--`region5`: planar regions
  for arrival-service pairs $(u, v)$.
- `Papers.arxiv_2302_11395.queueCount_hasLaw_poissonMeasure`: transient Poisson queue-length
  distribution and mean formulas.
- `Papers.arxiv_2302_11395.arrivalProcess_isPoissonRandomMeasure`: marginal Poisson arrival
  process with intensity $\lambda(u)\,du$.
- `Papers.arxiv_2302_11395.arrivalServiceIntensity_map_add_eq_withDensity` and
  `departureProcess_isPoissonRandomMeasure`: pushforward intensity and Poisson departure process
  with intensity $\lambda^-(t) = \mathbb{E}[\lambda(t - S)]$.
- `Papers.arxiv_2302_11395.indepFun_queueCount_departureRestrict`: independence of $Q(t)$ and
  departures on $(-\infty, t]$.
- `Papers.arxiv_2302_11395.integral_equilibriumExcessLaw_eq`: stationary excess mean identity
  $\mathbb{E}[S_e] = \frac{1}{2}\mathbb{E}[S](c_s^2 + 1)$.
- `Papers.arxiv_2302_11395.meanOccupancy_step` and `meanOccupancy_terminated`: step-arrival and
  terminated-arrival transient mean formulas.

## Source correspondence

- `main.tex`, Section 3.1, Eq. (1), Theorem 3.1 (`\label{masseysingletheorem}`, Eq. (2)
  `\label{massey1993theorem11}`, Eq. (3) `\label{departuretheo}`), Eq. (4), and Section 3.2
  Figure 2.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11395

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

/-- Expected service time $\mathbb{E}[S] = \int_{\mathbb{R}_{\ge 0}} u \, dG(u)$ for a service-time
measure $G$ on $\mathbb{R}_{\ge 0}$. -/
noncomputable def serviceMean (G : Measure ℝ≥0) : ℝ :=
  ∫ u : ℝ≥0, (u : ℝ) ∂G

/-- Definition lemma for `serviceMean`. -/
theorem serviceMean_def (G : Measure ℝ≥0) :
    serviceMean G = ∫ u : ℝ≥0, (u : ℝ) ∂G := rfl

/-- Complementary cumulative distribution function $G^c(u) = G(\mathrm{Ioi}\,u)$ of a service-time
measure $G$ on $\mathbb{R}_{\ge 0}$ (extended by $G^c(u) = 1$ for $u < 0$ when
`IsProbabilityMeasure G`). -/
noncomputable def serviceCcdf (G : Measure ℝ≥0) (u : ℝ) : ℝ :=
  if 0 ≤ u then G.real (Ioi u.toNNReal) else G.real univ

/-- Evaluation of `serviceCcdf` at nonnegative times $u \ge 0$. -/
@[simp]
theorem serviceCcdf_of_nonneg (G : Measure ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    serviceCcdf G u = G.real (Ioi u.toNNReal) := by
  simp [serviceCcdf, hu]

/-- Evaluation of `serviceCcdf` at negative times $u < 0$. -/
@[simp]
theorem serviceCcdf_of_neg (G : Measure ℝ≥0) {u : ℝ} (hu : u < 0) :
    serviceCcdf G u = G.real univ := by
  simp [serviceCcdf, not_le.mpr hu]

/-- For a probability measure $G$ on $\mathbb{R}_{\ge 0}$, $G^c(u) = 1$ for $u < 0$. -/
theorem serviceCcdf_eq_one_of_neg (G : Measure ℝ≥0) [IsProbabilityMeasure G] {u : ℝ} (hu : u < 0) :
    serviceCcdf G u = 1 := by
  simp [hu]

/-- Nonnegativity of `serviceCcdf G u`. -/
theorem serviceCcdf_nonneg (G : Measure ℝ≥0) (u : ℝ) : 0 ≤ serviceCcdf G u := by
  by_cases hu : 0 ≤ u
  · simp [hu, measureReal_nonneg]
  · push Not at hu
    simp [hu, measureReal_nonneg]

/-- Upper bound `serviceCcdf G u ≤ 1` for a probability measure $G$. -/
theorem serviceCcdf_le_one (G : Measure ℝ≥0) [IsProbabilityMeasure G] (u : ℝ) :
    serviceCcdf G u ≤ 1 := by
  by_cases hu : 0 ≤ u
  · simp only [serviceCcdf_of_nonneg G hu]
    exact measureReal_le_one
  · push Not at hu
    rw [serviceCcdf_eq_one_of_neg G hu]

/-- Measurability of `serviceCcdf G`. -/
theorem measurable_serviceCcdf (G : Measure ℝ≥0) [IsFiniteMeasure G] :
    Measurable (serviceCcdf G) := by
  have h1 : Measurable fun u : ℝ => G.real (Ioi u.toNNReal) := by
    have hant : Antitone fun u : ℝ => G.real (Ioi u.toNNReal) := fun a b hab =>
      measureReal_mono (Ioi_subset_Ioi (Real.toNNReal_le_toNNReal hab)) (measure_ne_top G _)
    exact hant.measurable
  exact Measurable.ite measurableSet_Ici h1 measurable_const

/-- `serviceCcdf G` is antitone on $\mathbb{R}$. -/
theorem antitone_serviceCcdf (G : Measure ℝ≥0) [IsProbabilityMeasure G] :
    Antitone (serviceCcdf G) := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := ha.trans hab
    simp only [serviceCcdf_of_nonneg _ ha, serviceCcdf_of_nonneg _ hb]
    exact measureReal_mono (Ioi_subset_Ioi (Real.toNNReal_le_toNNReal hab)) (measure_ne_top G _)
  · push Not at ha
    rw [serviceCcdf_eq_one_of_neg _ ha]
    exact serviceCcdf_le_one G b

/-- Stationary excess CDF $G_e(t) = G.\mathrm{equilibriumExcessLaw}.\mathrm{real}(\mathrm{Iic}\,t)$
(`\eqref{defnexcessdistn}`). -/
noncomputable def excessCdf (G : Measure ℝ≥0) (t : ℝ) : ℝ :=
  G.equilibriumExcessLaw.real (Iic t)

/-- Stationary excess CCDF $G_e^c(t) =
G.\mathrm{equilibriumExcessLaw}.\mathrm{real}(\mathrm{Ioi}\,t)$. -/
noncomputable def excessCcdf (G : Measure ℝ≥0) (t : ℝ) : ℝ :=
  G.equilibriumExcessLaw.real (Ioi t)

/-- Definition lemma for `excessCdf`. -/
theorem excessCdf_def (G : Measure ℝ≥0) (t : ℝ) :
    excessCdf G t = G.equilibriumExcessLaw.real (Iic t) := rfl

/-- Definition lemma for `excessCcdf`. -/
theorem excessCcdf_def (G : Measure ℝ≥0) (t : ℝ) :
    excessCcdf G t = G.equilibriumExcessLaw.real (Ioi t) := rfl

private theorem lintegral_coe_toReal_eq_serviceMean (G : Measure ℝ≥0) :
    (∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂G).toReal = serviceMean G := by
  rw [serviceMean_def, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun u => u.coe_nonneg) measurable_coe_nnreal_real.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun u => ENNReal.ofReal_coe_nnreal.symm

private theorem lintegral_coe_ne_top (G : Measure ℝ≥0)
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) :
    (∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂G) ≠ ∞ := by
  have h1 := hint.2
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => u.coe_nonneg)] at h1
  have h2 : (∫⁻ u : ℝ≥0, ENNReal.ofReal (u : ℝ) ∂G) = ∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂G :=
    lintegral_congr fun u => ENNReal.ofReal_coe_nnreal
  rw [h2] at h1
  exact h1.ne

private theorem lintegral_coe_ne_zero (G : Measure ℝ≥0) (hmean : 0 < serviceMean G) :
    (∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂G) ≠ 0 := by
  intro hz
  have h0 : serviceMean G = 0 := by
    rw [← lintegral_coe_toReal_eq_serviceMean G, hz, ENNReal.toReal_zero]
  linarith

/-- Integral representation $G_e(t) = \mathbb{E}[S]^{-1} \int_{(0, t]} G^c(u)\,du$ for
all $t \in \mathbb{R}$ (`\eqref{defnexcessdistn}`). -/
theorem excessCdf_eq_integral (G : Measure ℝ≥0) [IsProbabilityMeasure G] (t : ℝ) :
    excessCdf G t = (serviceMean G)⁻¹ * ∫ u in Ioc 0 t, serviceCcdf G u := by
  rw [excessCdf_def, Measure.equilibriumExcessLaw_real_Iic, ENNReal.toReal_inv,
    lintegral_coe_toReal_eq_serviceMean]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  rw [serviceCcdf_of_nonneg G (le_of_lt hu.1)]
  congr 1
  ext v
  simp [← NNReal.coe_lt_coe, Real.coe_toNNReal u (le_of_lt hu.1)]

/-- Complement identity $G_e(t) + G_e^c(t) = 1$ whenever $G_e$ is a probability measure. -/
theorem excessCdf_add_excessCcdf (G : Measure ℝ≥0) [IsProbabilityMeasure G.equilibriumExcessLaw]
    (t : ℝ) :
    excessCdf G t + excessCcdf G t = 1 := by
  rw [excessCdf_def, excessCcdf_def, ← compl_Iic, probReal_add_probReal_compl measurableSet_Iic]

/-- Integral representation $G_e^c(x) = \mathbb{E}[S]^{-1} \int_x^\infty G^c(u)\,du$ for any
measure $G$ on $\mathbb{R}_{\ge 0}$ and $x \ge 0$. -/
theorem excessCcdf_eq_integral_Ioi (G : Measure ℝ≥0)
    {x : ℝ} (hx : 0 ≤ x) :
    excessCcdf G x = (serviceMean G)⁻¹ * ∫ u in Ioi x, serviceCcdf G u := by
  have hx_nn : (x.toNNReal : ℝ) = x := Real.coe_toNNReal x hx
  have h1 := Measure.equilibriumExcessLaw_real_Ioi_eq_integral_tail_add G x.toNNReal
  rw [hx_nn] at h1
  rw [excessCcdf_def, h1, ENNReal.toReal_inv, lintegral_coe_toReal_eq_serviceMean]
  congr 1
  have hshift := MeasurePreserving.setIntegral_preimage_emb
    (measurePreserving_add_right (volume : Measure ℝ) x)
    (measurableEmbedding_addRight x)
    (serviceCcdf G) (Ioi x)
  have hpre : (fun t : ℝ => t + x) ⁻¹' Ioi x = Ioi 0 := by
    ext t; simp
  rw [hpre] at hshift
  rw [← hshift]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have htx : 0 ≤ t + x := by linarith [show 0 < t from ht]
  rw [serviceCcdf_of_nonneg G htx]
  congr 1
  ext u
  have hsum_nn : (t + x).toNNReal = t.toNNReal + x.toNNReal := by
    rw [add_comm, Real.toNNReal_add hx (le_of_lt ht), add_comm]
  rw [hsum_nn]

/-- Arrival-time intensity measure $\Lambda_\lambda(du) = \lambda(u)\,du$ on $\mathbb{R}$. -/
noncomputable def arrivalIntensityMeasure (lam : ℝ → ℝ≥0) : Measure ℝ :=
  volume.withDensity fun u => (lam u : ℝ≥0∞)

/-- Two-dimensional marked arrival-service intensity measure $\Lambda_{\lambda,G}(du, dv) =
\lambda(u)\,du \otimes G(dv)$ on $\mathbb{R} \times \mathbb{R}_{\ge 0}$. -/
noncomputable def arrivalServiceIntensity (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) :
    Measure (ℝ × ℝ≥0) :=
  (arrivalIntensityMeasure lam).prod G

/-- Definition lemma for `arrivalIntensityMeasure`. -/
theorem arrivalIntensityMeasure_def (lam : ℝ → ℝ≥0) :
    arrivalIntensityMeasure lam = volume.withDensity fun u => (lam u : ℝ≥0∞) := rfl

/-- Definition lemma for `arrivalServiceIntensity`. -/
theorem arrivalServiceIntensity_def (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) :
    arrivalServiceIntensity lam G = (arrivalIntensityMeasure lam).prod G := rfl

/-- The arrival intensity measure `arrivalIntensityMeasure lam` is $\sigma$-finite. -/
theorem sigmaFinite_arrivalIntensityMeasure (lam : ℝ → ℝ≥0) :
    SigmaFinite (arrivalIntensityMeasure lam) := by
  rw [arrivalIntensityMeasure_def]
  infer_instance

/-- Set of arrival-service pairs $(u, v)$ currently in service at time $t$: $u \le t < u + v$. -/
def busyRegion (t : ℝ) : Set (ℝ × ℝ≥0) :=
  {p : ℝ × ℝ≥0 | p.1 ≤ t ∧ t < p.1 + (p.2 : ℝ)}

/-- Set of arrival-service pairs $(u, v)$ whose departure time $u + v$ lies in $I$. -/
def departureRegion (I : Set ℝ) : Set (ℝ × ℝ≥0) :=
  {p : ℝ × ℝ≥0 | p.1 + (p.2 : ℝ) ∈ I}

/-- Region `(1)` in Figure 2: arrived by $\tau$ and departed by
$\tau$ ($u \le \tau$ and $u + v \le \tau$). -/
def region1 (τ : ℝ) : Set (ℝ × ℝ≥0) :=
  {p : ℝ × ℝ≥0 | p.1 ≤ τ ∧ p.1 + (p.2 : ℝ) ≤ τ}

/-- Region `(2)` in Figure 2: present at $\tau$ and departed by
$\tau + \delta$ ($u \le \tau$ and $\tau < u + v \le \tau + \delta$). -/
def region2 (τ δ : ℝ) : Set (ℝ × ℝ≥0) :=
  {p : ℝ × ℝ≥0 | p.1 ≤ τ ∧ τ < p.1 + (p.2 : ℝ) ∧ p.1 + (p.2 : ℝ) ≤ τ + δ}

/-- Region `(3)` in Figure 2: present at $\tau$ and still present at
$\tau + \delta$ ($u \le \tau$ and $\tau + \delta < u + v$). -/
def region3 (τ δ : ℝ) : Set (ℝ × ℝ≥0) :=
  {p : ℝ × ℝ≥0 | p.1 ≤ τ ∧ τ + δ < p.1 + (p.2 : ℝ)}

/-- Region `(4)` in Figure 2: arrived in $(\tau, \tau + \delta]$
and departed by $\tau + \delta$. -/
def region4 (τ δ : ℝ) : Set (ℝ × ℝ≥0) :=
  {p : ℝ × ℝ≥0 | τ < p.1 ∧ p.1 ≤ τ + δ ∧ p.1 + (p.2 : ℝ) ≤ τ + δ}

/-- Region `(5)` in Figure 2: arrived in $(\tau, \tau + \delta]$
and still present at $\tau + \delta$. -/
def region5 (τ δ : ℝ) : Set (ℝ × ℝ≥0) :=
  {p : ℝ × ℝ≥0 | τ < p.1 ∧ p.1 ≤ τ + δ ∧ τ + δ < p.1 + (p.2 : ℝ)}

@[simp]
theorem mem_busyRegion {t : ℝ} {p : ℝ × ℝ≥0} :
    p ∈ busyRegion t ↔ p.1 ≤ t ∧ t < p.1 + (p.2 : ℝ) := Iff.rfl

@[simp]
theorem mem_departureRegion {I : Set ℝ} {p : ℝ × ℝ≥0} :
    p ∈ departureRegion I ↔ p.1 + (p.2 : ℝ) ∈ I := Iff.rfl

@[simp]
theorem mem_region1 {τ : ℝ} {p : ℝ × ℝ≥0} :
    p ∈ region1 τ ↔ p.1 ≤ τ ∧ p.1 + (p.2 : ℝ) ≤ τ := Iff.rfl

@[simp]
theorem mem_region2 {τ δ : ℝ} {p : ℝ × ℝ≥0} :
    p ∈ region2 τ δ ↔ p.1 ≤ τ ∧ τ < p.1 + (p.2 : ℝ) ∧ p.1 + (p.2 : ℝ) ≤ τ + δ := Iff.rfl

@[simp]
theorem mem_region3 {τ δ : ℝ} {p : ℝ × ℝ≥0} :
    p ∈ region3 τ δ ↔ p.1 ≤ τ ∧ τ + δ < p.1 + (p.2 : ℝ) := Iff.rfl

@[simp]
theorem mem_region4 {τ δ : ℝ} {p : ℝ × ℝ≥0} :
    p ∈ region4 τ δ ↔ τ < p.1 ∧ p.1 ≤ τ + δ ∧ p.1 + (p.2 : ℝ) ≤ τ + δ := Iff.rfl

@[simp]
theorem mem_region5 {τ δ : ℝ} {p : ℝ × ℝ≥0} :
    p ∈ region5 τ δ ↔ τ < p.1 ∧ p.1 ≤ τ + δ ∧ τ + δ < p.1 + (p.2 : ℝ) := Iff.rfl

/-- Measurability of `busyRegion t`. -/
theorem measurableSet_busyRegion (t : ℝ) : MeasurableSet (busyRegion t) :=
  (measurableSet_Iic.preimage measurable_fst).inter
    (measurableSet_Ioi.preimage
      (measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd)))

/-- Measurability of `departureRegion I` for measurable `I`. -/
theorem measurableSet_departureRegion {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet (departureRegion I) :=
  hI.preimage (measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd))

/-- Measurability of `region2 τ δ`. -/
theorem measurableSet_region2 (τ δ : ℝ) : MeasurableSet (region2 τ δ) :=
  (measurableSet_Iic.preimage measurable_fst).inter
    ((measurableSet_Ioi.preimage
        (measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd))).inter
      (measurableSet_Iic.preimage
        (measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd))))

/-- Measurability of `region3 τ δ`. -/
theorem measurableSet_region3 (τ δ : ℝ) : MeasurableSet (region3 τ δ) :=
  (measurableSet_Iic.preimage measurable_fst).inter
    (measurableSet_Ioi.preimage
      (measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd)))

/-- Measurability of `region5 τ δ`. -/
theorem measurableSet_region5 (τ δ : ℝ) : MeasurableSet (region5 τ δ) :=
  (measurableSet_Ioi.preimage measurable_fst).inter
    ((measurableSet_Iic.preimage measurable_fst).inter
      (measurableSet_Ioi.preimage
        (measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd))))

/-- Disjointness of `busyRegion t` and `departureRegion (Iic t)`. -/
theorem disjoint_busyRegion_departureRegion (t : ℝ) :
    Disjoint (busyRegion t) (departureRegion (Iic t)) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  exact not_lt.mpr hp2 hp1.2

/-- Partition of `busyRegion τ` into `region2 τ δ` and `region3 τ δ` for $\delta \ge 0$. -/
theorem busyRegion_eq_union_region2_region3 {τ δ : ℝ} (hδ : 0 ≤ δ) :
    busyRegion τ = region2 τ δ ∪ region3 τ δ := by
  ext p
  simp only [busyRegion, region2, region3, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨hu, hv⟩
    by_cases hle : p.1 + (p.2 : ℝ) ≤ τ + δ
    · exact Or.inl ⟨hu, hv, hle⟩
    · exact Or.inr ⟨hu, lt_of_not_ge hle⟩
  · rintro (⟨hu, hv, _⟩ | ⟨hu, hv⟩)
    · exact ⟨hu, hv⟩
    · exact ⟨hu, lt_of_le_of_lt (le_add_of_nonneg_right hδ) hv⟩

/-- Disjointness of `region2 τ δ` and `region3 τ δ`. -/
theorem disjoint_region2_region3 (τ δ : ℝ) :
    Disjoint (region2 τ δ) (region3 τ δ) := by
  rw [Set.disjoint_left]
  intro p hp2 hp3
  exact not_lt.mpr hp2.2.2 hp3.2

/-- Partition of `busyRegion (τ + δ)` into `region3 τ δ` and `region5 τ δ` for $\delta \ge 0$. -/
theorem busyRegion_add_eq_union_region3_region5 {τ δ : ℝ} (hδ : 0 ≤ δ) :
    busyRegion (τ + δ) = region3 τ δ ∪ region5 τ δ := by
  ext p
  simp only [busyRegion, region3, region5, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨hu, hv⟩
    by_cases hle : p.1 ≤ τ
    · exact Or.inl ⟨hle, hv⟩
    · exact Or.inr ⟨lt_of_not_ge hle, hu, hv⟩
  · rintro (⟨hu, hv⟩ | ⟨_, hu, hv⟩)
    · exact ⟨hu.trans (le_add_of_nonneg_right hδ), hv⟩
    · exact ⟨hu, hv⟩

/-- Disjointness of `region3 τ δ` and `region5 τ δ`. -/
theorem disjoint_region3_region5 (τ δ : ℝ) :
    Disjoint (region3 τ δ) (region5 τ δ) := by
  rw [Set.disjoint_left]
  intro p hp3 hp5
  exact not_lt.mpr hp3.1 hp5.1

/-- Number of busy servers $Q(t)$ at time $t$ for an arrival-service point process $N$. -/
noncomputable def queueCount {Ω : Type*} (N : Ω → Measure (ℝ × ℝ≥0)) (t : ℝ) (ω : Ω) : ℕ :=
  ⌊(N ω (busyRegion t)).toNNReal⌋₊

/-- Evaluation lemma for `queueCount`. -/
theorem queueCount_apply {Ω : Type*} (N : Ω → Measure (ℝ × ℝ≥0)) (t : ℝ) (ω : Ω) :
    queueCount N t ω = ⌊(N ω (busyRegion t)).toNNReal⌋₊ := rfl

/-- Expected number of busy servers $m(t) = \int_{-\infty}^t \lambda(u) G^c(t - u)\,du$
(`\eqref{massey1993theorem11}`). -/
noncomputable def meanOccupancy (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (t : ℝ) : ℝ :=
  ∫ u in Iic t, (lam u : ℝ) * serviceCcdf G (t - u)

/-- Definition lemma for `meanOccupancy`. -/
theorem meanOccupancy_def (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (t : ℝ) :
    meanOccupancy lam G t = ∫ u in Iic t, (lam u : ℝ) * serviceCcdf G (t - u) := rfl

/-- Departure rate $\lambda^-(t) = \mathbb{E}[\lambda(t - S)] = \int_0^\infty \lambda(t - v)\,dG(v)$
(`\eqref{departuretheo}`). -/
noncomputable def departureRate (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (t : ℝ) : ℝ :=
  ∫ v : ℝ≥0, (lam (t - (v : ℝ)) : ℝ) ∂G

/-- Definition lemma for `departureRate`. -/
theorem departureRate_def (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (t : ℝ) :
    departureRate lam G t = ∫ v : ℝ≥0, (lam (t - (v : ℝ)) : ℝ) ∂G := rfl

/-- Tonelli formula expressing the intensity measure of `busyRegion t` as an extended integral of
the service tail: $\Lambda_{\lambda,G}(\mathrm{busyRegion}\,t) =
\int^-_{u \le t} \lambda(u) G(\mathrm{Ioi}(t - u))\,du$. -/
theorem arrivalServiceIntensity_busyRegion (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (t : ℝ) :
    arrivalServiceIntensity lam G (busyRegion t) =
      ∫⁻ u in Iic t, (lam u : ℝ≥0∞) * G (Ioi (t - u).toNNReal) := by
  have : SigmaFinite (arrivalIntensityMeasure lam) := by
    rw [arrivalIntensityMeasure]
    infer_instance
  rw [arrivalServiceIntensity, Measure.prod_apply (measurableSet_busyRegion t),
    arrivalIntensityMeasure, lintegral_withDensity_eq_lintegral_mul₀
      (f := fun u : ℝ => (lam u : ℝ≥0∞))
      (measurable_coe_nnreal_ennreal.comp hlam).aemeasurable
      (measurable_measure_prodMk_left (measurableSet_busyRegion t)).aemeasurable,
    ← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ≤ t
  · have hsec : Prod.mk u ⁻¹' busyRegion t = Ioi (t - u).toNNReal := by
      ext v
      simp only [busyRegion, mem_preimage, mem_ofPred_eq, mem_Ioi, ← NNReal.coe_lt_coe,
        Real.coe_toNNReal _ (sub_nonneg.mpr hu)]
      exact ⟨fun h => by linarith [h.2], fun h => ⟨hu, by linarith⟩⟩
    simp [hu, hsec]
  · have hsec : Prod.mk u ⁻¹' busyRegion t = ∅ := by
      ext v
      simp only [busyRegion, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hu h.1
    simp [hu, hsec]

/-- Eick--Massey--Whitt (1993) Theorem 1, part 1: for an
$M_t/G/\infty$ queue modeled by a Poisson random measure $N$ with intensity $\lambda(u)\,du
\otimes G(dv)$ and finite mean occupancy $m(t)$, $Q(t)$ has a Poisson distribution with mean
$m(t)$. -/
theorem queueCount_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (t : ℝ) (hfin : arrivalServiceIntensity lam G (busyRegion t) < ∞) :
    HasLaw (queueCount N t)
      (poissonMeasure (arrivalServiceIntensity lam G (busyRegion t)).toNNReal) P :=
  hN.hasLaw_natFloor (measurableSet_busyRegion t) hfin

/-- Eick--Massey--Whitt (1993) Theorem 1, Eq. (2), first identity:
$m(t) = \int_{-\infty}^t \lambda(u) G^c(t - u)\,du =
\mathbb{E}\!\left[\int_{t - S}^t \lambda(u)\,du\right]$. -/
theorem meanOccupancy_eq_integral_service (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (t : ℝ)
    (hint : IntegrableOn (fun u : ℝ => (lam u : ℝ) * serviceCcdf G (t - u)) (Iic t)) :
    meanOccupancy lam G t =
      ∫ v : ℝ≥0, (∫ u in Ioc (t - (v : ℝ)) t, (lam u : ℝ)) ∂G := by
  have hmeas_prod : Measurable fun p : ℝ × ℝ≥0 =>
      (busyRegion t).indicator (fun p : ℝ × ℝ≥0 => (lam p.1 : ℝ)) p :=
    (measurable_coe_nnreal_real.comp (hlam.comp measurable_fst)).indicator
      (measurableSet_busyRegion t)
  have hint_prod : Integrable
      ((busyRegion t).indicator (fun p : ℝ × ℝ≥0 => (lam p.1 : ℝ)))
      ((volume : Measure ℝ).prod G) := by
    rw [integrable_prod_iff hmeas_prod.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun u => ?_, ?_⟩
    · by_cases hu : u ≤ t
      · have hsec : Prod.mk u ⁻¹' busyRegion t = Ioi (t - u).toNNReal := by
          ext v
          simp only [busyRegion, mem_preimage, mem_ofPred_eq, mem_Ioi, ← NNReal.coe_lt_coe,
            Real.coe_toNNReal _ (sub_nonneg.mpr hu)]
          exact ⟨fun h => by linarith [h.2], fun h => ⟨hu, by linarith⟩⟩
        have hind : (fun v : ℝ≥0 =>
            (busyRegion t).indicator (fun p : ℝ × ℝ≥0 => (lam p.1 : ℝ)) (u, v)) =
            (Ioi (t - u).toNNReal).indicator (fun _ : ℝ≥0 => (lam u : ℝ)) := by
          ext v
          by_cases hv : v ∈ Ioi (t - u).toNNReal
          · have hp : (u, v) ∈ busyRegion t := by rw [← mem_preimage, hsec]; exact hv
            simp [hp, hv]
          · have hp : (u, v) ∉ busyRegion t := by rw [← mem_preimage, hsec]; exact hv
            simp [hp, hv]
        rw [hind]
        exact (integrableOn_const (hs := measure_ne_top G _)).integrable_indicator measurableSet_Ioi
      · have hsec : Prod.mk u ⁻¹' busyRegion t = ∅ := by
          ext v
          simp only [busyRegion, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun h => hu h.1
        have hind : (fun v : ℝ≥0 =>
            (busyRegion t).indicator (fun p : ℝ × ℝ≥0 => (lam p.1 : ℝ)) (u, v)) = 0 := by
          ext v
          have hp : (u, v) ∉ busyRegion t := by rw [← mem_preimage, hsec]; exact id
          simp [hp]
        rw [hind]
        exact integrable_zero _ _ _
    · have hnorm_eq : (fun u : ℝ => ∫ v : ℝ≥0,
          ‖(busyRegion t).indicator (fun p : ℝ × ℝ≥0 => (lam p.1 : ℝ)) (u, v)‖ ∂G) =
          (Iic t).indicator (fun u : ℝ => (lam u : ℝ) * serviceCcdf G (t - u)) := by
        ext u
        by_cases hu : u ≤ t
        · have hsec : Prod.mk u ⁻¹' busyRegion t = Ioi (t - u).toNNReal := by
            ext v
            simp only [busyRegion, mem_preimage, mem_ofPred_eq, mem_Ioi, ← NNReal.coe_lt_coe,
              Real.coe_toNNReal _ (sub_nonneg.mpr hu)]
            exact ⟨fun h => by linarith [h.2], fun h => ⟨hu, by linarith⟩⟩
          simp only [mem_Iic.mpr hu, indicator_of_mem, serviceCcdf_of_nonneg G (sub_nonneg.mpr hu)]
          have hind : (fun v : ℝ≥0 =>
              ‖(busyRegion t).indicator (fun p : ℝ × ℝ≥0 => (lam p.1 : ℝ)) (u, v)‖) =
              (Ioi (t - u).toNNReal).indicator (fun _ : ℝ≥0 => (lam u : ℝ)) := by
            ext v
            by_cases hv : v ∈ Ioi (t - u).toNNReal
            · have hp : (u, v) ∈ busyRegion t := by rw [← mem_preimage, hsec]; exact hv
              simp [hp, hv, Real.norm_of_nonneg (lam u).coe_nonneg]
            · have hp : (u, v) ∉ busyRegion t := by rw [← mem_preimage, hsec]; exact hv
              simp [hp, hv]
          rw [hind, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm]
        · have hsec : Prod.mk u ⁻¹' busyRegion t = ∅ := by
            ext v
            simp only [busyRegion, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            exact fun h => hu h.1
          have hmem : u ∉ Iic t := hu
          simp only [hmem, not_false_eq_true, indicator_of_notMem]
          have hind : (fun v : ℝ≥0 =>
              ‖(busyRegion t).indicator (fun p : ℝ × ℝ≥0 => (lam p.1 : ℝ)) (u, v)‖) = 0 := by
            ext v
            have hp : (u, v) ∉ busyRegion t := by rw [← mem_preimage, hsec]; exact id
            simp [hp]
          rw [hind]
          exact integral_zero _ _
      rw [hnorm_eq]
      exact (integrable_indicator_iff measurableSet_Iic).mpr hint
  have h1 : ∫ p : ℝ × ℝ≥0,
      (busyRegion t).indicator (fun p : ℝ × ℝ≥0 => (lam p.1 : ℝ)) p ∂((volume : Measure ℝ).prod G) =
      meanOccupancy lam G t := by
    rw [integral_prod _ hint_prod, meanOccupancy, ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    by_cases hu : u ≤ t
    · have hsec : Prod.mk u ⁻¹' busyRegion t = Ioi (t - u).toNNReal := by
        ext v
        simp only [busyRegion, mem_preimage, mem_ofPred_eq, mem_Ioi, ← NNReal.coe_lt_coe,
          Real.coe_toNNReal _ (sub_nonneg.mpr hu)]
        exact ⟨fun h => by linarith [h.2], fun h => ⟨hu, by linarith⟩⟩
      have hind : (fun v : ℝ≥0 =>
          (busyRegion t).indicator (fun p : ℝ × ℝ≥0 => (lam p.1 : ℝ)) (u, v)) =
          (Ioi (t - u).toNNReal).indicator (fun _ : ℝ≥0 => (lam u : ℝ)) := by
        ext v
        by_cases hv : v ∈ Ioi (t - u).toNNReal
        · have hp : (u, v) ∈ busyRegion t := by rw [← mem_preimage, hsec]; exact hv
          simp [hp, hv]
        · have hp : (u, v) ∉ busyRegion t := by rw [← mem_preimage, hsec]; exact hv
          simp [hp, hv]
      rw [hind, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm]
      simp [hu]
    · have hsec : Prod.mk u ⁻¹' busyRegion t = ∅ := by
        ext v
        simp only [busyRegion, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hu h.1
      have hmem : u ∉ Iic t := hu
      have hind : (fun v : ℝ≥0 =>
          (busyRegion t).indicator (fun p : ℝ × ℝ≥0 => (lam p.1 : ℝ)) (u, v)) = 0 := by
        ext v
        have hp : (u, v) ∉ busyRegion t := by rw [← mem_preimage, hsec]; exact id
        simp [hp]
      rw [hind, indicator_of_notMem hmem]
      exact integral_zero _ _
  have h2 : ∫ p : ℝ × ℝ≥0,
      (busyRegion t).indicator (fun p : ℝ × ℝ≥0 => (lam p.1 : ℝ)) p ∂((volume : Measure ℝ).prod G) =
      ∫ v : ℝ≥0, (∫ u in Ioc (t - (v : ℝ)) t, (lam u : ℝ)) ∂G := by
    rw [integral_prod_symm _ hint_prod]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    have hsec : (fun u : ℝ => (u, v)) ⁻¹' busyRegion t = Ioc (t - (v : ℝ)) t := by
      ext u
      simp only [busyRegion, mem_preimage, mem_ofPred_eq, mem_Ioc]
      exact ⟨fun h => ⟨by linarith [h.2], h.1⟩, fun h => ⟨h.2, by linarith [h.1]⟩⟩
    have hind : (fun u : ℝ =>
        (busyRegion t).indicator (fun p : ℝ × ℝ≥0 => (lam p.1 : ℝ)) (u, v)) =
        (Ioc (t - (v : ℝ)) t).indicator (fun u : ℝ => (lam u : ℝ)) := by
      ext u
      by_cases hu : u ∈ Ioc (t - (v : ℝ)) t
      · have hp : (u, v) ∈ busyRegion t := by
          change u ∈ (fun u : ℝ => (u, v)) ⁻¹' busyRegion t; rw [hsec]; exact hu
        simp [hp, hu]
      · have hp : (u, v) ∉ busyRegion t := by
          change u ∉ (fun u : ℝ => (u, v)) ⁻¹' busyRegion t; rw [hsec]; exact hu
        simp [hp, hu]
    rw [hind, integral_indicator measurableSet_Ioc]
  exact h1.symm.trans h2

/-- Expected occupancy written using an interval integral:
$m(t) = \mathbb{E}\!\left[\int_{t - S}^t \lambda(u)\,du\right]$. -/
theorem meanOccupancy_eq_intervalIntegral_service (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (t : ℝ)
    (hint : IntegrableOn (fun u : ℝ => (lam u : ℝ) * serviceCcdf G (t - u)) (Iic t)) :
    meanOccupancy lam G t =
      ∫ v : ℝ≥0, (∫ u in (t - (v : ℝ))..t, (lam u : ℝ)) ∂G := by
  rw [meanOccupancy_eq_integral_service lam hlam G t hint]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  exact (intervalIntegral.integral_of_le (sub_le_self t v.coe_nonneg)).symm

/-- Eick--Massey--Whitt (1993) Theorem 1, Eq. (2), second
identity: $m(t) = \int_{-\infty}^t \lambda(u) G^c(t - u)\,du =
\mathbb{E}[\lambda(t - S_e)]\,\mathbb{E}[S]$. -/
theorem meanOccupancy_eq_integral_excess (lam : ℝ → ℝ≥0)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (hmean : 0 < serviceMean G) (t : ℝ) :
    meanOccupancy lam G t =
      (∫ s : ℝ, (lam (t - s) : ℝ) ∂G.equilibriumExcessLaw) * serviceMean G := by
  have hneg : MeasurePreserving (Neg.neg : ℝ → ℝ) (volume : Measure ℝ) (volume : Measure ℝ) := by
    have : IsLocallyFiniteMeasure ((volume : Measure ℝ).map Neg.neg) :=
      ⟨fun x => ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
        rw [Measure.map_apply measurable_neg measurableSet_Ioo]
        have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (x - 1) (x + 1) = Ioo (-(x + 1)) (-(x - 1)) := by
          ext y; simp [neg_lt]
        rw [hpre, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top⟩⟩
    exact ⟨measurable_neg, Measure.ext_of_Ioc _ _ fun a b _ => by
      rw [Measure.map_apply measurable_neg measurableSet_Ioc]
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioc a b = Ico (-b) (-a) := by
        ext y; simp
      rw [hpre, Real.volume_Ioc, Real.volume_Ico]
      ring_nf⟩
  have hmp : MeasurePreserving (fun s : ℝ => t - s) (volume : Measure ℝ) (volume : Measure ℝ) := by
    have h1 : (fun s : ℝ => t - s) = (fun s : ℝ => t + s) ∘ Neg.neg := by
      ext s; simp [sub_eq_add_neg]
    rw [h1]
    exact (measurePreserving_add_left (volume : Measure ℝ) t).comp hneg
  have hemb : MeasurableEmbedding (fun s : ℝ => t - s) := by
    have h1 : (fun s : ℝ => t - s) = (fun s : ℝ => t + s) ∘ Neg.neg := by
      ext s; simp [sub_eq_add_neg]
    rw [h1]
    exact (measurableEmbedding_addLeft t).comp measurableEmbedding_neg
  have hshift := hmp.setIntegral_preimage_emb hemb
    (fun u : ℝ => (lam u : ℝ) * serviceCcdf G (t - u))
    (Iic t)
  have hpre : (fun s : ℝ => t - s) ⁻¹' Iic t = Ici 0 := by
    ext s; simp
  rw [hpre] at hshift
  have hIoi : ∫ s in Ici 0, (lam (t - s) : ℝ) * serviceCcdf G (t - (t - s)) =
      ∫ s in Ioi 0, (lam (t - s) : ℝ) * serviceCcdf G s := by
    rw [integral_Ici_eq_integral_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    ring_nf
  rw [meanOccupancy, ← hshift, hIoi]
  rw [Measure.equilibriumExcessLaw_def, integral_withDensity_eq_integral_toReal_smul]
  · rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have htail_eq : G.real {u : ℝ≥0 | s < (u : ℝ)} = serviceCcdf G s := by
      rw [serviceCcdf_of_nonneg G (le_of_lt hs)]
      congr 1
      ext u
      simp [← NNReal.coe_lt_coe, Real.coe_toNNReal s (le_of_lt hs)]
    simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
      htail_eq, lintegral_coe_toReal_eq_serviceMean]
    field_simp [hmean.ne']
  · exact Measurable.const_mul
      (Antitone.measurable fun _ _ h => measure_mono fun _ hu => h.trans_lt hu) _
  · exact ae_of_all _ fun s =>
      ENNReal.mul_lt_top
        (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (lintegral_coe_ne_zero G hmean)))
        (measure_lt_top _ _)

/-- Marginal Poisson arrival process: projecting the marked arrival-service Poisson random measure
$N$ onto the arrival-time coordinate yields a Poisson random measure on $\mathbb{R}$ with
intensity `arrivalIntensityMeasure lam`. -/
theorem arrivalProcess_isPoissonRandomMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G)) :
    TauCeti.Probability.IsPoissonRandomMeasure P (fun ω => (N ω).map Prod.fst)
      (arrivalIntensityMeasure lam) := by
  have hmap := hN.map (f := Prod.fst) measurable_fst
  rwa [arrivalServiceIntensity_def, Measure.map_fst_prod, measure_univ, one_smul] at hmap

/-- Pushforward of the arrival-service intensity measure along $(u, v) \mapsto u + v$ equals the
departure-rate density $\lambda^-(t)\,dt$ (`\eqref{departuretheo}`). -/
theorem arrivalServiceIntensity_map_add_eq_withDensity (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (hlam_bdd : ∃ C : ℝ, ∀ t, (lam t : ℝ) ≤ C)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] :
    (arrivalServiceIntensity lam G).map (fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ)) =
      volume.withDensity fun t : ℝ => ENNReal.ofReal (departureRate lam G t) := by
  have hmeas_sum : Measurable (fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ)) :=
    measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd)
  ext B hB
  have : SigmaFinite (arrivalIntensityMeasure lam) := by
    rw [arrivalIntensityMeasure]; infer_instance
  rw [Measure.map_apply hmeas_sum hB, arrivalServiceIntensity,
    Measure.prod_apply (hB.preimage hmeas_sum), withDensity_apply _ hB]
  have hlhs : ∫⁻ u : ℝ, G (Prod.mk u ⁻¹' ((fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ)) ⁻¹' B))
      ∂arrivalIntensityMeasure lam =
      ∫⁻ v : ℝ≥0, ∫⁻ t in B, (lam (t - (v : ℝ)) : ℝ≥0∞) ∂volume ∂G := by
    rw [arrivalIntensityMeasure, lintegral_withDensity_eq_lintegral_mul₀
      (f := fun u : ℝ => (lam u : ℝ≥0∞))
      (measurable_coe_nnreal_ennreal.comp hlam).aemeasurable
      (measurable_measure_prodMk_left (hB.preimage hmeas_sum)).aemeasurable]
    simp only [Pi.mul_apply]
    have hrew_G : ∀ u : ℝ, (lam u : ℝ≥0∞) *
        G (Prod.mk u ⁻¹' ((fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ)) ⁻¹' B)) =
        ∫⁻ v : ℝ≥0, ((fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ)) ⁻¹' B).indicator
          (fun p : ℝ × ℝ≥0 => (lam p.1 : ℝ≥0∞)) (u, v) ∂G := fun u => by
      have hind : (fun v : ℝ≥0 => ((fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ)) ⁻¹' B).indicator
          (fun p : ℝ × ℝ≥0 => (lam p.1 : ℝ≥0∞)) (u, v)) =
          (Prod.mk u ⁻¹' ((fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ)) ⁻¹' B)).indicator
            (fun _ : ℝ≥0 => (lam u : ℝ≥0∞)) := by
        ext v
        by_cases hv : u + (v : ℝ) ∈ B <;> simp [hv]
      rw [hind, lintegral_indicator_const
        (measurable_prodMk_left (hB.preimage hmeas_sum)), mul_comm]
    simp_rw [hrew_G]
    have hmeas_ind : AEMeasurable
        (Function.uncurry fun (u : ℝ) (v : ℝ≥0) =>
          ((fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ)) ⁻¹' B).indicator
            (fun p : ℝ × ℝ≥0 => (lam p.1 : ℝ≥0∞)) (u, v))
        ((volume : Measure ℝ).prod G) :=
      ((measurable_coe_nnreal_ennreal.comp (hlam.comp measurable_fst)).indicator
        (hB.preimage hmeas_sum)).aemeasurable
    rw [lintegral_lintegral_swap hmeas_ind]
    refine lintegral_congr fun v => ?_
    have hshift := MeasurePreserving.setLIntegral_comp_preimage
      (measurePreserving_add_right (volume : Measure ℝ) (v : ℝ)) hB
      (f := fun t : ℝ => (lam (t - (v : ℝ)) : ℝ≥0∞))
      (measurable_coe_nnreal_ennreal.comp (hlam.comp (measurable_id.sub measurable_const)))
    rw [← hshift, ← lintegral_indicator (hB.preimage (measurable_add_const (v : ℝ)))]
    refine lintegral_congr fun u => ?_
    by_cases hmem : u + (v : ℝ) ∈ B
    · have hmem' : u ∈ (fun t : ℝ => t + (v : ℝ)) ⁻¹' B := by simp [hmem]
      simp [hmem, hmem']
    · have hmem' : u ∉ (fun t : ℝ => t + (v : ℝ)) ⁻¹' B := by simp [hmem]
      simp [hmem, hmem']
  have hswap_meas : AEMeasurable
      (Function.uncurry fun (v : ℝ≥0) (t : ℝ) => (lam (t - (v : ℝ)) : ℝ≥0∞))
      (G.prod (volume.restrict B)) :=
    (measurable_coe_nnreal_ennreal.comp
      (hlam.comp
        (measurable_snd.sub (measurable_coe_nnreal_real.comp measurable_fst)))).aemeasurable
  rw [hlhs, lintegral_lintegral_swap hswap_meas]
  refine setLIntegral_congr_fun hB fun t _ => ?_
  rw [departureRate, ofReal_integral_eq_lintegral_ofReal]
  · refine lintegral_congr fun v => ?_
    simp
  · obtain ⟨C, hC⟩ := hlam_bdd
    refine Integrable.of_bound
      (measurable_coe_nnreal_real.comp
        (hlam.comp (measurable_const.sub measurable_coe_nnreal_real))).aestronglyMeasurable
      (max C 0) (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (lam _).coe_nonneg]
    exact (hC _).trans (le_max_left C 0)
  · exact ae_of_all _ fun v => (lam _).coe_nonneg

/-- Eick--Massey--Whitt (1993) Theorem 1, Eq. (3): for bounded measurable
arrival rate $\lambda$, the departure point process $(u, v) \mapsto u + v$ is a Poisson random
measure on $\mathbb{R}$ with intensity $\lambda^-(t)\,dt$, where
$\lambda^-(t) = \mathbb{E}[\lambda(t - S)]$. -/
theorem departureProcess_isPoissonRandomMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    (hlam_bdd : ∃ C : ℝ, ∀ t, (lam t : ℝ) ≤ C)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G)) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω => (N ω).map (fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ)))
      (volume.withDensity fun t : ℝ =>
        ENNReal.ofReal (departureRate lam G t)) := by
  have hmeas_sum : Measurable (fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ)) :=
    measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd)
  have hmap := hN.map (f := fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ)) hmeas_sum
  rwa [arrivalServiceIntensity_map_add_eq_withDensity lam hlam hlam_bdd G] at hmap

/-- Eick--Massey--Whitt (1993) Theorem 1, part 3: for each $t$,
the queue-length restriction on `busyRegion t` and the departure restriction on
`departureRegion (Iic t)` are independent. -/
theorem indepFun_queueCount_departureRestrict {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (t : ℝ) :
    IndepFun (fun ω => (N ω).restrict (busyRegion t))
      (fun ω => (N ω).restrict (departureRegion (Iic t))) P :=
  hN.indepFun_restrict (measurableSet_busyRegion t)
    (measurableSet_departureRegion measurableSet_Iic)
    (disjoint_busyRegion_departureRegion t)

/-- Stationary excess mean identity $\mathbb{E}[S_e] = \frac{\mathbb{E}[S^2]}{2\mathbb{E}[S]}$
for a probability measure $G$ on $\mathbb{R}_{\ge 0}$ with $\mathbb{E}[S] > 0$ (which writes as
$\frac{1}{2}\mathbb{E}[S](c_s^2 + 1)$ with squared coefficient of variation
$c_s^2 = \mathrm{Var}(S)/\mathbb{E}[S]^2$ when $\mathbb{E}[S^2] < \infty$). -/
theorem integral_equilibriumExcessLaw_eq (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hmean : 0 < serviceMean G) :
    ∫ x : ℝ, x ∂G.equilibriumExcessLaw =
      (∫ u : ℝ≥0, (u : ℝ) ^ 2 ∂G) / (2 * serviceMean G) := by
  have hmeas_tail : Measurable fun t : ℝ =>
      (∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂G)⁻¹ * G {u : ℝ≥0 | t < (u : ℝ)} :=
    Measurable.const_mul
      (Antitone.measurable fun _ _ h => measure_mono fun _ hu => h.trans_lt hu) _
  have hnonneg_ae : ∀ᵐ x ∂G.equilibriumExcessLaw, 0 ≤ x := by
    rw [Measure.equilibriumExcessLaw_def, ae_withDensity_iff hmeas_tail]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx _
    exact (show (0 : ℝ) < x from hx).le
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg_ae aestronglyMeasurable_id,
    Measure.equilibriumExcessLaw_def, lintegral_withDensity_eq_lintegral_mul _
      hmeas_tail ENNReal.measurable_ofReal]
  simp only [Pi.mul_apply]
  simp_rw [mul_assoc]
  rw [lintegral_const_mul _
    (f := fun a : ℝ => G {u : ℝ≥0 | a < (u : ℝ)} * ENNReal.ofReal a)
    ((Antitone.measurable fun _ _ h => measure_mono fun _ hu => h.trans_lt hu).mul
      ENNReal.measurable_ofReal)]
  have htonelli :
      (∫⁻ t : ℝ in Ioi 0, G {u : ℝ≥0 | t < (u : ℝ)} * ENNReal.ofReal t) =
        ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ 2 / 2) ∂G := by
    have hrew : ∀ t : ℝ, G {u : ℝ≥0 | t < (u : ℝ)} * ENNReal.ofReal t =
        ∫⁻ u : ℝ≥0, ({p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)}.indicator
          (fun p : ℝ × ℝ≥0 => ENNReal.ofReal p.1) (t, u)) ∂G := fun t => by
      have hind : (fun u : ℝ≥0 => ({p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)}.indicator
          (fun p : ℝ × ℝ≥0 => ENNReal.ofReal p.1) (t, u))) =
          {u : ℝ≥0 | t < (u : ℝ)}.indicator (fun _ : ℝ≥0 => ENNReal.ofReal t) := by
        ext u
        by_cases hu : t < (u : ℝ) <;> simp [hu]
      rw [hind, lintegral_indicator_const
        (measurableSet_lt measurable_const measurable_coe_nnreal_real), mul_comm]
    simp_rw [hrew]
    have hmeas_ind : AEMeasurable
        (Function.uncurry fun (t : ℝ) (u : ℝ≥0) =>
          ({p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)}.indicator
            (fun p : ℝ × ℝ≥0 => ENNReal.ofReal p.1) (t, u)))
        ((volume.restrict (Ioi (0 : ℝ))).prod G) :=
      ((ENNReal.measurable_ofReal.comp measurable_fst).indicator
        (measurableSet_lt measurable_fst
          (measurable_coe_nnreal_real.comp measurable_snd))).aemeasurable
    rw [lintegral_lintegral_swap hmeas_ind]
    refine lintegral_congr fun u => ?_
    have hind2 : (fun t : ℝ => ({p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)}.indicator
        (fun p : ℝ × ℝ≥0 => ENNReal.ofReal p.1) (t, u))) =
        (Iio (u : ℝ)).indicator (fun t : ℝ => ENNReal.ofReal t) := by
      ext t
      by_cases ht : t < (u : ℝ) <;> simp [ht]
    simp_rw [hind2]
    have hint_Ioc : IntegrableOn (fun x : ℝ => x) (Ioc 0 (u : ℝ)) volume :=
      Continuous.integrableOn_Ioc continuous_id
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, ← ofReal_integral_eq_lintegral_ofReal
        (hint_Ioc.mono_set Ioo_subset_Ioc_self)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => (show (0 : ℝ) < t from ht.1).le)]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le u.coe_nonneg,
      integral_id]
    simp [sq, div_eq_mul_inv]
  rw [htonelli, ENNReal.toReal_mul, ENNReal.toReal_inv, lintegral_coe_toReal_eq_serviceMean,
    ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun u : ℝ≥0 => by positivity)
      ((measurable_coe_nnreal_real.pow_const 2).div_const 2).aestronglyMeasurable,
    integral_div]
  field_simp [hmean.ne']

/-- Step-arrival transient mean $m(t) = \lambda G_e(t)\mathbb{E}[S]$ for $\lambda(u) = \lambda
\mathbf{1}_{u \ge 0}$ and all $t \in \mathbb{R}$. -/
theorem meanOccupancy_step (lam0 : ℝ≥0) (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G) (t : ℝ) :
    meanOccupancy (fun u => if 0 ≤ u then lam0 else 0) G t =
      (lam0 : ℝ) * excessCdf G t * serviceMean G := by
  have : IsProbabilityMeasure G.equilibriumExcessLaw :=
    (Measure.isProbabilityMeasure_equilibriumExcessLaw_iff G).mpr
      ⟨lintegral_coe_ne_zero G hmean, lintegral_coe_ne_top G hint⟩
  rw [meanOccupancy_eq_integral_excess _ G hmean t]
  congr 1
  have hfn : (fun s : ℝ => ((if 0 ≤ t - s then lam0 else 0 : ℝ≥0) : ℝ)) =
      (Iic t).indicator (fun _ : ℝ => (lam0 : ℝ)) := by
    ext s
    by_cases hs : s ≤ t
    · simp [hs, sub_nonneg.mpr hs]
    · have hlt : ¬ (0 ≤ t - s) := not_le.mpr (sub_neg.mpr (lt_of_not_ge hs))
      simp [hs, hlt]
  rw [hfn, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_comm,
    excessCdf_def]

/-- Terminated-arrival transient mean $m(t) = \lambda G_e^c(t)\mathbb{E}[S]$ for
$\lambda(u) = \lambda \mathbf{1}_{u < 0}$ and all $t \in \mathbb{R}$. -/
theorem meanOccupancy_terminated (lam0 : ℝ≥0) (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G) (t : ℝ) :
    meanOccupancy (fun u => if u < 0 then lam0 else 0) G t =
      (lam0 : ℝ) * excessCcdf G t * serviceMean G := by
  have : IsProbabilityMeasure G.equilibriumExcessLaw :=
    (Measure.isProbabilityMeasure_equilibriumExcessLaw_iff G).mpr
      ⟨lintegral_coe_ne_zero G hmean, lintegral_coe_ne_top G hint⟩
  rw [meanOccupancy_eq_integral_excess _ G hmean t]
  congr 1
  have hfn : (fun s : ℝ => ((if t - s < 0 then lam0 else 0 : ℝ≥0) : ℝ)) =
      (Ioi t).indicator (fun _ : ℝ => (lam0 : ℝ)) := by
    ext s
    by_cases hs : t < s
    · simp [hs, sub_neg.mpr hs]
    · have hlt : ¬ (t - s < 0) := not_lt.mpr (sub_nonneg.mpr (le_of_not_gt hs))
      simp [hs, hlt]
  rw [hfn, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm,
    excessCcdf_def]

/-- Stationary mean occupancy $m(t) = \lambda\,\mathbb{E}[S]$ for constant arrival rate
$\lambda(u) = \lambda$. -/
theorem meanOccupancy_const (lam0 : ℝ≥0) (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G) (t : ℝ) :
    meanOccupancy (fun _ => lam0) G t = (lam0 : ℝ) * serviceMean G := by
  have : IsProbabilityMeasure G.equilibriumExcessLaw :=
    (Measure.isProbabilityMeasure_equilibriumExcessLaw_iff G).mpr
      ⟨lintegral_coe_ne_zero G hmean, lintegral_coe_ne_top G hint⟩
  rw [meanOccupancy_eq_integral_excess _ G hmean t, integral_const, probReal_univ, one_smul]

private theorem setLIntegral_lam_mul_tail_toReal {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G] {s : Set ℝ} (hs : MeasurableSet s)
    {c : ℝ} (hsc : ∀ u ∈ s, u ≤ c)
    (hfin : (∫⁻ u in s, (lam u : ℝ≥0∞) * G (Ioi (c - u).toNNReal)) < ∞) :
    (∫⁻ u in s, (lam u : ℝ≥0∞) * G (Ioi (c - u).toNNReal)).toReal =
      ∫ u in s, (lam u : ℝ) * serviceCcdf G (c - u) := by
  have hcongr :
      (∫⁻ u in s, ENNReal.ofReal ((lam u : ℝ) * serviceCcdf G (c - u))) =
        ∫⁻ u in s, (lam u : ℝ≥0∞) * G (Ioi (c - u).toNNReal) := by
    refine setLIntegral_congr_fun hs fun u hu => ?_
    have hcu : 0 ≤ c - u := sub_nonneg.mpr (hsc u hu)
    rw [serviceCcdf_of_nonneg G hcu, ENNReal.ofReal_mul (lam u).coe_nonneg,
      ENNReal.ofReal_coe_nnreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top G _)]
  have hmeas : AEStronglyMeasurable (fun u : ℝ => (lam u : ℝ) * serviceCcdf G (c - u))
      (volume.restrict s) :=
    ((measurable_coe_nnreal_real.comp hlam).mul
      ((measurable_serviceCcdf G).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hnonneg : ∀ᵐ u ∂volume.restrict s, 0 ≤ (lam u : ℝ) * serviceCcdf G (c - u) :=
    ae_of_all _ fun u => mul_nonneg (lam u).coe_nonneg (serviceCcdf_nonneg G _)
  have hint : IntegrableOn (fun u : ℝ => (lam u : ℝ) * serviceCcdf G (c - u)) s := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg, hcongr]
    exact hfin
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  rw [hcongr] at hofReal
  have hint_nonneg : 0 ≤ ∫ u in s, (lam u : ℝ) * serviceCcdf G (c - u) :=
    setIntegral_nonneg hs fun u _ => mul_nonneg (lam u).coe_nonneg (serviceCcdf_nonneg G _)
  rw [← hofReal, ENNReal.toReal_ofReal hint_nonneg]

/-- Real-valued intensity of `busyRegion t` equals the Bochner integral `meanOccupancy lam G t`. -/
theorem arrivalServiceIntensity_busyRegion_toReal (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (t : ℝ)
    (hfin : arrivalServiceIntensity lam G (busyRegion t) < ∞) :
    (arrivalServiceIntensity lam G (busyRegion t)).toReal = meanOccupancy lam G t := by
  rw [arrivalServiceIntensity_busyRegion lam hlam G t] at hfin ⊢
  rw [meanOccupancy_def]
  exact setLIntegral_lam_mul_tail_toReal hlam measurableSet_Iic (fun _ hu => hu) hfin

/-- Nonnegative-real intensity of `busyRegion t` equals `(meanOccupancy lam G t).toNNReal`. -/
theorem arrivalServiceIntensity_busyRegion_toNNReal (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (t : ℝ)
    (hfin : arrivalServiceIntensity lam G (busyRegion t) < ∞) :
    (arrivalServiceIntensity lam G (busyRegion t)).toNNReal = (meanOccupancy lam G t).toNNReal := by
  rw [← arrivalServiceIntensity_busyRegion_toReal lam hlam G t hfin]
  ext
  exact (Real.coe_toNNReal _ ENNReal.toReal_nonneg).symm

/-- Tonelli formula for the arrival-service intensity of `region3 τ δ`. -/
theorem arrivalServiceIntensity_region3 (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ δ : ℝ) (hδ : 0 ≤ δ) :
    arrivalServiceIntensity lam G (region3 τ δ) =
      ∫⁻ u in Iic τ, (lam u : ℝ≥0∞) * G (Ioi (τ + δ - u).toNNReal) := by
  have : SigmaFinite (arrivalIntensityMeasure lam) := by
    rw [arrivalIntensityMeasure]
    infer_instance
  rw [arrivalServiceIntensity, Measure.prod_apply (measurableSet_region3 τ δ),
    arrivalIntensityMeasure, lintegral_withDensity_eq_lintegral_mul₀
      (f := fun u : ℝ => (lam u : ℝ≥0∞))
      (measurable_coe_nnreal_ennreal.comp hlam).aemeasurable
      (measurable_measure_prodMk_left (measurableSet_region3 τ δ)).aemeasurable,
    ← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ≤ τ
  · have hcu : 0 ≤ τ + δ - u := by linarith
    have hsec : Prod.mk u ⁻¹' region3 τ δ = Ioi (τ + δ - u).toNNReal := by
      ext v
      simp only [region3, mem_preimage, mem_ofPred_eq, mem_Ioi, ← NNReal.coe_lt_coe,
        Real.coe_toNNReal _ hcu]
      exact ⟨fun h => by linarith [h.2], fun h => ⟨hu, by linarith⟩⟩
    simp [hu, hsec]
  · have hsec : Prod.mk u ⁻¹' region3 τ δ = ∅ := by
      ext v
      simp only [region3, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hu h.1
    simp [hu, hsec]

/-- Real-valued intensity of `region3 τ δ` as a Bochner integral. -/
theorem arrivalServiceIntensity_region3_toReal (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ δ : ℝ) (hδ : 0 ≤ δ)
    (hfin : arrivalServiceIntensity lam G (region3 τ δ) < ∞) :
    (arrivalServiceIntensity lam G (region3 τ δ)).toReal =
      ∫ u in Iic τ, (lam u : ℝ) * serviceCcdf G (τ + δ - u) := by
  rw [arrivalServiceIntensity_region3 lam hlam G τ δ hδ] at hfin ⊢
  exact setLIntegral_lam_mul_tail_toReal hlam measurableSet_Iic
    (fun _ hu => le_trans hu (le_add_of_nonneg_right hδ)) hfin

/-- Tonelli formula for the arrival-service intensity of `region5 τ δ`. -/
theorem arrivalServiceIntensity_region5 (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ δ : ℝ) :
    arrivalServiceIntensity lam G (region5 τ δ) =
      ∫⁻ u in Ioc τ (τ + δ), (lam u : ℝ≥0∞) * G (Ioi (τ + δ - u).toNNReal) := by
  have : SigmaFinite (arrivalIntensityMeasure lam) := by
    rw [arrivalIntensityMeasure]
    infer_instance
  rw [arrivalServiceIntensity, Measure.prod_apply (measurableSet_region5 τ δ),
    arrivalIntensityMeasure, lintegral_withDensity_eq_lintegral_mul₀
      (f := fun u : ℝ => (lam u : ℝ≥0∞))
      (measurable_coe_nnreal_ennreal.comp hlam).aemeasurable
      (measurable_measure_prodMk_left (measurableSet_region5 τ δ)).aemeasurable,
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ Ioc τ (τ + δ)
  · have hcu : 0 ≤ τ + δ - u := sub_nonneg.mpr hu.2
    have hsec : Prod.mk u ⁻¹' region5 τ δ = Ioi (τ + δ - u).toNNReal := by
      ext v
      simp only [region5, mem_preimage, mem_ofPred_eq, mem_Ioi, ← NNReal.coe_lt_coe,
        Real.coe_toNNReal _ hcu]
      exact ⟨fun h => by linarith [h.2.2], fun h => ⟨hu.1, hu.2, by linarith⟩⟩
    simp [hu, hsec]
  · have hsec : Prod.mk u ⁻¹' region5 τ δ = ∅ := by
      ext v
      simp only [region5, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hu ⟨h.1, h.2.1⟩
    simp [hu, hsec]

/-- Real-valued intensity of `region5 τ δ` as a Bochner integral. -/
theorem arrivalServiceIntensity_region5_toReal (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ δ : ℝ)
    (hfin : arrivalServiceIntensity lam G (region5 τ δ) < ∞) :
    (arrivalServiceIntensity lam G (region5 τ δ)).toReal =
      ∫ u in Ioc τ (τ + δ), (lam u : ℝ) * serviceCcdf G (τ + δ - u) := by
  rw [arrivalServiceIntensity_region5 lam hlam G τ δ] at hfin ⊢
  exact setLIntegral_lam_mul_tail_toReal hlam measurableSet_Ioc (fun _ hu => hu.2) hfin

/-- Real-valued intensity of `region2 τ δ` as the difference between `meanOccupancy lam G τ` and
the survival intensity over `region3 τ δ`. -/
theorem arrivalServiceIntensity_region2_toReal (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ δ : ℝ) (hδ : 0 ≤ δ)
    (hfin : arrivalServiceIntensity lam G (busyRegion τ) < ∞) :
    (arrivalServiceIntensity lam G (region2 τ δ)).toReal =
      meanOccupancy lam G τ - ∫ u in Iic τ, (lam u : ℝ) * serviceCcdf G (τ + δ - u) := by
  have hpart :
      arrivalServiceIntensity lam G (busyRegion τ) =
        arrivalServiceIntensity lam G (region2 τ δ) +
          arrivalServiceIntensity lam G (region3 τ δ) := by
    rw [busyRegion_eq_union_region2_region3 hδ,
      measure_union (disjoint_region2_region3 τ δ) (measurableSet_region3 τ δ)]
  have hfin2 : arrivalServiceIntensity lam G (region2 τ δ) < ∞ :=
    lt_of_le_of_lt (hpart ▸ le_self_add) hfin
  have hfin3 : arrivalServiceIntensity lam G (region3 τ δ) < ∞ :=
    lt_of_le_of_lt (hpart ▸ le_add_self) hfin
  have hsum :
      (arrivalServiceIntensity lam G (busyRegion τ)).toReal =
        (arrivalServiceIntensity lam G (region2 τ δ)).toReal +
          (arrivalServiceIntensity lam G (region3 τ δ)).toReal := by
    rw [hpart, ENNReal.toReal_add hfin2.ne hfin3.ne]
  rw [arrivalServiceIntensity_busyRegion_toReal lam hlam G τ hfin,
    arrivalServiceIntensity_region3_toReal lam hlam G τ δ hδ hfin3] at hsum
  linarith

/-- Transient Poisson distribution of the queue length $Q(t)$ parameterized directly by
`(meanOccupancy lam G t).toNNReal`. -/
theorem queueCount_hasLaw_poissonMeasure_meanOccupancy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (t : ℝ) (hfin : arrivalServiceIntensity lam G (busyRegion t) < ∞) :
    HasLaw (queueCount N t) (poissonMeasure (meanOccupancy lam G t).toNNReal) P := by
  rw [← arrivalServiceIntensity_busyRegion_toNNReal lam hlam G t hfin]
  exact queueCount_hasLaw_poissonMeasure hN t hfin

/-- Expected queue length $\mathbb{E}[Q(t)] = m(t)$ under finite mean occupancy. -/
theorem integral_queueCount_eq_meanOccupancy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (t : ℝ) (hfin : arrivalServiceIntensity lam G (busyRegion t) < ∞) :
    ∫ ω, (queueCount N t ω : ℝ) ∂P = meanOccupancy lam G t := by
  have hLaw := queueCount_hasLaw_poissonMeasure_meanOccupancy hlam hN t hfin
  have hmean_nn : 0 ≤ meanOccupancy lam G t :=
    setIntegral_nonneg measurableSet_Iic fun u _ =>
      mul_nonneg (lam u).coe_nonneg (serviceCcdf_nonneg G _)
  have hint_eq : (∫ ω, (queueCount N t ω : ℝ) ∂P) =
      ∫ n : ℕ, (n : ℝ) ∂poissonMeasure (meanOccupancy lam G t).toNNReal :=
    hLaw.integral_comp (f := fun n : ℕ => (n : ℝ))
      (measurable_of_countable _).aestronglyMeasurable
  rw [hint_eq, TauCeti.Probability.integral_natCast_poissonMeasure,
    Real.coe_toNNReal _ hmean_nn]

/-- Independence of the queue length $Q(t)$ and the departure process restricted to
$(-\infty, t]$. -/
theorem indepFun_queueCount_departureProcess_Iic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (t : ℝ) :
    IndepFun (queueCount N t)
      (fun ω => ((N ω).map (fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ))).restrict (Iic t)) P := by
  have hmeas_sum : Measurable (fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ)) :=
    measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd)
  have hmeas_q : Measurable (fun μ : Measure (ℝ × ℝ≥0) => ⌊(μ (busyRegion t)).toNNReal⌋₊) :=
    Nat.measurable_floor.comp
      (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe (measurableSet_busyRegion t)))
  have hmeas_dep :
      Measurable (fun μ : Measure (ℝ × ℝ≥0) => μ.map (fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ))) :=
    Measure.measurable_map _ hmeas_sum
  have hind := (indepFun_queueCount_departureRestrict hN t).comp hmeas_q hmeas_dep
  have hq_eq : (fun μ : Measure (ℝ × ℝ≥0) => ⌊(μ (busyRegion t)).toNNReal⌋₊) ∘
      (fun ω => (N ω).restrict (busyRegion t)) = queueCount N t := by
    ext ω
    simp [Function.comp, queueCount, Measure.restrict_apply_self]
  have hdep_eq : (fun μ : Measure (ℝ × ℝ≥0) => μ.map (fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ))) ∘
      (fun ω => (N ω).restrict (departureRegion (Iic t))) =
      fun ω => ((N ω).map (fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ))).restrict (Iic t) := by
    ext ω s hs
    simp only [Function.comp]
    rw [Measure.restrict_map hmeas_sum measurableSet_Iic]
    rfl
  rwa [hq_eq, hdep_eq] at hind

/-- Exact squared-coefficient-of-variation identity for the stationary excess mean:
$\mathbb{E}[S_e] =
  \frac{1}{2}\mathbb{E}[S]\left(\frac{\mathrm{Var}(S)}{\mathbb{E}[S]^2} + 1\right)$. -/
theorem integral_equilibriumExcessLaw_eq_scv (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hsq : Integrable (fun u : ℝ≥0 => (u : ℝ) ^ 2) G) (hmean : 0 < serviceMean G) :
    ∫ x : ℝ, x ∂G.equilibriumExcessLaw =
      (1 / 2) * serviceMean G *
        (variance (fun u : ℝ≥0 => (u : ℝ)) G / (serviceMean G) ^ 2 + 1) := by
  have hmem : MemLp (fun u : ℝ≥0 => (u : ℝ)) 2 G :=
    (memLp_two_iff_integrable_sq measurable_coe_nnreal_real.aestronglyMeasurable).mpr hsq
  have hvar : variance (fun u : ℝ≥0 => (u : ℝ)) G =
      (∫ u : ℝ≥0, (u : ℝ) ^ 2 ∂G) - (serviceMean G) ^ 2 := by
    simpa [Pi.pow_apply, serviceMean_def] using variance_eq_sub hmem
  rw [integral_equilibriumExcessLaw_eq G hmean, hvar]
  field_simp [hmean.ne']
  ring

/-- Steady-state insensitivity limit for step arrivals:
$\lim_{t \to \infty} m(t) = \lambda\,\mathbb{E}[S]$. -/
theorem tendsto_meanOccupancy_step_atTop (lam0 : ℝ≥0) (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G) :
    Filter.Tendsto (fun t : ℝ => meanOccupancy (fun u => if 0 ≤ u then lam0 else 0) G t)
      Filter.atTop (nhds ((lam0 : ℝ) * serviceMean G)) := by
  have : IsProbabilityMeasure G.equilibriumExcessLaw :=
    (Measure.isProbabilityMeasure_equilibriumExcessLaw_iff G).mpr
      ⟨lintegral_coe_ne_zero G hmean, lintegral_coe_ne_top G hint⟩
  simp_rw [meanOccupancy_step lam0 G hint hmean]
  have hexcess_tendsto : Filter.Tendsto (excessCdf G) Filter.atTop (nhds 1) := by
    have hUnion : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
      ext x
      simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      exact exists_nat_ge x
    have hmono_set : Monotone (fun n : ℕ => Iic (n : ℝ)) := fun _ _ h =>
      Iic_subset_Iic.mpr (Nat.cast_le.mpr h)
    have htend_nat_enn :
        Filter.Tendsto (fun n : ℕ => G.equilibriumExcessLaw (Iic (n : ℝ)))
          Filter.atTop (nhds (1 : ℝ≥0∞)) := by
      have h := tendsto_measure_iUnion_atTop (μ := G.equilibriumExcessLaw) hmono_set
      rw [hUnion, measure_univ] at h
      exact h
    have htend_nat :
        Filter.Tendsto (fun n : ℕ => excessCdf G (n : ℝ)) Filter.atTop (nhds (1 : ℝ)) := by
      have h := (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞)).comp htend_nat_enn
      simpa only [Function.comp_def, ENNReal.toReal_one, excessCdf_def, measureReal_def] using h
    rw [Metric.tendsto_atTop] at htend_nat ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend_nat ε hε
    refine ⟨(N : ℝ), fun t ht => ?_⟩
    have hle_one : excessCdf G t ≤ 1 := by
      rw [excessCdf_def]
      exact measureReal_le_one
    have hmono : excessCdf G (N : ℝ) ≤ excessCdf G t := by
      rw [excessCdf_def, excessCdf_def]
      exact measureReal_mono (Iic_subset_Iic.mpr ht) (measure_ne_top _ _)
    have hN' := hN N le_rfl
    rw [Real.dist_eq] at hN' ⊢
    rw [abs_lt] at hN' ⊢
    constructor <;> linarith
  have hprod := (hexcess_tendsto.const_mul (lam0 : ℝ)).mul_const (serviceMean G)
  simpa using hprod

private theorem measurePreserving_sub_left_queue (c : ℝ) :
    MeasurePreserving (fun s : ℝ => c - s) (volume : Measure ℝ) (volume : Measure ℝ) := by
  have : IsLocallyFiniteMeasure ((volume : Measure ℝ).map Neg.neg) :=
    ⟨fun x => ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
      rw [Measure.map_apply measurable_neg measurableSet_Ioo,
        show (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (x - 1) (x + 1) = Ioo (-(x + 1)) (-(x - 1)) by
          ext y; simp [neg_lt], Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩⟩
  have hneg : MeasurePreserving (Neg.neg : ℝ → ℝ) (volume : Measure ℝ) (volume : Measure ℝ) :=
    ⟨measurable_neg, Measure.ext_of_Ioc _ _ fun a b _ => by
      rw [Measure.map_apply measurable_neg measurableSet_Ioc,
        show (Neg.neg : ℝ → ℝ) ⁻¹' Ioc a b = Ico (-b) (-a) by ext y; simp,
        Real.volume_Ioc, Real.volume_Ico]
      ring_nf⟩
  rw [show (fun s : ℝ => c - s) = (fun s : ℝ => c + s) ∘ Neg.neg by ext s; simp [sub_eq_add_neg]]
  exact (measurePreserving_add_left (volume : Measure ℝ) c).comp hneg

private theorem measurableEmbedding_sub_left_queue (c : ℝ) :
    MeasurableEmbedding (fun s : ℝ => c - s) := by
  rw [show (fun s : ℝ => c - s) = (fun s : ℝ => c + s) ∘ Neg.neg by ext s; simp [sub_eq_add_neg]]
  exact (measurableEmbedding_addLeft c).comp measurableEmbedding_neg

private theorem lintegral_Iic_measure_Ioi_toNNReal (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (t : ℝ) :
    (∫⁻ u in Iic t, G (Ioi (t - u).toNNReal)) = ∫⁻ v : ℝ≥0, (v : ℝ≥0∞) ∂G := by
  have hshift := (measurePreserving_sub_left_queue t).setLIntegral_comp_preimage_emb
    (measurableEmbedding_sub_left_queue t) (fun u : ℝ => G (Ioi (t - u).toNNReal)) (Iic t)
  have hpre : (fun s : ℝ => t - s) ⁻¹' Iic t = Ici 0 := by
    ext s
    simp
  rw [hpre] at hshift
  rw [← hshift]
  have hsub_eq : (∫⁻ s in Ici (0 : ℝ), G (Ioi (t - (t - s)).toNNReal)) =
      ∫⁻ s in Ioi (0 : ℝ), G (Ioi s.toNNReal) := by
    rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [sub_sub_cancel]
  rw [hsub_eq]
  have hrew : ∀ s ∈ Ioi (0 : ℝ), G (Ioi s.toNNReal) =
      ∫⁻ v : ℝ≥0, ({p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)}).indicator
        (fun _ => (1 : ℝ≥0∞)) (s, v) ∂G := by
    intro s hs
    have hsec : {v : ℝ≥0 | s < (v : ℝ)} = Ioi s.toNNReal := by
      ext v
      simp only [mem_ofPred_eq, mem_Ioi, Real.toNNReal_lt_iff_lt_coe (le_of_lt hs)]
    have hind : (fun v : ℝ≥0 =>
        ({p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)}).indicator (fun _ => (1 : ℝ≥0∞)) (s, v)) =
        (Ioi s.toNNReal).indicator (fun _ : ℝ≥0 => (1 : ℝ≥0∞)) := by
      ext v
      rw [← hsec]
      by_cases hv : s < (v : ℝ) <;> simp [hv]
    rw [hind, lintegral_indicator_const measurableSet_Ioi, one_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi hrew]
  have hmeas_ind : AEMeasurable
      (Function.uncurry fun (s : ℝ) (v : ℝ≥0) =>
        ({p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)}).indicator (fun _ => (1 : ℝ≥0∞)) (s, v))
      ((volume.restrict (Ioi (0 : ℝ))).prod G) :=
    (measurable_const.indicator
      (measurableSet_lt measurable_fst
        (measurable_coe_nnreal_real.comp measurable_snd))).aemeasurable
  rw [lintegral_lintegral_swap hmeas_ind]
  refine lintegral_congr fun v => ?_
  have hind2 : (fun s : ℝ =>
      ({p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)}).indicator (fun _ => (1 : ℝ≥0∞)) (s, v)) =
      (Iio (v : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) := by
    ext s
    by_cases hs : s < (v : ℝ) <;> simp [hs]
  rw [hind2, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi, setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_coe_nnreal]

/-- Finiteness of the intensity of `busyRegion t` under bounded arrival rate $\lambda$ and finite
mean service time $\mathbb{E}[S] < \infty$. -/
theorem arrivalServiceIntensity_busyRegion_lt_top_of_bounded (lam : ℝ → ℝ≥0)
    (hlam : Measurable lam) (hlam_bdd : ∃ C : ℝ, ∀ u, (lam u : ℝ) ≤ C)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (t : ℝ) :
    arrivalServiceIntensity lam G (busyRegion t) < ∞ := by
  obtain ⟨C, hC⟩ := hlam_bdd
  rw [arrivalServiceIntensity_busyRegion lam hlam G t]
  have hle : (∫⁻ u in Iic t, (lam u : ℝ≥0∞) * G (Ioi (t - u).toNNReal)) ≤
      ∫⁻ u in Iic t, ENNReal.ofReal C * G (Ioi (t - u).toNNReal) :=
    lintegral_mono fun u => mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal (hC u)) zero_le
  have hmeas_tail : Measurable fun u : ℝ => G (Ioi (t - u).toNNReal) :=
    Monotone.measurable fun _ _ h =>
      measure_mono (Ioi_subset_Ioi (Real.toNNReal_le_toNNReal (sub_le_sub_left h t)))
  rw [lintegral_const_mul _ hmeas_tail, lintegral_Iic_measure_Ioi_toNNReal] at hle
  exact lt_of_le_of_lt hle
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_coe_ne_top G hint).lt_top)

/-- Integrability on $(-\infty, t]$ of $u \mapsto \lambda(u) G^c(t - u)$ under bounded arrival
rate $\lambda$ and finite mean service time $\mathbb{E}[S] < \infty$. -/
theorem integrableOn_meanOccupancy_of_bounded (lam : ℝ → ℝ≥0)
    (hlam : Measurable lam) (hlam_bdd : ∃ C : ℝ, ∀ u, (lam u : ℝ) ≤ C)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (t : ℝ) :
    IntegrableOn (fun u : ℝ => (lam u : ℝ) * serviceCcdf G (t - u)) (Iic t) := by
  have hfin : (∫⁻ u in Iic t, (lam u : ℝ≥0∞) * G (Ioi (t - u).toNNReal)) < ∞ := by
    rw [← arrivalServiceIntensity_busyRegion lam hlam G t]
    exact arrivalServiceIntensity_busyRegion_lt_top_of_bounded lam hlam hlam_bdd G hint t
  have hcongr :
      (∫⁻ u in Iic t, ENNReal.ofReal ((lam u : ℝ) * serviceCcdf G (t - u))) =
        ∫⁻ u in Iic t, (lam u : ℝ≥0∞) * G (Ioi (t - u).toNNReal) := by
    refine setLIntegral_congr_fun measurableSet_Iic fun u hu => ?_
    have htu : 0 ≤ t - u := sub_nonneg.mpr hu
    rw [serviceCcdf_of_nonneg G htu, ENNReal.ofReal_mul (lam u).coe_nonneg,
      ENNReal.ofReal_coe_nnreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top G _)]
  have hmeas : AEStronglyMeasurable (fun u : ℝ => (lam u : ℝ) * serviceCcdf G (t - u))
      (volume.restrict (Iic t)) :=
    ((measurable_coe_nnreal_real.comp hlam).mul
      ((measurable_serviceCcdf G).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hnonneg : ∀ᵐ u ∂volume.restrict (Iic t), 0 ≤ (lam u : ℝ) * serviceCcdf G (t - u) :=
    ae_of_all _ fun u => mul_nonneg (lam u).coe_nonneg (serviceCcdf_nonneg G _)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnonneg, hcongr]
  exact hfin

private theorem arrivalServiceIntensity_set_prod_univ_lt_top_of_bounded (lam : ℝ → ℝ≥0)
    (hlam : Measurable lam) {s : Set ℝ} (hs : MeasurableSet s) (hvol : volume s < ∞)
    (hlam_bdd : ∃ C : ℝ, ∀ u ∈ s, (lam u : ℝ) ≤ C)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] :
    arrivalServiceIntensity lam G (s ×ˢ univ) < ∞ := by
  have : SigmaFinite (arrivalIntensityMeasure lam) := sigmaFinite_arrivalIntensityMeasure lam
  rw [arrivalServiceIntensity_def, Measure.prod_apply (hs.prod MeasurableSet.univ),
    arrivalIntensityMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      (f := fun u : ℝ => (lam u : ℝ≥0∞))
      (measurable_coe_nnreal_ennreal.comp hlam).aemeasurable
      (measurable_measure_prodMk_left (hs.prod MeasurableSet.univ)).aemeasurable]
  simp only [Pi.mul_apply]
  have hind : (fun u : ℝ => (lam u : ℝ≥0∞) * G (Prod.mk u ⁻¹' (s ×ˢ univ))) =
      s.indicator (fun u : ℝ => (lam u : ℝ≥0∞)) := by
    ext u
    by_cases hu : u ∈ s
    · have hsec : Prod.mk u ⁻¹' (s ×ˢ (univ : Set ℝ≥0)) = univ := by
        ext v; simp [hu]
      simp [hu, hsec]
    · have hsec : Prod.mk u ⁻¹' (s ×ˢ (univ : Set ℝ≥0)) = ∅ := by
        ext v; simp [hu]
      simp [hu, hsec]
  rw [hind, lintegral_indicator hs]
  obtain ⟨C, hC⟩ := hlam_bdd
  have hle : (∫⁻ u in s, (lam u : ℝ≥0∞)) ≤ ∫⁻ _ in s, ENNReal.ofReal C := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hs] with u hu
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hC u hu)
  rw [setLIntegral_const] at hle
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol)

/-- Finiteness of the arrival-service intensity on $(a, b] \times \mathbb{R}_{\ge 0}$ when
$\lambda$ is bounded on $(a, b]$. -/
theorem arrivalServiceIntensity_Ioc_prod_univ_lt_top_of_bounded (lam : ℝ → ℝ≥0)
    (hlam : Measurable lam) {a b : ℝ}
    (hlam_bdd : ∃ C : ℝ, ∀ u ∈ Ioc a b, (lam u : ℝ) ≤ C)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] :
    arrivalServiceIntensity lam G (Ioc a b ×ˢ univ) < ∞ :=
  arrivalServiceIntensity_set_prod_univ_lt_top_of_bounded lam hlam measurableSet_Ioc
    (Real.volume_Ioc ▸ ENNReal.ofReal_lt_top) hlam_bdd G

/-- Finiteness of the arrival-service intensity on $[a, b) \times \mathbb{R}_{\ge 0}$ when
$\lambda$ is bounded on $[a, b)$. -/
theorem arrivalServiceIntensity_Ico_prod_univ_lt_top_of_bounded (lam : ℝ → ℝ≥0)
    (hlam : Measurable lam) {a b : ℝ}
    (hlam_bdd : ∃ C : ℝ, ∀ u ∈ Ico a b, (lam u : ℝ) ≤ C)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] :
    arrivalServiceIntensity lam G (Ico a b ×ˢ univ) < ∞ :=
  arrivalServiceIntensity_set_prod_univ_lt_top_of_bounded lam hlam measurableSet_Ico
    (Real.volume_Ico ▸ ENNReal.ofReal_lt_top) hlam_bdd G

/-- Finiteness of the intensity of `region5 τ δ` when $\lambda$ is bounded on
$(\tau, \tau + \delta]$ (including $\delta < 0$, where `region5 τ δ` is empty). -/
theorem arrivalServiceIntensity_region5_lt_top_of_bounded (lam : ℝ → ℝ≥0)
    (hlam : Measurable lam) (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ δ : ℝ)
    (hlam_bdd : ∃ C : ℝ, ∀ u ∈ Ioc τ (τ + δ), (lam u : ℝ) ≤ C) :
    arrivalServiceIntensity lam G (region5 τ δ) < ∞ := by
  have hsub : region5 τ δ ⊆ Ioc τ (τ + δ) ×ˢ univ := fun _ hp => ⟨⟨hp.1, hp.2.1⟩, trivial⟩
  exact lt_of_le_of_lt (measure_mono hsub)
    (arrivalServiceIntensity_Ioc_prod_univ_lt_top_of_bounded lam hlam hlam_bdd G)

/-- Finiteness of the intensity of `region4 τ δ` when $\lambda$ is bounded on
$(\tau, \tau + \delta]$ (including $\delta < 0$, where `region4 τ δ` is empty). -/
theorem arrivalServiceIntensity_region4_lt_top_of_bounded (lam : ℝ → ℝ≥0)
    (hlam : Measurable lam) (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ δ : ℝ)
    (hlam_bdd : ∃ C : ℝ, ∀ u ∈ Ioc τ (τ + δ), (lam u : ℝ) ≤ C) :
    arrivalServiceIntensity lam G (region4 τ δ) < ∞ := by
  have hsub : region4 τ δ ⊆ Ioc τ (τ + δ) ×ˢ univ := fun _ hp => ⟨⟨hp.1, hp.2.1⟩, trivial⟩
  exact lt_of_le_of_lt (measure_mono hsub)
    (arrivalServiceIntensity_Ioc_prod_univ_lt_top_of_bounded lam hlam hlam_bdd G)

/-- Non-vacuity witness for the $M_t/G/\infty$ Poisson random measure model with unit constant
arrival rate and deterministic unit service time, achieving unit mean occupancy at time `0`. -/
theorem queueModel_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → Measure (ℝ × ℝ≥0)),
      TauCeti.Probability.IsPoissonRandomMeasure P N
        (arrivalServiceIntensity (fun _ => (1 : ℝ≥0)) (Measure.dirac (1 : ℝ≥0))) ∧
      0 < arrivalServiceIntensity (fun _ => (1 : ℝ≥0))
        (Measure.dirac (1 : ℝ≥0)) (busyRegion 0) ∧
      arrivalServiceIntensity (fun _ => (1 : ℝ≥0))
        (Measure.dirac (1 : ℝ≥0)) (busyRegion 0) < ∞ ∧
      meanOccupancy (fun _ => (1 : ℝ≥0)) (Measure.dirac (1 : ℝ≥0)) 0 = 1 := by
  let lam : ℝ → ℝ≥0 := fun _ => (1 : ℝ≥0)
  let G : Measure ℝ≥0 := Measure.dirac (1 : ℝ≥0)
  have hsigma_arr : SigmaFinite (arrivalIntensityMeasure lam) := by
    rw [arrivalIntensityMeasure]
    infer_instance
  have hsigma : SigmaFinite (arrivalServiceIntensity lam G) := by
    rw [arrivalServiceIntensity]
    infer_instance
  have hval : arrivalServiceIntensity lam G (busyRegion 0) = 1 := by
    rw [arrivalServiceIntensity_busyRegion lam measurable_const G 0]
    have hind : ∀ u ∈ Iic (0 : ℝ),
        ((lam u : ℝ≥0∞) * G (Ioi (0 - u).toNNReal)) =
          (Ioc (-1 : ℝ) 0).indicator (fun _ => (1 : ℝ≥0∞)) u := by
      intro u hu
      have h0u : 0 ≤ 0 - u := sub_nonneg.mpr hu
      simp only [lam, G, ENNReal.coe_one, one_mul, Measure.dirac_apply' _ measurableSet_Ioi]
      by_cases hmem : -1 < u
      · have h1 : (1 : ℝ≥0) ∈ Ioi (0 - u).toNNReal := by
          simp only [mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ h0u, NNReal.coe_one]
          linarith
        have hu_ioc : u ∈ Ioc (-1 : ℝ) 0 := ⟨hmem, hu⟩
        rw [indicator_of_mem h1, indicator_of_mem hu_ioc]
        rfl
      · have h1 : (1 : ℝ≥0) ∉ Ioi (0 - u).toNNReal := by
          simp only [mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ h0u, NNReal.coe_one, not_lt]
          linarith
        have hu_ioc : u ∉ Ioc (-1 : ℝ) 0 := fun h => hmem h.1
        rw [indicator_of_notMem h1, indicator_of_notMem hu_ioc]
    have hsub : Ioc (-1 : ℝ) 0 ⊆ Iic (0 : ℝ) := fun _ hx => hx.2
    rw [setLIntegral_congr_fun measurableSet_Iic hind, lintegral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hsub, setLIntegral_const, one_mul, Real.volume_Ioc]
    norm_num
  have hpos : 0 < arrivalServiceIntensity lam G (busyRegion 0) := by
    rw [hval]
    exact zero_lt_one
  have hfin : arrivalServiceIntensity lam G (busyRegion 0) < ∞ := by
    rw [hval]
    exact ENNReal.one_lt_top
  have hmean : meanOccupancy lam G 0 = 1 := by
    rw [← arrivalServiceIntensity_busyRegion_toReal lam measurable_const G 0 hfin, hval,
      ENNReal.toReal_one]
  exact ⟨Measure (ℝ × ℝ≥0), inferInstance,
    (arrivalServiceIntensity lam G).poissonLaw, id,
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (arrivalServiceIntensity lam G),
    hpos, hfin, hmean⟩

end Papers.arxiv_2302_11395

end
