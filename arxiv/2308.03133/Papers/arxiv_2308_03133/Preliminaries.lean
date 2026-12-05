module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Golse, "A Duality-Based Proof of
   the Triangle Inequality for the Wasserstein Distances", arXiv:2308.03133,
   https://arxiv.org/abs/2308.03133. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Preliminaries on Metric Polish Spaces, Couplings, and Wasserstein Distances

Section 1 of François Golse, *A Duality-Based Proof of the Triangle Inequality for the
Wasserstein Distances* (`arXiv:2308.03133`, `main.tex`).

## Main declarations

- `Papers.arxiv_2308_03133.prod_borel_eq_prod`: on a Polish metric space, the Borel σ-algebra of
  `E × E` coincides with the product of the Borel σ-algebra of `E` with itself.
- `wassersteinDist`: real-valued `p`-Wasserstein distance between measures on
  a metric space (`ENNReal.toReal` of `TauCeti.wassersteinEDist`).
- `Papers.arxiv_2308_03133.hasFiniteMoment_iff_exists_integrable_dist_rpow` and
  `Papers.arxiv_2308_03133.hasFiniteMoment_iff_forall_integrable_dist_rpow`: equivalence between
  `TauCeti.HasFiniteMoment` and `L¹`-integrability of `dist x₀ · ^ p`, together with
  basepoint independence.
- `Papers.arxiv_2308_03133.isCoupling_iff_forall_boundedContinuous_integral_eq` and
  `coupling_nonempty`: characterization of couplings via `C_b(E)` test functions
  and nonemptiness of `TauCeti.Coupling μ ν`.
- `Papers.arxiv_2308_03133.transportCost_dist_rpow_ne_top` and
  `wassersteinDist_rpow_eq_sInf`: finiteness of the primal transport cost and
  infimal transport-cost representation of `W_p(μ, ν)^p` over `TauCeti.Coupling μ ν`.
- `Papers.arxiv_2308_03133.exists_glued_measure_of_couplings`: gluing remark for pairs of couplings
  tested against `C_b(E × E)`.
- `Papers.arxiv_2308_03133.map_eq_iff_forall_boundedContinuous_integral_eq` and
  `Papers.arxiv_2308_03133.IsOptimalTransportMap`: pushforward characterization against `C_b(E)` and
  optimal transport maps.

## Source correspondence

- `main.tex`, Section 1 (lines 38–88, Footnotes 1–2).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal

namespace Papers.arxiv_2308_03133

section Basic

variable (E : Type*)

/-- On a Polish metric space, the Borel σ-algebra of `E × E` equals the product of the Borel
σ-algebra of `E` with itself. -/
theorem prod_borel_eq_prod [MetricSpace E] [PolishSpace E] :
    (borel (E × E) : MeasurableSpace (E × E)) = (borel E).prod (borel E) :=
  (@Prod.borelSpace E E _ (borel E) (@BorelSpace.mk E _ (borel E) rfl)
    _ (borel E) (@BorelSpace.mk E _ (borel E) rfl) inferInstance).measurable_eq.symm

end Basic

section WassersteinDef

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]

/-- The real-valued `p`-Wasserstein distance between two measures on a metric space, defined as the
`ENNReal.toReal` value of `TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν`. Callers must ensure
finiteness (e.g. via `TauCeti.HasFiniteMoment`) before interpreting `0` values, since
`ENNReal.toReal ⊤ = 0`. -/
def wassersteinDist (p : ℝ) (μ ν : Measure E) : ℝ :=
  (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal

theorem wassersteinDist_def (p : ℝ) (μ ν : Measure E) :
    wassersteinDist p μ ν = (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal := by
  rw [wassersteinDist]

@[simp]
theorem wassersteinDist_nonneg (p : ℝ) (μ ν : Measure E) :
    0 ≤ wassersteinDist p μ ν := by
  rw [wassersteinDist_def]
  exact ENNReal.toReal_nonneg

theorem ofReal_wassersteinDist {p : ℝ} {μ ν : Measure E}
    (hfin : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ⊤) :
    ENNReal.ofReal (wassersteinDist p μ ν) =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν := by
  rw [wassersteinDist_def, ENNReal.ofReal_toReal hfin]

theorem wassersteinDist_comm [BorelSpace E] [SecondCountableTopology E]
    (p : ℝ) (μ ν : Measure E) :
    wassersteinDist p μ ν = wassersteinDist p ν μ := by
  simp only [wassersteinDist_def, TauCeti.wassersteinEDist_comm measurable_edist]

@[simp]
theorem wassersteinDist_self [MeasurableEq E] (p : ℝ) (μ : Measure E) :
    wassersteinDist p μ μ = 0 := by
  simp [wassersteinDist_def, TauCeti.wassersteinEDist_self]

end WassersteinDef

section Moments

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma dist_rpow_le_split {p : ℝ} (hp : 0 ≤ p) (x₀ x y : E) :
    dist x y ^ p ≤
      (ENNReal.LpAddConst (ENNReal.ofReal p)⁻¹).toReal * dist x₀ x ^ p +
        (ENNReal.LpAddConst (ENNReal.ofReal p)⁻¹).toReal * dist x₀ y ^ p := by
  set C : ℝ := (ENNReal.LpAddConst (ENNReal.ofReal p)⁻¹).toReal
  have htri := TauCeti.edist_rpow_le_mul_edist_rpow_add_mul_edist_rpow hp x₀ x y
  have hnonneg : 0 ≤ C * dist x₀ x ^ p + C * dist x₀ y ^ p :=
    add_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg dist_nonneg _))
      (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg dist_nonneg _))
  refine (ENNReal.ofReal_le_ofReal_iff hnonneg).1 ?_
  rw [ENNReal.ofReal_add
      (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg dist_nonneg _))
      (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg dist_nonneg _)),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ENNReal.LpAddConst_lt_top _).ne,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp,
    ← edist_dist, ← edist_dist, ← edist_dist]
  exact htri

/-- Basepoint independence of the `p`-th moment condition: if `dist x₀ x ^ p` is integrable
against `μ` for one basepoint `x₀`, then it is integrable for every basepoint `x₁` when `0 ≤ p`
and `μ` is finite. -/
theorem integrable_dist_rpow_of_exists {μ : Measure E} [IsFiniteMeasure μ] {p : ℝ} (hp : 0 ≤ p)
    {x₀ : E} (hx₀ : Integrable (fun x ↦ dist x₀ x ^ p) μ) (x₁ : E) :
    Integrable (fun x ↦ dist x₁ x ^ p) μ := by
  have hcont : Continuous fun x : E ↦ dist x₁ x ^ p :=
    (continuous_const.dist continuous_id).rpow_const fun x ↦ by
      by_cases h : dist x₁ x = 0
      · exact Or.inr hp
      · exact Or.inl h
  set C : ℝ := (ENNReal.LpAddConst (ENNReal.ofReal p)⁻¹).toReal
  have hbound : Integrable (fun x ↦ C * dist x₀ x₁ ^ p + C * dist x₀ x ^ p) μ :=
    (integrable_const _).add (hx₀.const_mul C)
  refine hbound.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
  exact dist_rpow_le_split hp x₀ x₁ x

private theorem integrable_dist_rpow_iff_lintegral_edist_ne_top {p : ℝ} (hp : 0 ≤ p)
    (x₀ : E) (μ : Measure E) :
    Integrable (fun x ↦ dist x₀ x ^ p) μ ↔
      ∫⁻ x, edist x₀ x ^ p ∂μ ≠ ⊤ := by
  have hmeas : Measurable fun x : E ↦ dist x₀ x ^ p :=
    ((continuous_const.dist continuous_id).rpow_const fun x ↦ by
      by_cases h : dist x₀ x = 0 <;> simp [h, hp]).measurable
  have hcoe : (fun x ↦ ENNReal.ofReal |dist x₀ x ^ p|) = fun x ↦ edist x₀ x ^ p := by
    ext x
    rw [abs_of_nonneg (Real.rpow_nonneg dist_nonneg _),
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp, edist_dist]
  rw [Integrable, hasFiniteIntegral_iff_norm, lt_top_iff_ne_top]
  constructor
  · intro h
    simpa only [Real.norm_eq_abs, hcoe] using h.2
  · intro h
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    simpa only [Real.norm_eq_abs, hcoe] using h

/-- For `0 < p`, a finite Borel measure belongs to `𝒫_p(E)` in the sense of
`TauCeti.HasFiniteMoment` iff `dist x₀ · ^ p` is integrable for at least one basepoint `x₀`. -/
theorem hasFiniteMoment_iff_exists_integrable_dist_rpow {μ : Measure E} [IsFiniteMeasure μ]
    {p : ℝ} (hp : 0 < p) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ ↔
      ∃ x₀ : E, Integrable (fun x ↦ dist x₀ x ^ p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  constructor
  · intro h
    obtain ⟨x₀, _⟩ := TauCeti.hasFiniteMoment_def.1 h
    refine ⟨x₀, ?_⟩
    rw [integrable_dist_rpow_iff_lintegral_edist_ne_top hp.le]
    simpa [ENNReal.toReal_ofReal hp.le] using
      (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hptop x₀ μ).1 h
  · rintro ⟨x₀, hx₀⟩
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hptop x₀ μ,
      ENNReal.toReal_ofReal hp.le]
    exact (integrable_dist_rpow_iff_lintegral_edist_ne_top hp.le x₀ μ).1 hx₀

/-- For `0 < p` and a finite measure `μ`, `TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ` holds
iff `dist x₀ · ^ p` is integrable for every basepoint `x₀ : E`. -/
theorem hasFiniteMoment_iff_forall_integrable_dist_rpow [Nonempty E] {μ : Measure E}
    [IsFiniteMeasure μ] {p : ℝ} (hp : 0 < p) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ ↔
      ∀ x₀ : E, Integrable (fun x ↦ dist x₀ x ^ p) μ := by
  rw [hasFiniteMoment_iff_exists_integrable_dist_rpow hp]
  refine ⟨fun ⟨x₀, hx₀⟩ x₁ ↦ integrable_dist_rpow_of_exists hp.le hx₀ x₁, fun h ↦ ?_⟩
  obtain ⟨x₀⟩ := ‹Nonempty E›
  exact ⟨x₀, h x₀⟩

end Moments

section PolishBasics

variable {E : Type*} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Finiteness of the `p`-Wasserstein distance (`W_p(μ, ν) < +∞`) for two probability measures
with finite `p`-moment. -/
theorem wassersteinEDist_ne_top_of_hasFiniteMoment {p : ℝ}
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ⊤ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hμ).1 hν

omit [PolishSpace E] in
/-- A measure `ρ ∈ 𝒫(E × E)` is a coupling of `μ, ν ∈ 𝒫(E)` iff for all bounded continuous
functions `φ, ψ ∈ C_b(E)`, `∬ (φ(x) + ψ(y)) dρ = ∫ φ dμ + ∫ ψ dν`. -/
theorem isCoupling_iff_forall_boundedContinuous_integral_eq
    {ρ : Measure (E × E)} {μ ν : Measure E}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.IsCoupling ρ μ ν ↔
      ∀ φ ψ : E →ᵇ ℝ,
        ∫ z, (φ z.1 + ψ z.2) ∂ρ = ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν := by
  constructor
  · intro hρ φ ψ
    have hφρ : Integrable (fun z : E × E ↦ φ z.1) ρ :=
      hρ.integrable_comp_fst (φ.integrable μ)
    have hψρ : Integrable (fun z : E × E ↦ ψ z.2) ρ :=
      hρ.integrable_comp_snd (ψ.integrable ν)
    rw [integral_add hφρ hψρ, hρ.integral_comp_fst φ.continuous.aestronglyMeasurable,
      hρ.integral_comp_snd ψ.continuous.aestronglyMeasurable]
  · intro h
    refine ⟨?_, ?_⟩
    · refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
      have h0 := h φ 0
      simp only [FunLike.coe_zero, Pi.zero_apply, add_zero, integral_zero] at h0
      rw [Measure.fst, integral_map measurable_fst.aemeasurable
        φ.continuous.aestronglyMeasurable]
      simpa using h0
    · refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_
      have h0 := h 0 ψ
      simp only [FunLike.coe_zero, Pi.zero_apply, zero_add, integral_zero] at h0
      rw [Measure.snd, integral_map measurable_snd.aemeasurable
        ψ.continuous.aestronglyMeasurable]
      simpa using h0

omit [MetricSpace E] [PolishSpace E] [BorelSpace E] in
/-- The set of couplings of two probability measures is nonempty, witnessed by their product. -/
theorem coupling_nonempty (μ ν : ProbabilityMeasure E) :
    Nonempty (TauCeti.Coupling μ ν) :=
  ⟨TauCeti.Coupling.prod μ ν⟩

/-- For probability measures `μ, ν` with finite `p`-moment (`p > 0`), `W_p(μ, ν)` vanishes iff
`μ = ν`. Requires `HasFiniteMoment` to exclude `ENNReal.toReal ⊤ = 0`. -/
theorem wassersteinDist_eq_zero_iff {p : ℝ} (hp : 0 < p)
    {μ ν : ProbabilityMeasure E}
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (μ : Measure E))
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (ν : Measure E)) :
    wassersteinDist p (μ : Measure E) (ν : Measure E) = 0 ↔ μ = ν := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfin : TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ : Measure E) (ν : Measure E) ≠ ⊤ :=
    wassersteinEDist_ne_top_of_hasFiniteMoment hμ hν
  rw [wassersteinDist_def, ENNReal.toReal_eq_zero_iff]
  simp only [hfin, or_false]
  rw [TauCeti.wassersteinEDist_eq_zero_iff hp0 hptop]
  exact ProbabilityMeasure.toMeasure_injective.eq_iff

/-- Strict positivity of `W_p(μ, ν)` for distinct probability measures with finite `p`-moment. -/
theorem wassersteinDist_pos_of_ne {p : ℝ} (hp : 0 < p)
    {μ ν : ProbabilityMeasure E}
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (μ : Measure E))
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (ν : Measure E))
    (hne : μ ≠ ν) :
    0 < wassersteinDist p (μ : Measure E) (ν : Measure E) := by
  refine lt_of_le_of_ne (wassersteinDist_nonneg p _ _) ?_
  intro h0
  exact hne ((wassersteinDist_eq_zero_iff hp hμ hν).1 h0.symm)

/-- Finiteness of the primal `TauCeti.transportCost` for `edist ^ p` between probability measures
with finite `p`-moment (`0 < p`). -/
theorem transportCost_dist_rpow_ne_top {p : ℝ} (hp : 0 < p)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ p) μ ν ≠ ⊤ := by
  have hfin := wassersteinEDist_ne_top_of_hasFiniteMoment hμ hν
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have htr : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p =
      TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ p) μ ν := by
    simpa [ENNReal.toReal_ofReal hp.le] using
      TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hptop μ ν
  rw [← htr]
  exact ENNReal.rpow_ne_top_of_nonneg hp.le hfin

/-- Relation between `wassersteinDist p μ ν ^ p` and the primal `TauCeti.transportCost` for
`edist ^ p` (`0 < p`). Callers should couple this with `transportCost_dist_rpow_ne_top` to
avoid `ENNReal.toReal ⊤ = 0`. -/
theorem wassersteinDist_rpow_eq_toReal_transportCost {p : ℝ} (hp : 0 < p) (μ ν : Measure E) :
    wassersteinDist p μ ν ^ p =
      (TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ p) μ ν).toReal := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have htr : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p =
      TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ p) μ ν := by
    simpa [ENNReal.toReal_ofReal hp.le] using
      TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hptop μ ν
  rw [wassersteinDist_def, ENNReal.toReal_rpow, htr]

/-- Infimal representation of `W_p(μ, ν)^p` over couplings in `TauCeti.Coupling μ ν` of finite
transport cost (`Integrable (dist ·.1 ·.2 ^ p)`). -/
theorem wassersteinDist_rpow_eq_sInf {p : ℝ} (hp : 0 < p)
    (μ ν : ProbabilityMeasure E)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (μ : Measure E))
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (ν : Measure E)) :
    wassersteinDist p (μ : Measure E) (ν : Measure E) ^ p =
      sInf {r : ℝ | ∃ ρ : TauCeti.Coupling μ ν,
        Integrable (fun z : E × E ↦ dist z.1 z.2 ^ p) (ρ.1 : Measure (E × E)) ∧
        r = ∫ z, dist z.1 z.2 ^ p ∂(ρ.1 : Measure (E × E))} := by
  set S : Set ℝ := {r : ℝ | ∃ ρ : TauCeti.Coupling μ ν,
    Integrable (fun z : E × E ↦ dist z.1 z.2 ^ p) (ρ.1 : Measure (E × E)) ∧
    r = ∫ z, dist z.1 z.2 ^ p ∂(ρ.1 : Measure (E × E))}
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (μ : Measure E)
    obtain ⟨y₁, hy₁⟩ := (hasFiniteMoment_iff_exists_integrable_dist_rpow hp).1 hμ
    obtain ⟨y₂, hy₂⟩ := (hasFiniteMoment_iff_exists_integrable_dist_rpow hp).1 hν
    have hmμ := integrable_dist_rpow_of_exists hp.le hy₁ x₀
    have hmν := integrable_dist_rpow_of_exists hp.le hy₂ x₀
    let π := TauCeti.Coupling.prod μ ν
    have hcont : Continuous fun z : E × E ↦ dist z.1 z.2 ^ p :=
      (continuous_fst.dist continuous_snd).rpow_const fun z ↦ by
        by_cases h : dist z.1 z.2 = 0 <;> simp [h, hp.le]
    set C : ℝ := (ENNReal.LpAddConst (ENNReal.ofReal p)⁻¹).toReal
    have hdom : Integrable (fun z : E × E ↦ C * dist x₀ z.1 ^ p + C * dist x₀ z.2 ^ p)
        (π.1 : Measure (E × E)) :=
      (π.2.integrable_comp_fst (hmμ.const_mul C)).add
        (π.2.integrable_comp_snd (hmν.const_mul C))
    have hint : Integrable (fun z : E × E ↦ dist z.1 z.2 ^ p) (π.1 : Measure (E × E)) := by
      refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
      exact dist_rpow_le_split hp.le x₀ z.1 z.2
    exact ⟨_, π, hint, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by
    rintro r ⟨ρ, _, rfl⟩
    exact integral_nonneg fun z ↦ Real.rpow_nonneg dist_nonneg _⟩
  have hfin := transportCost_dist_rpow_ne_top hp hμ hν
  rw [wassersteinDist_rpow_eq_toReal_transportCost hp]
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro r ⟨ρ, hint, rfl⟩
    have hle : TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ p)
        (μ : Measure E) (ν : Measure E) ≤
        ENNReal.ofReal (∫ z, dist z.1 z.2 ^ p ∂(ρ.1 : Measure (E × E))) := by
      refine (TauCeti.transportCost_le_lintegral ρ.2 _).trans_eq ?_
      rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦
        Real.rpow_nonneg dist_nonneg _)]
      refine lintegral_congr fun z ↦ ?_
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
    exact ENNReal.toReal_le_of_le_ofReal
      (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg _) hle
  · have hsInf_nonneg : 0 ≤ sInf S :=
      le_csInf hS_ne fun _ ⟨_, _, hr⟩ ↦ hr ▸ integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg _
    have hle_enn : ENNReal.ofReal (sInf S) ≤
        TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ p)
          (μ : Measure E) (ν : Measure E) := by
      refine TauCeti.le_transportCost fun π hπ ↦ ?_
      by_cases htop : ∫⁻ z, edist z.1 z.2 ^ p ∂π = ⊤
      · simp [htop]
      · have hintπ : Integrable (fun z : E × E ↦ dist z.1 z.2 ^ p) π := by
          rw [Integrable, hasFiniteIntegral_iff_norm, lt_top_iff_ne_top]
          refine ⟨((continuous_fst.dist continuous_snd).rpow_const fun z ↦ by
            by_cases h : dist z.1 z.2 = 0 <;> simp [h, hp.le]).aestronglyMeasurable, ?_⟩
          have hcoe : (fun z : E × E ↦ ENNReal.ofReal |dist z.1 z.2 ^ p|) =
              fun z ↦ edist z.1 z.2 ^ p := by
            ext z
            rw [abs_of_nonneg (Real.rpow_nonneg dist_nonneg _),
              ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le, edist_dist]
          simpa only [Real.norm_eq_abs, hcoe] using htop
        have hprobπ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
        let ρ : TauCeti.Coupling μ ν := ⟨⟨π, hprobπ⟩, hπ⟩
        have hcs : sInf S ≤ ∫ z, dist z.1 z.2 ^ p ∂π :=
          csInf_le hS_bdd ⟨ρ, by simpa [ρ] using hintπ, by simp [ρ]⟩
        have hlin : ENNReal.ofReal (∫ z, dist z.1 z.2 ^ p ∂π) =
            ∫⁻ z, edist z.1 z.2 ^ p ∂π := by
          rw [ofReal_integral_eq_lintegral_ofReal hintπ (.of_forall fun _ ↦
            Real.rpow_nonneg dist_nonneg _)]
          refine lintegral_congr fun z ↦ ?_
          rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
        exact hlin ▸ ENNReal.ofReal_le_ofReal hcs
    calc sInf S = (ENNReal.ofReal (sInf S)).toReal := (ENNReal.toReal_ofReal hsInf_nonneg).symm
      _ ≤ (TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ p)
          (μ : Measure E) (ν : Measure E)).toReal :=
        (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).2 hle_enn

/-- **Gluing of couplings**: given couplings `ρ₁₂ ∈ 𝒞(l, m)` and `ρ₂₃ ∈ 𝒞(m, n)`, there exists
`σ ∈ 𝒫(E × E × E)` with `(X, Y)`-marginal `ρ₁₂` and `(Y, Z)`-marginal `ρ₂₃`, characterized
against `C_b(E × E)`. -/
theorem exists_glued_measure_of_couplings
    {l m n : ProbabilityMeasure E}
    (ρ₁₂ : TauCeti.Coupling l m) (ρ₂₃ : TauCeti.Coupling m n) :
    ∃ σ : ProbabilityMeasure (E × E × E),
      ∀ Φ Ψ : (E × E) →ᵇ ℝ,
        ∫ w, (Φ (w.1, w.2.1) + Ψ (w.2.1, w.2.2)) ∂(σ : Measure (E × E × E)) =
          ∫ p, Φ p ∂(ρ₁₂.1 : Measure (E × E)) +
            ∫ q, Ψ q ∂(ρ₂₃.1 : Measure (E × E)) := by
  have hmid : (ρ₁₂.1 : Measure (E × E)).snd = (ρ₂₃.1 : Measure (E × E)).fst := by
    rw [ρ₁₂.2.snd_eq, ρ₂₃.2.fst_eq]
  obtain ⟨γ, hγ₁, hγ₂⟩ :=
    MeasureTheory.Measure.exists_glue_of_standardBorel_right (ρ₁₂.1 : Measure (E × E))
      (ρ₂₃.1 : Measure (E × E)) hmid
  have hprob : IsProbabilityMeasure γ := by
    refine ⟨?_⟩
    have hmap : (γ.map (Prod.map id Prod.fst)) Set.univ = 1 := by
      rw [hγ₁]
      exact measure_univ
    rwa [Measure.map_apply (measurable_id.prodMap measurable_fst) MeasurableSet.univ,
      Set.preimage_univ] at hmap
  let σ : ProbabilityMeasure (E × E × E) := ⟨γ, hprob⟩
  refine ⟨σ, fun Φ Ψ ↦ ?_⟩
  have hf₁ : Continuous fun w : E × E × E ↦ (w.1, w.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hf₂ : Continuous fun w : E × E × E ↦ w.2 := continuous_snd
  have hΦ : Integrable (fun w : E × E × E ↦ Φ (w.1, w.2.1)) γ :=
    Integrable.of_bound (Φ.continuous.comp hf₁).aestronglyMeasurable ‖Φ‖
      (.of_forall fun w ↦ by simpa using Φ.norm_coe_le_norm (w.1, w.2.1))
  have hΨ : Integrable (fun w : E × E × E ↦ Ψ (w.2.1, w.2.2)) γ :=
    Integrable.of_bound (Ψ.continuous.comp hf₂).aestronglyMeasurable ‖Ψ‖
      (.of_forall fun w ↦ by simpa using Ψ.norm_coe_le_norm (w.2.1, w.2.2))
  have hσ : (σ : Measure (E × E × E)) = γ := rfl
  rw [hσ, integral_add hΦ hΨ]
  have hmap₁ : ∫ w, Φ (w.1, w.2.1) ∂γ = ∫ p, Φ p ∂(ρ₁₂.1 : Measure (E × E)) := by
    rw [← hγ₁, integral_map (measurable_id.prodMap measurable_fst).aemeasurable
      Φ.continuous.aestronglyMeasurable]
    rfl
  have hmap₂ : ∫ w, Ψ (w.2.1, w.2.2) ∂γ = ∫ q, Ψ q ∂(ρ₂₃.1 : Measure (E × E)) := by
    rw [← hγ₂, Measure.snd, integral_map measurable_snd.aemeasurable
      Ψ.continuous.aestronglyMeasurable]
  rw [hmap₁, hmap₂]

omit [PolishSpace E] in
/-- Pushforward measure characterization against bounded continuous test functions `C_b(E)`. -/
theorem map_eq_iff_forall_boundedContinuous_integral_eq
    {T : E → E} (hT : Measurable T) (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ.map T = ν ↔
      ∀ φ : E →ᵇ ℝ, ∫ y, φ y ∂ν = ∫ x, φ (T x) ∂μ := by
  constructor
  · intro h φ
    rw [← h, integral_map hT.aemeasurable φ.continuous.aestronglyMeasurable]
  · intro h
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
    rw [integral_map hT.aemeasurable φ.continuous.aestronglyMeasurable]
    exact (h φ).symm

/-- An optimal transport map between measures `μ` and `ν` with exponent `p`: a Borel
measurable map `T : E → E` pushing `μ` forward to `ν` with `dist · (T ·) ^ p ∈ L¹(μ)` and
`W_p(μ, ν) = (∫ d(x, T(x))^p dμ)^(1/p)`. On `𝒫_p(E)`, the integrability condition is automatic. -/
def IsOptimalTransportMap (p : ℝ) (T : E → E) (μ ν : Measure E) : Prop :=
  Measurable T ∧ μ.map T = ν ∧
    Integrable (fun x ↦ dist x (T x) ^ p) μ ∧
    wassersteinDist p μ ν = (∫ x, dist x (T x) ^ p ∂μ) ^ (1 / p)

omit [PolishSpace E] [BorelSpace E] in
theorem isOptimalTransportMap_def (p : ℝ) (T : E → E) (μ ν : Measure E) :
    IsOptimalTransportMap p T μ ν ↔
      Measurable T ∧ μ.map T = ν ∧
      Integrable (fun x ↦ dist x (T x) ^ p) μ ∧
      wassersteinDist p μ ν = (∫ x, dist x (T x) ^ p ∂μ) ^ (1 / p) := by
  rw [IsOptimalTransportMap]

/-- If `μ, ν ∈ 𝒫_p(E)` (`p > 0`) and `T : E → E` is Borel measurable with `T_# μ = ν`, then
`x ↦ dist x (T x) ^ p` is automatically `μ`-integrable. -/
theorem integrable_dist_map_rpow_of_hasFiniteMoment {p : ℝ} (hp : 0 < p)
    {T : E → E} (hT : Measurable T) {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν)
    (hmap : μ.map T = ν) :
    Integrable (fun x ↦ dist x (T x) ^ p) μ := by
  rcases isEmpty_or_nonempty E with _ | ⟨⟨x₀⟩⟩
  · have : μ = 0 := Measure.eq_zero_of_isEmpty μ
    simp [this]
  obtain ⟨y₁, hy₁⟩ := (hasFiniteMoment_iff_exists_integrable_dist_rpow hp).1 hμ
  obtain ⟨y₂, hy₂⟩ := (hasFiniteMoment_iff_exists_integrable_dist_rpow hp).1 hν
  have hxμ : Integrable (fun x ↦ dist x₀ x ^ p) μ :=
    integrable_dist_rpow_of_exists hp.le hy₁ x₀
  have hxν : Integrable (fun y ↦ dist x₀ y ^ p) ν :=
    integrable_dist_rpow_of_exists hp.le hy₂ x₀
  have hxT : Integrable (fun x ↦ dist x₀ (T x) ^ p) μ := by
    rw [← hmap] at hxν
    exact hxν.comp_measurable hT
  have hmeas : Measurable fun x ↦ dist x (T x) ^ p := (measurable_id.dist hT).pow_const p
  set C : ℝ := (ENNReal.LpAddConst (ENNReal.ofReal p)⁻¹).toReal
  refine ((hxμ.const_mul C).add (hxT.const_mul C)).mono' hmeas.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
  exact dist_rpow_le_split hp.le x₀ x (T x)

/-- On `𝒫_p(E)`, `IsOptimalTransportMap` matches the paper's formula verbatim. -/
theorem isOptimalTransportMap_iff_of_hasFiniteMoment {p : ℝ} (hp : 0 < p)
    {T : E → E} {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    IsOptimalTransportMap p T μ ν ↔
      Measurable T ∧ μ.map T = ν ∧
        wassersteinDist p μ ν = (∫ x, dist x (T x) ^ p ∂μ) ^ (1 / p) := by
  rw [isOptimalTransportMap_def]
  exact ⟨fun ⟨hT, hmap, _, hw⟩ ↦ ⟨hT, hmap, hw⟩, fun ⟨hT, hmap, hw⟩ ↦
    ⟨hT, hmap, integrable_dist_map_rpow_of_hasFiniteMoment hp hT hμ hν hmap, hw⟩⟩

end PolishBasics

end Papers.arxiv_2308_03133

end

end
