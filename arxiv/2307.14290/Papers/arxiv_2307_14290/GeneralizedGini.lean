module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Capaldo, Antonio Di Crescenzo,
   Alessandra Meoli, "Cumulative Information Generating Function and Generalized Gini
   Functions", arXiv:2307.14290 (v2), https://arxiv.org/abs/2307.14290v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Distortion
public import PaperLib.Statistics.Survival.GiniMeanDiff
public import PaperLib.Statistics.Survival.Orderings
public import Papers.arxiv_2307_14290.Defs
public import Papers.arxiv_2307_14290.Reliability
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Function.Monotone
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.Distributions.Uniform.Support

/-!
# Generalized and Weighted Gini Functions and Dispersive-Order Comparisons

Formalizes Section 5 of Capaldo–Di Crescenzo–Meoli
(`arXiv:2307.14290v2`) under standard Lean axioms, without requiring continuity of `q₁, q₂`:
- **Distorted functions and `qGini`** (Eq. `\eqref{eq:distfunct}`, Definition 5.1
  `\label{GCIGF}`): `distortedCdf`, `distortedSurvivalFun`, `qGini`, `qGiniDomain`, and bridges
  to `cigf`, `ProbabilityTheory.giniMeanDiff`, and `ProbabilityTheory.IsDistortionFun`.
- **Variability properties and Theorem 5.1**: affine equivariance, Dirac
  vanishing, nonnegativity, `qGini_le_of_dispersiveLe`, quantile-density formula, and degeneracy.
- **Weighted `q`-Gini and Theorem 5.2**:
  `weightedQGini`, `weightedQGiniDomain`, simultaneous affine invariance, one-sided quantile
  dominance, Theorem 5.2(i)–(ii), and non-vacuity witnesses.
- **Multi-component reliability and Proposition 5.1** (Theorem 5.3):
  stochastic/dispersive comparisons for `stressStrengthReliability` and the max-min identity.

## Main declarations

- **Distorted Gini & Theorem 5.1**: `distortedCdf`, `distortedSurvivalFun`, `qGini`,
  `qGiniDomain`, `qGini_rpow_eq_cigf`, `qGini_id_eq_half_giniMeanDiff`, `qGini_map_add_right`,
  `qGini_map_const_mul`, `qGini_dirac`, `qGini_nonneg`, `qGini_le_of_dispersiveLe`,
  `qGini_eq_integral_quantile_inv_pdf`, `exists_dirac_of_qGini_eq_zero`.
- **Weighted `q`-Gini, Theorems 5.2–5.3 & Prop. 5.1**: `weightedQGini`, `weightedQGiniDomain`,
  `weightedQGini_map_add_right_both`, `weightedQGini_map_const_mul_both`,
  `quantile_le_quantile_of_dispersiveLe_of_lowerSupport_eq`,
  `quantile_le_quantile_of_dispersiveLe_of_upperSupport_eq`,
  `weightedQGini_le_of_dispersiveLe_lower`, `weightedQGini_le_of_dispersiveLe_upper`,
  `stressStrengthReliability_le_of_stochOrderLe`, `weightedQGini_id_eq_half_integral_cdf_sub`.

## Source notes

See `Papers/arxiv_2307_14290/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for notes on simultaneous-shift properties and Theorem 5.3. Theorem 5.2's literal "same
support" clause is omitted in `weightedQGini_le_of_dispersiveLe_lower` and
`weightedQGini_le_of_dispersiveLe_upper` because combining it with dispersive order and
monotone/antitone density collapses (`μ = ν` on bounded support or `weightedQGini = 0` on
unbounded support).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2307_14290

/-! ### Distorted functions, `qGini`, and `IsDistortionFun` bridges -/

section CoreQGini

/-- Distorted cumulative distribution function $F_{q_1}(x) = q_1(F(x))$
(Eq. `\eqref{eq:distfunct}`). -/
noncomputable def distortedCdf (μ : Measure ℝ) (q₁ : ℝ → ℝ) (x : ℝ) : ℝ := q₁ (cdf μ x)

/-- Definitional expansion of `distortedCdf`. -/
theorem distortedCdf_def (μ : Measure ℝ) (q₁ : ℝ → ℝ) :
    distortedCdf μ q₁ = fun x ↦ q₁ (cdf μ x) := by rfl

/-- Pointwise evaluation of `distortedCdf`. -/
@[simp, grind =]
theorem distortedCdf_apply (μ : Measure ℝ) (q₁ : ℝ → ℝ) (x : ℝ) :
    distortedCdf μ q₁ x = q₁ (cdf μ x) := by rfl

/-- Distorted survival function $\overline{F}_{q_2}(x) = q_2(\overline{F}(x))$
(Eq. `\eqref{eq:distfunct}`). -/
noncomputable def distortedSurvivalFun (μ : Measure ℝ) (q₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  q₂ (survivalFun μ x)

/-- Definitional expansion of `distortedSurvivalFun`. -/
theorem distortedSurvivalFun_def (μ : Measure ℝ) (q₂ : ℝ → ℝ) :
    distortedSurvivalFun μ q₂ = fun x ↦ q₂ (survivalFun μ x) := by rfl

/-- Pointwise evaluation of `distortedSurvivalFun`. -/
@[simp, grind =]
theorem distortedSurvivalFun_apply (μ : Measure ℝ) (q₂ : ℝ → ℝ) (x : ℝ) :
    distortedSurvivalFun μ q₂ x = q₂ (survivalFun μ x) := by rfl

/-- Finiteness domain for `qGini`: integrability on `supportInterval μ`. -/
def qGiniDomain (μ : Measure ℝ) (q₁ q₂ : ℝ → ℝ) : Prop :=
  IntegrableOn (fun x ↦ distortedCdf μ q₁ x * distortedSurvivalFun μ q₂ x) (supportInterval μ)

/-- Definitional expansion of `qGiniDomain`. -/
theorem qGiniDomain_def (μ : Measure ℝ) (q₁ q₂ : ℝ → ℝ) :
    qGiniDomain μ q₁ q₂ ↔
      IntegrableOn (fun x ↦ distortedCdf μ q₁ x * distortedSurvivalFun μ q₂ x)
        (supportInterval μ) := Iff.rfl

/-- Characterization of `qGiniDomain`. -/
@[simp, grind =]
theorem qGiniDomain_iff (μ : Measure ℝ) (q₁ q₂ : ℝ → ℝ) :
    qGiniDomain μ q₁ q₂ ↔
      IntegrableOn (fun x ↦ distortedCdf μ q₁ x * distortedSurvivalFun μ q₂ x)
        (supportInterval μ) := Iff.rfl

/-- The $\mathbf{q}$-distorted Gini function $\hat{G}_X(\mathbf{q})$
(Definition 5.1). -/
noncomputable def qGini (μ : Measure ℝ) (q₁ q₂ : ℝ → ℝ) : ℝ :=
  ∫ x in supportInterval μ, distortedCdf μ q₁ x * distortedSurvivalFun μ q₂ x

/-- Definitional expansion of `qGini`. -/
theorem qGini_def (μ : Measure ℝ) (q₁ q₂ : ℝ → ℝ) :
    qGini μ q₁ q₂ =
      ∫ x in supportInterval μ, distortedCdf μ q₁ x * distortedSurvivalFun μ q₂ x := by rfl

/-- Power distortions $q_1(u) = u^\alpha$, $q_2(u) = u^\beta$ recover `cigf`. -/
theorem qGini_rpow_eq_cigf (μ : Measure ℝ) (α β : ℝ) :
    qGini μ (fun u ↦ u ^ α) (fun u ↦ u ^ β) = cigf μ α β := by rw [qGini_def, cigf_def]; rfl

private lemma indicator_supportInterval_cdf_mul_survivalFun (μ : Measure ℝ) :
    (supportInterval μ).indicator (fun x ↦ cdf μ x * survivalFun μ x) =
      fun x ↦ cdf μ x * survivalFun μ x := funext fun x ↦ by
  by_cases hx : x ∈ supportInterval μ
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx]
    simp only [mem_supportInterval_iff, not_and_or, not_lt] at hx
    rcases hx with hc | hs
    · rw [le_antisymm hc (cdf_nonneg μ x), zero_mul]
    · rw [le_antisymm hs (survivalFun_nonneg μ x), mul_zero]

/-- With $q_1 = q_2 = \mathrm{id}$, `qGini` recovers $\frac{1}{2}\,\mathrm{GMD}(\mu)$. -/
theorem qGini_id_eq_half_giniMeanDiff (μ : Measure ℝ) :
    qGini μ id id = (1 / 2 : ℝ) * ProbabilityTheory.giniMeanDiff μ := by
  rw [qGini_def, ProbabilityTheory.giniMeanDiff_def,
    ← integral_indicator (measurableSet_supportInterval μ)]
  change ∫ x, (supportInterval μ).indicator (fun x ↦ cdf μ x * survivalFun μ x) x = _
  rw [indicator_supportInterval_cdf_mul_survivalFun]; ring

/-- A bundled `ProbabilityTheory.IsDistortionFun` satisfies `MonotoneOn q (Set.Icc 0 1)`. -/
theorem monotoneOn_of_isDistortionFun {q : ℝ → ℝ} (hq : IsDistortionFun q) :
    MonotoneOn q (Set.Icc 0 1) := hq.monotoneOn

/-- A bundled `ProbabilityTheory.IsDistortionFun` satisfies `q 0 = 0`. -/
theorem map_zero_of_isDistortionFun {q : ℝ → ℝ} (hq : IsDistortionFun q) : q 0 = 0 := hq.map_zero

/-- A bundled `ProbabilityTheory.IsDistortionFun` satisfies `q 1 = 1`. -/
theorem map_one_of_isDistortionFun {q : ℝ → ℝ} (hq : IsDistortionFun q) : q 1 = 1 := hq.map_one

/-- Bridge from `ProbabilityTheory.IsDistortionFun` to the unbundled distortion assumptions. -/
theorem monotoneOn_zero_one_of_isDistortionFun {q : ℝ → ℝ} (hq : IsDistortionFun q) :
    MonotoneOn q (Set.Icc 0 1) ∧ q 0 = 0 ∧ q 1 = 1 :=
  ⟨hq.monotoneOn, hq.map_zero, hq.map_one⟩

end CoreQGini

/-! ### Private measure-pushforward and measurability helpers -/

section PrivateHelpers

private lemma monotoneOn_Icc_nonneg {q : ℝ → ℝ} (hq_mono : MonotoneOn q (Set.Icc 0 1))
    (hq_zero : q 0 = 0) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ q u :=
  hq_zero ▸ hq_mono ⟨le_rfl, zero_le_one⟩ hu hu.1

private lemma measurable_distortion_kernel {q₁ q₂ : ℝ → ℝ}
    (hq₁_mono : MonotoneOn q₁ (Set.Icc 0 1)) (hq₂_mono : MonotoneOn q₂ (Set.Icc 0 1)) :
    Measurable ((Set.Ioo (0 : ℝ) 1).indicator fun u ↦ q₁ u * q₂ (1 - u)) := by
  let h₁ : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator q₁
  let h₂ : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator fun u ↦ q₂ (1 - u)
  have hc : ∀ u, u < 0 ∨ 1 < u → u ∉ Set.Ioo (0 : ℝ) 1 := fun _ hu h ↦
    hu.elim (fun h0 ↦ h0.asymm h.1) (fun h1 ↦ h1.asymm h.2)
  have hm₁ : Measurable h₁ := MonotoneOn.measurable_of_eq_const (a := 0) (b := 1)
    (c := 0) (fun u hu v hv huv ↦ by
      simpa [h₁, hu, hv] using hq₁_mono (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) huv)
    (fun u hu ↦ Set.indicator_of_notMem (hc u hu) _)
  have hm₂ : Measurable h₂ := by
    rw [show h₂ = fun u ↦ -(-h₂ u) from funext fun u ↦ (neg_neg _).symm]
    exact (MonotoneOn.measurable_of_eq_const (a := 0) (b := 1) (c := 0)
      (fun u hu v hv huv ↦ by
        simpa [h₂, hu, hv] using hq₂_mono ⟨sub_nonneg.mpr hv.2.le, sub_le_self 1 hv.1.le⟩
          ⟨sub_nonneg.mpr hu.2.le, sub_le_self 1 hu.1.le⟩ (sub_le_sub_left huv 1))
      (fun u hu ↦ by simp [h₂, hc u hu])).neg
  rw [show ((Set.Ioo (0 : ℝ) 1).indicator fun u ↦ q₁ u * q₂ (1 - u)) = fun u ↦ h₁ u * h₂ u from
    funext fun u ↦ by by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1 <;> simp [h₁, h₂, hu]]
  exact hm₁.mul hm₂

private lemma cdf_map_add_right_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ x : ℝ) :
    cdf (μ.map (· + δ)) x = cdf μ (x - δ) := by
  have hm : Measurable (· + δ) := measurable_id.add_const δ
  have : IsProbabilityMeasure (μ.map (· + δ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply hm measurableSet_Iic,
    show (· + δ) ⁻¹' Set.Iic x = Set.Iic (x - δ) by ext y; simp [le_sub_iff_add_le]]

private lemma cdf_map_const_mul_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ} (hγ : 0 < γ)
    (x : ℝ) : cdf (μ.map (γ * ·)) x = cdf μ (x / γ) := by
  have hm : Measurable (γ * ·) := measurable_const.mul measurable_id
  have : IsProbabilityMeasure (μ.map (γ * ·)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply hm measurableSet_Iic,
    show (γ * ·) ⁻¹' Set.Iic x = Set.Iic (x / γ) by ext y; simp [le_div_iff₀ hγ, mul_comm y γ]]

private lemma tendsto_quantile_nhdsGT_upperQuantile (μ : Measure ℝ) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) : Tendsto μ.quantile (𝓝[>] p) (𝓝 (μ.upperQuantile p)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hp1] with r hr
    exact ha.trans_le (Measure.upperQuantile_le_quantile μ hp hr.1 hr.2)
  · filter_upwards [Ioo_mem_nhdsGT hp1,
      (Measure.continuousWithinAt_Ioi_upperQuantile μ hp).eventually (eventually_lt_nhds hb)]
      with r hr hrb
    exact (Measure.quantile_le_upperQuantile μ (hp.trans hr.1) hr.2).trans_lt hrb

private lemma upperQuantile_sub_le_of_dispersiveLe {μ ν : Measure ℝ} (hdisp : DispersiveLe μ ν)
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    μ.quantile q - μ.upperQuantile p ≤ ν.quantile q - ν.upperQuantile p := by
  refine le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub (tendsto_quantile_nhdsGT_upperQuantile μ hp (hpq.trans hq)))
    (tendsto_const_nhds.sub (tendsto_quantile_nhdsGT_upperQuantile ν hp (hpq.trans hq))) ?_
  filter_upwards [Ioo_mem_nhdsGT hpq] with r hr
  exact dispersiveLe_iff.mp hdisp (hp.trans hr.1) hr.2 hq

private lemma open_component_eq_Ioo {S : Set ℝ} {δ : ℝ} (hS_open : IsOpen S)
    (hS_ne : S.Nonempty) (hS_ord : S.OrdConnected) (hS_sub : S ⊆ Set.Icc δ (1 - δ)) :
    δ ≤ sInf S ∧ sInf S < sSup S ∧ sSup S ≤ 1 - δ ∧ S = Set.Ioo (sInf S) (sSup S) := by
  have hS_eq : S = Set.Ioo (sInf S) (sSup S) := by
    ext s; refine ⟨fun hs ↦ ?_, fun ⟨has, hsb⟩ ↦ ?_⟩
    · obtain ⟨ε, _, hball⟩ := Metric.isOpen_iff.mp hS_open s hs
      have hb : ∀ d, |d| < ε → s + d ∈ S := fun d hd ↦
        hball (by simpa [Metric.mem_ball, Real.dist_eq] using hd)
      exact ⟨(csInf_le ⟨δ, fun _ h ↦ (hS_sub h).1⟩
          (hb (-ε / 2) (by rw [abs_of_neg (by linarith)]; linarith))).trans_lt (by linarith),
        (by linarith : s < s + ε / 2).trans_le (le_csSup ⟨1 - δ, fun _ h ↦ (hS_sub h).2⟩
          (hb (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)))⟩
    · obtain ⟨u, huS, hus⟩ := exists_lt_of_csInf_lt hS_ne has
      obtain ⟨v, hvS, hsv⟩ := exists_lt_of_lt_csSup hS_ne hsb
      exact hS_ord.out huS hvS ⟨hus.le, hsv.le⟩
  have ⟨u, hu⟩ := hS_ne
  have hu' : u ∈ Set.Ioo (sInf S) (sSup S) := hS_eq ▸ hu
  exact ⟨le_csInf hS_ne fun _ hx ↦ (hS_sub hx).1, hu'.1.trans hu'.2,
    csSup_le hS_ne fun _ hx ↦ (hS_sub hx).2, hS_eq⟩

private lemma measure_le_of_Ioo_le_of_outerRegular {τ₁ τ₂ : Measure ℝ}
    (hnull : τ₁ (Set.Ioo (0 : ℝ) 1)ᶜ = 0)
    (hfin : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → τ₂ (Set.Ioo δ (1 - δ)) < ⊤)
    (hIoo : ∀ ⦃p q : ℝ⦄, 0 < p → p < q → q < 1 → τ₁ (Set.Ioo p q) ≤ τ₂ (Set.Ioo p q)) :
    τ₁ ≤ τ₂ := by
  have hopen : ∀ (δ : ℝ) (_ : 0 < δ) (_ : δ < 1 / 2) (U : Set ℝ),
      IsOpen U → U ⊆ Set.Ioo δ (1 - δ) → τ₁ U ≤ τ₂ U := fun δ hδ0 _ U hU_open hU_sub ↦ by
    let 𝒜 : Set (Set ℝ) := {S : Set ℝ | ∃ u ∈ U, S = connectedComponentIn U u}
    have h𝒜_count : 𝒜.Countable := (Set.countable_range fun q : {q : ℚ // (q : ℝ) ∈ U} ↦
      connectedComponentIn U q.1).mono fun S ⟨u, hu, hSu⟩ ↦ by
      obtain ⟨ε, _, hball⟩ := Metric.isOpen_iff.mp hU_open.connectedComponentIn u
        (mem_connectedComponentIn hu)
      obtain ⟨q, hq1, _⟩ := exists_rat_btwn (by linarith : u < u + ε)
      have hq : (q : ℝ) ∈ connectedComponentIn U u :=
        hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]; linarith)
      exact ⟨⟨q, connectedComponentIn_subset U u hq⟩,
        (connectedComponentIn_eq hq).symm.trans hSu.symm⟩
    have h𝒜_disj : 𝒜.PairwiseDisjoint id := by
      rintro S₁ ⟨u₁, _, rfl⟩ S₂ ⟨u₂, _, rfl⟩ hne
      rw [Function.onFun, id_eq, disjoint_iff_inter_eq_empty]
      by_contra hne_int
      obtain ⟨z, hz1, hz2⟩ := Set.nonempty_iff_ne_empty.mpr hne_int
      exact hne ((connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm)
    have h𝒜_union : U = ⋃ S ∈ 𝒜, S := by
      ext u; refine ⟨fun hu ↦ mem_biUnion ⟨u, hu, rfl⟩ (mem_connectedComponentIn hu), fun hu ↦ ?_⟩
      rcases mem_iUnion₂.mp hu with ⟨_, ⟨v, _, rfl⟩, huv⟩
      exact connectedComponentIn_subset U v huv
    have hsum : ∀ η : Measure ℝ, η U = ∑' S : 𝒜, η S.1 := fun η ↦ by
      conv_lhs => rw [h𝒜_union]
      exact measure_biUnion h𝒜_count h𝒜_disj fun _ ⟨_, _, hS⟩ ↦
        hS ▸ hU_open.connectedComponentIn.measurableSet
    rw [hsum τ₁, hsum τ₂]
    refine tsum_le_tsum fun S ↦ ?_
    rcases S.2 with ⟨u, hu, hSu⟩
    obtain ⟨ha, hab, hb, hIoo_S⟩ := open_component_eq_Ioo (hSu ▸ hU_open.connectedComponentIn)
      ⟨u, hSu ▸ mem_connectedComponentIn hu⟩
      (isPreconnected_iff_ordConnected.mp (hSu ▸ isPreconnected_connectedComponentIn))
      fun v hv ↦ Set.Ioo_subset_Icc_self (hU_sub (connectedComponentIn_subset U u (hSu ▸ hv)))
    rw [hIoo_S]; exact hIoo (hδ0.trans_le ha) hab (hb.trans_lt (by linarith))
  have hmeas_delta : ∀ (δ : ℝ) (_ : 0 < δ) (_ : δ < 1 / 2) (F : Set ℝ),
      F ⊆ Set.Ioo δ (1 - δ) → τ₁ F ≤ τ₂ F := fun δ hδ0 hδ1 F hF_sub ↦ by
    let m₂ : Measure ℝ := τ₂.restrict (Set.Ioo δ (1 - δ))
    have : IsFiniteMeasure m₂ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin δ hδ0 hδ1⟩
    rw [← (by rw [Measure.restrict_apply' measurableSet_Ioo, Set.inter_eq_left.mpr hF_sub] :
      m₂ F = τ₂ F), Set.measure_eq_iInf_isOpen F m₂]
    refine le_iInf fun U ↦ le_iInf fun hFU ↦ le_iInf fun hU_open ↦ ?_
    rw [Measure.restrict_apply' measurableSet_Ioo]
    exact (measure_mono (Set.subset_inter hFU hF_sub)).trans
      (hopen δ hδ0 hδ1 _ (hU_open.inter isOpen_Ioo) Set.inter_subset_right)
  refine Measure.le_iff.mpr fun E _ ↦ ?_
  have hE_split : τ₁ E = τ₁ (E ∩ Set.Ioo (0 : ℝ) 1) := by
    rw [← measure_inter_add_sdiff E measurableSet_Ioo,
      measure_mono_null (fun _ (h : _ ∈ E \ Set.Ioo (0 : ℝ) 1) ↦ h.2) hnull, add_zero]
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hUnion : (⋃ n : ℕ, Set.Ioo (δ n) (1 - δ n)) = Set.Ioo (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ioo]
    refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨(hδ_pos n).trans h1, h2.trans (sub_lt_self 1 (hδ_pos n))⟩,
      fun ⟨hx0, hx1⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hx0 (sub_pos.mpr hx1))
    have hdn : δ n < min x (1 - x) := (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_lt hn
    exact ⟨n, hdn.trans_le (min_le_left _ _), by linarith [hdn.trans_le (min_le_right x (1 - x))]⟩
  let F : ℕ → Set ℝ := fun n ↦ E ∩ Set.Ioo (δ n) (1 - δ n)
  have hF_mono : Monotone F := fun m n hmn x hx ↦
    have hδ_anti : δ n ≤ δ m := div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
    ⟨hx.1, hδ_anti.trans_lt hx.2.1, hx.2.2.trans_le (sub_le_sub_left hδ_anti 1)⟩
  have hFU : ⋃ n : ℕ, F n = E ∩ Set.Ioo (0 : ℝ) 1 := by rw [← Set.inter_iUnion, hUnion]
  rw [hE_split, ← hFU, hF_mono.measure_iUnion]
  refine (iSup_mono fun n ↦ hmeas_delta (δ n) (hδ_pos n) ?_ (F n) Set.inter_subset_right).trans
    (hF_mono.measure_iUnion.symm.trans_le (by rw [hFU]; exact measure_mono Set.inter_subset_left))
  dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

private lemma map_cdf_restrict_supportInterval_null_compl (m₀ η : Measure ℝ) :
    ((m₀.restrict (supportInterval η)).map (cdf η)) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [Measure.map_apply (monotone_cdf η).measurable measurableSet_Ioo.compl,
    Measure.restrict_apply' (measurableSet_supportInterval η),
    show (cdf η) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ ∩ supportInterval η = ∅ from
      Set.eq_empty_of_forall_notMem fun x hx ↦ hx.1 (cdf_mem_Ioo_of_mem_supportInterval hx.2),
    measure_empty]

private lemma map_cdf_restrict_supportInterval_Ioo (m₀ η : Measure ℝ) {p q : ℝ}
    (hp : 0 < p) (hq : q < 1) :
    ((m₀.restrict (supportInterval η)).map (cdf η)) (Set.Ioo p q) =
      m₀ ((cdf η) ⁻¹' Set.Ioo p q) := by
  have hsub : (cdf η) ⁻¹' Set.Ioo p q ⊆ supportInterval η := fun _ hx ↦
    mem_supportInterval_iff.mpr
      ⟨hp.trans hx.1, survivalFun_pos_iff_cdf_lt_one.mpr (hx.2.trans hq)⟩
  rw [Measure.map_apply (monotone_cdf η).measurable measurableSet_Ioo,
    Measure.restrict_apply' (measurableSet_supportInterval η), Set.inter_eq_left.mpr hsub]

private lemma preimage_cdf_Ioo_between (η : Measure ℝ) {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hq : q < 1) :
    Set.Ioo (η.upperQuantile p) (η.quantile q) ⊆ (cdf η) ⁻¹' Set.Ioo p q ∧
      (cdf η) ⁻¹' Set.Ioo p q ⊆ Set.Icc (η.upperQuantile p) (η.quantile q) :=
  ⟨fun _ ht ↦ ⟨Measure.lt_cdf_of_upperQuantile_lt η (hpq.trans hq) ht.1,
      (Measure.lt_quantile_iff η (hp.trans hpq) hq).mp ht.2⟩,
    fun _ ht ↦ ⟨Measure.upperQuantile_le_of_lt_cdf η hp ht.1,
      ((Measure.lt_quantile_iff η (hp.trans hpq) hq).mpr ht.2).le⟩⟩

private lemma measure_supportInterval_compl_eq_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : ν (supportInterval ν)ᶜ = 0 := by
  have hsingle : ∀ c : EReal, ∀ᵐ (x : ℝ) ∂ν, (x : EReal) ≠ c := fun c ↦ by
    rw [ae_iff]; simp only [ne_eq, not_not]
    rcases eq_or_ne c ⊥ with rfl | hbot
    · rw [show {x : ℝ | (x : EReal) = ⊥} = ∅ from
        Set.eq_empty_of_forall_notMem fun x hx ↦ EReal.coe_ne_bot x hx, measure_empty]
    rcases eq_or_ne c ⊤ with rfl | htop
    · rw [show {x : ℝ | (x : EReal) = ⊤} = ∅ from
        Set.eq_empty_of_forall_notMem fun x hx ↦ EReal.coe_ne_top x hx, measure_empty]
    rw [show {x : ℝ | (x : EReal) = c} = {c.toReal} from Set.ext fun x ↦
      ⟨fun (h : (x : EReal) = c) ↦ by rw [Set.mem_singleton_iff, ← h, EReal.toReal_coe],
       fun (h : x = c.toReal) ↦ by rw [Set.mem_ofPred_eq, h, EReal.coe_toReal htop hbot]⟩,
      measure_singleton]
  change ν {x : ℝ | ¬ x ∈ supportInterval ν} = 0; rw [← ae_iff]
  filter_upwards [ae_lowerSupport_le_and_le_upperSupport ν,
    hsingle (lowerSupport ν), hsingle (upperSupport ν)] with x ⟨hlx, hxu⟩ hnl hnu
  refine mem_supportInterval_iff.mpr ⟨(cdf_nonneg ν x).lt_of_ne' fun hc0 ↦ hnl ?_,
    (survivalFun_nonneg ν x).lt_of_ne' fun hs0 ↦ hnu ?_⟩
  · exact le_antisymm (lowerSupport_def ν ▸ le_iInf fun y ↦ EReal.coe_le_coe_iff.mpr
      (le_of_not_gt fun hxy ↦ ((monotone_cdf ν hxy.le).trans_eq hc0).not_gt y.2)) hlx
  · exact le_antisymm hxu (upperSupport_def ν ▸ iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr
      (le_of_not_gt fun hyx ↦ ((antitone_survivalFun ν hyx.le).trans_eq hs0).not_gt y.2))

private lemma restrict_inter_supportInterval_eq (η ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    ν.restrict (supportInterval η ∩ supportInterval ν) = ν.restrict (supportInterval η) := by
  refine Measure.restrict_congr_set ?_
  filter_upwards [ae_iff.mpr (measure_supportInterval_compl_eq_zero ν)] with x hx
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩

private lemma distortion_domain_and_le_of_map_le {m₀ μ ν : Measure ℝ}
    (hτ : (m₀.restrict (supportInterval μ)).map (cdf μ) ≤
      (m₀.restrict (supportInterval ν)).map (cdf ν))
    {q₁ q₂ : ℝ → ℝ} (hq₁_mono : MonotoneOn q₁ (Set.Icc 0 1)) (hq₁_zero : q₁ 0 = 0)
    (hq₂_mono : MonotoneOn q₂ (Set.Icc 0 1)) (hq₂_zero : q₂ 0 = 0)
    (hdom : IntegrableOn (fun x ↦ distortedCdf ν q₁ x * distortedSurvivalFun ν q₂ x)
      (supportInterval ν) m₀) :
    IntegrableOn (fun x ↦ distortedCdf μ q₁ x * distortedSurvivalFun μ q₂ x)
      (supportInterval μ) m₀ ∧
      (∫ x in supportInterval μ, distortedCdf μ q₁ x * distortedSurvivalFun μ q₂ x ∂m₀) ≤
        ∫ x in supportInterval ν, distortedCdf ν q₁ x * distortedSurvivalFun ν q₂ x ∂m₀ := by
  let h : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator fun u ↦ q₁ u * q₂ (1 - u)
  have hh_meas : Measurable h := measurable_distortion_kernel hq₁_mono hq₂_mono
  have hmeas_g : ∀ η : Measure ℝ,
      AEStronglyMeasurable (fun x ↦ distortedCdf η q₁ x * distortedSurvivalFun η q₂ x)
        (m₀.restrict (supportInterval η)) := fun η ↦
    ((hh_meas.comp (monotone_cdf η).measurable).aestronglyMeasurable.restrict).congr (by
      filter_upwards [ae_restrict_mem (measurableSet_supportInterval η)] with x hx
      simp [h, cdf_mem_Ioo_of_mem_supportInterval hx, survivalFun_def])
  have hnn_g : ∀ η : Measure ℝ,
      0 ≤ᵐ[m₀.restrict (supportInterval η)]
        fun x ↦ distortedCdf η q₁ x * distortedSurvivalFun η q₂ x := fun η ↦ .of_forall fun x ↦
    mul_nonneg (monotoneOn_Icc_nonneg hq₁_mono hq₁_zero ⟨cdf_nonneg η x, cdf_le_one η x⟩)
      (monotoneOn_Icc_nonneg hq₂_mono hq₂_zero ⟨survivalFun_nonneg η x, survivalFun_le_one η x⟩)
  have hmap_eq : ∀ η : Measure ℝ, ∫⁻ x in supportInterval η,
        ENNReal.ofReal (distortedCdf η q₁ x * distortedSurvivalFun η q₂ x) ∂m₀ =
      ∫⁻ u, ENNReal.ofReal (h u) ∂((m₀.restrict (supportInterval η)).map (cdf η)) := fun η ↦ by
    rw [lintegral_map (f := fun u ↦ ENNReal.ofReal (h u))
      (ENNReal.measurable_ofReal.comp hh_meas) (monotone_cdf η).measurable]
    exact setLIntegral_congr_fun (measurableSet_supportInterval η) fun x hx ↦ by
      simp [h, cdf_mem_Ioo_of_mem_supportInterval hx, survivalFun_def]
  have hlint_le : (∫⁻ x in supportInterval μ,
        ENNReal.ofReal (distortedCdf μ q₁ x * distortedSurvivalFun μ q₂ x) ∂m₀) ≤
      ∫⁻ x in supportInterval ν,
        ENNReal.ofReal (distortedCdf ν q₁ x * distortedSurvivalFun ν q₂ x) ∂m₀ := by
    rw [hmap_eq μ, hmap_eq ν]; exact lintegral_mono' hτ le_rfl
  have hν_ne_top := (lintegral_ofReal_ne_top_iff_integrable (hmeas_g ν) (hnn_g ν)).mpr hdom
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable (hmeas_g μ) (hnn_g μ)).mp
    (hlint_le.trans_lt hν_ne_top.lt_top).ne, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (hnn_g μ) (hmeas_g μ),
    integral_eq_lintegral_of_nonneg_ae (hnn_g ν) (hmeas_g ν)]
  exact ENNReal.toReal_mono hν_ne_top hlint_le

end PrivateHelpers

/-! ### Theorem 5.1: variability properties, dispersive ordering, and degeneracy -/

section Theorem5_1

private lemma indicator_qGini_map (μ : Measure ℝ) (f g : ℝ → ℝ)
    (hcdf : ∀ x, cdf (μ.map f) x = cdf μ (g x)) (q₁ q₂ : ℝ → ℝ) (x : ℝ) :
    (supportInterval (μ.map f)).indicator
        (fun y ↦ distortedCdf (μ.map f) q₁ y * distortedSurvivalFun (μ.map f) q₂ y) x =
      (supportInterval μ).indicator
        (fun t ↦ distortedCdf μ q₁ t * distortedSurvivalFun μ q₂ t) (g x) := by
  have hmem : x ∈ supportInterval (μ.map f) ↔ g x ∈ supportInterval μ := by
    simp [mem_supportInterval_iff, survivalFun_def, hcdf]
  by_cases hx : x ∈ supportInterval (μ.map f)
  · simp [hx, hmem.mp hx, survivalFun_def, hcdf]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx)]

/-- Domain invariance of `qGiniDomain` under translation $X + \delta$ (Theorem 5.1(1)). -/
theorem qGiniDomain_map_add_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ : ℝ)
    (q₁ q₂ : ℝ → ℝ) : qGiniDomain (μ.map (· + δ)) q₁ q₂ ↔ qGiniDomain μ q₁ q₂ := by
  rw [qGiniDomain_iff, qGiniDomain_iff,
    ← integrable_indicator_iff (measurableSet_supportInterval _),
    ← integrable_indicator_iff (measurableSet_supportInterval _),
    funext (indicator_qGini_map μ (· + δ) (· - δ) (cdf_map_add_right_eq μ δ) q₁ q₂)]
  exact ⟨fun h ↦ by simpa using h.comp_add_right δ,
    fun h ↦ by simpa [sub_eq_add_neg] using h.comp_add_right (-δ)⟩

/-- Theorem 5.1(1): translation invariance
$\hat{G}_{X+\delta}(\mathbf{q}) = \hat{G}_X(\mathbf{q})$. -/
theorem qGini_map_add_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ : ℝ) (q₁ q₂ : ℝ → ℝ) :
    qGini (μ.map (· + δ)) q₁ q₂ = qGini μ q₁ q₂ := by
  rw [qGini_def, qGini_def, ← integral_indicator (measurableSet_supportInterval _),
    ← integral_indicator (measurableSet_supportInterval _), ← integral_add_right_eq_self _ δ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  rw [indicator_qGini_map μ (· + δ) (· - δ) (cdf_map_add_right_eq μ δ) q₁ q₂,
    add_sub_cancel_right]

/-- Domain invariance of `qGiniDomain` under positive scaling $\gamma X$ (Theorem 5.1(2)). -/
theorem qGiniDomain_map_const_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ} (hγ : 0 < γ)
    (q₁ q₂ : ℝ → ℝ) : qGiniDomain (μ.map (γ * ·)) q₁ q₂ ↔ qGiniDomain μ q₁ q₂ := by
  rw [qGiniDomain_iff, qGiniDomain_iff,
    ← integrable_indicator_iff (measurableSet_supportInterval _),
    ← integrable_indicator_iff (measurableSet_supportInterval _),
    funext (indicator_qGini_map μ (γ * ·) (fun x ↦ γ⁻¹ * x)
      (fun x ↦ by rw [cdf_map_const_mul_eq μ hγ, div_eq_inv_mul]) q₁ q₂)]
  exact integrable_comp_mul_left_iff _ (inv_ne_zero hγ.ne')

/-- Theorem 5.1(2): positive homogeneity
$\hat{G}_{\gamma X}(\mathbf{q}) = \gamma\,\hat{G}_X(\mathbf{q})$ ($\gamma > 0$). -/
theorem qGini_map_const_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ} (hγ : 0 < γ)
    (q₁ q₂ : ℝ → ℝ) : qGini (μ.map (γ * ·)) q₁ q₂ = γ * qGini μ q₁ q₂ := by
  rw [qGini_def, qGini_def, ← integral_indicator (measurableSet_supportInterval _),
    ← integral_indicator (measurableSet_supportInterval _),
    funext (indicator_qGini_map μ (γ * ·) (· / γ) (cdf_map_const_mul_eq μ hγ) q₁ q₂),
    Measure.integral_comp_div _ γ, smul_eq_mul, abs_of_pos hγ]

/-- Theorem 5.1(3): Dirac vanishing $\hat{G}_X(\mathbf{q}) = 0$. -/
@[simp]
theorem qGini_dirac (c : ℝ) (q₁ q₂ : ℝ → ℝ) : qGini (Measure.dirac c) q₁ q₂ = 0 := by
  rw [qGini_def, supportInterval_dirac, setIntegral_empty]

/-- Theorem 5.1(4): nonnegativity $\hat{G}_X(\mathbf{q}) \ge 0$. -/
theorem qGini_nonneg (μ : Measure ℝ) {q₁ q₂ : ℝ → ℝ}
    (hq₁_mono : MonotoneOn q₁ (Set.Icc 0 1)) (hq₁_zero : q₁ 0 = 0)
    (hq₂_mono : MonotoneOn q₂ (Set.Icc 0 1)) (hq₂_zero : q₂ 0 = 0) : 0 ≤ qGini μ q₁ q₂ :=
  qGini_def μ q₁ q₂ ▸ setIntegral_nonneg (measurableSet_supportInterval μ) fun x _ ↦ mul_nonneg
    (monotoneOn_Icc_nonneg hq₁_mono hq₁_zero ⟨cdf_nonneg μ x, cdf_le_one μ x⟩)
    (monotoneOn_Icc_nonneg hq₂_mono hq₂_zero ⟨survivalFun_nonneg μ x, survivalFun_le_one μ x⟩)

private lemma pushforward_cdf_volume_le_of_dispersiveLe {μ ν : Measure ℝ}
    (hdisp : DispersiveLe μ ν) :
    (volume.restrict (supportInterval μ)).map (cdf μ) ≤
      (volume.restrict (supportInterval ν)).map (cdf ν) := by
  refine measure_le_of_Ioo_le_of_outerRegular
    (map_cdf_restrict_supportInterval_null_compl volume μ) (fun δ hδ0 hδ1 ↦ by
      rw [map_cdf_restrict_supportInterval_Ioo volume ν hδ0 (by linarith)]
      exact (measure_mono (preimage_cdf_Ioo_between ν hδ0 (by linarith) (by linarith)).2).trans_lt
        (Real.volume_Icc ▸ ENNReal.ofReal_lt_top)) fun p q hp hpq hq ↦ ?_
  have hvol : ∀ η : Measure ℝ,
      volume ((cdf η) ⁻¹' Set.Ioo p q) = ENNReal.ofReal (η.quantile q - η.upperQuantile p) :=
    fun η ↦ le_antisymm ((measure_mono (preimage_cdf_Ioo_between η hp hpq hq).2).trans_eq
      Real.volume_Icc) (Real.volume_Ioo.symm.trans_le
      (measure_mono (preimage_cdf_Ioo_between η hp hpq hq).1))
  rw [map_cdf_restrict_supportInterval_Ioo volume μ hp hq,
    map_cdf_restrict_supportInterval_Ioo volume ν hp hq, hvol μ, hvol ν]
  exact ENNReal.ofReal_le_ofReal (upperQuantile_sub_le_of_dispersiveLe hdisp hp hpq hq)

/-- Domain inheritance for Theorem 5.1(5): `qGiniDomain ν q₁ q₂` implies `qGiniDomain μ q₁ q₂`
under `DispersiveLe μ ν`. -/
theorem qGiniDomain_of_dispersiveLe {μ ν : Measure ℝ} {q₁ q₂ : ℝ → ℝ}
    (hq₁_mono : MonotoneOn q₁ (Set.Icc 0 1)) (hq₁_zero : q₁ 0 = 0) (_hq₁_one : q₁ 1 = 1)
    (hq₂_mono : MonotoneOn q₂ (Set.Icc 0 1)) (hq₂_zero : q₂ 0 = 0) (_hq₂_one : q₂ 1 = 1)
    (hdisp : DispersiveLe μ ν) (hdom : qGiniDomain ν q₁ q₂) : qGiniDomain μ q₁ q₂ :=
  (distortion_domain_and_le_of_map_le (pushforward_cdf_volume_le_of_dispersiveLe hdisp)
    hq₁_mono hq₁_zero hq₂_mono hq₂_zero hdom).1

/-- Theorem 5.1(5): dispersive-order monotonicity
$X \le_d Y \implies \hat{G}_X(\mathbf{q}) \le \hat{G}_Y(\mathbf{q})$ for general laws and
possibly discontinuous monotone distortions. -/
theorem qGini_le_of_dispersiveLe {μ ν : Measure ℝ} {q₁ q₂ : ℝ → ℝ}
    (hq₁_mono : MonotoneOn q₁ (Set.Icc 0 1)) (hq₁_zero : q₁ 0 = 0) (_hq₁_one : q₁ 1 = 1)
    (hq₂_mono : MonotoneOn q₂ (Set.Icc 0 1)) (hq₂_zero : q₂ 0 = 0) (_hq₂_one : q₂ 1 = 1)
    (hdisp : DispersiveLe μ ν) (hdom : qGiniDomain ν q₁ q₂) :
    qGini μ q₁ q₂ ≤ qGini ν q₁ q₂ :=
  (distortion_domain_and_le_of_map_le (pushforward_cdf_volume_le_of_dispersiveLe hdisp)
    hq₁_mono hq₁_zero hq₂_mono hq₂_zero hdom).2

/-- Bundled `ProbabilityTheory.IsDistortionFun` version of Theorem 5.1(5). -/
theorem qGini_le_of_dispersiveLe_of_isDistortionFun {μ ν : Measure ℝ} {q₁ q₂ : ℝ → ℝ}
    (hq₁ : IsDistortionFun q₁) (hq₂ : IsDistortionFun q₂) (hdisp : DispersiveLe μ ν)
    (hdom : qGiniDomain ν q₁ q₂) : qGini μ q₁ q₂ ≤ qGini ν q₁ q₂ :=
  qGini_le_of_dispersiveLe hq₁.monotoneOn hq₁.map_zero hq₁.map_one hq₂.monotoneOn
    hq₂.map_zero hq₂.map_one hdisp hdom

/-- Quantile-density integral representation for `qGini` (Theorem 5.1 proof). -/
theorem qGini_eq_integral_quantile_inv_pdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_meas : Measurable f)
    (hf_pos : ∀ x ∈ supportInterval μ, 0 < f x) {q₁ q₂ : ℝ → ℝ}
    (hq₁_mono : MonotoneOn q₁ (Set.Icc 0 1)) (hq₂_mono : MonotoneOn q₂ (Set.Icc 0 1)) :
    qGini μ q₁ q₂ = ∫ u in Set.Ioo (0 : ℝ) 1, q₁ u * q₂ (1 - u) * (f (μ.quantile u))⁻¹ := by
  have : NullSingletonClass μ := hμ ▸ nullSingletonClass_withDensity _
  let h : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator fun u ↦ q₁ u * q₂ (1 - u)
  let g : ℝ → ℝ := (supportInterval μ).indicator fun x ↦ h (cdf μ x) * (f x)⁻¹
  have hg_aem : AEStronglyMeasurable g μ := by
    have h2 : AEStronglyMeasurable ((supportInterval μ).indicator fun x ↦ (f x)⁻¹) μ :=
      (aestronglyMeasurable_indicator_iff (measurableSet_supportInterval μ)).mpr
        hf_meas.inv.aestronglyMeasurable
    refine ((((measurable_distortion_kernel hq₁_mono hq₂_mono).comp
      (monotone_cdf μ).measurable).aemeasurable.aestronglyMeasurable).mul h2).congr
        (.of_forall fun x ↦ by
          dsimp [g, h]
          by_cases hx : x ∈ supportInterval μ
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero])
  have hcongr : EqOn (fun u ↦ q₁ u * q₂ (1 - u) * (f (μ.quantile u))⁻¹) (fun u ↦ g (μ.quantile u))
      (Set.Ioo (0 : ℝ) 1) := fun u hu ↦ by
    have hq := Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2
    simp [g, h, mem_supportInterval_iff.mpr ⟨hu.1.trans_eq hq.symm,
      survivalFun_pos_iff_cdf_lt_one.mpr (hq.symm ▸ hu.2)⟩, hq, hu]
  have hmp := Measure.measurePreserving_quantile μ
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hg_aem), hmp.map_eq,
    integral_indicator (measurableSet_supportInterval μ),
    congrArg (fun ν ↦ ∫ x in supportInterval μ, h (cdf μ x) * (f x)⁻¹ ∂ν) hμ,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (f := fun x ↦ ENNReal.ofReal (f x))
      (ENNReal.measurable_ofReal.comp_aemeasurable hf_meas.aemeasurable)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ (measurableSet_supportInterval μ), qGini_def]
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (hf_pos x hx).le, smul_eq_mul, mul_comm (f x), mul_assoc,
    inv_mul_cancel₀ (hf_pos x hx).ne', mul_one]
  simp [h, cdf_mem_Ioo_of_mem_supportInterval hx, survivalFun_def]

/-- Strict positivity of `qGini` for nondegenerate laws and positive interior distortions. -/
theorem qGini_pos_of_nondegenerate {μ : Measure ℝ} {q₁ q₂ : ℝ → ℝ}
    (hne : (supportInterval μ).Nonempty) (hdom : qGiniDomain μ q₁ q₂)
    (hq₁_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < q₁ u)
    (hq₂_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < q₂ u) : 0 < qGini μ q₁ q₂ := by
  rcases hne with ⟨x₀, hx₀⟩
  have hx₀' := mem_supportInterval_iff.mp hx₀
  obtain ⟨u, hu, hIcc⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    ((rightContinuous_survivalFun μ x₀) (Ioi_mem_nhds hx₀'.2))
  have hpos_on : ∀ x ∈ supportInterval μ,
      0 < distortedCdf μ q₁ x * distortedSurvivalFun μ q₂ x := fun x hx ↦
    mul_pos (hq₁_pos _ (cdf_mem_Ioo_of_mem_supportInterval hx))
      (hq₂_pos _ (survivalFun_mem_Ioo_of_mem_supportInterval hx))
  have hmeas : 0 < volume (Function.support
      (fun x ↦ distortedCdf μ q₁ x * distortedSurvivalFun μ q₂ x) ∩ supportInterval μ) := by
    rw [Set.inter_eq_right.mpr fun x hx ↦ (hpos_on x hx).ne']
    exact (by simp [hu] : (0 : ℝ≥0∞) < volume (Set.Ioo x₀ u)).trans_le (measure_mono fun x hx ↦
      mem_supportInterval_iff.mpr
        ⟨lt_of_lt_of_le hx₀'.1 (monotone_cdf μ hx.1.le), hIcc ⟨hx.1.le, hx.2.le⟩⟩)
  rw [qGini_def]; rw [qGiniDomain_iff] at hdom
  exact (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem
    (measurableSet_supportInterval μ) fun x hx ↦ (hpos_on x hx).le) hdom).mpr hmeas

/-- Degeneracy remark following Theorem 5.1 (strictly positive interior distortions). -/
theorem exists_dirac_of_qGini_eq_zero_of_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q₁ q₂ : ℝ → ℝ} (hdom : qGiniDomain μ q₁ q₂)
    (hq_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < q₁ u ∧ 0 < q₂ u) (hzero : qGini μ q₁ q₂ = 0) :
    ∃ a : ℝ, μ = Measure.dirac a := by
  refine (supportInterval_eq_empty_iff_exists_dirac μ).mp ?_
  by_contra hne
  linarith [qGini_pos_of_nondegenerate (Set.nonempty_iff_ne_empty.mpr hne) hdom
    (fun u hu ↦ (hq_pos u hu).1) (fun u hu ↦ (hq_pos u hu).2)]

/-- Degeneracy remark following Theorem 5.1 ($q_i(0^+) > 0$ implies `μ` is Dirac). -/
theorem exists_dirac_of_qGini_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {q₁ q₂ : ℝ → ℝ}
    (hdom : qGiniDomain μ q₁ q₂)
    (hq_pos : ∃ c > 0, ∀ u ∈ Set.Ioo (0 : ℝ) 1, c ≤ q₁ u ∧ c ≤ q₂ u)
    (hzero : qGini μ q₁ q₂ = 0) : ∃ a : ℝ, μ = Measure.dirac a := by
  rcases hq_pos with ⟨c, hc, hle⟩
  exact exists_dirac_of_qGini_eq_zero_of_pos hdom
    (fun u hu ↦ ⟨hc.trans_le (hle u hu).1, hc.trans_le (hle u hu).2⟩) hzero

end Theorem5_1

/-! ### Weighted `q`-Gini, one-sided dispersive order, and Theorem 5.2 -/

section WeightedQGiniAndTheorem5_2

/-- Finiteness domain for `weightedQGini` $\hat{G}_X(\mathbf{q}, F_T)$. -/
def weightedQGiniDomain (μ ν : Measure ℝ) (q₁ q₂ : ℝ → ℝ) : Prop :=
  IntegrableOn (fun x ↦ distortedCdf μ q₁ x * distortedSurvivalFun μ q₂ x)
    (supportInterval μ ∩ supportInterval ν) ν

/-- Definitional expansion of `weightedQGiniDomain`. -/
theorem weightedQGiniDomain_def (μ ν : Measure ℝ) (q₁ q₂ : ℝ → ℝ) :
    weightedQGiniDomain μ ν q₁ q₂ ↔
      IntegrableOn (fun x ↦ distortedCdf μ q₁ x * distortedSurvivalFun μ q₂ x)
        (supportInterval μ ∩ supportInterval ν) ν := Iff.rfl

/-- Characterization of `weightedQGiniDomain`. -/
@[simp, grind =]
theorem weightedQGiniDomain_iff (μ ν : Measure ℝ) (q₁ q₂ : ℝ → ℝ) :
    weightedQGiniDomain μ ν q₁ q₂ ↔
      IntegrableOn (fun x ↦ distortedCdf μ q₁ x * distortedSurvivalFun μ q₂ x)
        (supportInterval μ ∩ supportInterval ν) ν := Iff.rfl

/-- Weighted $\mathbf{q}$-distorted Gini function $\hat{G}_X(\mathbf{q}, F_T)$
(Eq. `\eqref{extendhatGX}`). -/
noncomputable def weightedQGini (μ ν : Measure ℝ) (q₁ q₂ : ℝ → ℝ) : ℝ :=
  ∫ x in supportInterval μ ∩ supportInterval ν,
    distortedCdf μ q₁ x * distortedSurvivalFun μ q₂ x ∂ν

/-- Definitional expansion of `weightedQGini`. -/
theorem weightedQGini_def (μ ν : Measure ℝ) (q₁ q₂ : ℝ → ℝ) :
    weightedQGini μ ν q₁ q₂ =
      ∫ x in supportInterval μ ∩ supportInterval ν,
        distortedCdf μ q₁ x * distortedSurvivalFun μ q₂ x ∂ν := by rfl

/-- Weighted $\mathbf{q}$-Gini vanishes when `μ` is a Dirac point mass. -/
@[simp]
theorem weightedQGini_dirac (c : ℝ) (ν : Measure ℝ) (q₁ q₂ : ℝ → ℝ) :
    weightedQGini (Measure.dirac c) ν q₁ q₂ = 0 := by
  rw [weightedQGini_def, supportInterval_dirac, Set.empty_inter, setIntegral_empty]

/-- Weighted $\mathbf{q}$-Gini vanishes when the weighting law `ν` is a Dirac point mass. -/
@[simp]
theorem weightedQGini_dirac_right (μ : Measure ℝ) (c : ℝ) (q₁ q₂ : ℝ → ℝ) :
    weightedQGini μ (Measure.dirac c) q₁ q₂ = 0 := by
  rw [weightedQGini_def, supportInterval_dirac, Set.inter_empty, setIntegral_empty]

/-- Nonnegativity of `weightedQGini` for nonnegative distortions `q₁, q₂`. -/
theorem weightedQGini_nonneg (μ ν : Measure ℝ) {q₁ q₂ : ℝ → ℝ}
    (hq₁_mono : MonotoneOn q₁ (Set.Icc 0 1)) (hq₁_zero : q₁ 0 = 0)
    (hq₂_mono : MonotoneOn q₂ (Set.Icc 0 1)) (hq₂_zero : q₂ 0 = 0) :
    0 ≤ weightedQGini μ ν q₁ q₂ :=
  weightedQGini_def μ ν q₁ q₂ ▸ setIntegral_nonneg
    ((measurableSet_supportInterval μ).inter (measurableSet_supportInterval ν)) fun x _ ↦
      mul_nonneg (monotoneOn_Icc_nonneg hq₁_mono hq₁_zero ⟨cdf_nonneg μ x, cdf_le_one μ x⟩)
        (monotoneOn_Icc_nonneg hq₂_mono hq₂_zero ⟨survivalFun_nonneg μ x, survivalFun_le_one μ x⟩)

private lemma weightedQGini_map_equiv_aux (μ ν : Measure ℝ) (e : ℝ ≃ᵐ ℝ)
    (hcdf_μ : ∀ x, cdf (μ.map e) (e x) = cdf μ x)
    (hcdf_ν : ∀ x, cdf (ν.map e) (e x) = cdf ν x) (q₁ q₂ : ℝ → ℝ) :
    (weightedQGiniDomain (μ.map e) (ν.map e) q₁ q₂ ↔ weightedQGiniDomain μ ν q₁ q₂) ∧
      weightedQGini (μ.map e) (ν.map e) q₁ q₂ = weightedQGini μ ν q₁ q₂ := by
  have hpre : e ⁻¹' (supportInterval (μ.map e) ∩ supportInterval (ν.map e)) =
      supportInterval μ ∩ supportInterval ν := by
    ext x; simp [mem_supportInterval_iff, survivalFun_def, hcdf_μ, hcdf_ν]
  have hs := (measurableSet_supportInterval μ).inter (measurableSet_supportInterval ν)
  refine ⟨?_, ?_⟩
  · rw [weightedQGiniDomain_iff, weightedQGiniDomain_iff, integrableOn_map_equiv e, hpre]
    exact integrableOn_congr_fun (fun x _ ↦ by simp [survivalFun_def, hcdf_μ]) hs
  · rw [weightedQGini_def, weightedQGini_def, e.measurableEmbedding.setIntegral_map, hpre]
    exact setIntegral_congr_fun hs fun x _ ↦ by simp [survivalFun_def, hcdf_μ]

private lemma weightedQGini_add_aux (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (δ : ℝ) (q₁ q₂ : ℝ → ℝ) :
    (weightedQGiniDomain (μ.map (· + δ)) (ν.map (· + δ)) q₁ q₂ ↔
        weightedQGiniDomain μ ν q₁ q₂) ∧
      weightedQGini (μ.map (· + δ)) (ν.map (· + δ)) q₁ q₂ = weightedQGini μ ν q₁ q₂ := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.addRight δ).toMeasurableEquiv
  have h : ∀ η : Measure ℝ, [IsProbabilityMeasure η] → ∀ x, cdf (η.map e) (e x) = cdf η x :=
    fun η _ x ↦ by
      rw [show (⇑e : ℝ → ℝ) = (· + δ) from rfl, cdf_map_add_right_eq, add_sub_cancel_right]
  exact weightedQGini_map_equiv_aux μ ν e (h μ) (h ν) q₁ q₂

private lemma weightedQGini_mul_aux (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {γ : ℝ} (hγ : 0 < γ) (q₁ q₂ : ℝ → ℝ) :
    (weightedQGiniDomain (μ.map (γ * ·)) (ν.map (γ * ·)) q₁ q₂ ↔
        weightedQGiniDomain μ ν q₁ q₂) ∧
      weightedQGini (μ.map (γ * ·)) (ν.map (γ * ·)) q₁ q₂ = weightedQGini μ ν q₁ q₂ := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ γ hγ.ne').toMeasurableEquiv
  have h : ∀ η : Measure ℝ, [IsProbabilityMeasure η] → ∀ x, cdf (η.map e) (e x) = cdf η x :=
    fun η _ x ↦ by
      rw [show (⇑e : ℝ → ℝ) = (γ * ·) from rfl, cdf_map_const_mul_eq η hγ,
        mul_div_cancel_left₀ _ hγ.ne']
  exact weightedQGini_map_equiv_aux μ ν e (h μ) (h ν) q₁ q₂

/-- Domain invariance of `weightedQGiniDomain` under simultaneous translation of `μ` and `ν`. -/
theorem weightedQGiniDomain_map_add_right_both (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (δ : ℝ) (q₁ q₂ : ℝ → ℝ) :
    weightedQGiniDomain (μ.map (· + δ)) (ν.map (· + δ)) q₁ q₂ ↔
      weightedQGiniDomain μ ν q₁ q₂ :=
  (weightedQGini_add_aux μ ν δ q₁ q₂).1

/-- Translation invariance of `weightedQGini` when both `X` and `T` are shifted by `δ`. -/
theorem weightedQGini_map_add_right_both (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (δ : ℝ) (q₁ q₂ : ℝ → ℝ) :
    weightedQGini (μ.map (· + δ)) (ν.map (· + δ)) q₁ q₂ = weightedQGini μ ν q₁ q₂ :=
  (weightedQGini_add_aux μ ν δ q₁ q₂).2

/-- Domain invariance of `weightedQGiniDomain` under simultaneous scaling by `γ > 0`. -/
theorem weightedQGiniDomain_map_const_mul_both (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {γ : ℝ} (hγ : 0 < γ) (q₁ q₂ : ℝ → ℝ) :
    weightedQGiniDomain (μ.map (γ * ·)) (ν.map (γ * ·)) q₁ q₂ ↔
      weightedQGiniDomain μ ν q₁ q₂ :=
  (weightedQGini_mul_aux μ ν hγ q₁ q₂).1

/-- Scale invariance of `weightedQGini` when both `X` and `T` are scaled by `γ > 0`. -/
theorem weightedQGini_map_const_mul_both (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {γ : ℝ} (hγ : 0 < γ) (q₁ q₂ : ℝ → ℝ) :
    weightedQGini (μ.map (γ * ·)) (ν.map (γ * ·)) q₁ q₂ = weightedQGini μ ν q₁ q₂ :=
  (weightedQGini_mul_aux μ ν hγ q₁ q₂).2

/-- Identification of `lowerSupport μ` with the infimum of `μ.support` in `EReal`. -/
theorem lowerSupport_eq_iInf_support (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    lowerSupport μ = ⨅ x : μ.support, (x.1 : EReal) := by
  refine le_antisymm (le_iInf fun x ↦ le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_) ?_
  · obtain ⟨b, hxb, hbc⟩ := EReal.exists_between_coe_real hc
    rw [lowerSupport_def]
    exact (iInf_le (fun y : {y : ℝ // 0 < cdf μ y} ↦ (y.1 : EReal))
      ⟨b, Measure.cdf_pos_of_mem_support_of_lt μ x.2 (EReal.coe_lt_coe_iff.mp hxb)⟩).trans hbc.le
  · rw [lowerSupport_def]; refine le_iInf fun x ↦ ?_
    have hex : ∃ y ∈ μ.support, y ≤ x.1 := by
      by_contra hall; push Not at hall
      have hsub : Set.Iic x.1 ⊆ {y : ℝ | ¬ y ∈ μ.support} := fun y hy hys ↦
        (hall y hys).not_ge hy
      have hnull : μ (Set.Iic x.1) = 0 := measure_mono_null hsub (ae_iff.mp μ.support_mem_ae)
      exact x.2.ne' (by rw [cdf_eq_real, measureReal_def, hnull, ENNReal.toReal_zero])
    obtain ⟨y, hys, hyx⟩ := hex
    exact (iInf_le (fun z : μ.support ↦ (z.1 : EReal)) ⟨y, hys⟩).trans
      (EReal.coe_le_coe_iff.mpr hyx)

/-- Identification of `upperSupport μ` with the supremum of `μ.support` in `EReal`. -/
theorem upperSupport_eq_iSup_support (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    upperSupport μ = ⨆ x : μ.support, (x.1 : EReal) := by
  refine le_antisymm ?_ (iSup_le fun x ↦ le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
  · rw [upperSupport_def]; refine iSup_le fun x ↦ ?_
    have hex : ∃ y ∈ μ.support, x.1 < y := by
      by_contra hall; push Not at hall
      have hsub : Set.Ioi x.1 ⊆ {y : ℝ | ¬ y ∈ μ.support} := fun y hy hys ↦
        (hall y hys).not_gt hy
      have hnull : μ (Set.Ioi x.1) = 0 := measure_mono_null hsub (ae_iff.mp μ.support_mem_ae)
      exact x.2.ne' (by
        rw [survivalFun_eq_measureReal_Ioi, measureReal_def, hnull, ENNReal.toReal_zero])
    obtain ⟨y, hys, hxy⟩ := hex
    exact (EReal.coe_le_coe_iff.mpr hxy.le).trans
      (le_iSup (fun z : μ.support ↦ (z.1 : EReal)) ⟨y, hys⟩)
  · obtain ⟨a, hca, hax⟩ := EReal.exists_between_coe_real hc
    rw [upperSupport_def]
    exact hca.le.trans (le_iSup (fun y : {y : ℝ // 0 < survivalFun μ y} ↦ (y.1 : EReal))
      ⟨a, survivalFun_pos_iff_cdf_lt_one.mpr
        (Measure.cdf_lt_one_of_mem_support_of_lt μ x.2 (EReal.coe_lt_coe_iff.mp hax))⟩)

/-- Shaked–Shanthikumar Theorem 3.B.13 (lower-endpoint form): if $X \le_d Y$ and both laws share
a finite lower bound $l_X = l_Y > -\infty$, then $F^{-1}(u) \le G^{-1}(u)$ on $(0, 1)$. -/
theorem quantile_le_quantile_of_dispersiveLe_of_lowerSupport_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hl_eq : lowerSupport μ = lowerSupport ν) (hl_ne : lowerSupport μ ≠ ⊥)
    (hdisp : DispersiveLe μ ν) : ∀ u ∈ Set.Ioo (0 : ℝ) 1, μ.quantile u ≤ ν.quantile u := by
  obtain ⟨x₀, hx₀⟩ := μ.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have htop : lowerSupport μ ≠ ⊤ := ((lowerSupport_eq_iInf_support μ ▸
    iInf_le (fun z : μ.support ↦ (z.1 : EReal)) ⟨x₀, hx₀⟩).trans_lt (EReal.coe_lt_top x₀)).ne
  let l : ℝ := (lowerSupport μ).toReal
  have hlμ : lowerSupport μ = (l : EReal) := (EReal.coe_toReal htop hl_ne).symm
  have htend : ∀ η : Measure ℝ, [IsProbabilityMeasure η] → lowerSupport η = (l : EReal) →
      Tendsto η.quantile (𝓝[>] 0) (𝓝 l) := fun η _ hlη ↦ EReal.tendsto_coe.mp (by
    simpa [← lowerSupport_eq_iInf_support, hlη] using Measure.tendsto_quantile_nhdsGT_zero η)
  have hlim : Tendsto (fun r ↦ ν.quantile r - μ.quantile r) (𝓝[>] 0) (𝓝 0) := by
    simpa [sub_self] using (htend ν (hl_eq ▸ hlμ)).sub (htend μ hlμ)
  exact fun u hu ↦ sub_nonneg.mp <| le_of_tendsto hlim <| by
    filter_upwards [Ioo_mem_nhdsGT hu.1] with r hr
    linarith [dispersiveLe_iff.mp hdisp hr.1 hr.2 hu.2]

/-- Upper-quantile form of Shaked–Shanthikumar Theorem 3.B.13 under equal finite lower support. -/
theorem upperQuantile_le_upperQuantile_of_dispersiveLe_of_lowerSupport_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hl_eq : lowerSupport μ = lowerSupport ν) (hl_ne : lowerSupport μ ≠ ⊥)
    (hdisp : DispersiveLe μ ν) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, μ.upperQuantile u ≤ ν.upperQuantile u := fun u hu ↦ by
  refine le_of_tendsto_of_tendsto (tendsto_quantile_nhdsGT_upperQuantile μ hu.1 hu.2)
    (tendsto_quantile_nhdsGT_upperQuantile ν hu.1 hu.2) ?_
  filter_upwards [Ioo_mem_nhdsGT hu.2] with r hr
  exact quantile_le_quantile_of_dispersiveLe_of_lowerSupport_eq hl_eq hl_ne hdisp r
    ⟨hu.1.trans hr.1, hr.2⟩

/-- Shaked–Shanthikumar Theorem 3.B.13 (upper-endpoint form): if $X \le_d Y$ and both laws share
a finite upper bound $r_X = r_Y < +\infty$, then $G^{-1}(u) \le F^{-1}(u)$ on $(0, 1)$. -/
theorem quantile_le_quantile_of_dispersiveLe_of_upperSupport_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hr_eq : upperSupport μ = upperSupport ν) (hr_ne : upperSupport μ ≠ ⊤)
    (hdisp : DispersiveLe μ ν) : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ν.quantile u ≤ μ.quantile u := by
  obtain ⟨x₀, hx₀⟩ := μ.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hbot : upperSupport μ ≠ ⊥ := ((EReal.bot_lt_coe x₀).trans_le
    (upperSupport_eq_iSup_support μ ▸ le_iSup (fun z : μ.support ↦ (z.1 : EReal)) ⟨x₀, hx₀⟩)).ne'
  let r : ℝ := (upperSupport μ).toReal
  have hrμ : upperSupport μ = (r : EReal) := (EReal.coe_toReal hr_ne hbot).symm
  have htend : ∀ η : Measure ℝ, [IsProbabilityMeasure η] → upperSupport η = (r : EReal) →
      Tendsto η.quantile (𝓝[<] 1) (𝓝 r) := fun η _ hrη ↦ EReal.tendsto_coe.mp (by
    simpa [← upperSupport_eq_iSup_support, hrη] using Measure.tendsto_quantile_nhdsLT_one η)
  have hlim : Tendsto (fun s ↦ μ.quantile s - ν.quantile s) (𝓝[<] 1) (𝓝 0) := by
    simpa [sub_self] using (htend μ hrμ).sub (htend ν (hr_eq ▸ hrμ))
  exact fun u hu ↦ sub_nonneg.mp <| le_of_tendsto hlim <| by
    filter_upwards [Ioo_mem_nhdsLT hu.2] with s hs
    linarith [dispersiveLe_iff.mp hdisp hu.1 hs.1 hs.2]

/-- Upper-quantile form of Shaked–Shanthikumar Theorem 3.B.13 under equal finite upper support. -/
theorem upperQuantile_le_upperQuantile_of_dispersiveLe_of_upperSupport_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hr_eq : upperSupport μ = upperSupport ν) (hr_ne : upperSupport μ ≠ ⊤)
    (hdisp : DispersiveLe μ ν) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, ν.upperQuantile u ≤ μ.upperQuantile u := fun u hu ↦ by
  refine le_of_tendsto_of_tendsto (tendsto_quantile_nhdsGT_upperQuantile ν hu.1 hu.2)
    (tendsto_quantile_nhdsGT_upperQuantile μ hu.1 hu.2) ?_
  filter_upwards [Ioo_mem_nhdsGT hu.2] with r hr
  exact quantile_le_quantile_of_dispersiveLe_of_upperSupport_eq hr_eq hr_ne hdisp r
    ⟨hu.1.trans hr.1, hr.2⟩

/-- If $X \le_d Y$ with equal finite lower and upper support endpoints, then `μ = ν`. -/
theorem eq_of_dispersiveLe_of_support_bounds_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hl_eq : lowerSupport μ = lowerSupport ν)
    (hl_ne : lowerSupport μ ≠ ⊥) (hr_eq : upperSupport μ = upperSupport ν)
    (hr_ne : upperSupport μ ≠ ⊤) (hdisp : DispersiveLe μ ν) : μ = ν := by
  have hq : EqOn μ.quantile ν.quantile (Set.Ioo 0 1) := fun u hu ↦ le_antisymm
    (quantile_le_quantile_of_dispersiveLe_of_lowerSupport_eq hl_eq hl_ne hdisp u hu)
    (quantile_le_quantile_of_dispersiveLe_of_upperSupport_eq hr_eq hr_ne hdisp u hu)
  rw [← Measure.map_quantile_volume_Ioo μ, ← Measure.map_quantile_volume_Ioo ν]
  exact Measure.map_congr ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall hq))

private lemma withDensity_preimage_cdf_Ioo {ν_T : Measure ℝ} {f_T : ℝ → ℝ}
    (hνT : ν_T = volume.withDensity fun t ↦ ENNReal.ofReal (f_T t))
    (η : Measure ℝ) {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    ν_T ((cdf η) ⁻¹' Set.Ioo p q) =
      ∫⁻ x in Set.Ioo (η.upperQuantile p) (η.quantile q), ENNReal.ofReal (f_T x) := by
  have : NullSingletonClass ν_T := hνT ▸ nullSingletonClass_withDensity _
  obtain ⟨h1, h2⟩ := preimage_cdf_Ioo_between η hp hpq hq
  have hnull : ν_T (Set.Icc (η.upperQuantile p) (η.quantile q) \
      Set.Ioo (η.upperQuantile p) (η.quantile q)) = 0 := measure_mono_null
    (fun _ hx ↦ by rcases eq_or_lt_of_le hx.1.1 with rfl | h1x <;>
      [exact Or.inl rfl; exact Or.inr (hx.1.2.eq_of_not_lt fun hx2 ↦ hx.2 ⟨h1x, hx2⟩)])
    (((Set.finite_singleton _).insert _).measure_zero ν_T)
  have hIcc : ν_T (Set.Icc (η.upperQuantile p) (η.quantile q)) =
      ν_T (Set.Ioo (η.upperQuantile p) (η.quantile q)) := le_antisymm
    (by rw [← measure_inter_add_sdiff (Set.Icc _ _) measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Icc_self, hnull, add_zero])
    (measure_mono Set.Ioo_subset_Icc_self)
  rw [le_antisymm ((measure_mono h2).trans_eq hIcc) (measure_mono h1),
    hνT, withDensity_apply _ measurableSet_Ioo]

private lemma mem_supportInterval_of_upperQuantile_lt_lt_quantile (η : Measure ℝ)
    {p q x : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (hx1 : η.upperQuantile p < x) (hx2 : x < η.quantile q) : x ∈ supportInterval η :=
  mem_supportInterval_iff.mpr
    ⟨hp.trans (Measure.lt_cdf_of_upperQuantile_lt η (hpq.trans hq) hx1),
      survivalFun_pos_iff_cdf_lt_one.mpr
        (((Measure.lt_quantile_iff η (hp.trans hpq) hq).mp hx2).trans hq)⟩

private lemma lowerSupport_lt_of_upperQuantile_lt {η : Measure ℝ} {l p q x : ℝ}
    (hl : lowerSupport η = (l : EReal)) (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (hx1 : η.upperQuantile p < x) (hx2 : x < η.quantile q) : l < x := by
  have hlz := (lowerSupport_le_and_le_upperSupport_of_mem
    (mem_supportInterval_of_upperQuantile_lt_lt_quantile η hp hpq hq
      (by linarith : η.upperQuantile p < (η.upperQuantile p + x) / 2) (by linarith))).1
  rw [hl, EReal.coe_le_coe_iff] at hlz; linarith

private lemma lt_upperSupport_of_lt_quantile {η : Measure ℝ} {r p q x : ℝ}
    (hr : upperSupport η = (r : EReal)) (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (hx1 : η.upperQuantile p < x) (hx2 : x < η.quantile q) : x < r := by
  have hzr := (lowerSupport_le_and_le_upperSupport_of_mem
    (mem_supportInterval_of_upperQuantile_lt_lt_quantile η hp hpq hq
      (by linarith : η.upperQuantile p < (x + η.quantile q) / 2) (by linarith))).2
  rw [hr, EReal.coe_le_coe_iff] at hzr; linarith

private lemma lintegral_Ioo_ofReal_le_shift {f : ℝ → ℝ} {a₁ b₁ a₂ b₂ δ : ℝ}
    (ha : a₂ ≤ a₁ + δ) (hb : b₁ + δ ≤ b₂) (hle : ∀ x ∈ Set.Ioo a₁ b₁, f x ≤ f (x + δ)) :
    ∫⁻ x in Set.Ioo a₁ b₁, ENNReal.ofReal (f x) ≤
      ∫⁻ y in Set.Ioo a₂ b₂, ENNReal.ofReal (f y) := by
  have h1 : ∫⁻ x in Set.Ioo a₁ b₁, ENNReal.ofReal (f x) ≤
      ∫⁻ x, (Set.Ioo a₁ b₁).indicator (fun t ↦ ENNReal.ofReal (f (t + δ))) x := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Set.Ioo a₁ b₁
    · simp only [Set.indicator_of_mem hx]; exact ENNReal.ofReal_le_ofReal (hle x hx)
    · simp [hx]
  refine h1.trans ((lintegral_add_right_eq_self _ (-δ)).symm.trans_le ?_)
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : y + (-δ) ∈ Set.Ioo a₁ b₁
  · simp [hy, show y ∈ Set.Ioo a₂ b₂ from ⟨ha.trans_lt (by linarith [hy.1]),
      (by linarith [hy.2] : y < b₁ + δ).trans_le hb⟩, neg_add_cancel_right]
  · simp [hy]

private lemma weightedQGini_dispersiveLe_of_shift {μ ν ν_T : Measure ℝ}
    [IsProbabilityMeasure ν_T] {f_T : ℝ → ℝ}
    (hνT : ν_T = volume.withDensity fun t ↦ ENNReal.ofReal (f_T t))
    (hshift : ∀ ⦃p q : ℝ⦄, 0 < p → p < q → q < 1 → μ.upperQuantile p < μ.quantile q →
      ∃ δ : ℝ, ν.upperQuantile p ≤ μ.upperQuantile p + δ ∧ μ.quantile q + δ ≤ ν.quantile q ∧
        ∀ x ∈ Set.Ioo (μ.upperQuantile p) (μ.quantile q), f_T x ≤ f_T (x + δ))
    {q₁ q₂ : ℝ → ℝ} (hq₁_mono : MonotoneOn q₁ (Set.Icc 0 1)) (hq₁_zero : q₁ 0 = 0)
    (hq₂_mono : MonotoneOn q₂ (Set.Icc 0 1)) (hq₂_zero : q₂ 0 = 0)
    (hdom : weightedQGiniDomain ν ν_T q₁ q₂) :
    weightedQGiniDomain μ ν_T q₁ q₂ ∧
      weightedQGini μ ν_T q₁ q₂ ≤ weightedQGini ν ν_T q₁ q₂ := by
  have hτ : (ν_T.restrict (supportInterval μ)).map (cdf μ) ≤
      (ν_T.restrict (supportInterval ν)).map (cdf ν) := by
    refine measure_le_of_Ioo_le_of_outerRegular
      (map_cdf_restrict_supportInterval_null_compl ν_T μ)
      (fun _ _ _ ↦ (measure_mono (Set.subset_univ _)).trans_lt (by simp)) fun p q hp hpq hq ↦ ?_
    rw [map_cdf_restrict_supportInterval_Ioo ν_T μ hp hq,
      map_cdf_restrict_supportInterval_Ioo ν_T ν hp hq,
      withDensity_preimage_cdf_Ioo hνT μ hp hpq hq, withDensity_preimage_cdf_Ioo hνT ν hp hpq hq]
    rcases le_or_gt (μ.quantile q) (μ.upperQuantile p) with hba | hab
    · rw [Set.Ioo_eq_empty (not_lt.mpr hba), setLIntegral_empty]; exact zero_le
    · obtain ⟨δ, ha, hb, hle⟩ := hshift hp hpq hq hab
      exact lintegral_Ioo_ofReal_le_shift ha hb hle
  have : NullSingletonClass ν_T := hνT ▸ nullSingletonClass_withDensity _
  rw [weightedQGiniDomain_iff, IntegrableOn, restrict_inter_supportInterval_eq ν ν_T] at hdom
  rw [weightedQGiniDomain_iff, IntegrableOn, weightedQGini_def, weightedQGini_def,
    restrict_inter_supportInterval_eq μ ν_T, restrict_inter_supportInterval_eq ν ν_T]
  exact distortion_domain_and_le_of_map_le hτ hq₁_mono hq₁_zero hq₂_mono hq₂_zero hdom

private lemma weightedQGini_dispersiveLe_lower_aux {μ ν ν_T : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν_T] {f_T : ℝ → ℝ}
    (hνT : ν_T = volume.withDensity fun t ↦ ENNReal.ofReal (f_T t)) {l : ℝ}
    (hlμ : lowerSupport μ = (l : EReal)) (hlν : lowerSupport ν = (l : EReal))
    {S : Set ℝ} (hS_sub : (supportInterval μ ∪ supportInterval ν) ∩ Set.Ioi l ⊆ S)
    (hfT_mono : MonotoneOn f_T S) (hdisp : DispersiveLe μ ν) {q₁ q₂ : ℝ → ℝ}
    (hq₁_mono : MonotoneOn q₁ (Set.Icc 0 1)) (hq₁_zero : q₁ 0 = 0)
    (hq₂_mono : MonotoneOn q₂ (Set.Icc 0 1)) (hq₂_zero : q₂ 0 = 0)
    (hdom : weightedQGiniDomain ν ν_T q₁ q₂) : weightedQGiniDomain μ ν_T q₁ q₂ ∧
      weightedQGini μ ν_T q₁ q₂ ≤ weightedQGini ν ν_T q₁ q₂ := by
  refine weightedQGini_dispersiveLe_of_shift hνT (fun p q hp hpq hq _ ↦ ?_)
    hq₁_mono hq₁_zero hq₂_mono hq₂_zero hdom
  have ha_le : μ.upperQuantile p ≤ ν.upperQuantile p :=
    upperQuantile_le_upperQuantile_of_dispersiveLe_of_lowerSupport_eq
      (hlμ.trans hlν.symm) (hlμ ▸ EReal.coe_ne_bot l) hdisp p ⟨hp, hpq.trans hq⟩
  have hlen_le := upperQuantile_sub_le_of_dispersiveLe hdisp hp hpq hq
  refine ⟨ν.upperQuantile p - μ.upperQuantile p, by linarith, by linarith, fun x hx ↦ hfT_mono
    (hS_sub ⟨Or.inl (mem_supportInterval_of_upperQuantile_lt_lt_quantile μ hp hpq hq hx.1 hx.2),
      lowerSupport_lt_of_upperQuantile_lt hlμ hp hpq hq hx.1 hx.2⟩)
    (hS_sub ⟨Or.inr (mem_supportInterval_of_upperQuantile_lt_lt_quantile ν hp hpq hq
      (by linarith [hx.1]) (by linarith [hx.2, hlen_le])),
      lowerSupport_lt_of_upperQuantile_lt hlν hp hpq hq
        (by linarith [hx.1]) (by linarith [hx.2, hlen_le])⟩) (by linarith [ha_le])⟩

private lemma weightedQGini_dispersiveLe_upper_aux {μ ν ν_T : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν_T] {f_T : ℝ → ℝ}
    (hνT : ν_T = volume.withDensity fun t ↦ ENNReal.ofReal (f_T t)) {r : ℝ}
    (hrμ : upperSupport μ = (r : EReal)) (hrν : upperSupport ν = (r : EReal))
    {S : Set ℝ} (hS_sub : (supportInterval μ ∪ supportInterval ν) ∩ Set.Iio r ⊆ S)
    (hfT_anti : AntitoneOn f_T S) (hdisp : DispersiveLe μ ν) {q₁ q₂ : ℝ → ℝ}
    (hq₁_mono : MonotoneOn q₁ (Set.Icc 0 1)) (hq₁_zero : q₁ 0 = 0)
    (hq₂_mono : MonotoneOn q₂ (Set.Icc 0 1)) (hq₂_zero : q₂ 0 = 0)
    (hdom : weightedQGiniDomain ν ν_T q₁ q₂) : weightedQGiniDomain μ ν_T q₁ q₂ ∧
      weightedQGini μ ν_T q₁ q₂ ≤ weightedQGini ν ν_T q₁ q₂ := by
  refine weightedQGini_dispersiveLe_of_shift hνT (fun p q hp hpq hq _ ↦ ?_)
    hq₁_mono hq₁_zero hq₂_mono hq₂_zero hdom
  have hb_le : ν.quantile q ≤ μ.quantile q :=
    quantile_le_quantile_of_dispersiveLe_of_upperSupport_eq
      (hrμ.trans hrν.symm) (hrμ ▸ EReal.coe_ne_top r) hdisp q ⟨hp.trans hpq, hq⟩
  have hlen_le := upperQuantile_sub_le_of_dispersiveLe hdisp hp hpq hq
  refine ⟨ν.quantile q - μ.quantile q, by linarith, by linarith, fun x hx ↦ hfT_anti
    (hS_sub ⟨Or.inr (mem_supportInterval_of_upperQuantile_lt_lt_quantile ν hp hpq hq
      (by linarith [hx.1, hlen_le]) (by linarith [hx.2])),
      lt_upperSupport_of_lt_quantile hrν hp hpq hq
        (by linarith [hx.1, hlen_le]) (by linarith [hx.2])⟩)
    (hS_sub ⟨Or.inl (mem_supportInterval_of_upperQuantile_lt_lt_quantile μ hp hpq hq hx.1 hx.2),
      lt_upperSupport_of_lt_quantile hrμ hp hpq hq hx.1 hx.2⟩) (by linarith [hb_le])⟩

/-- Domain inheritance for Theorem 5.2(i). -/
theorem weightedQGiniDomain_of_dispersiveLe_lower {μ ν ν_T : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν_T] {f_T : ℝ → ℝ}
    (hνT : ν_T = volume.withDensity fun t ↦ ENNReal.ofReal (f_T t)) (_hfT_nn : ∀ t, 0 ≤ f_T t)
    {l : ℝ} (hlμ : lowerSupport μ = (l : EReal)) (hlν : lowerSupport ν = (l : EReal))
    {S : Set ℝ} (hS_sub : (supportInterval μ ∪ supportInterval ν) ∩ Set.Ioi l ⊆ S)
    (hfT_mono : MonotoneOn f_T S) (hdisp : DispersiveLe μ ν) {q₁ q₂ : ℝ → ℝ}
    (hq₁_mono : MonotoneOn q₁ (Set.Icc 0 1)) (hq₁_zero : q₁ 0 = 0) (_hq₁_one : q₁ 1 = 1)
    (hq₂_mono : MonotoneOn q₂ (Set.Icc 0 1)) (hq₂_zero : q₂ 0 = 0) (_hq₂_one : q₂ 1 = 1)
    (hdom : weightedQGiniDomain ν ν_T q₁ q₂) : weightedQGiniDomain μ ν_T q₁ q₂ :=
  (weightedQGini_dispersiveLe_lower_aux hνT hlμ hlν hS_sub hfT_mono hdisp
    hq₁_mono hq₁_zero hq₂_mono hq₂_zero hdom).1

/-- Theorem 5.2(i) (`\label{th:wconfr}`, Eq. `\eqref{eq:thXdY}`): if $X \le_d Y$ with common
finite lower bound $l > -\infty$ and increasing $f_T$ on
$((l_X, r_X) \cup (l_Y, r_Y)) \cap (l, \infty)$, then
$\hat{G}_X(\mathbf{q}, F_T) \le \hat{G}_Y(\mathbf{q}, F_T)$. -/
theorem weightedQGini_le_of_dispersiveLe_lower {μ ν ν_T : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν_T] {f_T : ℝ → ℝ}
    (hνT : ν_T = volume.withDensity fun t ↦ ENNReal.ofReal (f_T t)) (_hfT_nn : ∀ t, 0 ≤ f_T t)
    {l : ℝ} (hlμ : lowerSupport μ = (l : EReal)) (hlν : lowerSupport ν = (l : EReal))
    {S : Set ℝ} (hS_sub : (supportInterval μ ∪ supportInterval ν) ∩ Set.Ioi l ⊆ S)
    (hfT_mono : MonotoneOn f_T S) (hdisp : DispersiveLe μ ν) {q₁ q₂ : ℝ → ℝ}
    (hq₁_mono : MonotoneOn q₁ (Set.Icc 0 1)) (hq₁_zero : q₁ 0 = 0) (_hq₁_one : q₁ 1 = 1)
    (hq₂_mono : MonotoneOn q₂ (Set.Icc 0 1)) (hq₂_zero : q₂ 0 = 0) (_hq₂_one : q₂ 1 = 1)
    (hdom : weightedQGiniDomain ν ν_T q₁ q₂) :
    weightedQGini μ ν_T q₁ q₂ ≤ weightedQGini ν ν_T q₁ q₂ :=
  (weightedQGini_dispersiveLe_lower_aux hνT hlμ hlν hS_sub hfT_mono hdisp
    hq₁_mono hq₁_zero hq₂_mono hq₂_zero hdom).2

/-- Domain inheritance for Theorem 5.2(ii). -/
theorem weightedQGiniDomain_of_dispersiveLe_upper {μ ν ν_T : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν_T] {f_T : ℝ → ℝ}
    (hνT : ν_T = volume.withDensity fun t ↦ ENNReal.ofReal (f_T t)) (_hfT_nn : ∀ t, 0 ≤ f_T t)
    {r : ℝ} (hrμ : upperSupport μ = (r : EReal)) (hrν : upperSupport ν = (r : EReal))
    {S : Set ℝ} (hS_sub : (supportInterval μ ∪ supportInterval ν) ∩ Set.Iio r ⊆ S)
    (hfT_anti : AntitoneOn f_T S) (hdisp : DispersiveLe μ ν) {q₁ q₂ : ℝ → ℝ}
    (hq₁_mono : MonotoneOn q₁ (Set.Icc 0 1)) (hq₁_zero : q₁ 0 = 0) (_hq₁_one : q₁ 1 = 1)
    (hq₂_mono : MonotoneOn q₂ (Set.Icc 0 1)) (hq₂_zero : q₂ 0 = 0) (_hq₂_one : q₂ 1 = 1)
    (hdom : weightedQGiniDomain ν ν_T q₁ q₂) : weightedQGiniDomain μ ν_T q₁ q₂ :=
  (weightedQGini_dispersiveLe_upper_aux hνT hrμ hrν hS_sub hfT_anti hdisp
    hq₁_mono hq₁_zero hq₂_mono hq₂_zero hdom).1

/-- Theorem 5.2(ii) (`\label{th:wconfr}`, Eq. `\eqref{eq:thXdY}`): if $X \le_d Y$ with common
finite upper bound $r < +\infty$ and decreasing $f_T$ on
$((l_X, r_X) \cup (l_Y, r_Y)) \cap (-\infty, r)$, then
$\hat{G}_X(\mathbf{q}, F_T) \le \hat{G}_Y(\mathbf{q}, F_T)$. -/
theorem weightedQGini_le_of_dispersiveLe_upper {μ ν ν_T : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν_T] {f_T : ℝ → ℝ}
    (hνT : ν_T = volume.withDensity fun t ↦ ENNReal.ofReal (f_T t)) (_hfT_nn : ∀ t, 0 ≤ f_T t)
    {r : ℝ} (hrμ : upperSupport μ = (r : EReal)) (hrν : upperSupport ν = (r : EReal))
    {S : Set ℝ} (hS_sub : (supportInterval μ ∪ supportInterval ν) ∩ Set.Iio r ⊆ S)
    (hfT_anti : AntitoneOn f_T S) (hdisp : DispersiveLe μ ν) {q₁ q₂ : ℝ → ℝ}
    (hq₁_mono : MonotoneOn q₁ (Set.Icc 0 1)) (hq₁_zero : q₁ 0 = 0) (_hq₁_one : q₁ 1 = 1)
    (hq₂_mono : MonotoneOn q₂ (Set.Icc 0 1)) (hq₂_zero : q₂ 0 = 0) (_hq₂_one : q₂ 1 = 1)
    (hdom : weightedQGiniDomain ν ν_T q₁ q₂) :
    weightedQGini μ ν_T q₁ q₂ ≤ weightedQGini ν ν_T q₁ q₂ :=
  (weightedQGini_dispersiveLe_upper_aux hνT hrμ hrν hS_sub hfT_anti hdisp
    hq₁_mono hq₁_zero hq₂_mono hq₂_zero hdom).2

private lemma lowerSupport_uniformMeasure_eq {a b : ℝ} (hab : a < b) :
    lowerSupport (TauCeti.Probability.uniformMeasure a b) = (a : EReal) := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  rw [lowerSupport_eq_iInf_support]
  exact le_antisymm (iInf_le (fun z : (TauCeti.Probability.uniformMeasure a b).support ↦
      (z.1 : EReal))
    ⟨a, (TauCeti.Probability.support_uniformMeasure hab).symm ▸ ⟨le_rfl, hab.le⟩⟩)
    (le_iInf fun z ↦ EReal.coe_le_coe_iff.mpr
      ((Set.ext_iff.mp (TauCeti.Probability.support_uniformMeasure hab) z.1).mp z.2).1)

private lemma upperSupport_uniformMeasure_eq {a b : ℝ} (hab : a < b) :
    upperSupport (TauCeti.Probability.uniformMeasure a b) = (b : EReal) := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  rw [upperSupport_eq_iSup_support]
  exact le_antisymm (iSup_le fun z ↦ EReal.coe_le_coe_iff.mpr
      ((Set.ext_iff.mp (TauCeti.Probability.support_uniformMeasure hab) z.1).mp z.2).2)
    (le_iSup (fun z : (TauCeti.Probability.uniformMeasure a b).support ↦ (z.1 : EReal))
      ⟨b, (TauCeti.Probability.support_uniformMeasure hab).symm ▸ ⟨hab.le, le_rfl⟩⟩)

private lemma supportInterval_uniformMeasure_sub {a b : ℝ} (hab : a < b) :
    supportInterval (TauCeti.Probability.uniformMeasure a b) ⊆ Set.Ioo a b := fun x hx ↦ by
  rw [mem_supportInterval_iff, survivalFun_def, TauCeti.Probability.cdf_uniformMeasure hab] at hx
  split_ifs at hx with hxa hbx
  · linarith [hx.1]
  · linarith [hx.2]
  · exact ⟨not_le.mp hxa, not_le.mp hbx⟩

private lemma weightedQGiniDomain_id_id (μ ν : Measure ℝ) [IsFiniteMeasure ν] :
    weightedQGiniDomain μ ν id id := by
  rw [weightedQGiniDomain_iff]
  refine (Integrable.of_bound ((monotone_cdf μ).measurable.mul
    (measurable_survivalFun μ)).aestronglyMeasurable 1 (.of_forall fun x ↦ ?_)).integrableOn
  rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (cdf_nonneg μ x) (survivalFun_nonneg μ x))]
  exact (mul_le_of_le_one_left (survivalFun_nonneg μ x) (cdf_le_one μ x)).trans
    (survivalFun_le_one μ x)

private lemma isProbabilityMeasure_withDensity_Ioc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hnn : ∀ t ∈ Set.Ioc a b, 0 ≤ g t) (hint : IntegrableOn g (Set.Ioc a b))
    (h1 : ∫ t in a..b, g t = 1) :
    IsProbabilityMeasure (volume.withDensity fun t ↦
      ENNReal.ofReal (if t ∈ Set.Ioc a b then g t else 0)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    show (fun t ↦ ENNReal.ofReal (if t ∈ Set.Ioc a b then g t else 0)) =
      (Set.Ioc a b).indicator fun t ↦ ENNReal.ofReal (g t) by
      ext t; split_ifs with ht <;> simp [ht],
    lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc hnn),
    ← intervalIntegral.integral_of_le hab, h1, ENNReal.ofReal_one]⟩

private lemma dispersiveLe_uniformMeasure {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (hlen : b₁ - a₁ ≤ b₂ - a₂) :
    DispersiveLe (TauCeti.Probability.uniformMeasure a₁ b₁)
      (TauCeti.Probability.uniformMeasure a₂ b₂) :=
  dispersiveLe_iff.mpr fun p q hp hpq hq ↦ by
    rw [TauCeti.Probability.quantile_uniformMeasure h1 ⟨hp.trans hpq, hq⟩,
      TauCeti.Probability.quantile_uniformMeasure h1 ⟨hp, hpq.trans hq⟩,
      TauCeti.Probability.quantile_uniformMeasure h2 ⟨hp.trans hpq, hq⟩,
      TauCeti.Probability.quantile_uniformMeasure h2 ⟨hp, hpq.trans hq⟩]; nlinarith

private lemma weightedQGini_uniform_Ioc {a b c d v : ℝ} (hab : a < b) (hca : c ≤ a) (hbd : b ≤ d)
    {ν_T : Measure ℝ} [IsProbabilityMeasure ν_T] {g p F : ℝ → ℝ} (hg_meas : Measurable g)
    (hp_cont : Continuous p)
    (hνT : ν_T =
      volume.withDensity fun t ↦ ENNReal.ofReal (if t ∈ Set.Ioc c d then g t else 0))
    (hnn : ∀ t, 0 ≤ (if t ∈ Set.Ioc c d then g t else 0))
    (hp : ∀ t, ((t - a) / (b - a)) * (1 - (t - a) / (b - a)) * g t = p t)
    (hF : ∀ t, HasDerivAt F (p t) t) (hv : F b - F a = v) :
    weightedQGini (TauCeti.Probability.uniformMeasure a b) ν_T id id = v := by
  have : NullSingletonClass ν_T := hνT ▸ nullSingletonClass_withDensity _
  have hf_meas : Measurable fun t ↦ ENNReal.ofReal (if t ∈ Set.Ioc c d then g t else 0) :=
    (Measurable.ite measurableSet_Ioc hg_meas measurable_const).ennreal_ofReal
  trans ∫ t in a..b, ((t - a) / (b - a)) * (1 - (t - a) / (b - a)) * g t
  · rw [weightedQGini_def, restrict_inter_supportInterval_eq _ ν_T,
      supportInterval_uniformMeasure hab, ← integral_indicator measurableSet_Ioo, hνT,
      integral_withDensity_eq_integral_toReal_smul hf_meas
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hnn t), smul_eq_mul]
    by_cases ht : t ∈ Set.Ioo a b
    · have hcd : (if t ∈ Set.Ioc c d then g t else 0) = g t := by
        split_ifs with h <;> [rfl; exact absurd ⟨hca.trans_lt ht.1, ht.2.le.trans hbd⟩ h]
      have hcdf : cdf (TauCeti.Probability.uniformMeasure a b) t = (t - a) / (b - a) := by
        rw [TauCeti.Probability.cdf_uniformMeasure hab]
        split_ifs <;> [linarith [ht.1]; linarith [ht.2]; rfl]
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, hcd,
        distortedCdf_apply, distortedSurvivalFun_apply, survivalFun_def, hcdf]
      simp only [id_eq]
      ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero]
  · rw [intervalIntegral.integral_congr fun t _ ↦ hp t,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
        (hp_cont.intervalIntegrable a b), hv]

/-- Non-vacuity witness for Theorem 5.2(i): $\mathrm{Unif}(0, 1) \le_d \mathrm{Unif}(0, 2)$
with common lower support $0$, increasing density $f_T(t) = t/2$ on $(0, 2]$, distinct laws
$\mu \ne \nu$, nonempty support intervals, and strict inequality
$0 < \hat{G}_\mu(\mathrm{id}, F_T) = 1/24 < 1/6 = \hat{G}_\nu(\mathrm{id}, F_T)$. -/
theorem exists_weightedQGini_dispersiveLe_lower_witness :
    ∃ (μ ν ν_T : Measure ℝ) (f_T : ℝ → ℝ) (S : Set ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsProbabilityMeasure ν_T ∧
      ν_T = volume.withDensity (fun t ↦ ENNReal.ofReal (f_T t)) ∧ (∀ t, 0 ≤ f_T t) ∧
      lowerSupport μ = (0 : EReal) ∧ lowerSupport ν = (0 : EReal) ∧
      (supportInterval μ ∪ supportInterval ν) ∩ Set.Ioi 0 ⊆ S ∧
      MonotoneOn f_T S ∧ DispersiveLe μ ν ∧ weightedQGiniDomain ν ν_T id id ∧
      μ ≠ ν ∧ (supportInterval μ).Nonempty ∧ (supportInterval ν).Nonempty ∧
      0 < weightedQGini μ ν_T id id ∧
      weightedQGini μ ν_T id id < weightedQGini ν ν_T id id ∧
      weightedQGini μ ν_T id id ≤ weightedQGini ν ν_T id id := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  let ν := TauCeti.Probability.uniformMeasure 0 2
  let f_T : ℝ → ℝ := fun t ↦ if t ∈ Set.Ioc (0 : ℝ) 2 then t / 2 else 0
  let ν_T := volume.withDensity fun t ↦ ENNReal.ofReal (f_T t)
  have hμ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hν := TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_two
  have hfT_nn : ∀ t, 0 ≤ f_T t := fun t ↦ by
    dsimp [f_T]; split_ifs with ht <;> [linarith [ht.1]; rfl]
  have hνT_prob : IsProbabilityMeasure ν_T := isProbabilityMeasure_withDensity_Ioc (by norm_num)
    (fun _ ht ↦ div_nonneg ht.1.le (by norm_num)) (continuous_id.div_const 2).integrableOn_Ioc
    (by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ ((hasDerivAt_pow 2 t).div_const 4).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) 0 2)]; norm_num)
  have hdisp := dispersiveLe_uniformMeasure zero_lt_one zero_lt_two (by norm_num)
  have hS_sub : (supportInterval μ ∪ supportInterval ν) ∩ Set.Ioi 0 ⊆ Set.Ioc (0 : ℝ) 2 := by
    rintro x ⟨h1 | h2, hx0⟩
    · exact ⟨hx0, (supportInterval_uniformMeasure_sub zero_lt_one h1).2.le.trans (by norm_num)⟩
    · exact ⟨hx0, (supportInterval_uniformMeasure_sub zero_lt_two h2).2.le⟩
  have hfT_mono : MonotoneOn f_T (Set.Ioc 0 2) := fun s hs t ht _ ↦ by
    dsimp [f_T]; split_ifs; linarith
  have hlμ : lowerSupport μ = (0 : EReal) :=
    (lowerSupport_uniformMeasure_eq zero_lt_one).trans EReal.coe_zero
  have hlν : lowerSupport ν = (0 : EReal) :=
    (lowerSupport_uniformMeasure_eq zero_lt_two).trans EReal.coe_zero
  have hdom := weightedQGiniDomain_id_id ν ν_T
  have hne : μ ≠ ν := fun h ↦ by
    have hc := congrArg (fun η ↦ cdf η 1) h
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_two] at hc; norm_num at hc
  have hsupp_μ : (supportInterval μ).Nonempty :=
    (supportInterval_uniformMeasure zero_lt_one).symm ▸ ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  have hsupp_ν : (supportInterval ν).Nonempty :=
    (supportInterval_uniformMeasure zero_lt_two).symm ▸ ⟨1, ⟨by norm_num, by norm_num⟩⟩
  have hg_meas : Measurable fun t : ℝ ↦ t / 2 := (continuous_id.div_const 2).measurable
  have hGμ : weightedQGini μ ν_T id id = 1 / 24 :=
    weightedQGini_uniform_Ioc (c := (0 : ℝ)) (d := 2)
      (p := fun t : ℝ ↦ t ^ 2 / 2 - t ^ 3 / 2) (F := fun x : ℝ ↦ x ^ 3 / 6 - x ^ 4 / 8)
      zero_lt_one le_rfl (by norm_num) hg_meas (by fun_prop) rfl hfT_nn (fun _ ↦ by ring)
      (fun t ↦ (((hasDerivAt_pow 3 t).div_const 6).sub
        ((hasDerivAt_pow 4 t).div_const 8)).congr_deriv (by push_cast; ring)) (by norm_num)
  have hGν : weightedQGini ν ν_T id id = 1 / 6 :=
    weightedQGini_uniform_Ioc (c := (0 : ℝ)) (d := 2)
      (p := fun t : ℝ ↦ t ^ 2 / 4 - t ^ 3 / 8) (F := fun x : ℝ ↦ x ^ 3 / 12 - x ^ 4 / 32)
      zero_lt_two le_rfl le_rfl hg_meas (by fun_prop) rfl hfT_nn (fun _ ↦ by ring)
      (fun t ↦ (((hasDerivAt_pow 3 t).div_const 12).sub
        ((hasDerivAt_pow 4 t).div_const 32)).congr_deriv (by push_cast; ring)) (by norm_num)
  exact ⟨μ, ν, ν_T, f_T, Set.Ioc 0 2, hμ, hν, hνT_prob, rfl, hfT_nn, hlμ, hlν, hS_sub,
    hfT_mono, hdisp, hdom, hne, hsupp_μ, hsupp_ν, by rw [hGμ]; norm_num,
    by rw [hGμ, hGν]; norm_num, weightedQGini_le_of_dispersiveLe_lower rfl hfT_nn hlμ hlν hS_sub
      hfT_mono hdisp monotoneOn_id rfl rfl monotoneOn_id rfl rfl hdom⟩

/-- Non-vacuity witness for Theorem 5.2(ii): $\mathrm{Unif}(-1, 0) \le_d \mathrm{Unif}(-2, 0)$
with common upper support $0$, decreasing density $f_T(t) = -t/2$ on $(-2, 0]$, distinct laws
$\mu \ne \nu$, nonempty support intervals, and strict inequality
$0 < \hat{G}_\mu(\mathrm{id}, F_T) = 1/24 < 1/6 = \hat{G}_\nu(\mathrm{id}, F_T)$. -/
theorem exists_weightedQGini_dispersiveLe_upper_witness :
    ∃ (μ ν ν_T : Measure ℝ) (f_T : ℝ → ℝ) (S : Set ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsProbabilityMeasure ν_T ∧
      ν_T = volume.withDensity (fun t ↦ ENNReal.ofReal (f_T t)) ∧ (∀ t, 0 ≤ f_T t) ∧
      upperSupport μ = (0 : EReal) ∧ upperSupport ν = (0 : EReal) ∧
      (supportInterval μ ∪ supportInterval ν) ∩ Set.Iio 0 ⊆ S ∧
      AntitoneOn f_T S ∧ DispersiveLe μ ν ∧ weightedQGiniDomain ν ν_T id id ∧
      μ ≠ ν ∧ (supportInterval μ).Nonempty ∧ (supportInterval ν).Nonempty ∧
      0 < weightedQGini μ ν_T id id ∧
      weightedQGini μ ν_T id id < weightedQGini ν ν_T id id ∧
      weightedQGini μ ν_T id id ≤ weightedQGini ν ν_T id id := by
  let μ := TauCeti.Probability.uniformMeasure (-1) 0
  let ν := TauCeti.Probability.uniformMeasure (-2) 0
  let f_T : ℝ → ℝ := fun t ↦ if t ∈ Set.Ioc (-2 : ℝ) 0 then -t / 2 else 0
  let ν_T := volume.withDensity fun t ↦ ENNReal.ofReal (f_T t)
  have hμ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 0)
  have hν := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-2 : ℝ) < 0)
  have hfT_nn : ∀ t, 0 ≤ f_T t := fun t ↦ by
    dsimp [f_T]; split_ifs with ht <;> [linarith [ht.2]; rfl]
  have hνT_prob : IsProbabilityMeasure ν_T := isProbabilityMeasure_withDensity_Ioc (by norm_num)
    (fun _ ht ↦ div_nonneg (neg_nonneg.mpr ht.2) (by norm_num))
    (continuous_id.neg.div_const 2).integrableOn_Ioc
    (by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (((hasDerivAt_pow 2 t).neg).div_const 4).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) (-2) 0)]; norm_num)
  have hdisp : DispersiveLe μ ν :=
    dispersiveLe_uniformMeasure (by norm_num) (by norm_num) (by norm_num)
  have hS_sub : (supportInterval μ ∪ supportInterval ν) ∩ Set.Iio 0 ⊆ Set.Ioc (-2 : ℝ) 0 := by
    rintro x ⟨h1 | h2, hx0⟩
    · exact ⟨(by norm_num : (-2 : ℝ) ≤ -1).trans_lt
        (supportInterval_uniformMeasure_sub (by norm_num : (-1 : ℝ) < 0) h1).1, hx0.le⟩
    · exact ⟨(supportInterval_uniformMeasure_sub (by norm_num : (-2 : ℝ) < 0) h2).1, hx0.le⟩
  have hfT_anti : AntitoneOn f_T (Set.Ioc (-2) 0) := fun s hs t ht _ ↦ by
    dsimp [f_T]; split_ifs; linarith
  have hrμ : upperSupport μ = (0 : EReal) :=
    (upperSupport_uniformMeasure_eq (by norm_num : (-1 : ℝ) < 0)).trans EReal.coe_zero
  have hrν : upperSupport ν = (0 : EReal) :=
    (upperSupport_uniformMeasure_eq (by norm_num : (-2 : ℝ) < 0)).trans EReal.coe_zero
  have hdom := weightedQGiniDomain_id_id ν ν_T
  have hne : μ ≠ ν := fun h ↦ by
    have hc := congrArg (fun η ↦ cdf η (-1)) h
    rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num : (-1 : ℝ) < 0),
      TauCeti.Probability.cdf_uniformMeasure (by norm_num : (-2 : ℝ) < 0)] at hc; norm_num at hc
  have hsupp_μ : (supportInterval μ).Nonempty :=
    (supportInterval_uniformMeasure (by norm_num : (-1 : ℝ) < 0)).symm ▸
      ⟨-(1 / 2), ⟨by norm_num, by norm_num⟩⟩
  have hsupp_ν : (supportInterval ν).Nonempty :=
    (supportInterval_uniformMeasure (by norm_num : (-2 : ℝ) < 0)).symm ▸
      ⟨-1, ⟨by norm_num, by norm_num⟩⟩
  have hg_meas : Measurable fun t : ℝ ↦ -t / 2 := (continuous_id.neg.div_const 2).measurable
  have hGμ : weightedQGini μ ν_T id id = 1 / 24 :=
    weightedQGini_uniform_Ioc (c := (-2 : ℝ)) (d := 0)
      (p := fun t : ℝ ↦ t ^ 3 / 2 + t ^ 2 / 2) (F := fun x : ℝ ↦ x ^ 4 / 8 + x ^ 3 / 6)
      (by norm_num : (-1 : ℝ) < 0) (by norm_num) le_rfl hg_meas (by fun_prop) rfl hfT_nn
      (fun _ ↦ by ring) (fun t ↦ (((hasDerivAt_pow 4 t).div_const 8).add
        ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by push_cast; ring)) (by norm_num)
  have hGν : weightedQGini ν ν_T id id = 1 / 6 :=
    weightedQGini_uniform_Ioc (c := (-2 : ℝ)) (d := 0)
      (p := fun t : ℝ ↦ t ^ 3 / 8 + t ^ 2 / 4) (F := fun x : ℝ ↦ x ^ 4 / 32 + x ^ 3 / 12)
      (by norm_num : (-2 : ℝ) < 0) le_rfl le_rfl hg_meas (by fun_prop) rfl hfT_nn
      (fun _ ↦ by ring) (fun t ↦ (((hasDerivAt_pow 4 t).div_const 32).add
        ((hasDerivAt_pow 3 t).div_const 12)).congr_deriv (by push_cast; ring)) (by norm_num)
  exact ⟨μ, ν, ν_T, f_T, Set.Ioc (-2) 0, hμ, hν, hνT_prob, rfl, hfT_nn, hrμ, hrν, hS_sub,
    hfT_anti, hdisp, hdom, hne, hsupp_μ, hsupp_ν, by rw [hGμ]; norm_num,
    by rw [hGμ, hGν]; norm_num, weightedQGini_le_of_dispersiveLe_upper rfl hfT_nn hrμ hrν hS_sub
      hfT_anti hdisp monotoneOn_id rfl rfl monotoneOn_id rfl rfl hdom⟩

end WeightedQGiniAndTheorem5_2

/-! ### Theorem 5.3 and Proposition 5.1 -/

section Theorem5_3AndProposition5_1

/-- Stochastic-order monotonicity of multi-component stress-strength reliability $R_{k,n}$:
`StochOrderLe μ ν` implies $R_{k,n}^\mu \le R_{k,n}^\nu$ for any stress law `ν_T`. -/
theorem stressStrengthReliability_le_of_stochOrderLe {k n : ℕ} {μ ν ν_T : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν_T]
    (hst : StochOrderLe μ ν) :
    stressStrengthReliability k n μ ν_T ≤ stressStrengthReliability k n ν ν_T := by
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  let P : Measure ((Fin n → ℝ) × ℝ) := (Measure.pi fun _ : Fin n ↦ U).prod ν_T
  let S : Set ((Fin n → ℝ) × ℝ) := {z | k ≤ (Finset.univ.filter fun i ↦ z.2 < z.1 i).card}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const (by
    simp_rw [Finset.card_filter]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
      (measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst))
      measurable_const measurable_const)
  have hq_meas : ∀ η : Measure ℝ,
      Measurable (fun (u : Fin n → ℝ) (i : Fin n) ↦ η.quantile (u i)) := fun η ↦
    Measurable.of_eval fun i ↦ (Measure.measurable_quantile η).comp (measurable_pi_apply i)
  have hR_eq : ∀ η : Measure ℝ, [IsProbabilityMeasure η] → stressStrengthReliability k n η ν_T =
      P.real ((Prod.map (fun u i ↦ η.quantile (u i)) id) ⁻¹' S) := fun η _ ↦ by
    have hq_map : U.map η.quantile = η := Measure.map_quantile_volume_Ioo η
    have : ∀ _ : Fin n, SigmaFinite (U.map η.quantile) := fun _ ↦ hq_map ▸ inferInstance
    have hpi : (Measure.pi fun _ : Fin n ↦ U).map (fun u i ↦ η.quantile (u i)) =
        Measure.pi fun _ : Fin n ↦ η := by
      rw [Measure.pi_map_pi fun _ ↦ (Measure.measurable_quantile η).aemeasurable]
      simp_rw [hq_map]
    rw [← stressStrengthReliability_eq_measureReal k n η ν_T, ← hpi, ← Measure.map_id (μ := ν_T),
      Measure.map_prod_map (Measure.pi fun _ : Fin n ↦ U) ν_T (hq_meas η) measurable_id,
      map_measureReal_apply ((hq_meas η).prodMap measurable_id) hS_meas]
  have hP_ae : ∀ᵐ z ∂P, ∀ i : Fin n, z.1 i ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff, show {z : (Fin n → ℝ) × ℝ | ¬ ∀ i, z.1 i ∈ Set.Ioo (0 : ℝ) 1} =
        (⋃ i : Fin n, (fun u : Fin n → ℝ ↦ u i) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) ×ˢ Set.univ by
          ext z; simp, Measure.prod_prod, measure_iUnion_null fun i ↦ by
      rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Ioo.compl,
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ U) i).map_eq]; simp [U], zero_mul]
  rw [hR_eq μ, hR_eq ν, measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [hP_ae] with z hz hz_mem
  exact hz_mem.trans (Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans_le (stochOrderLe_iff_quantile_le.mp hst (z.1 i) (hz i).1 (hz i).2))

/-- Theorem 5.3 (Case (i)): $X \le_d Y$ with common finite lower support bound implies
$R_{k,n}^X \le R_{k,n}^Y$ for every stress law `ν_T`. -/
theorem stressStrengthReliability_le_of_dispersiveLe_lower {k n : ℕ} {μ ν ν_T : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν_T]
    (hl_eq : lowerSupport μ = lowerSupport ν) (hl_ne : lowerSupport μ ≠ ⊥)
    (hdisp : DispersiveLe μ ν) :
    stressStrengthReliability k n μ ν_T ≤ stressStrengthReliability k n ν ν_T :=
  stressStrengthReliability_le_of_stochOrderLe (stochOrderLe_iff_quantile_le.mpr fun u hu0 hu1 ↦
    quantile_le_quantile_of_dispersiveLe_of_lowerSupport_eq hl_eq hl_ne hdisp u ⟨hu0, hu1⟩)

/-- Theorem 5.3 (Case (ii), sharp reverse inequality): $X \le_d Y$ with common finite upper
support bound implies $R_{k,n}^Y \le R_{k,n}^X$ for every stress law `ν_T`. -/
theorem stressStrengthReliability_le_of_dispersiveLe_upper {k n : ℕ} {μ ν ν_T : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν_T]
    (hr_eq : upperSupport μ = upperSupport ν) (hr_ne : upperSupport μ ≠ ⊤)
    (hdisp : DispersiveLe μ ν) :
    stressStrengthReliability k n ν ν_T ≤ stressStrengthReliability k n μ ν_T :=
  stressStrengthReliability_le_of_stochOrderLe (stochOrderLe_iff_quantile_le.mpr fun u hu0 hu1 ↦
    quantile_le_quantile_of_dispersiveLe_of_upperSupport_eq hr_eq hr_ne hdisp u ⟨hu0, hu1⟩)

/-- Same-bounded-support equality for `stressStrengthReliability`. -/
theorem stressStrengthReliability_eq_of_dispersiveLe_of_support_bounds_eq {k n : ℕ}
    {μ ν ν_T : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hl_eq : lowerSupport μ = lowerSupport ν) (hl_ne : lowerSupport μ ≠ ⊥)
    (hr_eq : upperSupport μ = upperSupport ν) (hr_ne : upperSupport μ ≠ ⊤)
    (hdisp : DispersiveLe μ ν) :
    stressStrengthReliability k n μ ν_T = stressStrengthReliability k n ν ν_T := by
  rw [eq_of_dispersiveLe_of_support_bounds_eq hl_eq hl_ne hr_eq hr_ne hdisp]

/-- Proposition 5.1 (`\label{extendhatGX_prop}`, Eq. `\eqref{extendhatGX_prop}`):
$\hat{G}_X(\mathrm{id}, F_T) = \frac{1}{2}\,\mathbb{E}[F_T(\max(X, X')) - F_T(\min(X, X'))]$. -/
theorem weightedQGini_id_eq_half_integral_cdf_sub (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    weightedQGini μ ν id id =
      (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, (cdf ν (max p.1 p.2) - cdf ν (min p.1 p.2)) ∂(μ.prod μ) := by
  let E : Set ((ℝ × ℝ) × ℝ) := {z | z.2 ∈ Set.Ioc (min z.1.1 z.1.2) (max z.1.1 z.1.2)}
  let f : (ℝ × ℝ) × ℝ → ℝ≥0∞ := E.indicator (fun _ ↦ 1)
  have hf_meas : Measurable f := measurable_const.indicator ((measurableSet_lt
    ((measurable_fst.comp measurable_fst).min (measurable_snd.comp measurable_fst))
    measurable_snd).inter (measurableSet_le measurable_snd
    ((measurable_fst.comp measurable_fst).max (measurable_snd.comp measurable_fst))))
  have hlhs : (∫⁻ p : ℝ × ℝ, ∫⁻ t : ℝ, f (p, t) ∂ν ∂(μ.prod μ)) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (cdf ν (max p.1 p.2) - cdf ν (min p.1 p.2)) ∂(μ.prod μ) :=
    lintegral_congr fun p ↦ by
      rw [show (fun t ↦ f (p, t)) = (Set.Ioc (min p.1 p.2) (max p.1 p.2)).indicator 1 from rfl,
        lintegral_indicator_one measurableSet_Ioc, ← ENNReal.ofReal_toReal (measure_ne_top ν _),
        ← measureReal_def,
        Measure.measureReal_Ioc_eq_cdf_sub ν (min_le_max (a := p.1) (b := p.2))]
  have hrhs : (∫⁻ t : ℝ, ∫⁻ p : ℝ × ℝ, f (p, t) ∂(μ.prod μ) ∂ν) =
      ∫⁻ t : ℝ, ENNReal.ofReal (2 * (cdf μ t * survivalFun μ t)) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [(Measure.countable_meas_level_set_pos (μ := μ) measurable_id).ae_notMem ν]
      with t ht0
    have ht : μ {t} = 0 := by_contra fun hne ↦ ht0 (pos_iff_ne_zero.mpr hne)
    have hslice : {p : ℝ × ℝ | (p, t) ∈ E} =
        (Set.Iio t ×ˢ Set.Ici t) ∪ (Set.Ici t ×ˢ Set.Iio t) := by
      ext ⟨x, y⟩; simp only [E, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_union, Set.mem_prod,
        Set.mem_Iio, Set.mem_Ici, min_lt_iff, le_max_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim
          (fun hx ↦ h2.elim (fun hx2 ↦ absurd (hx.trans_le hx2) (lt_irrefl _)) (Or.inl ⟨hx, ·⟩))
          (fun hy ↦ h2.elim (fun hx ↦ Or.inr ⟨hx, hy⟩)
            (fun hy2 ↦ absurd (hy.trans_le hy2) (lt_irrefl _))),
        (·.elim (fun h ↦ ⟨Or.inl h.1, Or.inr h.2⟩) (fun h ↦ ⟨Or.inr h.2, Or.inl h.1⟩))⟩
    have hm2 : μ (Set.Ici t) = ENNReal.ofReal (survivalFun μ t) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def,
        measureReal_congr (Ioi_ae_eq_Ici' ht).symm, ← survivalFun_eq_measureReal_Ioi]
    rw [show (fun p : ℝ × ℝ ↦ f (p, t)) = {p : ℝ × ℝ | (p, t) ∈ E}.indicator 1 from rfl, hslice,
      lintegral_indicator_one ((measurableSet_Iio.prod measurableSet_Ici).union
        (measurableSet_Ici.prod measurableSet_Iio)),
      measure_union (Set.disjoint_left.mpr fun (p : ℝ × ℝ) (h1 : p ∈ Set.Iio t ×ˢ Set.Ici t)
          (h2 : p ∈ Set.Ici t ×ˢ Set.Iio t) ↦ not_le.mpr h1.1 h2.1)
        (measurableSet_Ici.prod measurableSet_Iio),
      Measure.prod_prod, Measure.prod_prod,
      (measure_congr (Iio_ae_eq_Iic' ht)).trans (ofReal_cdf μ t).symm,
      hm2, mul_comm (ENNReal.ofReal (survivalFun μ t)), ← two_mul,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (cdf_nonneg μ t), ENNReal.ofReal_ofNat]
  have hint_eq : ∫ p : ℝ × ℝ, (cdf ν (max p.1 p.2) - cdf ν (min p.1 p.2)) ∂(μ.prod μ) =
      ∫ t : ℝ, 2 * (cdf μ t * survivalFun μ t) ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun p : ℝ × ℝ ↦
        sub_nonneg.mpr (monotone_cdf ν (min_le_max (a := p.1) (b := p.2))))
        (((monotone_cdf ν).measurable.comp (measurable_fst.max measurable_snd)).sub
          ((monotone_cdf ν).measurable.comp
            (measurable_fst.min measurable_snd))).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun t ↦
        mul_nonneg (by norm_num) (mul_nonneg (cdf_nonneg μ t) (survivalFun_nonneg μ t)))
        (((monotone_cdf μ).measurable.mul
          (measurable_survivalFun μ)).const_mul 2).aestronglyMeasurable]
    exact congrArg ENNReal.toReal (hlhs ▸ hrhs ▸ lintegral_lintegral_swap hf_meas.aemeasurable)
  rw [weightedQGini_def, restrict_inter_supportInterval_eq μ ν,
    ← integral_indicator (measurableSet_supportInterval μ)]
  change ∫ t : ℝ, (supportInterval μ).indicator (fun t ↦ cdf μ t * survivalFun μ t) t ∂ν = _
  rw [indicator_supportInterval_cdf_mul_survivalFun, hint_eq, integral_const_mul]; ring

end Theorem5_3AndProposition5_1

end Papers.arxiv_2307_14290
