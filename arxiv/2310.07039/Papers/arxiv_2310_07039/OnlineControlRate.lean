module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Walden Huang, Stephen Roberts,
   Jan-Peter Calliess, "Lipschitz Interpolation: Non-parametric Convergence under Bounded
   Stochastic Noise", arXiv:2310.07039, https://arxiv.org/abs/2310.07039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julien Walden Huang, Stephen Roberts, and Jan-Peter Calliess, "Lipschitz Interpolation:
Non-parametric Convergence under Bounded Stochastic Noise", arXiv:2310.07039 (v1),
https://arxiv.org/abs/2310.07039. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Papers.arxiv_2310_07039.Defs
public import Papers.arxiv_2310_07039.DoeblinSampling
public import Papers.arxiv_2310_07039.MultiNar
public import Papers.arxiv_2310_07039.OnlineLearning
public import Papers.arxiv_2310_07039.RateSequence
public import Papers.arxiv_2310_07039.TechnicalLemmas
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2310_07039.OnlineRate
import Papers.arxiv_2310_07039.SnowflakingCover
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Multi-Dimensional Online and Tracking Convergence Rates

Appendix A convergence-rate guarantees (`autosam.tex:1132-1165`) for causal multi-dimensional
Lipschitz interpolation and closed-loop online trajectory tracking under regular sampling and
multi-dimensional boundary noise, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_07039.IsMultiBoundaryNoise`,
  `Papers.arxiv_2310_07039.isMultiBoundaryNoise_def`,
  `Papers.arxiv_2310_07039.isMultiBoundaryNoise_iff`,
  `Papers.arxiv_2310_07039.IsMultiBoundaryNoise.isMultiNoise`: multi-dimensional boundary noise
  combining `IsMultiNoise` with coordinatewise `IsBoundaryNoise` at exponent `η > 0`.
- `Papers.arxiv_2310_07039.multi_online_convergence_rate`,
  `Papers.arxiv_2310_07039.limsup_multi_online_convergence_rate`: causal expected $\ell^1$
  prediction-error rate `convRateSeq d α η n` on snowflaked `PiLp` input spaces under
  `IsRegularSampling` and `IsMultiBoundaryNoise`.
- `Papers.arxiv_2310_07039.cor_multi_online`: recursive multi-dimensional plant specialization
  (Corollary A.1, `autosam.tex:1136-1143`) with ambient dimension
  `d_y * l + (d_u + 1) * s`.
- `Papers.arxiv_2310_07039.online_tracking_contraction_rate`,
  `Papers.arxiv_2310_07039.online_tracking_spectral_rate`: causal tracking-error convergence
  rates for nonlinear $\ell^1$ contractions and Schur-stable linear recurrences.
- `Papers.arxiv_2310_07039.thm_online_theorem2`,
  `Papers.arxiv_2310_07039.cor_online_theorem2`: closed-loop tracking-error convergence rates
  on `ξ n ω - multiNarOutput f y_init u n ω` (Theorem A.2, `autosam.tex:1152-1159`, and its
  Schur-stable matrix specialization).
- `Papers.arxiv_2310_07039.onlineControlRate_nonvacuity`: joint intended-domain witness
  simultaneously instantiating `cor_multi_online`, `thm_online_theorem2`, and
  `cor_online_theorem2` on a genuine non-constant stochastic plant.

## Source correspondence

- Corollary A.1 (`autosam.tex:1136-1150`): `IsMultiBoundaryNoise`,
  `multi_online_convergence_rate`, `limsup_multi_online_convergence_rate`, `cor_multi_online`.
- Theorem A.2 (`autosam.tex:1152-1164`): `online_tracking_contraction_rate`,
  `online_tracking_spectral_rate`, `thm_online_theorem2`, `cor_online_theorem2`. Note that
  `autosam.tex:1156-1158` writes `e_n - e_*` inside the display by a minor notation slip for the
  tracking error $\zeta_n - \zeta_*$ ($\xi_n - y_n - \zeta_*$) defined in Section 6
  (`autosam.tex:703-705`, `autosam.tex:768-771`); `thm_online_theorem2` states the rate directly
  on the tracking error `ξ n ω - multiNarOutput f y_init u n ω`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open Metric.Snowflaking (toSnowflaking ofSnowflaking)
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2310_07039

/-! ### Multi-Dimensional Boundary Noise -/

section MultiBoundaryNoise

/-- Multi-dimensional boundary noise condition combining `IsMultiNoise` with coordinatewise
`IsBoundaryNoise` at a shared boundary-decay exponent `η > 0`. -/
def IsMultiBoundaryNoise {Ω : Type*} [MeasurableSpace Ω] {l : ℕ}
    (e : ℕ → Ω → Fin l → ℝ) (P : Measure Ω) (ebar : Fin l → ℝ) (η : ℝ) : Prop :=
  IsMultiNoise e P ebar ∧ 0 < η ∧
    ∀ j : Fin l, IsBoundaryNoise (fun k ω ↦ e k ω j) P (ebar j) η

/-- Unfolding identity for `IsMultiBoundaryNoise`. -/
theorem isMultiBoundaryNoise_def {Ω : Type*} [MeasurableSpace Ω] {l : ℕ}
    (e : ℕ → Ω → Fin l → ℝ) (P : Measure Ω) (ebar : Fin l → ℝ) (η : ℝ) :
    IsMultiBoundaryNoise e P ebar η =
      (IsMultiNoise e P ebar ∧ 0 < η ∧
        ∀ j : Fin l, IsBoundaryNoise (fun k ω ↦ e k ω j) P (ebar j) η) := by rfl

/-- Logical equivalence characterizing `IsMultiBoundaryNoise`. -/
@[grind =]
theorem isMultiBoundaryNoise_iff {Ω : Type*} [MeasurableSpace Ω] {l : ℕ}
    (e : ℕ → Ω → Fin l → ℝ) (P : Measure Ω) (ebar : Fin l → ℝ) (η : ℝ) :
    IsMultiBoundaryNoise e P ebar η ↔
      (IsMultiNoise e P ebar ∧ 0 < η ∧
        ∀ j : Fin l, IsBoundaryNoise (fun k ω ↦ e k ω j) P (ebar j) η) := by
  rw [isMultiBoundaryNoise_def]

/-- Projection from `IsMultiBoundaryNoise` to the underlying `IsMultiNoise` property. -/
theorem IsMultiBoundaryNoise.isMultiNoise {Ω : Type*} [MeasurableSpace Ω] {l : ℕ}
    {e : ℕ → Ω → Fin l → ℝ} {P : Measure Ω} {ebar : Fin l → ℝ} {η : ℝ}
    (h : IsMultiBoundaryNoise e P ebar η) : IsMultiNoise e P ebar := by
  rw [isMultiBoundaryNoise_iff] at h; exact h.1

end MultiBoundaryNoise

/-! ### Multi-Dimensional Online Prediction Convergence Rates -/

section MultiOnlineRate

private lemma indep_coord_of_indep_vec {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) {l : ℕ} {e : ℕ → Ω → Fin l → ℝ}
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    (j : Fin l) (k : ℕ) :
    Indep (ℱ k) (MeasurableSpace.comap (fun ω ↦ e k ω j) inferInstance) P := by
  refine indep_of_indep_of_le (he_indep k) le_rfl ?_
  change MeasurableSpace.comap ((fun v : Fin l → ℝ ↦ v j) ∘ e k) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply j).comap_le

private lemma lipschitzOnWith_coord_snow {d l : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧_all : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    {f : PiLp p (fun _ : Fin d ↦ ℝ) → Fin l → ℝ} {Lstar : ℝ≥0}
    (hf : LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁))) (j : Fin l) :
    LipschitzOnWith Lstar ((fun z ↦ f z j) ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ ?_
  have hd := hf.dist_le_mul u hu v hv; dsimp only [Function.comp_def] at hd ⊢
  rw [dist_eq_norm, ← WithLp.toLp_sub, PiLp.norm_eq_of_L1] at hd
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hd; rw [Real.dist_eq]
  exact (Finset.single_le_sum (f := fun m : Fin l ↦ |f (ofSnowflaking u) m -
    f (ofSnowflaking v) m|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans hd

private lemma aemeasurable_coord_snow_pred_err {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration ℕ mΩ) {d l : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧_all : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    (hx_all : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_all)
    {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    {f : PiLp p (fun _ : Fin d ↦ ℝ) → Fin l → ℝ} {Lstar : ℝ≥0}
    (hf : LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)))
    (L : ℝ) (n : ℕ) (j : Fin l) :
    AEMeasurable (fun ω ↦ f (x (n + 1) ω) j -
      multiLipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
        (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ toSnowflaking (x i ω)) (fun i r ↦ f (x i ω) r + e i ω r) L
        (toSnowflaking (x (n + 1) ω)) j) P := by
  obtain ⟨g_ext, hg_lip, hg_eq⟩ := (lipschitzOnWith_coord_snow hα₀ hα₁ hf j).extend_real
  let f_ext : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ := g_ext ∘ toSnowflaking
  have hf_ext_m : Measurable f_ext :=
    (hg_lip.continuous.comp Metric.Snowflaking.continuous_toSnowflaking).measurable
  have he_j : ∀ k, Measurable[ℱ (k + 1)] (fun ω ↦ e k ω j) := fun k ↦
    (measurable_pi_apply j).comp (he_meas k)
  have hceil := aemeasurable_lipschitzCeiling_snow_online (P := P) ℱ hα₀ hα₁
    (Finset.range (n + 1)) (rangeSucc_nonempty n) n hx_meas he_j f_ext hf_ext_m L
  have hfloor := aemeasurable_lipschitzFloor_snow_online (P := P) ℱ hα₀ hα₁
    (Finset.range (n + 1)) (rangeSucc_nonempty n) n hx_meas he_j f_ext hf_ext_m L
  refine ((hf_ext_m.comp_aemeasurable
    ((hx_meas (n + 1)).mono (ℱ.le (n + 1)) le_rfl).aemeasurable).sub
    ((hceil.add hfloor).div_const 2)).congr ?_
  filter_upwards [(eventually_all_finset (Finset.range (n + 2))).mpr fun i _ ↦ hx_all i]
    with ω hxω
  have hval : ∀ z ∈ 𝓧_all, f_ext z = f z j := fun z hz ↦ by
    simpa [f_ext, Metric.Snowflaking.ofSnowflaking_toSnowflaking] using (hg_eq ⟨z, hz, rfl⟩).symm
  have hxn1 := hval _ (hxω (n + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  have hxi : ∀ i ∈ Finset.range (n + 1), f_ext (x i ω) = f (x i ω) j := fun i hi ↦
    hval _ (hxω i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self _))))
  change f_ext (x (n + 1) ω) - (lipschitzCeiling (X := Metric.Snowflaking _ α hα₀ hα₁)
      (Finset.range (n + 1)) (rangeSucc_nonempty n) (fun i ↦ toSnowflaking (x i ω))
      (fun i ↦ f_ext (x i ω) + e i ω j) L (toSnowflaking (x (n + 1) ω)) +
    lipschitzFloor (X := Metric.Snowflaking _ α hα₀ hα₁) (Finset.range (n + 1))
      (rangeSucc_nonempty n) (fun i ↦ toSnowflaking (x i ω))
      (fun i ↦ f_ext (x i ω) + e i ω j) L (toSnowflaking (x (n + 1) ω))) / 2 = _
  rw [multiLipschitzInterp_apply, lipschitzInterp_def, hxn1, lipschitzCeiling_def,
    lipschitzCeiling_def, lipschitzFloor_def, lipschitzFloor_def,
    Finset.inf'_congr (rangeSucc_nonempty n) rfl fun i hi ↦ by rw [hxi i hi],
    Finset.sup'_congr (rangeSucc_nonempty n) rfl fun i hi ↦ by rw [hxi i hi]]

private lemma integrable_abs_coord_snow_pred_err {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration ℕ mΩ) {d l : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {𝓧_all : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    (hbdd_all : Bornology.IsBounded 𝓧_all)
    {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    (hx_all : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_all)
    {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    {ebar : Fin l → ℝ} (hnoise : IsMultiNoise e P ebar)
    {f : PiLp p (fun _ : Fin d ↦ ℝ) → Fin l → ℝ} {Lstar : ℝ≥0} {L : ℝ}
    (hf : LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)))
    (hL : (Lstar : ℝ) ≤ L) (n : ℕ) (j : Fin l) :
    Integrable (fun ω ↦ |f (x (n + 1) ω) j -
      multiLipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
        (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ toSnowflaking (x i ω)) (fun i r ↦ f (x i ω) r + e i ω r) L
        (toSnowflaking (x (n + 1) ω)) j|) P := by
  have : IsProbabilityMeasure P := (isMultiNoise_iff e P ebar).mp hnoise |>.2.1.isProbabilityMeasure
  obtain ⟨D, _, hD⟩ := exists_snowflaked_diam_isBounded hα₀ hα₁ hbdd_all
  have haem := aemeasurable_coord_snow_pred_err ℱ hα₀ hα₁ hx_meas hx_all he_meas hf L n j
  refine Integrable.mono' (integrable_const (ebar j + ((Lstar : ℝ) + L) / 2 * D))
    (continuous_abs.measurable.comp_aemeasurable haem).aestronglyMeasurable ?_
  filter_upwards [(eventually_all_finset (Finset.range (n + 2))).mpr fun i _ ↦ hx_all i,
    (eventually_all_finset (Finset.range (n + 1))).mpr fun i _ ↦
      ((isMultiNoise_iff e P ebar).mp hnoise).2.2.2.1 i j] with ω hxω heω
  rw [Real.norm_of_nonneg (abs_nonneg _), multiLipschitzInterp_apply, abs_sub_comm]
  have hLip : ∀ u ∈ (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)),
      ∀ v ∈ (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)),
        |((fun z ↦ f z j) ∘ ofSnowflaking) u - ((fun z ↦ f z j) ∘ ofSnowflaking) v| ≤
          (Lstar : ℝ) * dist u v := fun u hu v hv ↦ by
    simpa only [Real.dist_eq] using (lipschitzOnWith_coord_snow hα₀ hα₁ hf j).dist_le_mul u hu v hv
  simpa only [Function.comp_def, Metric.Snowflaking.ofSnowflaking_toSnowflaking] using
    abs_lipschitzInterp_sub_le_const (X := Metric.Snowflaking _ α hα₀ hα₁)
      (Finset.range (n + 1)) (rangeSucc_nonempty n)
      (f := (fun z ↦ f z j) ∘ ofSnowflaking) (e := fun i ↦ e i ω j)
      (𝓧 := toSnowflaking '' 𝓧_all) hLip Lstar.coe_nonneg hL
      (fun i hi ↦ abs_le.mpr (heω i hi)) (fun i hi ↦ ⟨x i ω,
        hxω i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self _))), rfl⟩)
      (by rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; exact hD u hu v hv)
      ⟨x (n + 1) ω, hxω (n + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _)), rfl⟩

/-- Under `IsMultiBoundaryNoise`, `IsRegularSampling` on `𝓧bar ⊆ 𝓧_all` satisfying
`HasRegularBallGeom`, and boundedness of `𝓧_all`, the scaled expected $\ell^1$ one-step
prediction error of `multiLipschitzInterp` decays at rate `convRateSeq d α η n` uniformly over
target maps `f` that are `Lstar`-Lipschitz in the $\ell^1$ output norm on the snowflaked domain
(`Lstar ≤ L`). -/
theorem multi_online_convergence_rate {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) {d l : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧_all 𝓧bar : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    (hbdd_all : Bornology.IsBounded 𝓧_all) (hsub_bar : 𝓧bar ⊆ 𝓧_all)
    (h𝓧bar : HasRegularBallGeom 𝓧bar)
    {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    (hx_all : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_all)
    (hreg : IsRegularSampling ℱ x P 𝓧bar)
    {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : Fin l → ℝ} {η : ℝ} (hnoise : IsMultiBoundaryNoise e P ebar η)
    {Lstar : ℝ≥0} {L : ℝ} (hL : (Lstar : ℝ) ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ (f : PiLp p (fun _ : Fin d ↦ ℝ) → Fin l → ℝ),
        LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f ∘ ofSnowflaking)
          (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
        (convRateSeq d α η n)⁻¹ * ∫ ω, (∑ j : Fin l, |f (x (n + 1) ω) j -
          multiLipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (x i ω)) (fun i r ↦ f (x i ω) r + e i ω r) L
            (toSnowflaking (x (n + 1) ω)) j|) ∂P ≤ C := by
  have hcoord_rate : ∀ j : Fin l, ∃ C_j : ℝ, 0 ≤ C_j ∧
      ∀ᶠ n in atTop, ∀ (f_j : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
        LipschitzOnWith Lstar (f_j ∘ ofSnowflaking)
          (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
        (convRateSeq d α η n)⁻¹ * ∫ ω, |f_j (x (n + 1) ω) -
          lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f_j (x i ω) + e i ω j) L
            (toSnowflaking (x (n + 1) ω))| ∂P ≤ C_j := fun j ↦
    online_convergence_rate ℱ hα₀ hα₁ hbdd_all hsub_bar h𝓧bar hx_meas hx_all hreg
      (fun k ↦ (measurable_pi_apply j).comp (he_meas k)) (indep_coord_of_indep_vec ℱ he_indep j)
      (((isMultiBoundaryNoise_iff e P ebar η).mp hnoise).2.2 j) hL
  choose C_vec hC_vec using hcoord_rate
  refine ⟨∑ j : Fin l, C_vec j, Finset.sum_nonneg fun j _ ↦ (hC_vec j).1, ?_⟩
  filter_upwards [(eventually_all_finset (Finset.univ : Finset (Fin l))).mpr
    fun j _ ↦ (hC_vec j).2] with n hn f hf
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_abs_coord_snow_pred_err ℱ hα₀ hα₁
    hbdd_all hx_meas hx_all he_meas hnoise.isMultiNoise hf hL n j, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    simpa only [multiLipschitzInterp_apply] using
      hn j (Finset.mem_univ j) (fun z ↦ f z j) (lipschitzOnWith_coord_snow hα₀ hα₁ hf j)

/-- Asymptotic `Filter.limsup` form of `multi_online_convergence_rate` for each target map `f`
that is `Lstar`-Lipschitz in the $\ell^1$ output norm on the snowflaked domain. -/
theorem limsup_multi_online_convergence_rate {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) {d l : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧_all 𝓧bar : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    (hbdd_all : Bornology.IsBounded 𝓧_all) (hsub_bar : 𝓧bar ⊆ 𝓧_all)
    (h𝓧bar : HasRegularBallGeom 𝓧bar)
    {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    (hx_all : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_all)
    (hreg : IsRegularSampling ℱ x P 𝓧bar)
    {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : Fin l → ℝ} {η : ℝ} (hnoise : IsMultiBoundaryNoise e P ebar η)
    {Lstar : ℝ≥0} {L : ℝ} (hL : (Lstar : ℝ) ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : PiLp p (fun _ : Fin d ↦ ℝ) → Fin l → ℝ),
        LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f ∘ ofSnowflaking)
          (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
        Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (convRateSeq d α η n)⁻¹ *
          ∫ ω, (∑ j : Fin l, |f (x (n + 1) ω) j -
            multiLipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
              (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ toSnowflaking (x i ω)) (fun i r ↦ f (x i ω) r + e i ω r) L
              (toSnowflaking (x (n + 1) ω)) j|) ∂P) ∧
        Filter.limsup (fun n ↦ (convRateSeq d α η n)⁻¹ * ∫ ω, (∑ j : Fin l, |f (x (n + 1) ω) j -
          multiLipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (x i ω)) (fun i r ↦ f (x i ω) r + e i ω r) L
            (toSnowflaking (x (n + 1) ω)) j|) ∂P) atTop ≤ C := by
  obtain ⟨C, hC_nn, hev⟩ := multi_online_convergence_rate ℱ hα₀ hα₁ hbdd_all hsub_bar h𝓧bar
    hx_meas hx_all hreg he_meas he_indep hnoise hL
  refine ⟨C, hC_nn, fun f hf ↦ ⟨⟨C, hev.mono fun _ hn ↦ hn f hf⟩,
    Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop (x := 0)
      (Filter.Eventually.of_forall fun n ↦ mul_nonneg (inv_nonneg.mpr
        (convRateSeq_nonneg d α η n)) (integral_nonneg fun _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))) (hev.mono fun _ hn ↦ hn f hf)⟩⟩

private lemma multiNar_piLp_confinement {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {d_y d_u l s : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ℱ : Filtration ℕ mΩ) {𝒰 : Set (Fin s → ℝ)} (h𝒰 : Bornology.IsBounded 𝒰)
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰)
    {y_init : ℤ → Ω → Fin l → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {M_init : ℝ} (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, ∑ r : Fin l, |y_init i ω r| ≤ M_init)
    {f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ}
    {Lstar : ℝ≥0} {Mstar : ℝ}
    (hf : LipschitzWith Lstar (WithLp.toLp 1 ∘ f ∘ (multiNarPiLpEquiv d_y d_u l s p).symm ∘
      (ofSnowflaking :
        Metric.Snowflaking (PiLp p (fun _ : Fin (d_y * l + (d_u + 1) * s) ↦ ℝ)) α hα₀ hα₁ → _)))
    (hf_bdd : ∀ z, ∑ r : Fin l, |f z r| ≤ Mstar)
    {𝓧bar : Set (PiLp p (fun _ : Fin (d_y * l + (d_u + 1) * s) ↦ ℝ))}
    (h𝓧bar : HasRegularBallGeom 𝓧bar) :
    Continuous f ∧
      (∀ k, Measurable[ℱ k]
        (fun ω ↦ multiNarPiLpEquiv d_y d_u l s p (multiNarState f y_init u k ω))) ∧
      ∃ 𝓧_all : Set (PiLp p (fun _ : Fin (d_y * l + (d_u + 1) * s) ↦ ℝ)),
        Bornology.IsBounded 𝓧_all ∧ 𝓧bar ⊆ 𝓧_all ∧
        ∀ k, ∀ᵐ ω ∂P, multiNarPiLpEquiv d_y d_u l s p (multiNarState f y_init u k ω) ∈ 𝓧_all := by
  let e_nar := multiNarPiLpEquiv d_y d_u l s p
  let d : ℕ := d_y * l + (d_u + 1) * s
  have hf_cont : Continuous f := by
    have hcomp : f = (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin l ↦ ℝ)) ∘
        (WithLp.toLp 1 ∘ f ∘ e_nar.symm ∘
          (ofSnowflaking : Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁ → _)) ∘
        toSnowflaking ∘ e_nar := by
      ext z r; simp [e_nar, Metric.Snowflaking.ofSnowflaking_toSnowflaking]
    rw [hcomp]
    exact (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin l ↦ ℝ)).continuous.comp
      (hf.continuous.comp (Metric.Snowflaking.continuous_toSnowflaking.comp
        (continuous_multiNarPiLpEquiv d_y d_u l s p)))
  have hx_meas : ∀ k, Measurable[ℱ k] (fun ω ↦ e_nar (multiNarState f y_init u k ω)) := fun k ↦
    (continuous_multiNarPiLpEquiv d_y d_u l s p).measurable.comp
      (measurable_multiNarState_and_output ℱ hf_cont.measurable hy_meas hu_meas k).1
  obtain ⟨R_u, hR_u⟩ := h𝒰.subset_closedBall (0 : Fin s → ℝ)
  let B : ℝ := max (max M_init Mstar) (max R_u 0)
  let 𝓧_box : Set (PiLp p (fun _ : Fin d ↦ ℝ)) := {v | ∀ r : Fin d, |v r| ≤ B}
  have hbdd_box : Bornology.IsBounded 𝓧_box :=
    (Metric.isBounded_closedBall (x := (0 : PiLp p (fun _ : Fin d ↦ ℝ))) (r := (d : ℝ) * B)).subset
      fun v hv ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_piLp_le_sum_abs v).trans ((Finset.sum_le_sum fun r _ ↦ hv r).trans_eq (by simp))
  refine ⟨hf_cont, hx_meas, 𝓧_box ∪ 𝓧bar, hbdd_box.union h𝓧bar.1.isBounded,
    Set.subset_union_right, fun k ↦ ?_⟩
  filter_upwards [(Filter.eventually_all_finset (Finset.univ : Finset (Fin d_y))).mpr fun j _ ↦
      hy_bdd ((k : ℤ) - d_y + j),
    (Filter.eventually_all_finset (Finset.univ : Finset (Fin (d_u + 1)))).mpr fun j _ ↦
      hu_ae ((k : ℤ) - d_u + j)] with ω hyiω huω
  refine Or.inl fun r ↦ ?_; rw [multiNarPiLpEquiv_apply]
  cases hr : finSumFinEquiv.symm r with
  | inl idx =>
    rw [multiNarState_def]; dsimp only
    set q := finProdFinEquiv.symm idx; set i : ℤ := (k : ℤ) - d_y + q.1
    by_cases hi : 0 ≤ i
    · simp only [hi, ↓reduceIte, multiNarOutput_eq]
      exact ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q.2)).trans
        (hf_bdd _)).trans ((le_max_right M_init Mstar).trans (le_max_left _ _))
    · simp only [hi, ↓reduceIte]
      exact ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q.2)).trans
        (hyiω q.1 (Finset.mem_univ q.1))).trans ((le_max_left M_init Mstar).trans (le_max_left _ _))
  | inr jdx =>
    rw [multiNarState_def]; dsimp only; set q := finProdFinEquiv.symm jdx
    have hm := hR_u (huω q.1 (Finset.mem_univ q.1))
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact ((norm_le_pi_norm (u _ ω) q.2).trans hm).trans
      ((le_max_left R_u 0).trans (le_max_right _ _))

/-- For the noiseless multi-dimensional recursive plant `y_n = f(x_n)` observed with additive
boundary noise `e_n` (`IsMultiBoundaryNoise e P ebar η`) under bounded control space `𝒰`, bounded
snowflaked `Lstar`-Lipschitz dynamics `f` (`Lstar ≤ L`), and `IsRegularSampling` on `𝓧bar`
satisfying `HasRegularBallGeom`, the scaled expected $\ell^1$ one-step prediction error has finite
`Filter.limsup` at rate `convRateSeq (d_y * l + (d_u + 1) * s) α η n`. -/
theorem cor_multi_online {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (d_y d_u l s : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝒰 : Set (Fin s → ℝ)} (h𝒰 : Bornology.IsBounded 𝒰)
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰)
    {y_init : ℤ → Ω → Fin l → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {M_init : ℝ} (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, ∑ r : Fin l, |y_init i ω r| ≤ M_init)
    {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : Fin l → ℝ} {η : ℝ} (hnoise : IsMultiBoundaryNoise e P ebar η)
    {f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ}
    {Lstar : ℝ≥0} {Mstar L : ℝ}
    (hf : LipschitzWith Lstar (WithLp.toLp 1 ∘ f ∘ (multiNarPiLpEquiv d_y d_u l s p).symm ∘
      (ofSnowflaking :
        Metric.Snowflaking (PiLp p (fun _ : Fin (d_y * l + (d_u + 1) * s) ↦ ℝ)) α hα₀ hα₁ → _)))
    (hf_bdd : ∀ z, ∑ r : Fin l, |f z r| ≤ Mstar) (hL : (Lstar : ℝ) ≤ L)
    {𝓧bar : Set (PiLp p (fun _ : Fin (d_y * l + (d_u + 1) * s) ↦ ℝ))}
    (h𝓧bar : HasRegularBallGeom 𝓧bar)
    (hreg : IsRegularSampling ℱ
      (fun k ω ↦ multiNarPiLpEquiv d_y d_u l s p (multiNarState f y_init u k ω)) P 𝓧bar) :
    ∃ C : ℝ, 0 ≤ C ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ (convRateSeq (d_y * l + (d_u + 1) * s) α η n)⁻¹ *
        ∫ ω, (∑ j : Fin l, |f (multiNarState f y_init u (n + 1) ω) j -
          multiLipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (multiNarPiLpEquiv d_y d_u l s p
              (multiNarState f y_init u i ω)))
            (fun i r ↦ multiNarOutput f y_init u i ω r + e i ω r) L
            (toSnowflaking (multiNarPiLpEquiv d_y d_u l s p
              (multiNarState f y_init u (n + 1) ω))) j|) ∂P) ∧
      Filter.limsup (fun n ↦ (convRateSeq (d_y * l + (d_u + 1) * s) α η n)⁻¹ *
        ∫ ω, (∑ j : Fin l, |f (multiNarState f y_init u (n + 1) ω) j -
          multiLipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ toSnowflaking (multiNarPiLpEquiv d_y d_u l s p
              (multiNarState f y_init u i ω)))
            (fun i r ↦ multiNarOutput f y_init u i ω r + e i ω r) L
            (toSnowflaking (multiNarPiLpEquiv d_y d_u l s p
              (multiNarState f y_init u (n + 1) ω))) j|) ∂P) atTop ≤ C := by
  obtain ⟨_, hx_meas, 𝓧_all, hbdd_all, hsub_bar, hx_all⟩ :=
    multiNar_piLp_confinement p hα₀ hα₁ ℱ h𝒰 hu_meas hu_ae hy_meas hy_bdd hf hf_bdd h𝓧bar
  obtain ⟨C, hC_nn, hlim⟩ := limsup_multi_online_convergence_rate ℱ hα₀ hα₁ hbdd_all hsub_bar
    h𝓧bar hx_meas hx_all hreg he_meas he_indep hnoise hL
  exact ⟨C, hC_nn, by
    simpa only [Function.comp_def, Equiv.symm_apply_apply, multiNarOutput_eq] using
      hlim (f ∘ (multiNarPiLpEquiv d_y d_u l s p).symm) hf.lipschitzOnWith⟩

end MultiOnlineRate

/-! ### Closed-Loop Online Tracking Convergence Rates -/

section OnlineTrackingRate

private noncomputable def auxContractionSeq {Ω : Type*} {l : ℕ}
    (ζ₀ : Ω → Fin l → ℝ) (φ : (Fin l → ℝ) → (Fin l → ℝ))
    (d_pred : ℕ → Ω → Fin l → ℝ) : ℕ → Ω → Fin l → ℝ
  | 0, ω => ζ₀ ω
  | n + 1, ω => φ (auxContractionSeq ζ₀ φ d_pred n ω) + d_pred n ω

private noncomputable def auxLinearSeq {Ω : Type*} {l_ζ l : ℕ}
    (ζ₀ : Ω → Fin l_ζ → ℝ) (M : Matrix (Fin l_ζ) (Fin l_ζ) ℝ)
    (B_d : Matrix (Fin l_ζ) (Fin l) ℝ) (d_pred : ℕ → Ω → Fin l → ℝ) : ℕ → Ω → Fin l_ζ → ℝ
  | 0, ω => ζ₀ ω
  | n + 1, ω => M *ᵥ auxLinearSeq ζ₀ M B_d d_pred n ω + B_d *ᵥ d_pred n ω

private lemma continuous_of_l1_contraction {l : ℕ} {φ : (Fin l → ℝ) → (Fin l → ℝ)} {lam : ℝ}
    (hlam₀ : 0 ≤ lam)
    (hφ : ∀ u v : Fin l → ℝ, ∑ j : Fin l, |φ u j - φ v j| ≤ lam * ∑ j : Fin l, |u j - v j|) :
    Continuous φ := by
  refine continuous_pi fun j ↦ (LipschitzWith.of_dist_le_mul
    (K := ⟨lam * l, mul_nonneg hlam₀ (Nat.cast_nonneg l)⟩) fun u v ↦ ?_).continuous
  rw [Real.dist_eq]
  calc |φ u j - φ v j|
      ≤ ∑ m : Fin l, |φ u m - φ v m| := Finset.single_le_sum
        (f := fun m : Fin l ↦ |φ u m - φ v m|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    _ ≤ lam * ∑ m : Fin l, |u m - v m| := hφ u v
    _ ≤ lam * ∑ _ : Fin l, dist u v := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun m _ ↦ by simpa [Real.dist_eq] using dist_le_pi_dist u v m) hlam₀
    _ = ((⟨lam * l, mul_nonneg hlam₀ (Nat.cast_nonneg l)⟩ : ℝ≥0) : ℝ) * dist u v := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma limsup_scaled_le_of_eventually_le {d : ℕ} {α η B : ℝ} {q q' : ℕ → ℝ}
    (hq_nn : ∀ n, 0 ≤ q n) (heq : ∀ n, q n = q' n)
    (hev : ∀ᶠ n in atTop, q' n ≤ B * convRateSeq d α η n) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (convRateSeq d α η n)⁻¹ * q n) ∧
      Filter.limsup (fun n ↦ (convRateSeq d α η n)⁻¹ * q n) atTop ≤ B := by
  have hev' : ∀ᶠ n in atTop, (convRateSeq d α η n)⁻¹ * q n ≤ B := by
    filter_upwards [hev, eventually_ge_atTop 2] with n hn hn2
    rw [heq n, inv_mul_le_iff₀ (convRateSeq_pos_of_two_le d (α := α) (η := η) hn2), mul_comm]
    exact hn
  exact ⟨⟨B, hev'⟩, Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop (x := 0)
    (Filter.Eventually.of_forall fun n ↦
      mul_nonneg (inv_nonneg.mpr (convRateSeq_nonneg d α η n)) (hq_nn n))) hev'⟩

private lemma d_pred_integrable_and_rate {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) {d l : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧_all 𝓧bar : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    (hbdd_all : Bornology.IsBounded 𝓧_all) (hsub_bar : 𝓧bar ⊆ 𝓧_all)
    (h𝓧bar : HasRegularBallGeom 𝓧bar)
    {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    (hx_all : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_all) (hreg : IsRegularSampling ℱ x P 𝓧bar)
    {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : Fin l → ℝ} {η : ℝ} (hnoise : IsMultiBoundaryNoise e P ebar η)
    {f : PiLp p (fun _ : Fin d ↦ ℝ) → Fin l → ℝ} {Lstar : ℝ≥0} {L : ℝ}
    (hf : LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)))
    (hL : (Lstar : ℝ) ≤ L) :
    let d_pred : ℕ → Ω → Fin l → ℝ := fun n ω ↦ f (x (n + 1) ω) -
      multiLipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
        (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ toSnowflaking (x i ω)) (fun i r ↦ f (x i ω) r + e i ω r) L
        (toSnowflaking (x (n + 1) ω))
    (∀ n, AEMeasurable (d_pred n) P) ∧
      (∀ n, Integrable (fun ω ↦ ∑ j : Fin l, |d_pred n ω j|) P) ∧
      (∃ C : ℝ, ∀ᶠ n in atTop,
        ∫ ω, (∑ j : Fin l, |d_pred n ω j|) ∂P ≤ C * convRateSeq d α η n) := by
  intro d_pred
  refine ⟨fun n ↦ aemeasurable_pi_iff.mpr fun j ↦
      aemeasurable_coord_snow_pred_err ℱ hα₀ hα₁ hx_meas hx_all he_meas hf L n j,
    fun n ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_abs_coord_snow_pred_err ℱ hα₀ hα₁ hbdd_all hx_meas hx_all he_meas
        hnoise.isMultiNoise hf hL n j, ?_⟩
  obtain ⟨C, _, hev_C⟩ := multi_online_convergence_rate ℱ hα₀ hα₁ hbdd_all hsub_bar h𝓧bar
    hx_meas hx_all hreg he_meas he_indep hnoise hL
  refine ⟨C, ?_⟩
  filter_upwards [hev_C, eventually_ge_atTop 2] with n hn hn2
  have ha_pos := convRateSeq_pos_of_two_le d (α := α) (η := η) hn2
  have hmul := mul_le_mul_of_nonneg_right (hn f hf) ha_pos.le
  rwa [inv_mul_eq_div, div_mul_cancel₀ _ ha_pos.ne'] at hmul

/-- Causal tracking-error convergence rate under an $\ell^1$ contraction `φ` (`0 ≤ lam_φ < 1`,
`φ ζ_star = ζ_star`), `IsRegularSampling`, and `IsMultiBoundaryNoise`: when `ζ` satisfies the
almost-sure perturbed recurrence driven by the `multiLipschitzInterp` prediction error, the scaled
expected $\ell^1$ tracking error has finite `Filter.limsup` at rate `convRateSeq d α η n`. -/
theorem online_tracking_contraction_rate {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) {d l : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧_all 𝓧bar : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    (hbdd_all : Bornology.IsBounded 𝓧_all) (hsub_bar : 𝓧bar ⊆ 𝓧_all)
    (h𝓧bar : HasRegularBallGeom 𝓧bar)
    {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    (hx_all : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_all)
    (hreg : IsRegularSampling ℱ x P 𝓧bar)
    {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : Fin l → ℝ} {η : ℝ} (hnoise : IsMultiBoundaryNoise e P ebar η)
    {f : PiLp p (fun _ : Fin d ↦ ℝ) → Fin l → ℝ} {Lstar : ℝ≥0} {L : ℝ}
    (hf : LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)))
    (hL : (Lstar : ℝ) ≤ L)
    {φ : (Fin l → ℝ) → (Fin l → ℝ)} {ζ_star : Fin l → ℝ} {lam_φ : ℝ}
    (hlam₀ : 0 ≤ lam_φ) (hlam₁ : lam_φ < 1)
    (hφ_lip : ∀ u v : Fin l → ℝ,
      ∑ j : Fin l, |φ u j - φ v j| ≤ lam_φ * ∑ j : Fin l, |u j - v j|)
    (hφ_fix : φ ζ_star = ζ_star)
    {ζ : ℕ → Ω → Fin l → ℝ} (hζ₀_meas : AEMeasurable (ζ 0) P)
    (hint₀ : Integrable (fun ω ↦ ∑ j : Fin l, |ζ 0 ω j - ζ_star j|) P)
    (hrec : ∀ n, ∀ᵐ ω ∂P, ζ (n + 1) ω = φ (ζ n ω) +
      (f (x (n + 1) ω) - multiLipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
        (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ toSnowflaking (x i ω)) (fun i r ↦ f (x i ω) r + e i ω r) L
        (toSnowflaking (x (n + 1) ω)))) :
    ∃ B : ℝ, 0 ≤ B ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (convRateSeq d α η n)⁻¹ *
        ∫ ω, (∑ j : Fin l, |ζ n ω j - ζ_star j|) ∂P) ∧
      Filter.limsup (fun n ↦ (convRateSeq d α η n)⁻¹ *
        ∫ ω, (∑ j : Fin l, |ζ n ω j - ζ_star j|) ∂P) atTop ≤ B := by
  let d_pred : ℕ → Ω → Fin l → ℝ := fun n ω ↦ f (x (n + 1) ω) -
    multiLipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
      (Finset.range (n + 1)) (rangeSucc_nonempty n)
      (fun i ↦ toSnowflaking (x i ω)) (fun i r ↦ f (x i ω) r + e i ω r) L
      (toSnowflaking (x (n + 1) ω))
  let ζ' := auxContractionSeq (ζ 0) φ d_pred
  have hζ_ae : ∀ n, ∀ᵐ ω ∂P, ζ n ω = ζ' n ω := fun n ↦ by
    induction n with
    | zero => exact Filter.Eventually.of_forall fun _ ↦ rfl
    | succ n ih => filter_upwards [ih, hrec n] with ω h1 h2; rw [h2, h1]; rfl
  obtain ⟨haem_d, hint_d, hb_rate⟩ := d_pred_integrable_and_rate ℱ hα₀ hα₁ hbdd_all hsub_bar
    h𝓧bar hx_meas hx_all hreg he_meas he_indep hnoise hf hL
  have hφ_m : Measurable φ := (continuous_of_l1_contraction hlam₀ hφ_lip).measurable
  have hζ'_aem : ∀ n, AEMeasurable (ζ' n) P := fun n ↦ by
    induction n with
    | zero => exact hζ₀_meas | succ _ ih => exact (hφ_m.comp_aemeasurable ih).add (haem_d _)
  have hpt_step : ∀ n ω, (∑ j : Fin l, |ζ' (n + 1) ω j - ζ_star j|) ≤
      lam_φ * (∑ j : Fin l, |ζ' n ω j - ζ_star j|) + ∑ j : Fin l, |d_pred n ω j| := fun n ω ↦ by
    calc ∑ j : Fin l, |ζ' (n + 1) ω j - ζ_star j|
        = ∑ j : Fin l, |(φ (ζ' n ω) j - φ ζ_star j) + d_pred n ω j| :=
          Finset.sum_congr rfl fun j _ ↦ by
            change |φ (ζ' n ω) j + d_pred n ω j - ζ_star j| = _
            rw [congr_fun hφ_fix j]; ring_nf
      _ ≤ (∑ j : Fin l, |φ (ζ' n ω) j - φ ζ_star j|) + ∑ j : Fin l, |d_pred n ω j| := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _
      _ ≤ lam_φ * (∑ j : Fin l, |ζ' n ω j - ζ_star j|) + ∑ j : Fin l, |d_pred n ω j| :=
          add_le_add (hφ_lip (ζ' n ω) ζ_star) le_rfl
  have hint_ζ' : ∀ n, Integrable (fun ω ↦ ∑ j : Fin l, |ζ' n ω j - ζ_star j|) P := fun n ↦ by
    induction n with
    | zero => exact hint₀
    | succ n ih =>
      refine Integrable.mono' ((ih.const_mul lam_φ).add (hint_d n))
        (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
          continuous_abs.measurable.comp_aemeasurable (((measurable_pi_apply j).comp_aemeasurable
            (hζ'_aem (n + 1))).sub_const (ζ_star j))).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]; exact hpt_step n ω
  let z : ℕ → ℝ := fun n ↦ ∫ ω, (∑ j : Fin l, |ζ' n ω j - ζ_star j|) ∂P
  let b : ℕ → ℝ := fun n ↦ ∫ ω, (∑ j : Fin l, |d_pred n ω j|) ∂P
  have hz_rec : ∀ n, z (n + 1) ≤ lam_φ * z n + b n := fun n ↦
    (integral_mono (hint_ζ' (n + 1)) (((hint_ζ' n).const_mul lam_φ).add (hint_d n))
      (hpt_step n)).trans_eq (by
        dsimp only [Pi.add_apply]
        rw [integral_add ((hint_ζ' n).const_mul lam_φ) (hint_d n), integral_const_mul])
  obtain ⟨B, hB_nn, hev_B⟩ := exists_eventually_le_mul_of_le_mul_add (z := z) (b := b)
    (fun _ ↦ integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    hlam₀ hlam₁ hz_rec ((eventually_ge_atTop 2).mono fun _ hn ↦ convRateSeq_pos_of_two_le d hn)
    (tendsto_convRateSeq_div_succ d α η) hb_rate
  exact ⟨B, hB_nn, limsup_scaled_le_of_eventually_le
    (fun _ ↦ integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (fun n ↦ integral_congr_ae ((hζ_ae n).mono fun _ hω ↦ by dsimp only; rw [hω])) hev_B⟩

private lemma matrix_mulVec_l1_le {l_ζ l : ℕ} (B_d : Matrix (Fin l_ζ) (Fin l) ℝ)
    (v : Fin l → ℝ) :
    ∑ j : Fin l_ζ, |(B_d *ᵥ v) j| ≤
      (∑ j : Fin l_ζ, ∑ r : Fin l, |B_d j r|) * ∑ r : Fin l, |v r| := by
  let K_B : ℝ := ∑ j : Fin l_ζ, ∑ r : Fin l, |B_d j r|
  have hrow : ∀ r : Fin l, (∑ j : Fin l_ζ, |B_d j r|) ≤ K_B := fun r ↦ by
    dsimp only [K_B]; rw [Finset.sum_comm]
    exact Finset.single_le_sum (f := fun r' : Fin l ↦ ∑ j : Fin l_ζ, |B_d j r'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
  calc ∑ j : Fin l_ζ, |(B_d *ᵥ v) j|
      ≤ ∑ j : Fin l_ζ, ∑ r : Fin l, |B_d j r| * |v r| := Finset.sum_le_sum fun j _ ↦ by
        rw [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; simp_rw [abs_mul]; exact le_rfl
    _ = ∑ r : Fin l, (∑ j : Fin l_ζ, |B_d j r|) * |v r| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ r : Fin l, K_B * |v r| :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hrow r) (abs_nonneg _)
    _ = K_B * ∑ r : Fin l, |v r| := (Finset.mul_sum _ _ _).symm

/-- Causal tracking-error convergence rate for a Schur-stable linear state transition matrix `M`
(`matrixSpectralRadius M < 1`) and disturbance matrix `B_d` driven by the `multiLipschitzInterp`
prediction error under `IsRegularSampling` and `IsMultiBoundaryNoise`. -/
theorem online_tracking_spectral_rate {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) {d l l_ζ : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧_all 𝓧bar : Set (PiLp p (fun _ : Fin d ↦ ℝ))}
    (hbdd_all : Bornology.IsBounded 𝓧_all) (hsub_bar : 𝓧bar ⊆ 𝓧_all)
    (h𝓧bar : HasRegularBallGeom 𝓧bar)
    {x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    (hx_all : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_all)
    (hreg : IsRegularSampling ℱ x P 𝓧bar)
    {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : Fin l → ℝ} {η : ℝ} (hnoise : IsMultiBoundaryNoise e P ebar η)
    {f : PiLp p (fun _ : Fin d ↦ ℝ) → Fin l → ℝ} {Lstar : ℝ≥0} {L : ℝ}
    (hf : LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧_all : Set (Metric.Snowflaking _ α hα₀ hα₁)))
    (hL : (Lstar : ℝ) ≤ L)
    {M : Matrix (Fin l_ζ) (Fin l_ζ) ℝ} (hM : matrixSpectralRadius M < 1)
    (B_d : Matrix (Fin l_ζ) (Fin l) ℝ)
    {ζ : ℕ → Ω → Fin l_ζ → ℝ}
    (hζ₀_meas : AEMeasurable (ζ 0) P)
    (hint₀ : Integrable (fun ω ↦ ∑ j : Fin l_ζ, |ζ 0 ω j|) P)
    (hrec : ∀ n, ∀ᵐ ω ∂P, ζ (n + 1) ω = M *ᵥ ζ n ω + B_d *ᵥ
      (f (x (n + 1) ω) - multiLipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
        (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ toSnowflaking (x i ω)) (fun i r ↦ f (x i ω) r + e i ω r) L
        (toSnowflaking (x (n + 1) ω)))) :
    ∃ B : ℝ, 0 ≤ B ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (convRateSeq d α η n)⁻¹ *
        ∫ ω, (∑ j : Fin l_ζ, |ζ n ω j|) ∂P) ∧
      Filter.limsup (fun n ↦ (convRateSeq d α η n)⁻¹ *
        ∫ ω, (∑ j : Fin l_ζ, |ζ n ω j|) ∂P) atTop ≤ B := by
  let d_pred : ℕ → Ω → Fin l → ℝ := fun n ω ↦ f (x (n + 1) ω) -
    multiLipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
      (Finset.range (n + 1)) (rangeSucc_nonempty n)
      (fun i ↦ toSnowflaking (x i ω)) (fun i r ↦ f (x i ω) r + e i ω r) L
      (toSnowflaking (x (n + 1) ω))
  let ζ' := auxLinearSeq (ζ 0) M B_d d_pred
  let d' : ℕ → Ω → Fin l_ζ → ℝ := fun n ω ↦ B_d *ᵥ d_pred n ω
  have hζ_ae : ∀ n, ∀ᵐ ω ∂P, ζ n ω = ζ' n ω := fun n ↦ by
    induction n with
    | zero => exact Filter.Eventually.of_forall fun _ ↦ rfl
    | succ n ih => filter_upwards [ih, hrec n] with ω h1 h2; rw [h2, h1]; rfl
  let K_B : ℝ := ∑ j : Fin l_ζ, ∑ r : Fin l, |B_d j r|
  have hK_B_nn : 0 ≤ K_B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB_cont : Continuous (fun v : Fin l → ℝ ↦ B_d *ᵥ v) := by fun_prop
  obtain ⟨haem_d, hint_d, C_b, hev_Cb⟩ := d_pred_integrable_and_rate ℱ hα₀ hα₁ hbdd_all hsub_bar
    h𝓧bar hx_meas hx_all hreg he_meas he_indep hnoise hf hL
  have hint_d' : ∀ n, Integrable (fun ω ↦ ∑ j : Fin l_ζ, |d' n ω j|) P := fun n ↦ by
    refine Integrable.mono' ((hint_d n).const_mul K_B)
      (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        continuous_abs.measurable.comp_aemeasurable ((measurable_pi_apply j).comp_aemeasurable
          (hB_cont.measurable.comp_aemeasurable (haem_d n)))).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    exact matrix_mulVec_l1_le B_d (d_pred n ω)
  have hd'_rate : ∃ C_d : ℝ, ∀ᶠ n in atTop,
      ∫ ω, (∑ j : Fin l_ζ, |d' n ω j|) ∂P ≤ C_d * convRateSeq d α η n := by
    refine ⟨K_B * C_b, hev_Cb.mono fun n hn ↦ ?_⟩
    calc ∫ ω, (∑ j : Fin l_ζ, |d' n ω j|) ∂P
        ≤ ∫ ω, K_B * (∑ r : Fin l, |d_pred n ω r|) ∂P :=
          integral_mono (hint_d' n) ((hint_d n).const_mul K_B) fun ω ↦
            matrix_mulVec_l1_le B_d (d_pred n ω)
      _ = K_B * ∫ ω, (∑ r : Fin l, |d_pred n ω r|) ∂P := integral_const_mul _ _
      _ ≤ K_B * (C_b * convRateSeq d α η n) := mul_le_mul_of_nonneg_left hn hK_B_nn
      _ = (K_B * C_b) * convRateSeq d α η n := (mul_assoc _ _ _).symm
  obtain ⟨B, hB_nn, hev_B⟩ :=
    exists_eventually_l1_expectation_le_mul_of_matrixSpectralRadius_lt_one
      (ζ := ζ') (d := d') (a := convRateSeq d α η) (fun _ _ ↦ rfl) hM
      hζ₀_meas hint₀ (fun n ↦ hB_cont.measurable.comp_aemeasurable (haem_d n)) hint_d'
      ((eventually_ge_atTop 2).mono fun _ hn ↦ convRateSeq_pos_of_two_le d hn)
      (tendsto_convRateSeq_div_succ d α η) hd'_rate
  exact ⟨B, hB_nn, limsup_scaled_le_of_eventually_le
    (fun _ ↦ integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (fun n ↦ integral_congr_ae ((hζ_ae n).mono fun _ hω ↦ by dsimp only; rw [hω])) hev_B⟩

private lemma integrable_init_nar_err {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {d_y d_u l s : ℕ}
    {f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ} (hf : Continuous f)
    {Mstar : ℝ} (hf_bdd : ∀ z, ∑ r : Fin l, |f z r| ≤ Mstar)
    {y_init : ℤ → Ω → Fin l → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    {ξ₀ : Ω → Fin l → ℝ} (hξ₀_meas : Measurable[ℱ 0] ξ₀)
    {M_ξ : ℝ} (hξ₀_bdd : ∀ᵐ ω ∂P, ∑ r : Fin l, |ξ₀ ω r| ≤ M_ξ) (ζ_star : Fin l → ℝ) :
    Measurable (fun ω ↦ ξ₀ ω - multiNarOutput f y_init u 0 ω) ∧
      Integrable (fun ω ↦
        ∑ j : Fin l, |(ξ₀ ω - multiNarOutput f y_init u 0 ω) j - ζ_star j|) P := by
  have hζ₀_m : Measurable (fun ω ↦ ξ₀ ω - multiNarOutput f y_init u 0 ω) :=
    (hξ₀_meas.mono (ℱ.le 0) le_rfl).sub (((measurable_multiNarState_and_output ℱ hf.measurable
      hy_meas hu_meas 0).2).mono (ℱ.le 0) le_rfl)
  refine ⟨hζ₀_m, Integrable.mono' (integrable_const (M_ξ + Mstar + ∑ j : Fin l, |ζ_star j|))
    (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ continuous_abs.measurable.comp_aemeasurable
      (((measurable_pi_apply j).comp hζ₀_m).aemeasurable.sub_const
        (ζ_star j))).aestronglyMeasurable ?_⟩
  filter_upwards [hξ₀_bdd] with ω hξω
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  calc ∑ j : Fin l, |(ξ₀ ω - multiNarOutput f y_init u 0 ω) j - ζ_star j|
      ≤ ∑ j : Fin l, (|ξ₀ ω j| + |multiNarOutput f y_init u 0 ω j| + |ζ_star j|) :=
        Finset.sum_le_sum fun j _ ↦ by
          have h1 := abs_sub (ξ₀ ω j - multiNarOutput f y_init u 0 ω j) (ζ_star j)
          have h2 := abs_sub (ξ₀ ω j) (multiNarOutput f y_init u 0 ω j)
          dsimp only [Pi.sub_apply]; linarith
    _ = (∑ j : Fin l, |ξ₀ ω j|) + (∑ j : Fin l, |f (multiNarState f y_init u 0 ω) j|) +
          ∑ j : Fin l, |ζ_star j| := by simp only [Finset.sum_add_distrib, multiNarOutput_eq]
    _ ≤ M_ξ + Mstar + ∑ j : Fin l, |ζ_star j| := add_le_add (add_le_add hξω (hf_bdd _)) le_rfl

/-- Closed-loop trajectory tracking convergence rate for the noiseless multi-dimensional plant
`y_n = f(x_n)` with bounded adapted reference `ξ_n` and $\ell^1$ error contraction `φ`
(`0 ≤ lam_φ < 1`, `φ ζ_star = ζ_star`) under `IsMultiBoundaryNoise` and `IsRegularSampling`:
the scaled expected $\ell^1$ tracking error `ξ n ω - multiNarOutput f y_init u n ω - ζ_star` has
finite `Filter.limsup` at rate `convRateSeq (d_y * l + (d_u + 1) * s) α η n`. -/
theorem thm_online_theorem2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (d_y d_u l s : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝒰 : Set (Fin s → ℝ)} (h𝒰 : Bornology.IsBounded 𝒰)
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰)
    {y_init : ℤ → Ω → Fin l → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {M_init : ℝ} (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, ∑ r : Fin l, |y_init i ω r| ≤ M_init)
    {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : Fin l → ℝ} {η : ℝ} (hnoise : IsMultiBoundaryNoise e P ebar η)
    {f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ}
    {Lstar : ℝ≥0} {Mstar L : ℝ}
    (hf : LipschitzWith Lstar (WithLp.toLp 1 ∘ f ∘ (multiNarPiLpEquiv d_y d_u l s p).symm ∘
      (ofSnowflaking :
        Metric.Snowflaking (PiLp p (fun _ : Fin (d_y * l + (d_u + 1) * s) ↦ ℝ)) α hα₀ hα₁ → _)))
    (hf_bdd : ∀ z, ∑ r : Fin l, |f z r| ≤ Mstar) (hL : (Lstar : ℝ) ≤ L)
    {𝓧bar : Set (PiLp p (fun _ : Fin (d_y * l + (d_u + 1) * s) ↦ ℝ))}
    (h𝓧bar : HasRegularBallGeom 𝓧bar)
    (hreg : IsRegularSampling ℱ
      (fun k ω ↦ multiNarPiLpEquiv d_y d_u l s p (multiNarState f y_init u k ω)) P 𝓧bar)
    {ξ : ℕ → Ω → Fin l → ℝ} (hξ_meas : ∀ k, Measurable[ℱ k] (ξ k))
    {M_ξ : ℝ} (hξ_bdd : ∀ k, ∀ᵐ ω ∂P, ∑ r : Fin l, |ξ k ω r| ≤ M_ξ)
    {φ : (Fin l → ℝ) → (Fin l → ℝ)} {ζ_star : Fin l → ℝ} {lam_φ : ℝ}
    (hlam₀ : 0 ≤ lam_φ) (hlam₁ : lam_φ < 1)
    (hφ_lip : ∀ v w : Fin l → ℝ,
      ∑ j : Fin l, |φ v j - φ w j| ≤ lam_φ * ∑ j : Fin l, |v j - w j|)
    (hφ_fix : φ ζ_star = ζ_star)
    (hrec : ∀ n, ∀ᵐ ω ∂P,
      ξ (n + 1) ω - multiNarOutput f y_init u (n + 1) ω =
        φ (ξ n ω - multiNarOutput f y_init u n ω) +
          (f (multiNarState f y_init u (n + 1) ω) -
            multiLipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
              (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ toSnowflaking (multiNarPiLpEquiv d_y d_u l s p
                (multiNarState f y_init u i ω)))
              (fun i r ↦ multiNarOutput f y_init u i ω r + e i ω r) L
              (toSnowflaking (multiNarPiLpEquiv d_y d_u l s p
                (multiNarState f y_init u (n + 1) ω))))) :
    ∃ B : ℝ, 0 ≤ B ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ (convRateSeq (d_y * l + (d_u + 1) * s) α η n)⁻¹ *
          ∫ ω, (∑ j : Fin l,
            |(ξ n ω - multiNarOutput f y_init u n ω) j - ζ_star j|) ∂P) ∧
      Filter.limsup (fun n ↦ (convRateSeq (d_y * l + (d_u + 1) * s) α η n)⁻¹ *
        ∫ ω, (∑ j : Fin l,
          |(ξ n ω - multiNarOutput f y_init u n ω) j - ζ_star j|) ∂P) atTop ≤ B := by
  have : IsProbabilityMeasure P :=
    (isMultiNoise_iff e P ebar).mp hnoise.isMultiNoise |>.2.1.isProbabilityMeasure
  obtain ⟨hf_cont, hx_meas, 𝓧_all, hbdd_all, hsub_bar, hx_all⟩ :=
    multiNar_piLp_confinement p hα₀ hα₁ ℱ h𝒰 hu_meas hu_ae hy_meas hy_bdd hf hf_bdd h𝓧bar
  obtain ⟨hζ₀_m, hint₀⟩ := integrable_init_nar_err ℱ hf_cont hf_bdd hy_meas hu_meas
    (hξ_meas 0) (hξ_bdd 0) ζ_star
  exact online_tracking_contraction_rate ℱ hα₀ hα₁ hbdd_all hsub_bar h𝓧bar hx_meas hx_all hreg
    he_meas he_indep hnoise (f := f ∘ (multiNarPiLpEquiv d_y d_u l s p).symm)
    hf.lipschitzOnWith hL hlam₀ hlam₁ hφ_lip hφ_fix hζ₀_m.aemeasurable hint₀ fun n ↦ by
      simpa only [Function.comp_def, Equiv.symm_apply_apply, multiNarOutput_eq] using hrec n

/-- Schur-stable linear matrix specialization of `thm_online_theorem2`: when the tracking error
`ξ n ω - multiNarOutput f y_init u n ω` satisfies `ζ_{n+1} = M *ᵥ ζ_n + d_pred_n` with
`matrixSpectralRadius M < 1`, its scaled expected $\ell^1$ norm has finite `Filter.limsup` at rate
`convRateSeq (d_y * l + (d_u + 1) * s) α η n`. -/
theorem cor_online_theorem2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (d_y d_u l s : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝒰 : Set (Fin s → ℝ)} (h𝒰 : Bornology.IsBounded 𝒰)
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰)
    {y_init : ℤ → Ω → Fin l → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {M_init : ℝ} (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, ∑ r : Fin l, |y_init i ω r| ≤ M_init)
    {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : Fin l → ℝ} {η : ℝ} (hnoise : IsMultiBoundaryNoise e P ebar η)
    {f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ}
    {Lstar : ℝ≥0} {Mstar L : ℝ}
    (hf : LipschitzWith Lstar (WithLp.toLp 1 ∘ f ∘ (multiNarPiLpEquiv d_y d_u l s p).symm ∘
      (ofSnowflaking :
        Metric.Snowflaking (PiLp p (fun _ : Fin (d_y * l + (d_u + 1) * s) ↦ ℝ)) α hα₀ hα₁ → _)))
    (hf_bdd : ∀ z, ∑ r : Fin l, |f z r| ≤ Mstar) (hL : (Lstar : ℝ) ≤ L)
    {𝓧bar : Set (PiLp p (fun _ : Fin (d_y * l + (d_u + 1) * s) ↦ ℝ))}
    (h𝓧bar : HasRegularBallGeom 𝓧bar)
    (hreg : IsRegularSampling ℱ
      (fun k ω ↦ multiNarPiLpEquiv d_y d_u l s p (multiNarState f y_init u k ω)) P 𝓧bar)
    {ξ : ℕ → Ω → Fin l → ℝ} (hξ_meas : ∀ k, Measurable[ℱ k] (ξ k))
    {M_ξ : ℝ} (hξ_bdd : ∀ k, ∀ᵐ ω ∂P, ∑ r : Fin l, |ξ k ω r| ≤ M_ξ)
    {M : Matrix (Fin l) (Fin l) ℝ} (hM : matrixSpectralRadius M < 1)
    (hrec : ∀ n, ∀ᵐ ω ∂P,
      ξ (n + 1) ω - multiNarOutput f y_init u (n + 1) ω =
        M *ᵥ (ξ n ω - multiNarOutput f y_init u n ω) +
          (f (multiNarState f y_init u (n + 1) ω) -
            multiLipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
              (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ toSnowflaking (multiNarPiLpEquiv d_y d_u l s p
                (multiNarState f y_init u i ω)))
              (fun i r ↦ multiNarOutput f y_init u i ω r + e i ω r) L
              (toSnowflaking (multiNarPiLpEquiv d_y d_u l s p
                (multiNarState f y_init u (n + 1) ω))))) :
    ∃ B : ℝ, 0 ≤ B ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ (convRateSeq (d_y * l + (d_u + 1) * s) α η n)⁻¹ *
          ∫ ω, (∑ j : Fin l, |(ξ n ω - multiNarOutput f y_init u n ω) j|) ∂P) ∧
      Filter.limsup (fun n ↦ (convRateSeq (d_y * l + (d_u + 1) * s) α η n)⁻¹ *
        ∫ ω, (∑ j : Fin l, |(ξ n ω - multiNarOutput f y_init u n ω) j|) ∂P) atTop ≤ B := by
  have : IsProbabilityMeasure P :=
    (isMultiNoise_iff e P ebar).mp hnoise.isMultiNoise |>.2.1.isProbabilityMeasure
  obtain ⟨hf_cont, hx_meas, 𝓧_all, hbdd_all, hsub_bar, hx_all⟩ :=
    multiNar_piLp_confinement p hα₀ hα₁ ℱ h𝒰 hu_meas hu_ae hy_meas hy_bdd hf hf_bdd h𝓧bar
  obtain ⟨hζ₀_m, hint₀⟩ := integrable_init_nar_err ℱ hf_cont hf_bdd hy_meas hu_meas
    (hξ_meas 0) (hξ_bdd 0) 0
  exact online_tracking_spectral_rate ℱ hα₀ hα₁ hbdd_all hsub_bar h𝓧bar hx_meas hx_all hreg
    he_meas he_indep hnoise (f := f ∘ (multiNarPiLpEquiv d_y d_u l s p).symm)
    hf.lipschitzOnWith hL hM (1 : Matrix (Fin l) (Fin l) ℝ) hζ₀_m.aemeasurable
    (by simpa only [Pi.zero_apply, sub_zero] using hint₀) fun n ↦ by
      simpa only [Function.comp_def, Equiv.symm_apply_apply, multiNarOutput_eq, Matrix.one_mulVec]
        using hrec n

end OnlineTrackingRate

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

open TauCeti.Probability (blockSigma blockSigma_le blockSigma_mono measurable_blockSigma_of_mem
  indep_blockSigma_of_disjoint iIndepFun_eval_infinitePi)

private noncomputable def unitIntervalUnif : Measure ℝ :=
  volume.withDensity ((Set.Icc (-1 : ℝ) 1).indicator fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ))

private lemma isProbabilityMeasure_unitIntervalUnif :
    IsProbabilityMeasure unitIntervalUnif := by
  refine ⟨?_⟩
  rw [unitIntervalUnif, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num)]; norm_num

private noncomputable def witnessPlantFn
    (z : (Fin 1 → Fin 1 → ℝ) × (Fin (0 + 1) → Fin 1 → ℝ)) : Fin 1 → ℝ :=
  fun _ ↦ max (-1 : ℝ) (min 1 ((1 / 2 : ℝ) * z.1 0 0 + z.2 0 0))

private lemma abs_clamp_sub_le (a b : ℝ) :
    |max (-1 : ℝ) (min 1 a) - max (-1 : ℝ) (min 1 b)| ≤ |a - b| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using
    ((LipschitzWith.id.const_min (1 : ℝ)).const_max (-1 : ℝ)).dist_le_mul a b

private lemma lipschitzWith_witnessPlantFn :
    have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
    LipschitzWith 1 (WithLp.toLp 1 ∘ witnessPlantFn ∘ (multiNarPiLpEquiv 1 0 1 1 1).symm ∘
      (ofSnowflaking : Metric.Snowflaking (PiLp 1 (fun _ : Fin (1 * 1 + (0 + 1) * 1) ↦ ℝ))
        1 zero_lt_one le_rfl → _)) := by
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩; refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hdist_uv : dist u v = dist (ofSnowflaking u) (ofSnowflaking v) := by
    change dist (toSnowflaking (ofSnowflaking u)) (toSnowflaking (ofSnowflaking v)) = _
    rw [Metric.Snowflaking.dist_toSnowflaking_toSnowflaking, Real.rpow_one]
  simp only [NNReal.coe_one, one_mul]; refine le_trans ?_ hdist_uv.ge
  rw [show dist
      ((WithLp.toLp 1 ∘ witnessPlantFn ∘ (multiNarPiLpEquiv 1 0 1 1 1).symm ∘ ofSnowflaking) u)
      ((WithLp.toLp 1 ∘ witnessPlantFn ∘ (multiNarPiLpEquiv 1 0 1 1 1).symm ∘ ofSnowflaking) v) =
      |max (-1 : ℝ) (min 1 ((1 / 2) * ofSnowflaking u 0 + ofSnowflaking u 1)) -
        max (-1 : ℝ) (min 1 ((1 / 2) * ofSnowflaking v 0 + ofSnowflaking v 1))| from by
    simp only [Function.comp_apply, dist_eq_norm, ← WithLp.toLp_sub, PiLp.norm_eq_of_L1,
      Fin.sum_univ_one, Pi.sub_apply, Real.norm_eq_abs, witnessPlantFn,
      multiNarPiLpEquiv_symm_apply]
    rw [show finSumFinEquiv (Sum.inl (finProdFinEquiv (0, 0))) =
        (0 : Fin (1 * 1 + (0 + 1) * 1)) by decide,
      show finSumFinEquiv (Sum.inr (finProdFinEquiv (0, 0))) =
        (1 : Fin (1 * 1 + (0 + 1) * 1)) by decide],
    show dist (ofSnowflaking u) (ofSnowflaking v) =
      |ofSnowflaking u 0 - ofSnowflaking v 0| + |ofSnowflaking u 1 - ofSnowflaking v 1| from by
      rw [dist_eq_norm, PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp [Real.norm_eq_abs]]
  have h := abs_clamp_sub_le ((1 / 2 : ℝ) * ofSnowflaking u 0 + ofSnowflaking u 1)
    ((1 / 2 : ℝ) * ofSnowflaking v 0 + ofSnowflaking v 1)
  have ha := abs_add_le ((1 / 2 : ℝ) * (ofSnowflaking u 0 - ofSnowflaking v 0))
    (ofSnowflaking u 1 - ofSnowflaking v 1)
  rw [show (1 / 2 : ℝ) * ofSnowflaking u 0 + ofSnowflaking u 1 -
      ((1 / 2 : ℝ) * ofSnowflaking v 0 + ofSnowflaking v 1) =
      (1 / 2 : ℝ) * (ofSnowflaking u 0 - ofSnowflaking v 0) +
      (ofSnowflaking u 1 - ofSnowflaking v 1) by ring] at h
  rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at ha
  linarith [abs_nonneg (ofSnowflaking u 0 - ofSnowflaking v 0)]

private lemma hasRegularBallGeom_witnessBox :
    let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
    HasRegularBallGeom {v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) |
      v 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ v 1 ∈ Set.Icc (-2 : ℝ) 2} := by
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let 𝓧 : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
    {v | v 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ v 1 ∈ Set.Icc (-2 : ℝ) 2}
  have hcomp : IsCompact 𝓧 :=
    (show 𝓧 = WithLp.toLp 1 '' Set.pi Set.univ fun i : Fin 2 ↦
        Set.Icc ((![-1, -2] : Fin 2 → ℝ) i) ((![1, 2] : Fin 2 → ℝ) i) from by
      ext v; simp only [𝓧, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
        forall_true_left, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun hv ↦ ⟨WithLp.ofLp v, hv, rfl⟩, fun ⟨w, hw, hwv⟩ ↦ hwv ▸ hw⟩) ▸
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
        (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous
  refine ⟨hcomp, fun _ hx _ hy c₁ c₂ hc₁ hc₂ hsum ↦
      ⟨(convex_Icc (-1 : ℝ) 1) hx.1 hy.1 hc₁ hc₂ hsum,
        (convex_Icc (-2 : ℝ) 2) hx.2 hy.2 hc₁ hc₂ hsum⟩,
    1, zero_lt_one, 1 / 16, ⟨by norm_num, by norm_num⟩, fun x hx r hr ↦ ?_⟩
  let U : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := (WithLp.ofLp : _ → Fin 2 → ℝ) ⁻¹'
    Set.pi Set.univ fun i : Fin 2 ↦ Set.Icc (x i - r) (x i + r)
  have hball_sub : Metric.ball x r ⊆ U := fun y hy i _ ↦ by
    rw [Metric.mem_ball, dist_eq_norm, PiLp.norm_eq_of_L1, Fin.sum_univ_two] at hy
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at hy
    have h0 := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg (y 1 - x 1))) hy.le)
    have h1 := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg (y 0 - x 0))) hy.le)
    fin_cases i <;> dsimp <;> [exact ⟨by linarith [h0.1], by linarith [h0.2]⟩;
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩]
  have hU_vol : haarPiLp 1 2 U = ENNReal.ofReal (4 * r ^ 2) := by
    rw [haarPiLp_def, Measure.map_apply (WithLp.measurable_toLp 1 _)
        ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
          (PiLp.continuous_ofLp 1 _).measurable),
      show (WithLp.toLp 1) ⁻¹' U = Set.pi Set.univ fun i : Fin 2 ↦ Set.Icc (x i - r) (x i + r)
        from rfl, volume_pi_pi, Fin.prod_univ_two, Real.volume_Icc, Real.volume_Icc,
      show x 0 + r - (x 0 - r) = 2 * r by ring, show x 1 + r - (x 1 - r) = 2 * r by ring,
      ← ENNReal.ofReal_mul (by linarith [hr.1])]; congr 1; ring
  let lo : Fin 2 → ℝ := fun i ↦ if x i ≤ 0 then x i else x i - r / 2
  let hi : Fin 2 → ℝ := fun i ↦ if x i ≤ 0 then x i + r / 2 else x i
  let Q : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := (WithLp.ofLp : _ → Fin 2 → ℝ) ⁻¹'
    Set.pi Set.univ fun i : Fin 2 ↦ Set.Ioo (lo i) (hi i)
  have hQ_sub : Q ⊆ Metric.ball x r ∩ 𝓧 := fun y hy ↦ by
    have hcoord_lt : ∀ i : Fin 2, |y i - x i| < r / 2 := fun i ↦ by
      have hyi := hy i (Set.mem_univ i); dsimp [lo, hi] at hyi
      split_ifs at hyi <;> rw [abs_lt] <;>
        exact ⟨by linarith [hyi.1, hr.1], by linarith [hyi.2, hr.1]⟩
    have hy0 := hy 0 (Set.mem_univ 0); have hy1 := hy 1 (Set.mem_univ 1); dsimp [lo, hi] at hy0 hy1
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs]; linarith [hcoord_lt 0, hcoord_lt 1]
    · split_ifs at hy0 <;> [exact ⟨by linarith [hx.1.1, hy0.1], by linarith [hy0.2, hr.2]⟩;
        exact ⟨by linarith [hy0.1, hr.2], by linarith [hx.1.2, hy0.2]⟩]
    · split_ifs at hy1 <;> [exact ⟨by linarith [hx.2.1, hy1.1], by linarith [hy1.2, hr.2]⟩;
        exact ⟨by linarith [hy1.1, hr.2], by linarith [hx.2.2, hy1.2]⟩]
  have hQ_vol : haarPiLp 1 2 Q = ENNReal.ofReal (r ^ 2 / 4) := by
    have hlen : ∀ i : Fin 2, hi i - lo i = r / 2 := fun i ↦ by dsimp [lo, hi]; split_ifs <;> ring
    rw [haarPiLp_def, Measure.map_apply (WithLp.measurable_toLp 1 _)
        ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage
          (PiLp.continuous_ofLp 1 _).measurable),
      show (WithLp.toLp 1) ⁻¹' Q = Set.pi Set.univ fun i : Fin 2 ↦ Set.Ioo (lo i) (hi i) from rfl,
      volume_pi_pi, Fin.prod_univ_two, Real.volume_Ioo, Real.volume_Ioo, hlen 0, hlen 1,
      ← ENNReal.ofReal_mul (by linarith [hr.1])]; congr 1; ring
  have hU_fin : haarPiLp 1 2 U ≠ ⊤ := hU_vol ▸ ENNReal.ofReal_ne_top
  have hball_le := (ENNReal.toReal_mono hU_fin (measure_mono hball_sub)).trans_eq
    (by rw [hU_vol, ENNReal.toReal_ofReal (by positivity)])
  have hinter_ge := (ENNReal.toReal_mono ((measure_mono (Set.inter_subset_left.trans
    hball_sub)).trans_lt hU_fin.lt_top).ne (measure_mono hQ_sub)).trans_eq'
    (by rw [hQ_vol, ENNReal.toReal_ofReal (by positivity)])
  linarith

private lemma volume_preimage_affine_two (c : ℝ) (S : Set ℝ) :
    (volume : Measure ℝ) ((fun t : ℝ ↦ c + 2 * t) ⁻¹' S) =
      ENNReal.ofReal (1 / 2 : ℝ) * (volume : Measure ℝ) S := by
  rw [show (fun t : ℝ ↦ c + 2 * t) ⁻¹' S = (2 * ·) ⁻¹' ((c + ·) ⁻¹' S) from rfl,
    Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0), measure_preimage_add]; norm_num

private lemma unitIntervalUnif_prod_doeblin {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Icc (-1 : ℝ) 1)
    {A₂ : Set (ℝ × ℝ)} (hA₂_m : MeasurableSet A₂)
    (hA₂_sub : A₂ ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-2 : ℝ) 2) :
    ENNReal.ofReal (1 / 16 : ℝ) * (volume.prod volume) A₂ ≤
      (unitIntervalUnif.prod unitIntervalUnif)
        {t : ℝ × ℝ | (max (-1 : ℝ) (min 1 ((1 / 2 : ℝ) * y₀ + 2 * t.1)), 2 * t.2) ∈ A₂} := by
  have : IsProbabilityMeasure unitIntervalUnif := isProbabilityMeasure_unitIntervalUnif
  let ψ : ℝ × ℝ → ℝ × ℝ := fun t ↦ ((1 / 2 : ℝ) * y₀ + 2 * t.1, 2 * t.2)
  have hpre_sub : ψ ⁻¹' A₂ ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := fun t ht ↦ by
    obtain ⟨hz1, hz2⟩ := hA₂_sub ht; dsimp only [ψ] at hz1 hz2
    exact ⟨⟨by linarith [hz1.1, hy₀.2], by linarith [hz1.2, hy₀.1]⟩,
      ⟨by linarith [hz2.1], by linarith [hz2.2]⟩⟩
  refine le_trans ?_ (measure_mono (μ := unitIntervalUnif.prod unitIntervalUnif)
    (s := ψ ⁻¹' A₂) fun t ht ↦ ?_)
  · have hpre_m : MeasurableSet (ψ ⁻¹' A₂) := hA₂_m.preimage (by fun_prop)
    rw [Measure.prod_apply hpre_m]
    let g : ℝ → ℝ≥0∞ := fun z₁ ↦ (volume : Measure ℝ) {z₂ : ℝ | (z₁, z₂) ∈ A₂}
    have hg_m : Measurable g := measurable_measure_prodMk_left hA₂_m
    have haff_m : Measurable (fun t₁ : ℝ ↦ (1 / 2 : ℝ) * y₀ + 2 * t₁) := by fun_prop
    have hga_m : Measurable (fun t₁ : ℝ ↦ g ((1 / 2 : ℝ) * y₀ + 2 * t₁)) := hg_m.comp haff_m
    have hsec_eq : ∀ t₁ : ℝ, unitIntervalUnif (Prod.mk t₁ ⁻¹' (ψ ⁻¹' A₂)) =
        ENNReal.ofReal (1 / 4 : ℝ) * g ((1 / 2 : ℝ) * y₀ + 2 * t₁) := fun t₁ ↦ by
      rw [unitIntervalUnif, withDensity_apply _ (hpre_m.preimage measurable_prodMk_left),
        lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_self_of_subset_right (s := Set.Icc (-1 : ℝ) 1) (fun _ ht₂ ↦ (hpre_sub ht₂).2),
        setLIntegral_const, show Prod.mk t₁ ⁻¹' (ψ ⁻¹' A₂) = (fun t₂ : ℝ ↦ 0 + 2 * t₂) ⁻¹'
          {z₂ | ((1 / 2) * y₀ + 2 * t₁, z₂) ∈ A₂} from by ext t₂; simp [ψ],
        volume_preimage_affine_two 0]
      change ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (1 / 2 : ℝ) * g _) = _
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hg_supp : ∀ t₁ ∉ Set.Icc (-1 : ℝ) 1, g ((1 / 2 : ℝ) * y₀ + 2 * t₁) = 0 := fun t₁ ht₁ ↦ by
      dsimp only [g]
      rw [show {z₂ : ℝ | ((1 / 2 : ℝ) * y₀ + 2 * t₁, z₂) ∈ A₂} = ∅ from
        Set.eq_empty_of_forall_notMem fun _ hz₂ ↦ ht₁ <| by
          obtain ⟨hz1, _⟩ := hA₂_sub hz₂
          exact ⟨by linarith [hz1.1, hy₀.2], by linarith [hz1.2, hy₀.1]⟩, measure_empty]
    simp_rw [hsec_eq]
    rw [lintegral_const_mul _ hga_m, unitIntervalUnif,
      lintegral_withDensity_eq_lintegral_mul volume (measurable_const.indicator measurableSet_Icc)
        hga_m (g := fun t₁ ↦ g ((1 / 2 : ℝ) * y₀ + 2 * t₁)),
      show ((Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ)) *
          fun t₁ ↦ g ((1 / 2 : ℝ) * y₀ + 2 * t₁)) =
        fun t₁ ↦ ENNReal.ofReal (1 / 2 : ℝ) * g ((1 / 2 : ℝ) * y₀ + 2 * t₁) from funext fun t₁ ↦ by
          by_cases ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1
          · simp [Set.indicator_of_mem ht₁]
          · rw [Pi.mul_apply, Set.indicator_of_notMem ht₁, zero_mul, hg_supp t₁ ht₁, mul_zero],
      lintegral_const_mul _ hga_m, (lintegral_map hg_m haff_m).symm,
      show Measure.map (fun t₁ : ℝ ↦ (1 / 2 : ℝ) * y₀ + 2 * t₁) volume =
        ENNReal.ofReal (1 / 2 : ℝ) • (volume : Measure ℝ) from by
          ext S hS; rw [Measure.map_apply haff_m hS, smul_apply, smul_eq_mul,
            volume_preimage_affine_two],
      lintegral_smul_measure, smul_eq_mul,
      show (∫⁻ z₁, g z₁ ∂volume) = (volume.prod volume) A₂ from (Measure.prod_apply hA₂_m).symm,
      ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  · obtain ⟨hz1, _⟩ := hA₂_sub ht
    change (max (-1 : ℝ) (min 1 ((1 / 2 : ℝ) * y₀ + 2 * t.1)), 2 * t.2) ∈ A₂
    rwa [min_eq_right hz1.2, max_eq_right hz1.1]

private noncomputable def witnessRefSeq (u y_init : ℤ → (ℕ → ℝ) → Fin 1 → ℝ)
    (e : ℕ → (ℕ → ℝ) → Fin 1 → ℝ) (M : Matrix (Fin 1) (Fin 1) ℝ) : ℕ → (ℕ → ℝ) → Fin 1 → ℝ
  | 0, _ => fun _ ↦ 2
  | n + 1, ω =>
    have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
    multiNarOutput witnessPlantFn y_init u (n + 1) ω +
      M *ᵥ (witnessRefSeq u y_init e M n ω - multiNarOutput witnessPlantFn y_init u n ω) +
      (witnessPlantFn (multiNarState witnessPlantFn y_init u (n + 1) ω) -
        multiLipschitzInterp (X := Metric.Snowflaking _ 1 zero_lt_one le_rfl)
          (Finset.range (n + 1)) (rangeSucc_nonempty n)
          (fun i ↦ toSnowflaking (multiNarPiLpEquiv 1 0 1 1 1
            (multiNarState witnessPlantFn y_init u i ω)))
          (fun i r ↦ multiNarOutput witnessPlantFn y_init u i ω r + e i ω r) 1
          (toSnowflaking (multiNarPiLpEquiv 1 0 1 1 1
            (multiNarState witnessPlantFn y_init u (n + 1) ω))))

private lemma measurable_finset_inf_sup {Ω ι : Type*} {m : MeasurableSpace Ω}
    (s : Finset ι) (hs : s.Nonempty) (g : ι → Ω → ℝ) (hg : ∀ i ∈ s, Measurable[m] (g i)) :
    Measurable[m] (fun ω ↦ s.inf' hs fun i ↦ g i ω) ∧
      Measurable[m] (fun ω ↦ s.sup' hs fun i ↦ g i ω) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp [hg a (Finset.mem_singleton_self a)]
  | cons a t hat hne ih =>
    have hm := fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    exact ⟨by simp_rw [Finset.inf'_cons hne]; exact (hg a (by simp)).min (ih hm).1,
      by simp_rw [Finset.sup'_cons hne]; exact (hg a (by simp)).max (ih hm).2⟩

private noncomputable def witnessMap
    (f : ((Fin 1 → Fin 1 → ℝ) × (Fin (0 + 1) → Fin 1 → ℝ)) → Fin 1 → ℝ)
    (y_init u : ℤ → (ℕ → ℝ) → Fin 1 → ℝ) : ℕ → (ℕ → ℝ) →
    have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩; PiLp 1 (fun _ : Fin (1 * 1 + (0 + 1) * 1) ↦ ℝ) :=
  fun k ω ↦ let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
    multiNarPiLpEquiv 1 0 1 1 1 (multiNarState f y_init u k ω)

private lemma witness_hy_out_mem (y_init u : ℤ → (ℕ → ℝ) → Fin 1 → ℝ)
    (hf_bdd : ∀ z, ∑ r : Fin 1, |witnessPlantFn z r| ≤ (1 : ℝ)) (k : ℕ) (ω : ℕ → ℝ) :
    multiNarOutput witnessPlantFn y_init u k ω 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [multiNarOutput_eq]
  simpa [Fin.sum_univ_one, abs_le] using hf_bdd (multiNarState witnessPlantFn y_init u k ω)

private lemma witness_isRegularSampling (P : Measure (ℕ → ℝ)) (Z : ℕ → (ℕ → ℝ) → ℝ)
    (hZ_eq : ∀ m ω, Z m ω = ω m) (hZ_meas : ∀ m, Measurable (Z m)) (hZ_indep : iIndepFun Z P)
    (hZ_map : ∀ m, Measure.map (Z m) P = unitIntervalUnif)
    (hZ_ae : ∀ m, ∀ᵐ ω ∂P, ω m ∈ Set.Icc (-1 : ℝ) 1) (ℱ : Filtration ℕ inferInstance)
    (hℱ : ∀ k, ℱ k = blockSigma Z (Set.Iic (2 * k))) (u y_init : ℤ → (ℕ → ℝ) → Fin 1 → ℝ)
    (hu_eq : ∀ i ω, u i ω = fun _ ↦ if 0 ≤ i then 2 * ω (2 * i.toNat) else 0)
    (hy_eq : ∀ i ω, y_init i ω = 0) (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i)) (hf_cont : Continuous witnessPlantFn)
    (hf_bdd : ∀ z, ∑ r : Fin 1, |witnessPlantFn z r| ≤ (1 : ℝ)) :
    let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
    have : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
    IsRegularSampling ℱ (witnessMap witnessPlantFn y_init u) P
      {v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) |
        v 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ v 1 ∈ Set.Icc (-2 : ℝ) 2} := by
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have hP : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
  let X := witnessMap witnessPlantFn y_init u
  have hst0 : ∀ ω, (multiNarState witnessPlantFn y_init u 0 ω).1 0 0 = 0 := fun ω ↦ by
    simp [multiNarState_def, hy_eq]
  have hstS : ∀ m ω, (multiNarState witnessPlantFn y_init u (m + 1) ω).1 0 0 =
      multiNarOutput witnessPlantFn y_init u m ω 0 := fun m ω ↦ by
    rw [multiNarState_def]; dsimp only
    rw [show ((m + 1 : ℕ) : ℤ) - (1 : ℕ) + ((0 : Fin 1) : ℕ) = (m : ℕ) by omega,
      ite_eq_left_iff.mpr (fun h ↦ (h (by omega : (0 : ℤ) ≤ m)).elim), Int.toNat_natCast]
  have hst2 : ∀ k ω, (multiNarState witnessPlantFn y_init u k ω).2 0 0 = 2 * ω (2 * k) :=
    fun k ω ↦ by
      rw [multiNarState_def]; dsimp only
      rw [hu_eq, ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim),
        show ((k : ℤ) - (0 : ℕ) + ((0 : Fin 1) : ℕ)).toNat = k by omega]
  have hX_coords : ∀ k ω, X k ω =
      WithLp.toLp 1 ![((multiNarState witnessPlantFn y_init u k ω).1 0 0),
        ((multiNarState witnessPlantFn y_init u k ω).2 0 0)] := fun k ω ↦ by
    ext r; dsimp [X, witnessMap]; rw [multiNarPiLpEquiv_apply]; fin_cases r <;> simp [Fin.zero_eta,
      Fin.mk_one, show finSumFinEquiv.symm (0 : Fin (1 * 1 + (0 + 1) * 1)) = Sum.inl 0 by decide,
      show finSumFinEquiv.symm (1 : Fin (1 * 1 + (0 + 1) * 1)) = Sum.inr 0 by decide,
      show finProdFinEquiv.symm (0 : Fin (1 * 1)) = ((0 : Fin 1), (0 : Fin 1)) by decide]
  have hy_out_mem := witness_hy_out_mem y_init u hf_bdd
  rw [isRegularSampling_iff]
  refine ⟨0, 2, by decide, fun k _ ↦ by
    filter_upwards [hZ_ae (2 * k)] with ω hω
    change (X k ω).ofLp 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ (X k ω).ofLp 1 ∈ Set.Icc (-2 : ℝ) 2
    rw [hX_coords k ω]; refine ⟨?_, ?_⟩
    · cases k with | zero => simp [hst0] | succ m => simpa [hstS] using hy_out_mem m ω
    · rw [WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, hst2]
      exact ⟨by linarith [hω.1], by linarith [hω.2]⟩,
    1 / 16, by norm_num, fun k _ F hF A hA𝓧 hAm ↦ ?_⟩
  let U : (ℕ → ℝ) → ℝ × ℝ :=
    fun ω ↦ (F.indicator (fun _ ↦ (1 : ℝ)) ω, multiNarOutput witnessPlantFn y_init u k ω 0)
  let V : (ℕ → ℝ) → ℝ × ℝ := fun ω ↦ (Z (2 * k + 2) ω, Z (2 * k + 4) ω)
  have hU_mS : Measurable[blockSigma Z (Set.Iic (2 * k))] U := hℱ k ▸
    (measurable_const.indicator hF).prodMk ((measurable_pi_apply 0).comp
      (measurable_multiNarState_and_output ℱ hf_cont.measurable hy_meas hu_meas k).2)
  have hV_mT : Measurable[blockSigma Z {2 * k + 2, 2 * k + 4}] V :=
    (measurable_blockSigma_of_mem (Set.mem_insert _ _)).prodMk
      (measurable_blockSigma_of_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hU_top := hU_mS.mono (blockSigma_le _ fun i _ ↦ hZ_meas i) le_rfl
  have hV_top := hV_mT.mono (blockSigma_le _ fun i _ ↦ hZ_meas i) le_rfl
  have hmap_UV : Measure.map (fun ω ↦ (U ω, V ω)) P = (Measure.map U P).prod (Measure.map V P) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU_top.aemeasurable hV_top.aemeasurable).mp
      ((IndepFun_iff_Indep U V P).mpr (indep_of_indep_of_le (indep_blockSigma_of_disjoint
        hZ_indep hZ_meas (Set.disjoint_iff.mpr fun m ⟨hmS, hmT⟩ ↦ by
          simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff] at hmS hmT; omega))
        hU_mS.comap_le hV_mT.comap_le))
  have hmap_V : Measure.map V P = unitIntervalUnif.prod unitIntervalUnif := by
    change Measure.map (fun ω ↦ (Z (2 * k + 2) ω, Z (2 * k + 4) ω)) P = _
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hZ_meas (2 * k + 2)).aemeasurable
      (hZ_meas (2 * k + 4)).aemeasurable).mp (hZ_indep.indepFun (by omega)),
      hZ_map (2 * k + 2), hZ_map (2 * k + 4)]
  let Φ : ℝ → ℝ × ℝ → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := fun y₀ t ↦
    WithLp.toLp 1 ![max (-1 : ℝ) (min 1 ((1 / 2 : ℝ) * y₀ + 2 * t.1)), 2 * t.2]
  have hX_eq_Φ : ∀ ω, X (k + 2) ω = Φ (U ω).2 (V ω) := fun ω ↦ by
    rw [hX_coords (k + 2) ω]; congr 1; ext r; fin_cases r
    · dsimp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, U, V]
      rw [hstS (k + 1) ω, multiNarOutput_eq]; dsimp only [witnessPlantFn]
      rw [hstS k ω, hst2 (k + 1) ω, hZ_eq (2 * k + 2) ω, show 2 * (k + 1) = 2 * k + 2 by omega]
    · dsimp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, V]
      rw [hst2 (k + 2) ω, hZ_eq (2 * k + 4) ω, show 2 * (k + 2) = 2 * k + 4 by omega]
  let E_set : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | q.1.1 = 1 ∧ Φ q.1.2 q.2 ∈ A}
  have hE_meas : MeasurableSet E_set := ((measurable_fst.comp measurable_fst)
    (measurableSet_singleton 1)).inter (hAm.preimage <| (WithLp.measurable_toLp 1 _).comp <|
      measurable_pi_iff.mpr fun r ↦ by fin_cases r <;> fun_prop)
  let e₂ := MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ
  let A₂ : Set (ℝ × ℝ) := e₂.symm ⁻¹' ((WithLp.toLp 1) ⁻¹' A)
  have hA₂_m := (hAm.preimage (WithLp.measurable_toLp 1 _)).preimage e₂.symm.measurable
  have hA₂_vol : (volume.prod volume) A₂ = haarPiLp 1 2 A := by
    change (volume : Measure (ℝ × ℝ)) A₂ = _
    rw [haarPiLp_def, Measure.map_apply (WithLp.measurable_toLp 1 _) hAm,
      show (WithLp.toLp 1) ⁻¹' A = e₂ ⁻¹' A₂ from by ext v; simp [A₂]]
    exact ((volume_preserving_piFinTwo fun _ : Fin 2 ↦ ℝ).measure_preimage
      hA₂_m.nullMeasurableSet).symm
  let G_U : Set (ℝ × ℝ) := {uv | uv.1 = 1 ∧ uv.2 ∈ Set.Icc (-1 : ℝ) 1}
  have hG_U_m : MeasurableSet G_U :=
    (measurable_fst (measurableSet_singleton 1)).inter (measurable_snd measurableSet_Icc)
  have hP_ge : ENNReal.ofReal (1 / 16 : ℝ) * haarPiLp 1 2 A * P F ≤
      P (F ∩ {ω | X (k + 2) ω ∈ A}) := by
    rw [show F ∩ {ω | X (k + 2) ω ∈ A} = (fun ω ↦ (U ω, V ω)) ⁻¹' E_set from by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, E_set, U,
          hX_eq_Φ ω]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Set.indicator_of_mem h1 _, h2⟩, fun ⟨h1, h2⟩ ↦
          ⟨by by_contra hn; rw [Set.indicator_of_notMem hn] at h1; norm_num at h1, h2⟩⟩,
      ← Measure.map_apply (hU_top.prodMk hV_top) hE_meas, hmap_UV, Measure.prod_apply hE_meas,
      show P F = (Measure.map U P) G_U from by
        rw [Measure.map_apply hU_top hG_U_m, show U ⁻¹' G_U = F from by
          ext ω; simp only [Set.mem_preimage, G_U, Set.mem_ofPred_eq, U, hy_out_mem k ω, and_true]
          exact ⟨fun h1 ↦ by by_contra h; rw [Set.indicator_of_notMem h] at h1; norm_num at h1,
            fun hFω ↦ Set.indicator_of_mem hFω _⟩]]
    calc ENNReal.ofReal (1 / 16 : ℝ) * haarPiLp 1 2 A * (Measure.map U P) G_U
        = ∫⁻ _ in G_U, ENNReal.ofReal (1 / 16 : ℝ) * haarPiLp 1 2 A ∂(Measure.map U P) :=
          (setLIntegral_const G_U _).symm
      _ ≤ ∫⁻ uv in G_U, (Measure.map V P) (Prod.mk uv ⁻¹' E_set) ∂(Measure.map U P) :=
          setLIntegral_mono' hG_U_m fun uv huv ↦ by
            rw [show Prod.mk uv ⁻¹' E_set = {t | Φ uv.2 t ∈ A} from by ext t; simp [E_set, huv.1],
              hmap_V, ← hA₂_vol, show {t : ℝ × ℝ | Φ uv.2 t ∈ A} = {t : ℝ × ℝ |
                (max (-1 : ℝ) (min 1 ((1 / 2 : ℝ) * uv.2 + 2 * t.1)), 2 * t.2) ∈ A₂} from by
                ext t; simp only [Set.mem_ofPred_eq, A₂, Set.mem_preimage, Φ]
                rw [show e₂.symm (max (-1 : ℝ) (min 1 ((1 / 2 : ℝ) * uv.2 + 2 * t.1)), 2 * t.2) =
                    ![max (-1 : ℝ) (min 1 ((1 / 2 : ℝ) * uv.2 + 2 * t.1)), 2 * t.2] by
                  ext i; fin_cases i <;> rfl]]
            exact unitIntervalUnif_prod_doeblin huv.2 hA₂_m fun q hq ↦ hA𝓧 hq
      _ ≤ ∫⁻ uv, (Measure.map V P) (Prod.mk uv ⁻¹' E_set) ∂(Measure.map U P) :=
          setLIntegral_le_lintegral _ _
  simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    using ENNReal.toReal_mono (measure_ne_top P _) hP_ge

private lemma witness_measurable_refSeq (ℱ : Filtration ℕ inferInstance)
    (u y_init : ℤ → (ℕ → ℝ) → Fin 1 → ℝ) (e : ℕ → (ℕ → ℝ) → Fin 1 → ℝ)
    (M : Matrix (Fin 1) (Fin 1) ℝ) (hf_cont : Continuous witnessPlantFn)
    (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k)) :
    ∀ k, Measurable[ℱ k] (witnessRefSeq u y_init e M k) := fun k ↦ by
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let X := witnessMap witnessPlantFn y_init u
  let S := Metric.Snowflaking (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1 zero_lt_one le_rfl
  have hy_m : ∀ i, Measurable[ℱ i] (multiNarOutput witnessPlantFn y_init u i) := fun i ↦
    (measurable_multiNarState_and_output ℱ hf_cont.measurable hy_meas hu_meas i).2
  have hX_m : ∀ i, Measurable[ℱ i] (X i) := fun i ↦
    (continuous_multiNarPiLpEquiv 1 0 1 1 1).measurable.comp
      (measurable_multiNarState_and_output ℱ hf_cont.measurable hy_meas hu_meas i).1
  induction k with
  | zero => exact measurable_const
  | succ n ih =>
    have hdist_m : ∀ i ∈ Finset.range (n + 1), Measurable[ℱ (n + 1)]
        (fun ω ↦ dist (toSnowflaking (X (n + 1) ω) : S) (toSnowflaking (X i ω))) := fun i hi ↦ by
      have hXi := (hX_m i).mono (ℱ.mono (Nat.le_of_lt (Finset.mem_range.mp hi))) le_rfl
      have hp : ∀ r : Fin 2, Measurable (fun v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ v r) :=
        fun r ↦ (PiLp.continuous_apply 1 (fun _ : Fin 2 ↦ ℝ) r).measurable
      refine (show (fun ω ↦ dist (toSnowflaking (X (n + 1) ω) : S) (toSnowflaking (X i ω))) =
          fun ω ↦ |X (n + 1) ω 0 - X i ω 0| + |X (n + 1) ω 1 - X i ω 1| from funext fun ω ↦ by
            rw [Metric.Snowflaking.dist_toSnowflaking_toSnowflaking, Real.rpow_one,
              dist_eq_norm, PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp [Real.norm_eq_abs]) ▸
        (continuous_abs.measurable.comp (((hp 0).comp (hX_m (n + 1))).sub ((hp 0).comp hXi))).add
          (continuous_abs.measurable.comp (((hp 1).comp (hX_m (n + 1))).sub ((hp 1).comp hXi)))
    let interp : (ℕ → ℝ) → Fin 1 → ℝ := fun ω ↦ multiLipschitzInterp (X := S)
      (Finset.range (n + 1)) (rangeSucc_nonempty n) (fun i ↦ toSnowflaking (X i ω))
      (fun i r ↦ multiNarOutput witnessPlantFn y_init u i ω r + e i ω r) 1
      (toSnowflaking (X (n + 1) ω))
    have hinterp_m : Measurable[ℱ (n + 1)] interp := @Measurable.of_eval _ _ _ (ℱ (n + 1)) _ _
      fun r ↦ by
        have hterm : ∀ i ∈ Finset.range (n + 1), Measurable[ℱ (n + 1)]
            (fun ω ↦ multiNarOutput witnessPlantFn y_init u i ω r + e i ω r) := fun i hi ↦
          have := Finset.mem_range.mp hi
          ((measurable_pi_apply r).comp ((hy_m i).mono (ℱ.mono (by omega)) le_rfl)).add
            ((measurable_pi_apply r).comp ((he_meas i).mono (ℱ.mono (by omega)) le_rfl))
        exact (show (fun ω ↦ interp ω r) = fun ω ↦ ((_ + _ : ℝ)) / 2 from funext fun ω ↦ by
          dsimp only [interp]; rw [multiLipschitzInterp_apply, lipschitzInterp_def,
            lipschitzCeiling_def, lipschitzFloor_def]) ▸
          ((measurable_finset_inf_sup (Finset.range (n + 1)) (rangeSucc_nonempty n) _ fun i hi ↦
            (hterm i hi).add (measurable_const.mul (hdist_m i hi))).1.add
          (measurable_finset_inf_sup (Finset.range (n + 1)) (rangeSucc_nonempty n) _ fun i hi ↦
            (hterm i hi).sub (measurable_const.mul (hdist_m i hi))).2).div_const 2
    rw [show witnessRefSeq u y_init e M (n + 1) = fun ω ↦
        multiNarOutput witnessPlantFn y_init u (n + 1) ω +
          M *ᵥ (witnessRefSeq u y_init e M n ω - multiNarOutput witnessPlantFn y_init u n ω) +
          (multiNarOutput witnessPlantFn y_init u (n + 1) ω - interp ω) from funext fun ω ↦ by
        ext r; dsimp [witnessRefSeq, interp, X, witnessMap]; rw [multiNarOutput_eq]]
    exact ((hy_m (n + 1)).add ((by fun_prop : Continuous fun v : Fin 1 → ℝ ↦ M *ᵥ v).measurable.comp
      ((ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl).sub
        ((hy_m n).mono (ℱ.mono (Nat.le_succ n)) le_rfl)))).add ((hy_m (n + 1)).sub hinterp_m)

/-- Joint intended-domain non-vacuity witness simultaneously instantiating `cor_multi_online`,
`thm_online_theorem2`, and `cor_online_theorem2` on a genuine non-constant stochastic plant
(`d_y = 1`, `d_u = 0`, `l = 1`, `s = 1`, `p = 1`, `α = 1`, `η = 1`, ambient dimension `2`) with
bounded controls in `[-2, 2]`, independent uniform noise in `[-1, 1]`, Doeblin regular sampling on
`[-1, 1] × [-2, 2]` with stride `M = 2` and minorization constant `1 / 16`, and a bounded adapted
reference trajectory with strictly positive initial tracking error. -/
theorem onlineControlRate_nonvacuity :
    let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (𝒰 : Set (Fin 1 → ℝ)) (u : ℤ → Ω → Fin 1 → ℝ) (y_init : ℤ → Ω → Fin 1 → ℝ)
      (e : ℕ → Ω → Fin 1 → ℝ)
      (f : ((Fin 1 → Fin 1 → ℝ) × (Fin (0 + 1) → Fin 1 → ℝ)) → Fin 1 → ℝ)
      (𝓧bar : Set (PiLp 1 (fun _ : Fin (1 * 1 + (0 + 1) * 1) ↦ ℝ)))
      (ξ : ℕ → Ω → Fin 1 → ℝ) (φ : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (M : Matrix (Fin 1) (Fin 1) ℝ),
      let y_out := multiNarOutput f y_init u
      let x_st := fun k ω ↦ multiNarPiLpEquiv 1 0 1 1 1 (multiNarState f y_init u k ω)
      let d_pred := fun n ω ↦ f (multiNarState f y_init u (n + 1) ω) -
        multiLipschitzInterp (X := Metric.Snowflaking _ 1 zero_lt_one le_rfl)
          (Finset.range (n + 1)) (rangeSucc_nonempty n)
          (fun i ↦ toSnowflaking (x_st i ω)) (fun i r ↦ y_out i ω r + e i ω r) 1
          (toSnowflaking (x_st (n + 1) ω))
      IsProbabilityMeasure P ∧ Bornology.IsBounded 𝒰 ∧
      (∀ i : ℤ, Measurable[ℱ i.toNat] (u i)) ∧ (∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰) ∧
      (∀ i : ℤ, Measurable[ℱ 0] (y_init i)) ∧
      (∀ i : ℤ, ∀ᵐ ω ∂P, ∑ r : Fin 1, |y_init i ω r| ≤ (0 : ℝ)) ∧
      (∀ k, Measurable[ℱ (k + 1)] (e k)) ∧
      (∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P) ∧
      IsMultiBoundaryNoise e P (fun _ ↦ 1) 1 ∧
      LipschitzWith 1 (WithLp.toLp 1 ∘ f ∘ (multiNarPiLpEquiv 1 0 1 1 1).symm ∘
        (ofSnowflaking :
          Metric.Snowflaking (PiLp 1 (fun _ : Fin (1 * 1 + (0 + 1) * 1) ↦ ℝ))
            1 zero_lt_one le_rfl → _)) ∧
      (∀ z, ∑ r : Fin 1, |f z r| ≤ (1 : ℝ)) ∧
      (f (0, 0) 0 = 0 ∧ f (0, fun _ _ ↦ 1) 0 = 1) ∧
      HasRegularBallGeom 𝓧bar ∧ IsRegularSampling ℱ x_st P 𝓧bar ∧
      (∀ k, Measurable[ℱ k] (ξ k)) ∧ (∀ k, ∀ᵐ ω ∂P, ∑ r : Fin 1, |ξ k ω r| ≤ (7 : ℝ)) ∧
      (∀ ω, 1 ≤ (ξ 0 ω - y_out 0 ω) 0) ∧
      (∀ v w : Fin 1 → ℝ,
        ∑ j : Fin 1, |φ v j - φ w j| ≤ (1 / 2 : ℝ) * ∑ j : Fin 1, |v j - w j|) ∧
      φ 0 = 0 ∧ matrixSpectralRadius M < 1 ∧
      (∀ n, ∀ᵐ ω ∂P, ξ (n + 1) ω - y_out (n + 1) ω = φ (ξ n ω - y_out n ω) + d_pred n ω) ∧
      (∀ n, ∀ᵐ ω ∂P, ξ (n + 1) ω - y_out (n + 1) ω = M *ᵥ (ξ n ω - y_out n ω) + d_pred n ω) ∧
      (∃ C : ℝ, 0 ≤ C ∧
        Filter.IsBoundedUnder (· ≤ ·) atTop
          (fun n ↦ (convRateSeq (1 * 1 + (0 + 1) * 1) 1 1 n)⁻¹ *
            ∫ ω, (∑ j : Fin 1, |d_pred n ω j|) ∂P) ∧
        Filter.limsup (fun n ↦ (convRateSeq (1 * 1 + (0 + 1) * 1) 1 1 n)⁻¹ *
          ∫ ω, (∑ j : Fin 1, |d_pred n ω j|) ∂P) atTop ≤ C) ∧
      (∃ B : ℝ, 0 ≤ B ∧
        Filter.IsBoundedUnder (· ≤ ·) atTop
          (fun n ↦ (convRateSeq (1 * 1 + (0 + 1) * 1) 1 1 n)⁻¹ *
            ∫ ω, (∑ j : Fin 1, |(ξ n ω - y_out n ω) j - (0 : Fin 1 → ℝ) j|) ∂P) ∧
        Filter.limsup (fun n ↦ (convRateSeq (1 * 1 + (0 + 1) * 1) 1 1 n)⁻¹ *
          ∫ ω, (∑ j : Fin 1, |(ξ n ω - y_out n ω) j - (0 : Fin 1 → ℝ) j|) ∂P) atTop ≤ B) ∧
      (∃ B : ℝ, 0 ≤ B ∧
        Filter.IsBoundedUnder (· ≤ ·) atTop
          (fun n ↦ (convRateSeq (1 * 1 + (0 + 1) * 1) 1 1 n)⁻¹ *
            ∫ ω, (∑ j : Fin 1, |(ξ n ω - y_out n ω) j|) ∂P) ∧
        Filter.limsup (fun n ↦ (convRateSeq (1 * 1 + (0 + 1) * 1) 1 1 n)⁻¹ *
          ∫ ω, (∑ j : Fin 1, |(ξ n ω - y_out n ω) j|) ∂P) atTop ≤ B) := by
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have hμ₀ : IsProbabilityMeasure unitIntervalUnif := isProbabilityMeasure_unitIntervalUnif
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ unitIntervalUnif
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun m ω ↦ ω m
  have hZ_indep : iIndepFun Z P := iIndepFun_eval_infinitePi _
  have hZ_map : ∀ m, Measure.map (Z m) P = unitIntervalUnif := Measure.infinitePi_map_eval _
  have hZ_ae : ∀ m : ℕ, ∀ᵐ ω ∂P, ω m ∈ Set.Icc (-1 : ℝ) 1 := fun m ↦ by
    rw [ae_iff, show {ω | ¬ ω m ∈ Set.Icc (-1 : ℝ) 1} = Z m ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ from rfl,
      ← Measure.map_apply (measurable_pi_apply m) isClosed_Icc.measurableSet.compl, hZ_map m,
      unitIntervalUnif, withDensity_apply _ isClosed_Icc.measurableSet.compl]
    exact le_antisymm ((setLIntegral_mono' isClosed_Icc.measurableSet.compl fun t ht ↦
      (Set.indicator_of_notMem ht _).le).trans (by simp)) bot_le
  let ℱ : Filtration ℕ inferInstance := ⟨fun k ↦ blockSigma Z (Set.Iic (2 * k)),
    fun _ _ hkl ↦ blockSigma_mono (Set.Iic_subset_Iic.mpr (by omega)),
    fun _ ↦ blockSigma_le _ fun i _ ↦ measurable_pi_apply i⟩
  let 𝒰 : Set (Fin 1 → ℝ) := Metric.closedBall 0 2
  let u : ℤ → (ℕ → ℝ) → Fin 1 → ℝ := fun i ω _ ↦ if 0 ≤ i then 2 * ω (2 * i.toNat) else 0
  let y_init : ℤ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let e : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun k ω _ ↦ ω (2 * k + 1)
  let 𝓧bar : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
    {v | v 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ v 1 ∈ Set.Icc (-2 : ℝ) 2}
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  let φ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun v ↦ M *ᵥ v
  let ξ := witnessRefSeq u y_init e M
  have hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i) := fun i ↦ @Measurable.of_eval _ _ _
    (ℱ i.toNat) _ _ fun _ ↦ by
      by_cases hi : 0 ≤ i
      · exact (funext fun ω ↦ by simp [u, Z, hi] : (fun ω ↦ u i ω 0) =
          fun ω ↦ 2 * Z (2 * i.toNat) ω) ▸ measurable_const.mul
            (measurable_blockSigma_of_mem (Set.mem_Iic.mpr le_rfl))
      · exact (funext fun ω ↦ by simp [u, hi] : (fun ω ↦ u i ω 0) = fun _ ↦ 0) ▸ measurable_const
  have hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰 := fun i ↦ by
    by_cases hi : 0 ≤ i
    · filter_upwards [hZ_ae (2 * i.toNat)] with ω hω
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_const]; dsimp [u]
      simp only [hi, ↓reduceIte]; exact abs_le.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
    · filter_upwards with ω; dsimp [u]; simp [𝒰, hi]
  have hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i) := fun _ ↦ measurable_const
  have hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, ∑ r : Fin 1, |y_init i ω r| ≤ (0 : ℝ) :=
    fun _ ↦ Eventually.of_forall fun _ ↦ by simp [y_init]
  have he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k) := fun k ↦ @Measurable.of_eval _ _ _
    (ℱ (k + 1)) _ _ fun _ ↦ measurable_blockSigma_of_mem (Z := Z) (S := Set.Iic (2 * (k + 1)))
      (by simp only [Set.mem_Iic]; omega)
  have he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P := fun k ↦
    indep_of_indep_of_le_right (indep_blockSigma_of_disjoint hZ_indep measurable_pi_apply
      (Set.disjoint_singleton_right.mpr (by simp only [Set.mem_Iic]; omega) :
        Disjoint (Set.Iic (2 * k)) {2 * k + 1})) (@Measurable.of_eval _ _ _ (blockSigma Z
          {2 * k + 1}) _ _ fun _ ↦ measurable_blockSigma_of_mem (Set.mem_singleton _)).comap_le
  have hindep_odd := hZ_indep.precomp fun i j (h : 2 * i + 1 = 2 * j + 1) ↦ by omega
  have hbn_scalar : IsBoundaryNoise (fun k ω ↦ ω (2 * k + 1)) P 1 1 :=
    isBoundaryNoise_of_uniform one_pos hindep_odd (fun k ↦ measurable_pi_apply (2 * k + 1))
      fun k ↦ by rw [hZ_map (2 * k + 1)]; simp [unitIntervalUnif, one_div]
  have hnoise : IsMultiBoundaryNoise e P (fun _ ↦ 1) 1 := by
    rw [isMultiBoundaryNoise_iff, isMultiNoise_iff]
    have hcm : Measurable (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) := by fun_prop
    have hgen' := (isGeneralNoise_iff _ P 1).mp ((isBoundaryNoise_iff _ P 1 1).mp hbn_scalar).1
    exact ⟨⟨fun _ ↦ one_pos, hindep_odd.comp (fun _ t _ ↦ t) fun _ ↦ hcm, fun k₁ k₂ ↦
      (IdentDistrib.mk (measurable_pi_apply (2 * k₁ + 1)).aemeasurable
        (measurable_pi_apply (2 * k₂ + 1)).aemeasurable
        ((hZ_map (2 * k₁ + 1)).trans (hZ_map (2 * k₂ + 1)).symm)).comp hcm,
      fun k _ ↦ hgen'.2.2.2.1 k, fun _ ↦ hgen'.2.2.2.2⟩, one_pos, fun _ ↦ hbn_scalar⟩
  have hf_bdd : ∀ z, ∑ r : Fin 1, |witnessPlantFn z r| ≤ (1 : ℝ) := fun z ↦ by
    rw [Fin.sum_univ_one, abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hf_cont : Continuous witnessPlantFn := (multiNar_piLp_confinement 1 zero_lt_one le_rfl ℱ
    Metric.isBounded_closedBall hu_meas hu_ae hy_meas hy_bdd lipschitzWith_witnessPlantFn hf_bdd
    hasRegularBallGeom_witnessBox).1
  have hreg := witness_isRegularSampling P Z (fun _ _ ↦ rfl) measurable_pi_apply hZ_indep hZ_map
    hZ_ae ℱ (fun _ ↦ rfl) u y_init (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hu_meas hy_meas hf_cont hf_bdd
  let X := witnessMap witnessPlantFn y_init u
  have hξ_meas := witness_measurable_refSeq ℱ u y_init e M hf_cont hu_meas hy_meas he_meas
  have hrec_M : ∀ n, ∀ᵐ ω ∂P, ξ (n + 1) ω - multiNarOutput witnessPlantFn y_init u (n + 1) ω =
      M *ᵥ (ξ n ω - multiNarOutput witnessPlantFn y_init u n ω) +
        (witnessPlantFn (multiNarState witnessPlantFn y_init u (n + 1) ω) -
          multiLipschitzInterp (X := Metric.Snowflaking _ 1 zero_lt_one le_rfl) (Finset.range
            (n + 1)) (rangeSucc_nonempty n) (fun i ↦ toSnowflaking (X i ω)) (fun i r ↦
              multiNarOutput witnessPlantFn y_init u i ω r + e i ω r) 1
            (toSnowflaking (X (n + 1) ω))) := fun n ↦
    Eventually.of_forall fun ω ↦ by ext r; dsimp [ξ, witnessRefSeq, X, witnessMap]; ring
  have hy_out_mem := witness_hy_out_mem y_init u hf_bdd
  have hξ_bdd : ∀ k, ∀ᵐ ω ∂P, ∑ r : Fin 1, |ξ k ω r| ≤ (7 : ℝ) := fun k ↦ by
    have hζ_bdd : ∀ k, ∀ᵐ ω ∂P, |ξ k ω 0 - multiNarOutput witnessPlantFn y_init u k ω 0| ≤ 6 :=
      fun m ↦ by induction m with
      | zero =>
        refine Eventually.of_forall fun ω ↦ ?_
        have hy0 := hy_out_mem 0 ω; rw [abs_le]; dsimp [ξ, witnessRefSeq]
        exact ⟨by linarith [hy0.2], by linarith [hy0.1]⟩
      | succ n ih =>
        filter_upwards [ih, (eventually_all_finset (Finset.range (n + 1))).mpr fun i _ ↦
          ((isMultiNoise_iff e P _).mp hnoise.isMultiNoise).2.2.2.1 i 0, hrec_M n]
          with ω hζn heω hrecω
        have hrec0 := congr_fun hrecω 0
        simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, M,
          Matrix.of_apply] at hrec0
        have hinterp_le := abs_multiLipschitzInterp_apply_le
          (X := Metric.Snowflaking _ 1 zero_lt_one le_rfl) (Finset.range (n + 1))
          (rangeSucc_nonempty n) (fun i ↦ toSnowflaking (X i ω))
          (y := fun i r ↦ multiNarOutput witnessPlantFn y_init u i ω r + e i ω r) (B := 2) (j := 0)
          (fun i hi ↦ abs_le.mpr ⟨by linarith [(hy_out_mem i ω).1, (heω i hi).1],
            by linarith [(hy_out_mem i ω).2, (heω i hi).2]⟩) 1 (toSnowflaking (X (n + 1) ω))
        have hf_n1 : |witnessPlantFn (multiNarState witnessPlantFn y_init u (n + 1) ω) 0| ≤ 1 := by
          simpa [Fin.sum_univ_one] using hf_bdd (multiNarState witnessPlantFn y_init u (n + 1) ω)
        rw [hrec0]; refine ((abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))).trans ?_
        rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith
    filter_upwards [hζ_bdd k] with ω hω
    rw [Fin.sum_univ_one, abs_le]; have hyk := hy_out_mem k ω; rw [abs_le] at hω
    exact ⟨by linarith [hω.1, hyk.1], by linarith [hω.2, hyk.2]⟩
  have hφ_lip : ∀ v w : Fin 1 → ℝ,
      ∑ j : Fin 1, |φ v j - φ w j| ≤ (1 / 2 : ℝ) * ∑ j : Fin 1, |v j - w j| := fun v w ↦ by
    simp only [Fin.sum_univ_one, φ, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
    rw [← mul_sub, abs_mul]; norm_num
  have hM_spec : matrixSpectralRadius M < 1 := by
    rw [← isEventuallyContracting_mulVecLin_iff_matrixSpectralRadius_lt_one M,
      isEventuallyContracting_iff]
    refine ⟨(PiLp.continuous_toLp 1 _).comp ((by fun_prop : Continuous fun v ↦ M *ᵥ v).comp
        (PiLp.continuous_ofLp 1 _)), 1, le_rfl, 1 / 2, ⟨by norm_num, by norm_num⟩, fun x y ↦ ?_⟩
    simp only [Function.iterate_one, dist_eq_norm, ← WithLp.toLp_sub, ← Matrix.mulVec_sub,
      PiLp.norm_eq_of_L1, Fin.sum_univ_one, Real.norm_eq_abs, Matrix.mulVec, dotProduct, M,
      Matrix.of_apply, Pi.sub_apply, PiLp.sub_apply]; rw [abs_mul]; norm_num
  exact ⟨ℕ → ℝ, inferInstance, P, ℱ, 𝒰, u, y_init, e, witnessPlantFn, 𝓧bar, ξ, φ, M,
    inferInstance, Metric.isBounded_closedBall, hu_meas, hu_ae, hy_meas, hy_bdd, he_meas,
    he_indep, hnoise, lipschitzWith_witnessPlantFn, hf_bdd,
    ⟨by simp [witnessPlantFn], by simp [witnessPlantFn]⟩, hasRegularBallGeom_witnessBox, hreg,
    hξ_meas, hξ_bdd, fun ω ↦ by have := (hy_out_mem 0 ω).2; dsimp [ξ, witnessRefSeq]; linarith,
    hφ_lip, Matrix.mulVec_zero M, hM_spec, hrec_M, hrec_M,
    cor_multi_online ℱ 1 0 1 1 zero_lt_one le_rfl Metric.isBounded_closedBall hu_meas hu_ae hy_meas
      hy_bdd he_meas he_indep hnoise lipschitzWith_witnessPlantFn hf_bdd le_rfl
      hasRegularBallGeom_witnessBox hreg,
    thm_online_theorem2 ℱ 1 0 1 1 zero_lt_one le_rfl Metric.isBounded_closedBall hu_meas hu_ae
      hy_meas hy_bdd he_meas he_indep hnoise lipschitzWith_witnessPlantFn hf_bdd le_rfl
      hasRegularBallGeom_witnessBox hreg hξ_meas hξ_bdd (by norm_num) (by norm_num) hφ_lip
      (Matrix.mulVec_zero M) hrec_M,
    cor_online_theorem2 ℱ 1 0 1 1 zero_lt_one le_rfl Metric.isBounded_closedBall hu_meas hu_ae
      hy_meas hy_bdd he_meas he_indep hnoise lipschitzWith_witnessPlantFn hf_bdd le_rfl
      hasRegularBallGeom_witnessBox hreg hξ_meas hξ_bdd hM_spec hrec_M⟩

end NonVacuity

end Papers.arxiv_2310_07039
