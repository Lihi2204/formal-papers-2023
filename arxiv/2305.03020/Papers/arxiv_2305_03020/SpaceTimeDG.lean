module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Zapf, Johannes Haubner, Lukas
   Baumgärtner, Stephan Schmidt, "Medical Image Registration Using Optimal Control of a Linear
   Hyperbolic Transport Equation with a DG Discretization", arXiv:2305.03020,
   https://arxiv.org/abs/2305.03020, DOI: https://doi.org/10.1137/23m1570727. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03020.CharacteristicFlow
public import Papers.arxiv_2305_03020.UpwindDG
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid

/-!
# Space-Time Variational Derivation of the Upwind DG Scheme

Formalizes the space-time variational derivation of the semi-discrete upwind discontinuous
Galerkin (DG) scheme from Section 3.2.2 of Zapf, Haubner,
Baumgärtner, and Schmidt (`arXiv:2305.03020`):

1. **Characteristic facet jump limit**: Along backward characteristics
   `η(x, s, t)` entering the upwind neighboring cell (`E₁` when `v(x) · n_F(x) > 0`, and `E₂`
   when `v(x) · n_F(x) < 0`) (`characteristic_enters_upwind_side`,
   `characteristic_transport_upwind_limit`), the facet jump `[[ψ(x) φ̄(x, s)]] (v(x) · n_F(x))`
   converges pointwise as `s → t⁺` to `[[ψ(x)]] f(φ̄|_{E₁}(x, t), φ̄|_{E₂}(x, t), v(x), n_F(x))`
   (`characteristicUpwindPointwiseLimit`), and its right time average converges under Lebesgue's
   dominated convergence theorem as `Δt → 0⁺` to the upwind facet integral
   `∫_F [[ψ(x)]] f(φ̄|_{E₁}(x, t), φ̄|_{E₂}(x, t), v(x), n_F(x)) dS`
   (`lemma_1_facet_timeAvg_limit`).
2. **Element integral time-average limits (`\label{lemma::2}`, Eqs. `\eqref{eq::lemma42::1}`–
   `\eqref{eq::lemma42::3}`)**:
   - Convergence of the time-difference quotient `Δt⁻¹ ∫_Ω (φ̄(x, t + Δt) - φ̄(x, t)) ψ(x) dx` to
     `∫_Ω ∂_t φ̄(x, t) ψ(x) dx` (`\eqref{eq::lemma42::1}`, `lemma_2_time_deriv_limit`).
   - Explicit `L^∞`–`L^1` error bound `element_timeAvg_Linf_L1_bound` and `Δt → 0⁺` convergence
     for the element divergence integral (`\eqref{eq::lemma42::2}`, `lemma_2_div_limit`) and
     element gradient integral (`\eqref{eq::lemma42::3}`, `lemma_2_grad_limit`).
3. **Recovery of the upwind DG weak formulation**: Passing to the limit `Δt → 0⁺` in the
   space-time slab identity `\eqref{eq::integral1}` divided by `Δt` yields the semi-discrete
   upwind DG scheme `upwindDGSemidiscreteForm` (`\eqref{eq::final_weak_form}`), proved both from
   the four termwise limits (`spaceTime_limit_recovers_upwindDG`) and end-to-end from the
   `L^∞`–`L^1` and dominated convergence hypotheses (`spaceTime_derivation_of_upwindDG`), together
   with a concrete non-degenerate 1D 2-cell witness (`spaceTime_limit_recovers_upwindDG_witness`).

## Main declarations

- `Papers.arxiv_2305_03020.characteristicUpwindPointwiseLimit`.
- `Papers.arxiv_2305_03020.characteristic_enters_upwind_side`.
- `Papers.arxiv_2305_03020.characteristic_transport_upwind_limit`.
- `Papers.arxiv_2305_03020.timeAvg_tendsto_of_tendsto_right`.
- `Papers.arxiv_2305_03020.lemma_1_facet_timeAvg_limit`.
- `Papers.arxiv_2305_03020.lemma_2_time_deriv_limit`.
- `Papers.arxiv_2305_03020.element_timeAvg_Linf_L1_bound`,
  `Papers.arxiv_2305_03020.lemma_2_element_timeAvg_limit`,
  `Papers.arxiv_2305_03020.lemma_2_div_limit`,
  `Papers.arxiv_2305_03020.lemma_2_grad_limit`.
- `Papers.arxiv_2305_03020.spaceTime_limit_recovers_upwindDG`.
- `Papers.arxiv_2305_03020.spaceTime_derivation_of_upwindDG`.
- `Papers.arxiv_2305_03020.spaceTime_limit_recovers_upwindDG_witness`.

## Source correspondence

- `main_revision.tex` (`arXiv:2305.03020`), Section 3.2.2:
  - Facet jump limit: `characteristicUpwindPointwiseLimit`,
    `characteristic_enters_upwind_side`, `characteristic_transport_upwind_limit`,
    `timeAvg_tendsto_of_tendsto_right`, `lemma_1_facet_timeAvg_limit`.
  - Element time-average limits (`\label{lemma::2}`, Eqs. `\eqref{eq::lemma42::1}`–
    `\eqref{eq::lemma42::3}`): `lemma_2_time_deriv_limit`, `element_timeAvg_Linf_L1_bound`,
    `lemma_2_element_timeAvg_limit`, `lemma_2_div_limit`, `lemma_2_grad_limit`.
  - Limit recovery of Eq. `\eqref{eq::final_weak_form}` from Eq. `\eqref{eq::integral1}`:
    `spaceTime_limit_recovers_upwindDG`, `spaceTime_derivation_of_upwindDG`,
    `spaceTime_limit_recovers_upwindDG_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_03020

open Filter MeasureTheory Set Topology
open scoped NNReal RealInnerProductSpace

section CharacteristicFacetLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma `\label{lemma::1}` (Pointwise characteristic facet jump limit, Section 3.2.2)**:
At a facet point `x` with normal `nF`, if for `v · nF > 0` both one-sided traces `φ₁(s), φ₂(s)`
approach `φ₁₀` as `s → t⁺` (since backward characteristics `X(x, t - s)` enter `E₁`), and for
`v · nF < 0` both approach `φ₂₀` (since backward characteristics enter `E₂`), then
`lim_{s → t⁺} [[ψ φ(s)]] (v · nF) = [[ψ]] f(φ₁₀, φ₂₀, v, nF)`. -/
theorem characteristicUpwindPointwiseLimit (ψ₁ ψ₂ φ₁₀ φ₂₀ : ℝ) (v nF : E)
    (φ₁ φ₂ : ℝ → ℝ) (t : ℝ)
    (hpos : 0 < ⟪v, nF⟫ →
      Tendsto φ₁ (nhdsWithin t (Ioi t)) (𝓝 φ₁₀) ∧
        Tendsto φ₂ (nhdsWithin t (Ioi t)) (𝓝 φ₁₀))
    (hneg : ⟪v, nF⟫ < 0 →
      Tendsto φ₁ (nhdsWithin t (Ioi t)) (𝓝 φ₂₀) ∧
        Tendsto φ₂ (nhdsWithin t (Ioi t)) (𝓝 φ₂₀)) :
    Tendsto (fun s ↦ dgJump (ψ₁ * φ₁ s) (ψ₂ * φ₂ s) * ⟪v, nF⟫)
      (nhdsWithin t (Ioi t))
      (𝓝 (dgJump ψ₁ ψ₂ * upwindFlux φ₁₀ φ₂₀ v nF)) := by
  rcases lt_trichotomy ⟪v, nF⟫ 0 with hlt | heq | hgt
  · obtain ⟨h1, h2⟩ := hneg hlt
    have hlim : Tendsto (fun s ↦ dgJump (ψ₁ * φ₁ s) (ψ₂ * φ₂ s) * ⟪v, nF⟫)
        (nhdsWithin t (Ioi t)) (𝓝 ((ψ₁ * φ₂₀ - ψ₂ * φ₂₀) * ⟪v, nF⟫)) :=
      (((tendsto_const_nhds.mul h1).sub (tendsto_const_nhds.mul h2)).mul tendsto_const_nhds)
    have hrhs : dgJump ψ₁ ψ₂ * upwindFlux φ₁₀ φ₂₀ v nF = (ψ₁ * φ₂₀ - ψ₂ * φ₂₀) * ⟪v, nF⟫ := by
      simp only [dgJump_def, upwindFlux_def, not_le.mpr hlt, ↓reduceIte]
      ring
    rwa [hrhs]
  · simp only [heq, mul_zero, upwindFlux_def, le_rfl, ↓reduceIte]
    exact tendsto_const_nhds
  · obtain ⟨h1, h2⟩ := hpos hgt
    have hlim : Tendsto (fun s ↦ dgJump (ψ₁ * φ₁ s) (ψ₂ * φ₂ s) * ⟪v, nF⟫)
        (nhdsWithin t (Ioi t)) (𝓝 ((ψ₁ * φ₁₀ - ψ₂ * φ₁₀) * ⟪v, nF⟫)) :=
      (((tendsto_const_nhds.mul h1).sub (tendsto_const_nhds.mul h2)).mul tendsto_const_nhds)
    have hrhs : dgJump ψ₁ ψ₂ * upwindFlux φ₁₀ φ₂₀ v nF = (ψ₁ * φ₁₀ - ψ₂ * φ₁₀) * ⟪v, nF⟫ := by
      simp only [dgJump_def, upwindFlux_def, hgt.le, ↓reduceIte]
      ring
    rwa [hrhs]

/-- **Upwind cell entry along backward characteristics (`\label{lemma::1}`, Section 3.2.2)**:
For an autonomous Lipschitz velocity `v : E → E` on a complete inner product space `E`, if
`⟪v x, nF⟫ > 0`, then for `s > t` sufficiently close to `t` the backward characteristic
`η(x, s, t)` enters the upwind side `{y | ⟪y - x, nF⟫ < 0}` (`E₁`), while if `⟪v x, nF⟫ < 0`,
it enters `{y | 0 < ⟪y - x, nF⟫}` (`E₂`). -/
theorem characteristic_enters_upwind_side [CompleteSpace E]
    (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) (x nF : E) (t : ℝ) :
    (0 < ⟪v x, nF⟫ →
      ∀ᶠ s in nhdsWithin t (Ioi t),
        ⟪transportEta (fun _ ↦ v) x s t - x, nF⟫ < 0) ∧
    (⟪v x, nF⟫ < 0 →
      ∀ᶠ s in nhdsWithin t (Ioi t),
        0 < ⟪transportEta (fun _ ↦ v) x s t - x, nF⟫) := by
  let η : ℝ → E := fun s ↦ transportEta (fun _ ↦ v) x s t
  have hη : HasDerivAt η (-v x) t := transportEta_autonomous_hasDerivAt_left v hv x t
  have hη_self : η t = x := transportEta_self (fun _ ↦ v) x t
  have hg_deriv : HasDerivAt (fun s ↦ ⟪η s - x, nF⟫) (-⟪v x, nF⟫) t := by
    simpa [hη_self] using (hη.sub_const x).inner ℝ (hasDerivAt_const t nF)
  have hslope : Tendsto (slope (fun s ↦ ⟪η s - x, nF⟫) t)
      (nhdsWithin t (Ioi t)) (𝓝 (-⟪v x, nF⟫)) :=
    (hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
      (nhdsWithin_mono t fun _ h ↦ ne_of_gt h)
  have hgt : ∀ᶠ s in nhdsWithin t (Ioi t), t < s := eventually_mem_nhdsWithin
  have hval : ∀ s : ℝ, t < s → ⟪η s - x, nF⟫ = (s - t) * slope (fun r ↦ ⟪η r - x, nF⟫) t s :=
    fun s hs ↦ by
      rw [slope_def_field, hη_self, sub_self, inner_zero_left, sub_zero,
        mul_div_cancel₀ _ (sub_pos.mpr hs).ne']
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · filter_upwards [hgt, hslope.eventually (eventually_lt_nhds (neg_lt_zero.mpr hpos))]
      with s hs hsl
    rw [hval s hs]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hs) hsl
  · filter_upwards [hgt, hslope.eventually (eventually_gt_nhds (neg_pos.mpr hneg))]
      with s hs hsl
    rw [hval s hs]
    exact mul_pos (sub_pos.mpr hs) hsl

/-- **Characteristic-to-upwind limit (`\label{lemma::1}`, Section 3.2.2)**:
If `φt : E → ℝ` agrees on `{y | ⟪y - x, nF⟫ < 0}` with `φ₁` (continuous at `x`) and on
`{y | 0 < ⟪y - x, nF⟫}` with `φ₂` (continuous at `x`), then for `φbar y s := φt (η(y, s, t))`
and one-sided traces `φbar₁, φbar₂ : ℝ → ℝ` matching `φbar x` on `Ioi t`,
`lim_{s → t⁺} [[ψ φbar(x, s)]] (v(x) · nF) = [[ψ]] f(φ₁(x), φ₂(x), v(x), nF)`. -/
theorem characteristic_transport_upwind_limit [CompleteSpace E]
    (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) (x nF : E) (t : ℝ)
    (ψ₁ ψ₂ : ℝ) (φt φ₁ φ₂ : E → ℝ)
    (hφ₁_eq : EqOn φt φ₁ {y | ⟪y - x, nF⟫ < 0})
    (hφ₂_eq : EqOn φt φ₂ {y | 0 < ⟪y - x, nF⟫})
    (hφ₁_cont : ContinuousAt φ₁ x) (hφ₂_cont : ContinuousAt φ₂ x)
    (φbar₁ φbar₂ : ℝ → ℝ)
    (hφbar₁ : EqOn φbar₁ (fun s ↦ φt (transportEta (fun _ ↦ v) x s t)) (Ioi t))
    (hφbar₂ : EqOn φbar₂ (fun s ↦ φt (transportEta (fun _ ↦ v) x s t)) (Ioi t)) :
    Tendsto (fun s ↦ dgJump (ψ₁ * φbar₁ s) (ψ₂ * φbar₂ s) * ⟪v x, nF⟫)
      (nhdsWithin t (Ioi t))
      (𝓝 (dgJump ψ₁ ψ₂ * upwindFlux (φ₁ x) (φ₂ x) (v x) nF)) := by
  let η : ℝ → E := fun s ↦ transportEta (fun _ ↦ v) x s t
  have hη_cont : ContinuousAt η t :=
    (transportEta_autonomous_hasDerivAt_left v hv x t).continuousAt
  have hη_self : η t = x := transportEta_self (fun _ ↦ v) x t
  have h_side := characteristic_enters_upwind_side v hv x nF t
  have htrace : ∀ {S : Set E} {φ₀ : E → ℝ},
      EqOn φt φ₀ S → ContinuousAt φ₀ x → (∀ᶠ s in nhdsWithin t (Ioi t), η s ∈ S) →
      Tendsto φbar₁ (nhdsWithin t (Ioi t)) (𝓝 (φ₀ x)) ∧
        Tendsto φbar₂ (nhdsWithin t (Ioi t)) (𝓝 (φ₀ x)) := by
    intro S φ₀ hS hcont hs_mem
    have hlim : Tendsto (fun s ↦ φ₀ (η s)) (nhdsWithin t (Ioi t)) (𝓝 (φ₀ x)) := by
      have hc : ContinuousAt (fun s ↦ φ₀ (η s)) t := hcont.comp_of_eq hη_cont hη_self
      simpa [hη_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨hlim.congr' ?_, hlim.congr' ?_⟩ <;>
      filter_upwards [eventually_mem_nhdsWithin, hs_mem] with s hs_ioi hsS
    · exact (hS hsS).symm.trans (hφbar₁ hs_ioi).symm
    · exact (hS hsS).symm.trans (hφbar₂ hs_ioi).symm
  exact characteristicUpwindPointwiseLimit ψ₁ ψ₂ (φ₁ x) (φ₂ x) (v x) nF φbar₁ φbar₂ t
    (fun hpos ↦ htrace hφ₁_eq hφ₁_cont (h_side.1 hpos))
    (fun hneg ↦ htrace hφ₂_eq hφ₂_cont (h_side.2 hneg))

/-- Right time-average convergence: if `g(s) → L` as `s → t⁺` and `g` is interval integrable on
`t..(t + Δt)` for small `Δt > 0`, then `Δt⁻¹ ∫_{s ∈ t..(t + Δt)} g(s) ds → L` as `Δt → 0⁺`. -/
theorem timeAvg_tendsto_of_tendsto_right {g : ℝ → ℝ} {t L : ℝ}
    (hg : Tendsto g (nhdsWithin t (Ioi t)) (𝓝 L))
    (hg_int : ∀ᶠ Δt in nhdsWithin 0 (Ioi 0), IntervalIntegrable g volume t (t + Δt)) :
    Tendsto (fun Δt ↦ Δt⁻¹ * ∫ s in t..(t + Δt), g s)
      (nhdsWithin 0 (Ioi 0)) (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev_g := (Metric.tendsto_nhds.mp hg) (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_g
  obtain ⟨δ, hδ, hball⟩ := hev_g
  have hsmall : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0), Δt ∈ Ioo 0 δ := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun Δt hdist hpos ↦ ?_⟩
    rw [mem_Ioi] at hpos
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hdist
    exact ⟨hpos, hdist⟩
  filter_upwards [hg_int, hsmall] with Δt hint ⟨hΔt_pos, hΔt_lt⟩
  have hL_int : (∫ _ in t..(t + Δt), L) = Δt * L := by
    simp [intervalIntegral.integral_const]
  have hsub : Δt⁻¹ * (∫ s in t..(t + Δt), g s) - L =
      Δt⁻¹ * ∫ s in t..(t + Δt), (g s - L) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, hL_int]
    field_simp [hΔt_pos.ne']
  rw [Real.dist_eq, hsub, abs_mul, abs_of_pos (inv_pos.mpr hΔt_pos)]
  have hbound : ‖∫ s in t..(t + Δt), (g s - L)‖ ≤ (ε / 2) * |(t + Δt) - t| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le (by linarith)] at hs
    have hs_dist : dist s t < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
      linarith [hs.2]
    exact (hball hs_dist hs.1).le
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hΔt_pos] at hbound
  calc Δt⁻¹ * |∫ s in t..(t + Δt), (g s - L)|
      ≤ Δt⁻¹ * ((ε / 2) * Δt) := by gcongr
    _ = ε / 2 := by field_simp [hΔt_pos.ne']
    _ < ε := half_lt_self hε

/-- **Lemma `\label{lemma::1}` (Facet integral limit via Lebesgue Dominated Convergence,
Section 3.2.2)**:
For a facet `F` with surface measure `μF`, if the time-averaged jump flux converges `μF`-a.e. as
`Δt → 0⁺` to `[[ψ(x)]] f(φ₁₀(x), φ₂₀(x), v(x), n_F(x))` and is uniformly dominated by a
`μF`-integrable bound, then
`lim_{Δt → 0⁺} Δt⁻¹ ∫_t^{t+Δt} ∫_F [[ψ(x) φ̄(x, s)]] (v(x) · n_F(x)) dS ds`
`= ∫_F [[ψ(x)]] f(φ₁₀(x), φ₂₀(x), v(x), n_F(x)) dS`. -/
theorem lemma_1_facet_timeAvg_limit [MeasurableSpace E] (μF : Measure E)
    (v : E → E) (nF : E → E) (ψ₁ ψ₂ φ₁₀ φ₂₀ : E → ℝ) (φ₁ φ₂ : E → ℝ → ℝ) (t : ℝ)
    (bound : E → ℝ) (hbound_int : Integrable bound μF)
    (hmeas : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      AEStronglyMeasurable (fun x ↦ Δt⁻¹ * ∫ s in t..(t + Δt),
        dgJump (ψ₁ x * φ₁ x s) (ψ₂ x * φ₂ x s) * ⟪v x, nF x⟫) μF)
    (hdom : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0), ∀ᵐ x ∂μF,
      ‖Δt⁻¹ * ∫ s in t..(t + Δt),
        dgJump (ψ₁ x * φ₁ x s) (ψ₂ x * φ₂ x s) * ⟪v x, nF x⟫‖ ≤ bound x)
    (hae_lim : ∀ᵐ x ∂μF,
      Tendsto (fun Δt ↦ Δt⁻¹ * ∫ s in t..(t + Δt),
        dgJump (ψ₁ x * φ₁ x s) (ψ₂ x * φ₂ x s) * ⟪v x, nF x⟫)
        (nhdsWithin 0 (Ioi 0))
        (𝓝 (dgJump (ψ₁ x) (ψ₂ x) * upwindFlux (φ₁₀ x) (φ₂₀ x) (v x) (nF x)))) :
    Tendsto (fun Δt ↦ ∫ x, (Δt⁻¹ * ∫ s in t..(t + Δt),
      dgJump (ψ₁ x * φ₁ x s) (ψ₂ x * φ₂ x s) * ⟪v x, nF x⟫) ∂μF)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (∫ x, dgJump (ψ₁ x) (ψ₂ x) * upwindFlux (φ₁₀ x) (φ₂₀ x) (v x) (nF x) ∂μF)) :=
  tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound_int hae_lim

end CharacteristicFacetLimit

section ElementLimits

variable {E : Type*} [MeasurableSpace E]

/-- **Lemma `\label{lemma::2}`, Eq. `\eqref{eq::lemma42::1}` (Time-derivative limit)**:
Under dominated convergence for the difference quotient `Δt⁻¹ (φ̄(x, t + Δt) - φ̄(x, t))`,
`lim_{Δt → 0⁺} Δt⁻¹ ∫_Ω (φ̄(x, t + Δt) - φ̄(x, t)) ψ(x) dx = ∫_Ω ∂_t φ̄(x, t) ψ(x) dx`. -/
theorem lemma_2_time_deriv_limit (μΩ : Measure E)
    (φ : E → ℝ → ℝ) (dtφ ψ : E → ℝ) (t : ℝ)
    (bound : E → ℝ) (hbound_int : Integrable bound μΩ)
    (hmeas : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      AEStronglyMeasurable (fun x ↦ Δt⁻¹ * (φ x (t + Δt) - φ x t) * ψ x) μΩ)
    (hdom : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0), ∀ᵐ x ∂μΩ,
      ‖Δt⁻¹ * (φ x (t + Δt) - φ x t) * ψ x‖ ≤ bound x)
    (hae_diff : ∀ᵐ x ∂μΩ,
      Tendsto (fun Δt ↦ Δt⁻¹ * (φ x (t + Δt) - φ x t)) (nhdsWithin 0 (Ioi 0)) (𝓝 (dtφ x))) :
    Tendsto (fun Δt ↦ ∫ x, Δt⁻¹ * (φ x (t + Δt) - φ x t) * ψ x ∂μΩ)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (∫ x, dtφ x * ψ x ∂μΩ)) := by
  refine tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound_int ?_
  filter_upwards [hae_diff] with x hx
  exact hx.mul tendsto_const_nhds

/-- **Explicit `L^∞`–`L^1` estimate from the proof of Lemma `\label{lemma::2}` (Section 3.2.2)**:
`|Δt⁻¹ ∫_t^{t+Δt} ∫_E w(x) (φ̄(x, s) - φ̄(x, t)) dx ds| ≤ M_∞ · M_1` whenever `‖w(x)‖ ≤ M_∞` a.e.
on `E` and `∫_E ‖φ̄(x, s) - φ̄(x, t)‖ dx ≤ M_1` for all `s ∈ [t, t + Δt]`. -/
theorem element_timeAvg_Linf_L1_bound (μE : Measure E)
    (w : E → ℝ) (φ : E → ℝ → ℝ) (t Δt M_inf M_1 : ℝ)
    (hΔt : 0 < Δt) (hM_inf : 0 ≤ M_inf)
    (hw_bound : ∀ᵐ x ∂μE, ‖w x‖ ≤ M_inf)
    (hφ_L1 : ∀ s ∈ Icc t (t + Δt), (∫ x, ‖φ x s - φ x t‖ ∂μE) ≤ M_1)
    (hφ_int : ∀ s ∈ Icc t (t + Δt), Integrable (fun x ↦ ‖φ x s - φ x t‖) μE)
    (hint_space : ∀ s ∈ Icc t (t + Δt), Integrable (fun x ↦ w x * (φ x s - φ x t)) μE) :
    ‖Δt⁻¹ * ∫ s in t..(t + Δt), ∫ x, w x * (φ x s - φ x t) ∂μE‖ ≤ M_inf * M_1 := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΔt)]
  have htime : ‖∫ s in t..(t + Δt), ∫ x, w x * (φ x s - φ x t) ∂μE‖ ≤
      (M_inf * M_1) * |(t + Δt) - t| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le (by linarith)] at hs
    have hs_icc : s ∈ Icc t (t + Δt) := ⟨hs.1.le, hs.2⟩
    have hspace1 : ‖∫ x, w x * (φ x s - φ x t) ∂μE‖ ≤
        ∫ x, ‖w x * (φ x s - φ x t)‖ ∂μE :=
      norm_integral_le_integral_norm _
    have hspace2 : (∫ x, ‖w x * (φ x s - φ x t)‖ ∂μE) ≤
        ∫ x, M_inf * ‖φ x s - φ x t‖ ∂μE := by
      refine integral_mono_ae (hint_space s hs_icc).norm ((hφ_int s hs_icc).const_mul M_inf) ?_
      filter_upwards [hw_bound] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have hspace3 : (∫ x, M_inf * ‖φ x s - φ x t‖ ∂μE) = M_inf * ∫ x, ‖φ x s - φ x t‖ ∂μE :=
      integral_const_mul M_inf _
    calc ‖∫ x, w x * (φ x s - φ x t) ∂μE‖
        ≤ M_inf * ∫ x, ‖φ x s - φ x t‖ ∂μE := hspace1.trans (hspace2.trans_eq hspace3)
      _ ≤ M_inf * M_1 := mul_le_mul_of_nonneg_left (hφ_L1 s hs_icc) hM_inf
  rw [add_sub_cancel_left, abs_of_pos hΔt] at htime
  calc Δt⁻¹ * ‖∫ s in t..(t + Δt), ∫ x, w x * (φ x s - φ x t) ∂μE‖
      ≤ Δt⁻¹ * ((M_inf * M_1) * Δt) := by gcongr
    _ = M_inf * M_1 := by field_simp [hΔt.ne']

/-- **Lemma `\label{lemma::2}` (General element integral limit, Eqs. `\eqref{eq::lemma42::2}` &
`\eqref{eq::lemma42::3}`)**:
If `‖w(x)‖ ≤ M_inf` a.e. on `E` and `sup_{s ∈ [t, t+Δt]} ‖φ̄(·, s) - φ̄(·, t)‖_{L¹(E)} ≤ M_1(Δt)`
with `M_1(Δt) → 0` as `Δt → 0⁺`, then
`lim_{Δt → 0⁺} Δt⁻¹ ∫_t^{t+Δt} ∫_E w(x) φ̄(x, s) dx ds = ∫_E w(x) φ̄(x, t) dx`. -/
theorem lemma_2_element_timeAvg_limit (μE : Measure E)
    (w : E → ℝ) (φ : E → ℝ → ℝ) (t M_inf : ℝ) (M_1 : ℝ → ℝ)
    (hM_inf : 0 ≤ M_inf)
    (hw_bound : ∀ᵐ x ∂μE, ‖w x‖ ≤ M_inf)
    (hwφ_t : Integrable (fun x ↦ w x * φ x t) μE)
    (hφ_L1 : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ s ∈ Icc t (t + Δt), (∫ x, ‖φ x s - φ x t‖ ∂μE) ≤ M_1 Δt)
    (hφ_int : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ s ∈ Icc t (t + Δt), Integrable (fun x ↦ ‖φ x s - φ x t‖) μE)
    (hint_space_s : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ s ∈ Icc t (t + Δt), Integrable (fun x ↦ w x * φ x s) μE)
    (hint_time_s : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      IntervalIntegrable (fun s ↦ ∫ x, w x * φ x s ∂μE) volume t (t + Δt))
    (hM1_tendsto : Tendsto M_1 (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    Tendsto (fun Δt ↦ Δt⁻¹ * ∫ s in t..(t + Δt), ∫ x, w x * φ x s ∂μE)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (∫ x, w x * φ x t ∂μE)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Tendsto (fun Δt ↦ M_inf * M_1 Δt) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hM1_tendsto
  refine squeeze_zero_norm' ?_ hlim0
  have hpos : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0), 0 < Δt := eventually_mem_nhdsWithin
  filter_upwards [hpos, hφ_L1, hφ_int, hint_space_s, hint_time_s] with Δt hΔt hL1 hfi hss hts
  have hint_diff_space : ∀ s ∈ Icc t (t + Δt), Integrable (fun x ↦ w x * (φ x s - φ x t)) μE := by
    intro s hs
    have heq : (fun x ↦ w x * (φ x s - φ x t)) = fun x ↦ w x * φ x s - w x * φ x t := by
      ext x; ring
    rw [heq]
    exact (hss s hs).sub hwφ_t
  have hcongr : EqOn (fun s ↦ ∫ x, w x * (φ x s - φ x t) ∂μE)
      (fun s ↦ (∫ x, w x * φ x s ∂μE) - (∫ x, w x * φ x t ∂μE)) (uIcc t (t + Δt)) := by
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    dsimp only
    have heq2 : (fun x ↦ w x * (φ x s - φ x t)) = fun x ↦ w x * φ x s - w x * φ x t := by
      ext x; ring
    rw [heq2, integral_sub (hss s hs) hwφ_t]
  have hc_int : (∫ _ in t..(t + Δt), ∫ x, w x * φ x t ∂μE) = Δt * ∫ x, w x * φ x t ∂μE := by
    simp [intervalIntegral.integral_const]
  have hsub : Δt⁻¹ * (∫ s in t..(t + Δt), ∫ x, w x * φ x s ∂μE) - (∫ x, w x * φ x t ∂μE) =
      Δt⁻¹ * ∫ s in t..(t + Δt), ∫ x, w x * (φ x s - φ x t) ∂μE := by
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub hts intervalIntegrable_const, hc_int]
    field_simp [hΔt.ne']
  rw [norm_norm, hsub]
  exact element_timeAvg_Linf_L1_bound μE w φ t Δt M_inf (M_1 Δt) hΔt hM_inf
    hw_bound hL1 hfi hint_diff_space

/-- **Lemma `\label{lemma::2}`, Eq. `\eqref{eq::lemma42::2}` (Divergence element limit)**:
`lim_{Δt → 0⁺} Δt⁻¹ ∫_t^{t+Δt} ∫_E div(v(x)) ψ(x) φ̄(x, s) dx ds =`
`∫_E div(v(x)) ψ(x) φ̄(x, t) dx`. -/
theorem lemma_2_div_limit (μE : Measure E)
    (divV ψ : E → ℝ) (φ : E → ℝ → ℝ) (t M_inf : ℝ) (M_1 : ℝ → ℝ)
    (hM_inf : 0 ≤ M_inf)
    (hw_bound : ∀ᵐ x ∂μE, ‖divV x * ψ x‖ ≤ M_inf)
    (hwφ_t : Integrable (fun x ↦ divV x * ψ x * φ x t) μE)
    (hφ_L1 : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ s ∈ Icc t (t + Δt), (∫ x, ‖φ x s - φ x t‖ ∂μE) ≤ M_1 Δt)
    (hφ_int : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ s ∈ Icc t (t + Δt), Integrable (fun x ↦ ‖φ x s - φ x t‖) μE)
    (hint_space_s : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ s ∈ Icc t (t + Δt), Integrable (fun x ↦ divV x * ψ x * φ x s) μE)
    (hint_time_s : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      IntervalIntegrable (fun s ↦ ∫ x, divV x * ψ x * φ x s ∂μE) volume t (t + Δt))
    (hM1_tendsto : Tendsto M_1 (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    Tendsto (fun Δt ↦ Δt⁻¹ * ∫ s in t..(t + Δt), ∫ x, divV x * ψ x * φ x s ∂μE)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (∫ x, divV x * ψ x * φ x t ∂μE)) :=
  lemma_2_element_timeAvg_limit μE (fun x ↦ divV x * ψ x) φ t M_inf M_1
    hM_inf hw_bound hwφ_t hφ_L1 hφ_int hint_space_s hint_time_s hM1_tendsto

/-- **Lemma `\label{lemma::2}`, Eq. `\eqref{eq::lemma42::3}` (Gradient element limit)**:
`lim_{Δt → 0⁺} Δt⁻¹ ∫_t^{t+Δt} ∫_E φ̄(x, s) (v(x) · ∇ψ(x)) dx ds =`
`∫_E φ̄(x, t) (v(x) · ∇ψ(x)) dx`. -/
theorem lemma_2_grad_limit [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μE : Measure E)
    (v gradψ : E → E) (φ : E → ℝ → ℝ) (t M_inf : ℝ) (M_1 : ℝ → ℝ)
    (hM_inf : 0 ≤ M_inf)
    (hw_bound : ∀ᵐ x ∂μE, ‖⟪v x, gradψ x⟫‖ ≤ M_inf)
    (hwφ_t : Integrable (fun x ↦ φ x t * ⟪v x, gradψ x⟫) μE)
    (hφ_L1 : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ s ∈ Icc t (t + Δt), (∫ x, ‖φ x s - φ x t‖ ∂μE) ≤ M_1 Δt)
    (hφ_int : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ s ∈ Icc t (t + Δt), Integrable (fun x ↦ ‖φ x s - φ x t‖) μE)
    (hint_space_s : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ s ∈ Icc t (t + Δt), Integrable (fun x ↦ φ x s * ⟪v x, gradψ x⟫) μE)
    (hint_time_s : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      IntervalIntegrable (fun s ↦ ∫ x, φ x s * ⟪v x, gradψ x⟫ ∂μE) volume t (t + Δt))
    (hM1_tendsto : Tendsto M_1 (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    Tendsto (fun Δt ↦ Δt⁻¹ * ∫ s in t..(t + Δt), ∫ x, φ x s * ⟪v x, gradψ x⟫ ∂μE)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (∫ x, φ x t * ⟪v x, gradψ x⟫ ∂μE)) := by
  have hconv := lemma_2_element_timeAvg_limit μE (fun x ↦ ⟪v x, gradψ x⟫) φ t M_inf M_1
    hM_inf hw_bound (by simpa [mul_comm] using hwφ_t) hφ_L1 hφ_int
    (by
      filter_upwards [hint_space_s] with Δt hΔt s hs
      simpa [mul_comm] using hΔt s hs)
    (by
      filter_upwards [hint_time_s] with Δt hΔt
      simpa [mul_comm] using hΔt)
    hM1_tendsto
  simpa [mul_comm] using hconv

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {l : Filter ℝ} {f : ι → ℝ → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end ElementLimits

section SpaceTimeRecovery

/-- **Recovery of the semi-discrete upwind DG formulation (`\eqref{eq::final_weak_form}`) from the
space-time slab identity (`\eqref{eq::integral1}`) as `Δt → 0⁺` (Section 3.2.2)**:
If the four space-time slab terms divided by `Δt` sum to `0` for all `Δt > 0` and converge as
`Δt → 0⁺` to the time-derivative, element-divergence, element-gradient, and upwind-facet terms,
then `upwindDGSemidiscreteForm` holds at time `t`. -/
theorem spaceTime_limit_recovers_upwindDG {d : ℕ} {Elem Facet : Type*}
    [Fintype Elem] [Fintype Facet]
    (μΩ : Measure (EuclideanSpace ℝ (Fin d)))
    (μE : Elem → Measure (EuclideanSpace ℝ (Fin d)))
    (μF : Facet → Measure (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (nF : Facet → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (dtφ ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ₁ φ₂ : Facet → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (ψ₁ ψ₂ : Facet → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (hslab : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      (∫ x, Δt⁻¹ * (φ x (t + Δt) - φ x t) * ψ x ∂μΩ) -
      (∑ e : Elem, Δt⁻¹ * ∫ s in t..(t + Δt),
        ∫ x, spatialDiv v x * ψ x * φ x s ∂(μE e)) -
      (∑ e : Elem, Δt⁻¹ * ∫ s in t..(t + Δt),
        ∫ x, φ x s * ⟪v x, gradient ψ x⟫ ∂(μE e)) +
      (∑ f : Facet, ∫ x, (Δt⁻¹ * ∫ s in t..(t + Δt),
        dgJump (ψ₁ f x * φ₁ f x s) (ψ₂ f x * φ₂ f x s) *
          ⟪v x, nF f x⟫) ∂(μF f)) = 0)
    (hlim_dt : Tendsto (fun Δt ↦ ∫ x, Δt⁻¹ * (φ x (t + Δt) - φ x t) * ψ x ∂μΩ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x, dtφ x * ψ x ∂μΩ)))
    (hlim_div : ∀ e : Elem,
      Tendsto (fun Δt ↦ Δt⁻¹ * ∫ s in t..(t + Δt),
          ∫ x, spatialDiv v x * ψ x * φ x s ∂(μE e))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x, spatialDiv v x * ψ x * φ x t ∂(μE e))))
    (hlim_grad : ∀ e : Elem,
      Tendsto (fun Δt ↦ Δt⁻¹ * ∫ s in t..(t + Δt),
          ∫ x, φ x s * ⟪v x, gradient ψ x⟫ ∂(μE e))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x, φ x t * ⟪v x, gradient ψ x⟫ ∂(μE e))))
    (hlim_facet : ∀ f : Facet,
      Tendsto (fun Δt ↦ ∫ x, (Δt⁻¹ * ∫ s in t..(t + Δt),
          dgJump (ψ₁ f x * φ₁ f x s) (ψ₂ f x * φ₂ f x s) * ⟪v x, nF f x⟫) ∂(μF f))
        (nhdsWithin 0 (Ioi 0))
        (𝓝 (∫ x, dgJump (ψ₁ f x) (ψ₂ f x) *
          upwindFlux (φ₁ f x t) (φ₂ f x t) (v x) (nF f x) ∂(μF f)))) :
    upwindDGSemidiscreteForm μΩ μE μF v nF dtφ (fun x ↦ φ x t) ψ
      (fun f x ↦ φ₁ f x t) (fun f x ↦ φ₂ f x t) ψ₁ ψ₂ := by
  classical
  exact tendsto_nhds_unique
    (((hlim_dt.sub (tendsto_finset_sum_real Finset.univ fun e _ ↦ hlim_div e)).sub
      (tendsto_finset_sum_real Finset.univ fun e _ ↦ hlim_grad e)).add
      (tendsto_finset_sum_real Finset.univ fun f _ ↦ hlim_facet f))
    (tendsto_const_nhds.congr' (hslab.mono fun _ h ↦ h.symm))

/-- **End-to-end space-time derivation of the semi-discrete upwind DG scheme
(`\eqref{eq::integral1}` → `\eqref{eq::final_weak_form}`, Section 3.2.2)**:
Chains `lemma_2_time_deriv_limit`, `lemma_2_div_limit`, `lemma_2_grad_limit`, and
`lemma_1_facet_timeAvg_limit` directly from the `Δt`-averaged space-time slab identity and
`L^∞`–`L^1` / dominated convergence hypotheses to `upwindDGSemidiscreteForm`. -/
theorem spaceTime_derivation_of_upwindDG {d : ℕ} {Elem Facet : Type*}
    [Fintype Elem] [Fintype Facet]
    (μΩ : Measure (EuclideanSpace ℝ (Fin d)))
    (μE : Elem → Measure (EuclideanSpace ℝ (Fin d)))
    (μF : Facet → Measure (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (nF : Facet → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (dtφ ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ₁ φ₂ : Facet → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (ψ₁ ψ₂ : Facet → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (hslab : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      (∫ x, Δt⁻¹ * (φ x (t + Δt) - φ x t) * ψ x ∂μΩ) -
      (∑ e : Elem, Δt⁻¹ * ∫ s in t..(t + Δt),
        ∫ x, spatialDiv v x * ψ x * φ x s ∂(μE e)) -
      (∑ e : Elem, Δt⁻¹ * ∫ s in t..(t + Δt),
        ∫ x, φ x s * ⟪v x, gradient ψ x⟫ ∂(μE e)) +
      (∑ f : Facet, ∫ x, (Δt⁻¹ * ∫ s in t..(t + Δt),
        dgJump (ψ₁ f x * φ₁ f x s) (ψ₂ f x * φ₂ f x s) * ⟪v x, nF f x⟫) ∂(μF f)) = 0)
    (bound_dt : EuclideanSpace ℝ (Fin d) → ℝ) (hbound_dt : Integrable bound_dt μΩ)
    (hmeas_dt : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      AEStronglyMeasurable (fun x ↦ Δt⁻¹ * (φ x (t + Δt) - φ x t) * ψ x) μΩ)
    (hdom_dt : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0), ∀ᵐ x ∂μΩ,
      ‖Δt⁻¹ * (φ x (t + Δt) - φ x t) * ψ x‖ ≤ bound_dt x)
    (hae_diff : ∀ᵐ x ∂μΩ,
      Tendsto (fun Δt ↦ Δt⁻¹ * (φ x (t + Δt) - φ x t)) (nhdsWithin 0 (Ioi 0)) (𝓝 (dtφ x)))
    (M_inf_div M_inf_grad : Elem → ℝ) (M_1 : Elem → ℝ → ℝ)
    (hM_inf_div : ∀ e, 0 ≤ M_inf_div e) (hM_inf_grad : ∀ e, 0 ≤ M_inf_grad e)
    (hw_div_bound : ∀ e, ∀ᵐ x ∂(μE e), ‖spatialDiv v x * ψ x‖ ≤ M_inf_div e)
    (hw_grad_bound : ∀ e, ∀ᵐ x ∂(μE e), ‖⟪v x, gradient ψ x⟫‖ ≤ M_inf_grad e)
    (hwφ_div_t : ∀ e, Integrable (fun x ↦ spatialDiv v x * ψ x * φ x t) (μE e))
    (hwφ_grad_t : ∀ e, Integrable (fun x ↦ φ x t * ⟪v x, gradient ψ x⟫) (μE e))
    (hφ_L1 : ∀ e, ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ s ∈ Icc t (t + Δt), (∫ x, ‖φ x s - φ x t‖ ∂(μE e)) ≤ M_1 e Δt)
    (hφ_int : ∀ e, ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ s ∈ Icc t (t + Δt), Integrable (fun x ↦ ‖φ x s - φ x t‖) (μE e))
    (hint_space_div : ∀ e, ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ s ∈ Icc t (t + Δt), Integrable (fun x ↦ spatialDiv v x * ψ x * φ x s) (μE e))
    (hint_time_div : ∀ e, ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      IntervalIntegrable (fun s ↦ ∫ x, spatialDiv v x * ψ x * φ x s ∂(μE e)) volume t (t + Δt))
    (hint_space_grad : ∀ e, ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ s ∈ Icc t (t + Δt), Integrable (fun x ↦ φ x s * ⟪v x, gradient ψ x⟫) (μE e))
    (hint_time_grad : ∀ e, ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      IntervalIntegrable (fun s ↦ ∫ x, φ x s * ⟪v x, gradient ψ x⟫ ∂(μE e)) volume t (t + Δt))
    (hM1_tendsto : ∀ e, Tendsto (M_1 e) (nhdsWithin 0 (Ioi 0)) (𝓝 0))
    (bound_F : Facet → EuclideanSpace ℝ (Fin d) → ℝ) (hbound_F : ∀ f, Integrable (bound_F f) (μF f))
    (hmeas_F : ∀ f, ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      AEStronglyMeasurable (fun x ↦ Δt⁻¹ * ∫ s in t..(t + Δt),
        dgJump (ψ₁ f x * φ₁ f x s) (ψ₂ f x * φ₂ f x s) * ⟪v x, nF f x⟫) (μF f))
    (hdom_F : ∀ f, ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0), ∀ᵐ x ∂(μF f),
      ‖Δt⁻¹ * ∫ s in t..(t + Δt),
        dgJump (ψ₁ f x * φ₁ f x s) (ψ₂ f x * φ₂ f x s) * ⟪v x, nF f x⟫‖ ≤ bound_F f x)
    (hae_lim_F : ∀ f, ∀ᵐ x ∂(μF f),
      Tendsto (fun Δt ↦ Δt⁻¹ * ∫ s in t..(t + Δt),
        dgJump (ψ₁ f x * φ₁ f x s) (ψ₂ f x * φ₂ f x s) * ⟪v x, nF f x⟫)
        (nhdsWithin 0 (Ioi 0))
        (𝓝 (dgJump (ψ₁ f x) (ψ₂ f x) * upwindFlux (φ₁ f x t) (φ₂ f x t) (v x) (nF f x)))) :
    upwindDGSemidiscreteForm μΩ μE μF v nF dtφ (fun x ↦ φ x t) ψ
      (fun f x ↦ φ₁ f x t) (fun f x ↦ φ₂ f x t) ψ₁ ψ₂ :=
  spaceTime_limit_recovers_upwindDG μΩ μE μF v nF φ dtφ ψ φ₁ φ₂ ψ₁ ψ₂ t hslab
    (lemma_2_time_deriv_limit μΩ φ dtφ ψ t bound_dt hbound_dt hmeas_dt hdom_dt hae_diff)
    (fun e ↦ lemma_2_div_limit (μE e) (spatialDiv v) ψ φ t (M_inf_div e) (M_1 e)
      (hM_inf_div e) (hw_div_bound e) (hwφ_div_t e) (hφ_L1 e) (hφ_int e)
      (hint_space_div e) (hint_time_div e) (hM1_tendsto e))
    (fun e ↦ lemma_2_grad_limit (μE e) v (gradient ψ) φ t (M_inf_grad e) (M_1 e)
      (hM_inf_grad e) (hw_grad_bound e) (hwφ_grad_t e) (hφ_L1 e) (hφ_int e)
      (hint_space_grad e) (hint_time_grad e) (hM1_tendsto e))
    (fun f ↦ lemma_1_facet_timeAvg_limit (μF f) v (nF f) (ψ₁ f) (ψ₂ f)
      (fun x ↦ φ₁ f x t) (fun x ↦ φ₂ f x t) (φ₁ f) (φ₂ f) t
      (bound_F f) (hbound_F f) (hmeas_F f) (hdom_F f) (hae_lim_F f))

/-- Concrete non-degenerate 1D 2-cell space-time DG witness (`\eqref{eq::integral1}` →
`\eqref{eq::final_weak_form}`): on `Ω = (0, 1)` split at `x = 1/2` into `(0, 1/2)` and `(1/2, 1)`
with velocity `v(x) = 2x₀ + 1`, facet normal `n_F = 1`, test function `ψ = 1_{(0, 1/2)}`, and
trial state `φ(x, s) = 1_{(0, 1/2)}(x) exp(-2s)`, all hypotheses of
`spaceTime_limit_recovers_upwindDG` hold at `t = 0` with non-zero time derivative, non-zero
facet jump `[[ψ]] = 1`, and non-zero upwind flux `f(1, 0, 2, 1) = 2`. -/
theorem spaceTime_limit_recovers_upwindDG_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
    let cellSet : Bool → Set (EuclideanSpace ℝ (Fin 1)) := fun b ↦
      if b then {x | x 0 ∈ Ioo (1 / 2 : ℝ) 1} else {x | x 0 ∈ Ioo (0 : ℝ) (1 / 2)}
    let μΩ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict Ω
    let μE : Bool → Measure (EuclideanSpace ℝ (Fin 1)) := fun b ↦ volume.restrict (cellSet b)
    let xF : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let μF : Unit → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Measure.dirac xF
    let v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ EuclideanSpace.single 0 (2 * x 0 + 1)
    let nF : Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
      fun x s ↦ if x 0 < 1 / 2 then Real.exp (-2 * s) else 0
    let dtφ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 < 1 / 2 then (-2 : ℝ) else 0
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 < 1 / 2 then 1 else 0
    let φ₁ : Unit → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ s ↦ Real.exp (-2 * s)
    let φ₂ : Unit → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ _ ↦ 0
    let ψ₁ : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
    let ψ₂ : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let t : ℝ := 0
    (∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      (∫ x, Δt⁻¹ * (φ x (t + Δt) - φ x t) * ψ x ∂μΩ) -
      (∑ e : Bool, Δt⁻¹ * ∫ s in t..(t + Δt), ∫ x, spatialDiv v x * ψ x * φ x s ∂(μE e)) -
      (∑ e : Bool, Δt⁻¹ * ∫ s in t..(t + Δt), ∫ x, φ x s * ⟪v x, gradient ψ x⟫ ∂(μE e)) +
      (∑ f : Unit, ∫ x, (Δt⁻¹ * ∫ s in t..(t + Δt),
        dgJump (ψ₁ f x * φ₁ f x s) (ψ₂ f x * φ₂ f x s) * ⟪v x, nF f x⟫) ∂(μF f)) = 0) ∧
    Tendsto (fun Δt ↦ ∫ x, Δt⁻¹ * (φ x (t + Δt) - φ x t) * ψ x ∂μΩ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x, dtφ x * ψ x ∂μΩ)) ∧
    (∀ e : Bool, Tendsto (fun Δt ↦ Δt⁻¹ * ∫ s in t..(t + Δt),
        ∫ x, spatialDiv v x * ψ x * φ x s ∂(μE e))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x, spatialDiv v x * ψ x * φ x t ∂(μE e)))) ∧
    (∀ e : Bool, Tendsto (fun Δt ↦ Δt⁻¹ * ∫ s in t..(t + Δt),
        ∫ x, φ x s * ⟪v x, gradient ψ x⟫ ∂(μE e))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x, φ x t * ⟪v x, gradient ψ x⟫ ∂(μE e)))) ∧
    (∀ f : Unit, Tendsto (fun Δt ↦ ∫ x, (Δt⁻¹ * ∫ s in t..(t + Δt),
        dgJump (ψ₁ f x * φ₁ f x s) (ψ₂ f x * φ₂ f x s) * ⟪v x, nF f x⟫) ∂(μF f))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x, dgJump (ψ₁ f x) (ψ₂ f x) *
        upwindFlux (φ₁ f x t) (φ₂ f x t) (v x) (nF f x) ∂(μF f)))) ∧
    upwindDGSemidiscreteForm μΩ μE μF v nF dtφ (fun x ↦ φ x t) ψ
      (fun f x ↦ φ₁ f x t) (fun f x ↦ φ₂ f x t) ψ₁ ψ₂ ∧
    dtφ ≠ 0 ∧ (∫ x, dtφ x * ψ x ∂μΩ) ≠ 0 ∧ dgJump (ψ₁ () xF) (ψ₂ () xF) ≠ 0 ∧
    upwindFlux (φ₁ () xF t) (φ₂ () xF t) (v xF) (nF () xF) ≠ 0 := by
  intro Ω cellSet μΩ μE xF μF v nF φ dtφ ψ φ₁ φ₂ ψ₁ ψ₂ t
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hΩ_meas : MeasurableSet Ω := measurableSet_Ioo.preimage hcoord.measurable
  have hE_open : ∀ b : Bool, IsOpen (cellSet b) := fun b ↦ by
    cases b <;> exact isOpen_Ioo.preimage hcoord
  have hE_meas : ∀ b : Bool, MeasurableSet (cellSet b) := fun b ↦ (hE_open b).measurableSet
  let iso : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hiso_mp : MeasurePreserving iso volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hE1_real : volume.real (cellSet false) = 1 / 2 := by
    have hpre : cellSet false = iso ⁻¹' Ioo (0 : ℝ) (1 / 2) := by ext x; simp [cellSet, iso]
    have hvol : volume (cellSet false) = ENNReal.ofReal (1 / 2) := by
      rw [hpre, hiso_mp.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
      norm_num
    simp [Measure.real, hvol]
  have hinter : Ω ∩ cellSet false = cellSet false := inter_eq_right.mpr fun x hx ↦
    ⟨(by simpa [cellSet] using hx : x 0 ∈ Ioo (0 : ℝ) (1 / 2)).1,
     (by simpa [cellSet] using hx : x 0 ∈ Ioo (0 : ℝ) (1 / 2)).2.trans (by norm_num)⟩
  have hint_Ω_ind : ∀ c : ℝ, (∫ x, (if x 0 < 1 / 2 then c else 0) * ψ x ∂μΩ) = (1 / 2) * c := by
    intro c
    have hcongr : ∀ x ∈ Ω,
        (if x 0 < 1 / 2 then c else 0) * ψ x = (cellSet false).indicator (fun _ ↦ c) x := by
      intro x hx
      by_cases hlt : x 0 < 1 / 2
      · have hxE : x ∈ cellSet false := by
          simpa [cellSet] using show x 0 ∈ Ioo (0 : ℝ) (1 / 2) from ⟨hx.1, hlt⟩
        simp only [ψ, hlt, ↓reduceIte, mul_one, Set.indicator_of_mem hxE]
      · have hxE : x ∉ cellSet false := fun hmem ↦
          hlt (by simpa [cellSet] using hmem : x 0 ∈ Ioo (0 : ℝ) (1 / 2)).2
        simp only [ψ, hlt, ↓reduceIte, mul_zero, Set.indicator_of_notMem hxE]
    rw [setIntegral_congr_fun hΩ_meas hcongr, setIntegral_indicator (hE_meas false), hinter,
      setIntegral_const, smul_eq_mul, hE1_real]
  have hdiv_v : ∀ x, spatialDiv v x = 2 := fun x ↦ by
    rw [spatialDiv_eq_deriv_one]
    have heq : (fun r : ℝ ↦ v (EuclideanSpace.single 0 r) 0) = fun r : ℝ ↦ 2 * r + 1 := by
      ext r; simp [v]
    rw [heq, (by simpa using ((hasDerivAt_id (x 0)).const_mul 2).add_const (1 : ℝ) :
      HasDerivAt (fun r : ℝ ↦ 2 * r + 1) 2 (x 0)).deriv]
  have hgrad_ψ : ∀ (e : Bool) (x : EuclideanSpace ℝ (Fin 1)),
      x ∈ cellSet e → gradient ψ x = 0 := by
    intro e x hx
    cases e
    · have hev : ψ =ᶠ[nhds x] Function.const _ (1 : ℝ) := by
        refine Filter.eventuallyEq_of_mem ((hE_open false).mem_nhds hx) fun y hy ↦ ?_
        have hy' : y 0 < 1 / 2 := (by simpa [cellSet] using hy : y 0 ∈ Ioo (0 : ℝ) (1 / 2)).2
        simp only [ψ, hy', ↓reduceIte, Function.const_apply]
      rw [hev.gradient_eq, gradient_const]
    · have hev : ψ =ᶠ[nhds x] Function.const _ (0 : ℝ) := by
        refine Filter.eventuallyEq_of_mem ((hE_open true).mem_nhds hx) fun y hy ↦ ?_
        have hy' : 1 / 2 < y 0 := (by simpa [cellSet] using hy : y 0 ∈ Ioo (1 / 2 : ℝ) 1).1
        simp only [ψ, not_lt.mpr hy'.le, ↓reduceIte, Function.const_apply]
      rw [hev.gradient_eq, gradient_const]
  have hexp_int : ∀ Δt : ℝ,
      (∫ s in (0 : ℝ)..Δt, Real.exp (-2 * s)) = -(1 / 2) * (Real.exp (-2 * Δt) - 1) := fun Δt ↦ by
    have hd : ∀ s ∈ uIcc (0 : ℝ) Δt,
        HasDerivAt (fun r : ℝ ↦ -(1 / 2) * Real.exp (-2 * r)) (Real.exp (-2 * s)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ -2 * r) (-2) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
      have h2 : HasDerivAt (fun r : ℝ ↦ -(1 / 2) * Real.exp (-2 * r))
          (-(1 / 2) * (Real.exp (-2 * s) * -2)) s :=
        ((Real.hasDerivAt_exp (-2 * s)).comp s h1).const_mul (-(1 / 2 : ℝ))
      exact h2.congr_deriv (by ring)
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (-2 * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 Δt)]
    simp [mul_sub]
  have hexp_lim : Tendsto (fun Δt : ℝ ↦ Δt⁻¹ * (Real.exp (-2 * Δt) - 1))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (-2)) := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -2 * r) (-2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
    have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * r)) (-2) 0 :=
      ((Real.hasDerivAt_exp (-2 * (0 : ℝ))).comp (0 : ℝ) h1).congr_deriv (by simp)
    simpa [smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ h ↦ ne_of_gt h)
  have hdt_eq : ∀ Δt : ℝ,
      (∫ x, Δt⁻¹ * (φ x (t + Δt) - φ x t) * ψ x ∂μΩ) =
        (1 / 2) * (Δt⁻¹ * (Real.exp (-2 * Δt) - 1)) := fun Δt ↦ by
    have hcongr : (fun x ↦ Δt⁻¹ * (φ x (t + Δt) - φ x t) * ψ x) =
        fun x ↦ (if x 0 < 1 / 2 then Δt⁻¹ * (Real.exp (-2 * Δt) - 1) else 0) * ψ x := by
      ext x
      by_cases hlt : x 0 < 1 / 2
      · simp only [φ, t, hlt, ↓reduceIte, zero_add, mul_zero, Real.exp_zero]
      · simp only [φ, hlt, ↓reduceIte, sub_zero, mul_zero, zero_mul]
    rw [hcongr, hint_Ω_ind]
  have hdt_val : (∫ x, dtφ x * ψ x ∂μΩ) = -1 := by
    change (∫ x, (if x 0 < 1 / 2 then (-2 : ℝ) else 0) * ψ x ∂μΩ) = -1
    rw [hint_Ω_ind]; norm_num
  have hdiv_false_eq : ∀ Δt : ℝ,
      (Δt⁻¹ * ∫ s in t..(t + Δt), ∫ x, spatialDiv v x * ψ x * φ x s ∂(μE false)) =
        -(1 / 2) * (Δt⁻¹ * (Real.exp (-2 * Δt) - 1)) := fun Δt ↦ by
    have hspace : ∀ s : ℝ, (∫ x, spatialDiv v x * ψ x * φ x s ∂(μE false)) = Real.exp (-2 * s) :=
      fun s ↦ by
        have hcongr : ∀ x ∈ cellSet false,
            spatialDiv v x * ψ x * φ x s = 2 * Real.exp (-2 * s) := fun x hx ↦ by
          have hx' : x 0 < 1 / 2 := (by simpa [cellSet] using hx : x 0 ∈ Ioo (0 : ℝ) (1 / 2)).2
          simp only [hdiv_v x, ψ, φ, hx', ↓reduceIte, mul_one]
        rw [setIntegral_congr_fun (hE_meas false) hcongr, setIntegral_const, smul_eq_mul, hE1_real]
        ring
    simp only [t, zero_add, hspace, hexp_int]; ring
  have hdiv_true : ∀ s : ℝ, (∫ x, spatialDiv v x * ψ x * φ x s ∂(μE true)) = 0 := fun _ ↦
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      have hx' : 1 / 2 < x 0 := (by simpa [cellSet] using hx : x 0 ∈ Ioo (1 / 2 : ℝ) 1).1
      simp only [ψ, φ, not_lt.mpr hx'.le, ↓reduceIte, mul_zero]
  have hgrad_zero : ∀ (e : Bool) (s : ℝ), (∫ x, φ x s * ⟪v x, gradient ψ x⟫ ∂(μE e)) = 0 :=
    fun e _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      simp only [hgrad_ψ e x hx, inner_zero_right, mul_zero]
  have hinner_F : ⟪v xF, nF () xF⟫ = 2 := by
    simp only [v, nF, xF, EuclideanSpace.inner_single_right, PiLp.single_apply, ↓reduceIte]
    norm_num
  have hfacet_eq : ∀ Δt : ℝ,
      (∫ x, (Δt⁻¹ * ∫ s in t..(t + Δt),
        dgJump (ψ₁ () x * φ₁ () x s) (ψ₂ () x * φ₂ () x s) * ⟪v x, nF () x⟫) ∂(μF ())) =
        -(Δt⁻¹ * (Real.exp (-2 * Δt) - 1)) := fun Δt ↦ by
    rw [show μF () = Measure.dirac xF from rfl, integral_dirac _ xF]
    have hintegrand : (fun s : ℝ ↦
        dgJump (ψ₁ () xF * φ₁ () xF s) (ψ₂ () xF * φ₂ () xF s) * ⟪v xF, nF () xF⟫) =
        fun s : ℝ ↦ 2 * Real.exp (-2 * s) := funext fun s ↦ by
      rw [hinner_F]
      simp only [dgJump_def, ψ₁, ψ₂, φ₁, φ₂, one_mul, mul_zero, sub_zero, mul_comm]
    rw [hintegrand, intervalIntegral.integral_const_mul]
    dsimp only [t]
    rw [zero_add, hexp_int]; ring
  have hslab : ∀ᶠ Δt in nhdsWithin (0 : ℝ) (Ioi 0),
      (∫ x, Δt⁻¹ * (φ x (t + Δt) - φ x t) * ψ x ∂μΩ) -
      (∑ e : Bool, Δt⁻¹ * ∫ s in t..(t + Δt), ∫ x, spatialDiv v x * ψ x * φ x s ∂(μE e)) -
      (∑ e : Bool, Δt⁻¹ * ∫ s in t..(t + Δt), ∫ x, φ x s * ⟪v x, gradient ψ x⟫ ∂(μE e)) +
      (∑ f : Unit, ∫ x, (Δt⁻¹ * ∫ s in t..(t + Δt),
        dgJump (ψ₁ f x * φ₁ f x s) (ψ₂ f x * φ₂ f x s) * ⟪v x, nF f x⟫) ∂(μF f)) = 0 :=
    Eventually.of_forall fun Δt ↦ by
      simp only [Fintype.sum_bool, hdiv_true, hgrad_zero, intervalIntegral.integral_zero, mul_zero,
        add_zero, sub_zero, Finset.univ_unique, Finset.sum_singleton, hdt_eq Δt, hdiv_false_eq Δt,
        hfacet_eq Δt]
      ring
  have hlim_dt : Tendsto (fun Δt ↦ ∫ x, Δt⁻¹ * (φ x (t + Δt) - φ x t) * ψ x ∂μΩ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x, dtφ x * ψ x ∂μΩ)) := by
    simp_rw [hdt_eq, hdt_val]
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hexp_lim
  have hlim_div : ∀ e : Bool,
      Tendsto (fun Δt ↦ Δt⁻¹ * ∫ s in t..(t + Δt),
          ∫ x, spatialDiv v x * ψ x * φ x s ∂(μE e))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x, spatialDiv v x * ψ x * φ x t ∂(μE e))) := by
    rintro (_ | _)
    · have hval : (∫ x, spatialDiv v x * ψ x * φ x t ∂(μE false)) = 1 := by
        have hcongr : ∀ x ∈ cellSet false, spatialDiv v x * ψ x * φ x t = 2 := fun x hx ↦ by
          have hx' : x 0 < 1 / 2 := (by simpa [cellSet] using hx : x 0 ∈ Ioo (0 : ℝ) (1 / 2)).2
          simp only [hdiv_v x, ψ, φ, t, hx', ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
        rw [setIntegral_congr_fun (hE_meas false) hcongr, setIntegral_const, smul_eq_mul, hE1_real]
        norm_num
      simp_rw [hdiv_false_eq, hval]
      simpa using (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul hexp_lim
    · simp only [hdiv_true, intervalIntegral.integral_zero, mul_zero, tendsto_const_nhds]
  have hlim_grad : ∀ e : Bool,
      Tendsto (fun Δt ↦ Δt⁻¹ * ∫ s in t..(t + Δt),
          ∫ x, φ x s * ⟪v x, gradient ψ x⟫ ∂(μE e))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x, φ x t * ⟪v x, gradient ψ x⟫ ∂(μE e))) := fun e ↦ by
    simp only [hgrad_zero, intervalIntegral.integral_zero, mul_zero, tendsto_const_nhds]
  have hlim_facet : ∀ f : Unit,
      Tendsto (fun Δt ↦ ∫ x, (Δt⁻¹ * ∫ s in t..(t + Δt),
          dgJump (ψ₁ f x * φ₁ f x s) (ψ₂ f x * φ₂ f x s) * ⟪v x, nF f x⟫) ∂(μF f))
        (nhdsWithin 0 (Ioi 0))
        (𝓝 (∫ x, dgJump (ψ₁ f x) (ψ₂ f x) *
          upwindFlux (φ₁ f x t) (φ₂ f x t) (v x) (nF f x) ∂(μF f))) := by
    rintro ⟨⟩
    have hval : (∫ x, dgJump (ψ₁ () x) (ψ₂ () x) *
        upwindFlux (φ₁ () x t) (φ₂ () x t) (v x) (nF () x) ∂(μF ())) = 2 := by
      rw [show μF () = Measure.dirac xF from rfl, integral_dirac _ xF]
      simp [dgJump_def, upwindFlux_def, hinner_F, ψ₁, ψ₂, φ₁, t]
    simp_rw [hfacet_eq, hval]
    simpa using hexp_lim.neg
  have hform := spaceTime_limit_recovers_upwindDG μΩ μE μF v nF φ dtφ ψ φ₁ φ₂ ψ₁ ψ₂ t
    hslab hlim_dt hlim_div hlim_grad hlim_facet
  refine ⟨hslab, hlim_dt, hlim_div, hlim_grad, hlim_facet, hform, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hval := congrFun h0 (EuclideanSpace.single 0 (0 : ℝ))
    simp [dtφ] at hval
  · rw [hdt_val]; norm_num
  · simp [dgJump_def, ψ₁, ψ₂]
  · simp [upwindFlux_def, hinner_F, φ₁, t]

end SpaceTimeRecovery

end Papers.arxiv_2305_03020
