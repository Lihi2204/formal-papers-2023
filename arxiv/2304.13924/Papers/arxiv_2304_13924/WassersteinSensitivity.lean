module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Liu, Zhihai Zhang, "Solving
   Data-Driven Newsvendor Pricing Problems with Decision-Dependent Effect", arXiv:2304.13924
   (v1), https://arxiv.org/abs/2304.13924. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Optimization.Performative.Sensitivity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Wasserstein Sensitivity, Kantorovich--Rubinstein Bounds, and Integral Differentiation

This module formalizes the Section 3.1 preliminaries and Appendix transport lemmas of
`arXiv:2304.13924v1` on canonical `Performative.IsEpsilonSensitive`, `TauCeti.wassersteinEDist 1`,
and `TauCeti.WassersteinSpace 1` carriers:

- `IsEpsSensitive`: `ε`-sensitivity of a decision-dependent distribution map in `1`-Wasserstein
  distance (`assum::eps-sensitive`, `eq::eps-sensitive`), reusing
  `Performative.IsEpsilonSensitive`.
- `kantorovich_rubinstein_abs_le`: scalar Kantorovich--Rubinstein bound (`lem::Kanto-Rubin`)
  derived directly from `TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one`.
- `norm_integral_sub_integral_le_of_lipschitz`: vector-valued expectation distance bound under
  `1`-Wasserstein transport (`lem::eps-distribution-distance`).
- `hasFDerivAt_integral_of_dominated_grad`: differentiation under the integral sign
  (`assum::switch-int`) on real Hilbert spaces using Mathlib's parametric integral theorem.

## Source correspondence

Formalizes Assumption `assum::switch-int` (`analysis.tex:13-15`), Assumption `assum::eps-sensitive`
(`analysis.tex:27-35`), Lemma `lem::Kanto-Rubin` (`appendix.tex:87-94`), and Lemma
`lem::eps-distribution-distance` (`appendix.tex:96-129`) of `arXiv:2304.13924v1`.

## Formalization notes

None for the statements in this module (the typographical duplicate `\mathbb{E}` in
`appendix.tex:91` is resolved to the standard expectation difference).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2304_13924

/-! ### 1. `ε`-Sensitivity in Canonical `1`-Wasserstein Distance (`assum::eps-sensitive`) -/

section EpsSensitive

variable {E V : Type*} [PseudoMetricSpace E] [PseudoMetricSpace V] [MeasurableSpace V]

/-- A decision-dependent measure map `D : E → Measure V` is `ε`-sensitive (`assum::eps-sensitive`,
`eq::eps-sensitive`) if `0 ≤ ε` and `W₁(D x₁, D x₂) ≤ ε * dist x₁ x₂` for all `x₁, x₂ : E`, stated
via canonical `Performative.IsEpsilonSensitive` on `TauCeti.wassersteinEDist 1`. -/
abbrev IsEpsSensitive (D : E → Measure V) (ε : ℝ) : Prop :=
  Performative.IsEpsilonSensitive D ε

/-- Definitional unfolding of `IsEpsSensitive`. -/
lemma isEpsSensitive_def (D : E → Measure V) (ε : ℝ) :
    IsEpsSensitive D ε =
      (0 ≤ ε ∧ ∀ x₁ x₂ : E,
        TauCeti.wassersteinEDist 1 (D x₁) (D x₂) ≤ ENNReal.ofReal (ε * dist x₁ x₂)) := by
  rfl

/-- Unfolding equivalence for `IsEpsSensitive`. -/
lemma isEpsSensitive_iff {D : E → Measure V} {ε : ℝ} :
    IsEpsSensitive D ε ↔
      0 ≤ ε ∧ ∀ x₁ x₂ : E,
        TauCeti.wassersteinEDist 1 (D x₁) (D x₂) ≤ ENNReal.ofReal (ε * dist x₁ x₂) :=
  Performative.isEpsilonSensitive_iff

/-- `IsEpsSensitive` implies `0 ≤ ε`. -/
lemma IsEpsSensitive.nonneg {D : E → Measure V} {ε : ℝ} (h : IsEpsSensitive D ε) : 0 ≤ ε :=
  Performative.IsEpsilonSensitive.nonneg h

/-- `IsEpsSensitive` implies the `1`-Wasserstein distance between any two distributions is
finite. -/
lemma IsEpsSensitive.wassersteinEDist_ne_top {D : E → Measure V} {ε : ℝ}
    (h : IsEpsSensitive D ε) (x₁ x₂ : E) :
    TauCeti.wassersteinEDist 1 (D x₁) (D x₂) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.2 x₁ x₂)

/-- Real-valued form of `ε`-sensitivity: `(W₁(D x₁, D x₂)).toReal ≤ ε * dist x₁ x₂`. -/
theorem IsEpsSensitive.toReal_wassersteinEDist_le {D : E → Measure V} {ε : ℝ}
    (h : IsEpsSensitive D ε) (x₁ x₂ : E) :
    (TauCeti.wassersteinEDist 1 (D x₁) (D x₂)).toReal ≤ ε * dist x₁ x₂ :=
  (ENNReal.toReal_le_of_le_ofReal (mul_nonneg h.1 dist_nonneg) (h.2 x₁ x₂))

/-- A constant (decision-independent) distribution map is `0`-sensitive. -/
theorem isEpsSensitive_const [MeasurableEq V] (μ : Measure V) :
    IsEpsSensitive (fun _ : E ↦ μ) 0 :=
  Performative.isEpsilonSensitive_const μ

/-- Monotonicity of `IsEpsSensitive` in `ε`. -/
theorem IsEpsSensitive.mono {D : E → Measure V} {ε₁ ε₂ : ℝ}
    (h : IsEpsSensitive D ε₁) (hε : ε₁ ≤ ε₂) : IsEpsSensitive D ε₂ :=
  Performative.IsEpsilonSensitive.mono h hε

/-- Bridge to canonical `TauCeti.WassersteinSpace 1 V`: `IsEpsSensitive` is equivalent to
Lipschitz continuity into `WassersteinSpace 1 V`. -/
theorem isEpsSensitive_wassersteinSpace_iff [StandardBorelSpace V] [BorelSpace V]
    [SecondCountableTopology V]
    {D : E → TauCeti.WassersteinSpace 1 V} {ε : ℝ} :
    IsEpsSensitive (fun x ↦ ((D x : ProbabilityMeasure V) : Measure V)) ε ↔
      0 ≤ ε ∧ ∀ x₁ x₂ : E, dist (D x₁) (D x₂) ≤ ε * dist x₁ x₂ := by
  constructor
  · intro h
    refine ⟨h.1, fun x₁ x₂ ↦ ?_⟩
    rw [TauCeti.WassersteinSpace.dist_def]
    exact h.toReal_wassersteinEDist_le x₁ x₂
  · rintro ⟨hε, hdist⟩
    refine ⟨hε, fun x₁ x₂ ↦ ?_⟩
    have hfin := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist (D x₁) (D x₂)
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (by
      simpa [TauCeti.WassersteinSpace.dist_def] using hdist x₁ x₂)

/-- Explicit Dirac-shift map `x ↦ Measure.dirac (T x)` is `ε`-sensitive whenever `T` is
`ε`-Lipschitz. -/
theorem isEpsSensitive_dirac [MeasurableSingletonClass V] {T : E → V} {ε : ℝ}
    (hε : 0 ≤ ε) (hT : ∀ x₁ x₂, dist (T x₁) (T x₂) ≤ ε * dist x₁ x₂) :
    IsEpsSensitive (fun x ↦ Measure.dirac (T x)) ε :=
  Performative.isEpsilonSensitive_dirac_iff.mpr ⟨hε, hT⟩

end EpsSensitive

/-! ### 2. Kantorovich--Rubinstein & Vector Bounds (`lem::Kanto-Rubin`) -/

section KantorovichRubinstein

variable {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V]

/-- **Lemma `lem::Kanto-Rubin`** (Kantorovich--Rubinstein inequality): for any `1`-Lipschitz
function `f : V → ℝ` integrable under `μ` and `ν` with finite `1`-Wasserstein distance,
`|∫ f dμ - ∫ f dν| ≤ (W₁(μ, ν)).toReal`. -/
theorem kantorovich_rubinstein_abs_le {μ ν : Measure V} {f : V → ℝ}
    (hf : LipschitzWith 1 f) (hμ : Integrable f μ) (hν : Integrable f ν)
    (hW : TauCeti.wassersteinEDist 1 μ ν ≠ ∞) :
    |∫ v, f v ∂μ - ∫ v, f v ∂ν| ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have h1 : ∫ v, f v ∂μ - ∫ v, f v ∂ν ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
    have h := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf hμ hν
    exact (ENNReal.ofReal_le_iff_le_toReal hW).mp h
  have h2 : ∫ v, f v ∂ν - ∫ v, f v ∂μ ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
    have h := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf.neg hμ.neg hν.neg
    simp only [Pi.neg_apply, integral_neg] at h
    have hsub : -(∫ v, f v ∂μ) - -(∫ v, f v ∂ν) = ∫ v, f v ∂ν - ∫ v, f v ∂μ := by ring
    rw [hsub] at h
    exact (ENNReal.ofReal_le_iff_le_toReal hW).mp h
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Scaled scalar Kantorovich--Rubinstein bound for an `L`-Lipschitz real function (`0 ≤ L`)
when `W₁(μ, ν) ≤ ENNReal.ofReal C` (`0 ≤ C`). -/
theorem abs_integral_sub_integral_le_of_lipschitz {μ ν : Measure V} {f : V → ℝ} {L C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hf : ∀ v₁ v₂, |f v₁ - f v₂| ≤ L * dist v₁ v₂)
    (hμ : Integrable f μ) (hν : Integrable f ν)
    (hW : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal C) :
    |∫ v, f v ∂μ - ∫ v, f v ∂ν| ≤ L * C := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have hconst : ∀ v₁ v₂, f v₁ = f v₂ := fun v₁ v₂ ↦ by
      have h0 := hf v₁ v₂
      simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at h0
      exact h0
    by_cases hV : Nonempty V
    · by_cases hne : ∫ v, f v ∂μ - ∫ v, f v ∂ν = 0
      · simp [hne]
      · exfalso
        have hpos : 0 < |∫ v, f v ∂μ - ∫ v, f v ∂ν| := abs_pos.mpr hne
        set t : ℝ := (C + 1) / |∫ v, f v ∂μ - ∫ v, f v ∂ν|
        have ht : 0 < t := div_pos (by linarith) hpos
        have htlip : LipschitzWith 1 (fun v ↦ t * f v) :=
          LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
            rw [Real.dist_eq, ← mul_sub, abs_mul, hconst v₁ v₂, sub_self, abs_zero, mul_zero]
            exact mul_nonneg (by norm_num) dist_nonneg
        have hW_ne : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
        have hkr := kantorovich_rubinstein_abs_le htlip (hμ.const_mul t) (hν.const_mul t) hW_ne
        rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos ht] at hkr
        have htoReal : (TauCeti.wassersteinEDist 1 μ ν).toReal ≤ C :=
          ENNReal.toReal_le_of_le_ofReal hC hW
        have hmul : t * |∫ v, f v ∂μ - ∫ v, f v ∂ν| = C + 1 :=
          div_mul_cancel₀ (C + 1) (ne_of_gt hpos)
        linarith
    · have : IsEmpty V := not_nonempty_iff.mp hV
      simp [Measure.eq_zero_of_isEmpty μ, Measure.eq_zero_of_isEmpty ν]
  · have hlip : LipschitzWith 1 (fun v ↦ L⁻¹ * f v) :=
      LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hL_pos), NNReal.coe_one,
          one_mul, inv_mul_le_iff₀ hL_pos]
        exact hf v₁ v₂
    have hW_ne : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
    have hkr := kantorovich_rubinstein_abs_le hlip (hμ.const_mul L⁻¹) (hν.const_mul L⁻¹) hW_ne
    rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hL_pos), inv_mul_le_iff₀ hL_pos] at hkr
    have htoReal : (TauCeti.wassersteinEDist 1 μ ν).toReal ≤ C :=
      ENNReal.toReal_le_of_le_ofReal hC hW
    exact hkr.trans (mul_le_mul_of_nonneg_left htoReal hL)

/-- **Lemma `lem::eps-distribution-distance`** (`appendix.tex:96-129`): for any `L`-Lipschitz
Hilbert-space-valued function `f : V → H` and measures `μ, ν` with `W₁(μ, ν) ≤ C`,
`‖∫ f dμ - ∫ f dν‖ ≤ L * C`. Proved via the paper's unit-vector inner product reduction. -/
theorem norm_integral_sub_integral_le_of_lipschitz
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ ν : Measure V} {f : V → H} {L C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hf : ∀ v₁ v₂, ‖f v₁ - f v₂‖ ≤ L * dist v₁ v₂)
    (hμ : Integrable f μ) (hν : Integrable f ν)
    (hW : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal C) :
    ‖(∫ v, f v ∂μ) - (∫ v, f v ∂ν)‖ ≤ L * C := by
  set u : H := (∫ v, f v ∂μ) - (∫ v, f v ∂ν)
  by_cases hu : u = 0
  · rw [hu, norm_zero]; exact mul_nonneg hL hC
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set e : H := ‖u‖⁻¹ • u
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hu_pos)]
    have hlip_e : ∀ v₁ v₂, |⟪e, f v₁⟫_ℝ - ⟪e, f v₂⟫_ℝ| ≤ L * dist v₁ v₂ := by
      intro v₁ v₂
      rw [← inner_sub_right]
      calc |⟪e, f v₁ - f v₂⟫_ℝ|
          ≤ ‖e‖ * ‖f v₁ - f v₂‖ := abs_real_inner_le_norm e (f v₁ - f v₂)
        _ = ‖f v₁ - f v₂‖ := by rw [he_norm, one_mul]
        _ ≤ L * dist v₁ v₂ := hf v₁ v₂
    have hμ_e : Integrable (fun v ↦ ⟪e, f v⟫_ℝ) μ :=
      (innerSL ℝ e).integrable_comp hμ
    have hν_e : Integrable (fun v ↦ ⟪e, f v⟫_ℝ) ν :=
      (innerSL ℝ e).integrable_comp hν
    have hscalar := abs_integral_sub_integral_le_of_lipschitz hL hC hlip_e hμ_e hν_e hW
    have hinner : ⟪e, u⟫_ℝ = ‖u‖ := by
      simp only [e, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [ne_of_gt hu_pos]
    have hcomp : ⟪e, u⟫_ℝ = (∫ v, ⟪e, f v⟫_ℝ ∂μ) - (∫ v, ⟪e, f v⟫_ℝ ∂ν) := by
      simp only [u, inner_sub_right]
      have h1 : ⟪e, ∫ v, f v ∂μ⟫_ℝ = ∫ v, ⟪e, f v⟫_ℝ ∂μ :=
        ((innerSL ℝ e).integral_comp_comm hμ).symm
      have h2 : ⟪e, ∫ v, f v ∂ν⟫_ℝ = ∫ v, ⟪e, f v⟫_ℝ ∂ν :=
        ((innerSL ℝ e).integral_comp_comm hν).symm
      rw [h1, h2]
    rw [← hinner, hcomp]
    exact (le_abs_self _).trans hscalar

/-- Corollary of `lem::eps-distribution-distance` under `IsEpsSensitive D ε`:
`‖∫ f d(D x₁) - ∫ f d(D x₂)‖ ≤ L * ε * dist x₁ x₂`. -/
theorem norm_integral_sub_integral_le_of_isEpsSensitive
    {E H : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {D : E → Measure V} {ε L : ℝ} {f : V → H}
    (hD : IsEpsSensitive D ε) (hL : 0 ≤ L)
    (hf : ∀ v₁ v₂, ‖f v₁ - f v₂‖ ≤ L * dist v₁ v₂)
    {x₁ x₂ : E} (hμ : Integrable f (D x₁)) (hν : Integrable f (D x₂)) :
    ‖(∫ v, f v ∂(D x₁)) - (∫ v, f v ∂(D x₂))‖ ≤ L * ε * dist x₁ x₂ := by
  have h := norm_integral_sub_integral_le_of_lipschitz hL (mul_nonneg hD.1 dist_nonneg)
    hf hμ hν (hD.2 x₁ x₂)
  linarith

/-- Scalar specialization under `IsEpsSensitive D ε`:
`|∫ f d(D x₁) - ∫ f d(D x₂)| ≤ L * ε * dist x₁ x₂`. -/
theorem abs_integral_sub_integral_le_of_isEpsSensitive
    {E : Type*} [PseudoMetricSpace E]
    {D : E → Measure V} {ε L : ℝ} {f : V → ℝ}
    (hD : IsEpsSensitive D ε) (hL : 0 ≤ L)
    (hf : ∀ v₁ v₂, |f v₁ - f v₂| ≤ L * dist v₁ v₂)
    {x₁ x₂ : E} (hμ : Integrable f (D x₁)) (hν : Integrable f (D x₂)) :
    |(∫ v, f v ∂(D x₁)) - (∫ v, f v ∂(D x₂))| ≤ L * ε * dist x₁ x₂ := by
  have h := abs_integral_sub_integral_le_of_lipschitz hL (mul_nonneg hD.1 dist_nonneg)
    hf hμ hν (hD.2 x₁ x₂)
  linarith

end KantorovichRubinstein

/-! ### 3. Differentiation Under the Integral Sign (`assum::switch-int`) -/

section SwitchInt

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace V]

/-- **Assumption `assum::switch-int`** (differentiate--integrate exchange): if `l(x, v)` has
gradient `gradL x v` in `x` on a ball around `x₀`, dominated by an integrable function `bound`,
then `x ↦ ∫ v, l x v ∂μ` is Fréchet differentiable at `x₀` with gradient
`∫ v, gradL x₀ v ∂μ`. -/
theorem hasFDerivAt_integral_of_dominated_grad
    {μ : Measure V} {l : E → V → ℝ} {gradL : E → V → E} {bound : V → ℝ} {x₀ : E} {δ : ℝ}
    (hδ : 0 < δ)
    (hl_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (l x) μ)
    (hl_int : Integrable (l x₀) μ)
    (hgrad_meas : AEStronglyMeasurable (fun v ↦ gradL x₀ v) μ)
    (hbound : ∀ᵐ v ∂μ, ∀ x ∈ Metric.ball x₀ δ, ‖gradL x v‖ ≤ bound v)
    (hbound_int : Integrable bound μ)
    (hdiff : ∀ᵐ v ∂μ, ∀ x ∈ Metric.ball x₀ δ,
      HasFDerivAt (fun y ↦ l y v) (innerSL ℝ (gradL x v)) x) :
    HasFDerivAt (fun x ↦ ∫ v, l x v ∂μ) (innerSL ℝ (∫ v, gradL x₀ v ∂μ)) x₀ := by
  have hF_meas : AEStronglyMeasurable (fun v ↦ innerSL ℝ (gradL x₀ v)) μ :=
    (innerSL ℝ).continuous.comp_aestronglyMeasurable hgrad_meas
  have hF_bound : ∀ᵐ v ∂μ, ∀ x ∈ Metric.ball x₀ δ, ‖innerSL ℝ (gradL x v)‖ ≤ bound v := by
    filter_upwards [hbound] with v hv x hx
    simpa [LinearIsometryEquiv.norm_map] using hv x hx
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := l) (F' := fun x v ↦ innerSL ℝ (gradL x v)) (x₀ := x₀) (s := Metric.ball x₀ δ)
    (Metric.ball_mem_nhds x₀ hδ) hl_meas hl_int hF_meas hF_bound hbound_int hdiff
  have hgrad_int : Integrable (fun v ↦ gradL x₀ v) μ := by
    refine hbound_int.mono' hgrad_meas ?_
    filter_upwards [hbound] with v hv
    exact hv x₀ (Metric.mem_ball_self hδ)
  have hcomm : ∫ v, innerSL ℝ (gradL x₀ v) ∂μ = innerSL ℝ (∫ v, gradL x₀ v ∂μ) :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integral_comp_comm hgrad_int
  rw [← hcomm]
  exact hres

/-- Product-rule differentiate--integrate exchange for `f(x) = ∫ v, l(x, v) * pdf(x, v) ∂ν`:
yields the Leibniz decomposition
`∇_x ∫ l(x, v) pdf(x, v) dν = ∫ (∇_x l(x, v)) pdf(x, v) dν + ∫ l(x, v) (∇_x pdf(x, v)) dν`. -/
theorem hasFDerivAt_integral_mul_pdf
    {ν : Measure V} {l pdf : E → V → ℝ} {gradL gradPdf : E → V → E}
    {bound : V → ℝ} {x₀ : E} {δ : ℝ}
    (hδ : 0 < δ)
    (hprod_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun v ↦ l x v * pdf x v) ν)
    (hprod_int : Integrable (fun v ↦ l x₀ v * pdf x₀ v) ν)
    (hterm1_int : Integrable (fun v ↦ pdf x₀ v • gradL x₀ v) ν)
    (hterm2_int : Integrable (fun v ↦ l x₀ v • gradPdf x₀ v) ν)
    (hbound : ∀ᵐ v ∂ν, ∀ x ∈ Metric.ball x₀ δ,
      ‖pdf x v • gradL x v + l x v • gradPdf x v‖ ≤ bound v)
    (hbound_int : Integrable bound ν)
    (hl_diff : ∀ᵐ v ∂ν, ∀ x ∈ Metric.ball x₀ δ,
      HasFDerivAt (fun y ↦ l y v) (innerSL ℝ (gradL x v)) x)
    (hpdf_diff : ∀ᵐ v ∂ν, ∀ x ∈ Metric.ball x₀ δ,
      HasFDerivAt (fun y ↦ pdf y v) (innerSL ℝ (gradPdf x v)) x) :
    HasFDerivAt (fun x ↦ ∫ v, l x v * pdf x v ∂ν)
      (innerSL ℝ ((∫ v, pdf x₀ v • gradL x₀ v ∂ν) + (∫ v, l x₀ v • gradPdf x₀ v ∂ν))) x₀ := by
  have hsum_meas : AEStronglyMeasurable
      (fun v ↦ pdf x₀ v • gradL x₀ v + l x₀ v • gradPdf x₀ v) ν :=
    hterm1_int.aestronglyMeasurable.add hterm2_int.aestronglyMeasurable
  have hdiff : ∀ᵐ v ∂ν, ∀ x ∈ Metric.ball x₀ δ,
      HasFDerivAt (fun y ↦ l y v * pdf y v)
        (innerSL ℝ (pdf x v • gradL x v + l x v • gradPdf x v)) x := by
    filter_upwards [hl_diff, hpdf_diff] with v hlv hpdfv x hx
    have hmul := (hlv x hx).mul (hpdfv x hx)
    convert hmul using 1
    ext h
    simp
    ring
  have h := hasFDerivAt_integral_of_dominated_grad hδ hprod_meas hprod_int hsum_meas
    hbound hbound_int hdiff
  rwa [integral_add hterm1_int hterm2_int] at h

end SwitchInt

end Papers.arxiv_2304_13924
