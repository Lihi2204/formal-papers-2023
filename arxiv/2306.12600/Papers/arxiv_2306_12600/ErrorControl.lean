module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stability analysis of
   an implicit and explicit numerical method for Volterra integro-differential equations with
   kernel K(x,y(t),t)", arXiv:2306.12600, https://arxiv.org/abs/2306.12600, DOI:
   https://doi.org/10.15388/LMR.2025.44494. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.RichardsonExtrapolation
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2306_12600.FirstOrderError

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Fourth- and Fifth-Order Richardson Extrapolation and Error Control (§4)

Formalization of the Richardson extrapolation error-control framework of Section 4 of
J. S. C. Prentice, *"Stability analysis of an implicit and explicit numerical method for Volterra
integro-differential equations with kernel $K(x, y(t), t)$"* (`arXiv:2306.12600`), under standard
Lean axioms:

1. **Dyadic Richardson extrapolations & embedded estimator (§4)**:
   `fourthOrderRichardson` ($Y_i^4$), `fifthOrderRichardson` ($Y_i^5$),
   `fourthOrderRichardsonEstimator` ($Y_i^4 - Y_i^5$), explicit dyadic weight formulas
   (`fourthOrderRichardson_formula`, `fifthOrderRichardson_formula`), $O(h^4)$ and $O(h^5)$
   asymptotic accuracy (`fourthOrderRichardson_isBigO`, `fifthOrderRichardson_isBigO`), and
   asymptotic exactness $Y_i^4 - Y_i^5 = -\frac{1}{64} c_4 h^4 + O(h^5)$
   (`fourthOrderRichardsonEstimator_isBigO`, `tendsto_fourthOrderRichardsonEstimator_div`,
   `fourthOrderRichardson_sub_estimator_isBigO`).
2. **Dyadic-grid endpoint specialization & non-vacuity witnesses**:
   `volterraExplicitEndpointApprox`, `volterraExplicitGridEndpoint`,
   `volterraExplicitEndpointApprox_dyadic_eq`,
   `volterraExplicitEndpointApprox_dyadic_richardson_le`,
   `volterraExplicitEndpointApprox_dyadic_estimator_eq`,
   `fourthOrderRichardsonEstimator_witness`, and the nonzero-$c_4$ quartic Volterra/ODE witness
   `volterraExplicitEndpoint_quartic_witness`.
-/

public section

open Asymptotics Filter
open scoped Topology

namespace Papers.arxiv_2306_12600

section RichardsonErrorControl

/-- Fourth-order dyadic Richardson extrapolation $Y_i^4$ using four nested grids
$h, h/2, h/4, h/8$ for a first-order numerical approximation $g(h)$. -/
noncomputable def fourthOrderRichardson (g : ℝ → ℝ) (h : ℝ) : ℝ :=
  NumericalAnalysis.dyadicRichardson 4 g h

theorem fourthOrderRichardson_def (g : ℝ → ℝ) (h : ℝ) :
    fourthOrderRichardson g h = NumericalAnalysis.dyadicRichardson 4 g h := by rfl

/-- Fifth-order dyadic Richardson extrapolation $Y_i^5$ using five nested grids
$h, h/2, h/4, h/8, h/16$ for a first-order numerical approximation $g(h)$. -/
noncomputable def fifthOrderRichardson (g : ℝ → ℝ) (h : ℝ) : ℝ :=
  NumericalAnalysis.dyadicRichardson 5 g h

theorem fifthOrderRichardson_def (g : ℝ → ℝ) (h : ℝ) :
    fifthOrderRichardson g h = NumericalAnalysis.dyadicRichardson 5 g h := by rfl

/-- Embedded Richardson error estimator $Y_i^4 - Y_i^5$ used for error control in §4. -/
noncomputable def fourthOrderRichardsonEstimator (g : ℝ → ℝ) (h : ℝ) : ℝ :=
  fourthOrderRichardson g h - fifthOrderRichardson g h

theorem fourthOrderRichardsonEstimator_def (g : ℝ → ℝ) (h : ℝ) :
    fourthOrderRichardsonEstimator g h =
      fourthOrderRichardson g h - fifthOrderRichardson g h := by rfl

/-- Explicit dyadic weight expansion for `fourthOrderRichardson`. -/
theorem fourthOrderRichardson_formula (g : ℝ → ℝ) (h : ℝ) :
    fourthOrderRichardson g h =
      -(1 / 21 : ℝ) * g h + (2 / 3 : ℝ) * g (h / 2) - (8 / 3 : ℝ) * g (h / 4) +
        (64 / 21 : ℝ) * g (h / 8) := by
  rw [fourthOrderRichardson_def, NumericalAnalysis.dyadicRichardson_four]

/-- Explicit dyadic weight expansion for `fifthOrderRichardson`. -/
theorem fifthOrderRichardson_formula (g : ℝ → ℝ) (h : ℝ) :
    fifthOrderRichardson g h =
      (1 / 315 : ℝ) * g h - (2 / 21 : ℝ) * g (h / 2) + (8 / 9 : ℝ) * g (h / 4) -
        (64 / 21 : ℝ) * g (h / 8) + (1024 / 315 : ℝ) * g (h / 16) := by
  rw [fifthOrderRichardson_def, NumericalAnalysis.dyadicRichardson_five]

/-- Fourth-order $O(h^4)$ convergence of `fourthOrderRichardson` as $h \to 0^+$. -/
theorem fourthOrderRichardson_isBigO (g : ℝ → ℝ) (yExact : ℝ) (c : ℕ → ℝ)
    (hO : (fun h ↦ g h - (yExact + ∑ j ∈ Finset.Icc 1 3, c j * h ^ j)) =O[𝓝[>] 0]
      (fun h ↦ h ^ 4)) :
    (fun h ↦ fourthOrderRichardson g h - yExact) =O[𝓝[>] 0] (fun h ↦ h ^ 4) :=
  NumericalAnalysis.richardsonCombine_isBigO_nhdsGT (by norm_num) (by norm_num) (by norm_num) hO

/-- Fifth-order $O(h^5)$ convergence of `fifthOrderRichardson` as $h \to 0^+$. -/
theorem fifthOrderRichardson_isBigO (g : ℝ → ℝ) (yExact : ℝ) (c : ℕ → ℝ)
    (hO : (fun h ↦ g h - (yExact + ∑ j ∈ Finset.Icc 1 4, c j * h ^ j)) =O[𝓝[>] 0]
      (fun h ↦ h ^ 5)) :
    (fun h ↦ fifthOrderRichardson g h - yExact) =O[𝓝[>] 0] (fun h ↦ h ^ 5) :=
  NumericalAnalysis.richardsonCombine_isBigO_nhdsGT (by norm_num) (by norm_num) (by norm_num) hO

/-- The embedded estimator $Y_i^4 - Y_i^5$ matches $-\frac{1}{64} c_4 h^4$ up to $O(h^5)$
as $h \to 0^+$. -/
theorem fourthOrderRichardsonEstimator_isBigO (g : ℝ → ℝ) (yExact : ℝ) (c : ℕ → ℝ)
    (hO : (fun h ↦ g h - (yExact + ∑ j ∈ Finset.Icc 1 4, c j * h ^ j)) =O[𝓝[>] 0]
      (fun h ↦ h ^ 5)) :
    (fun h ↦ fourthOrderRichardsonEstimator g h - (-(1 / 64 : ℝ) * c 4 * h ^ 4)) =O[𝓝[>] 0]
      (fun h ↦ h ^ 5) := by
  have h := NumericalAnalysis.richardsonCombine_sub_succ_isBigO
    (r := 1 / 2) (m := 4) (by norm_num) (by norm_num) (by norm_num) hO
  have hcoeff : (-1 : ℝ) ^ (4 - 1) * (1 / 2 : ℝ) ^ (4 * (4 - 1) / 2) * c 4 =
      -(1 / 64 : ℝ) * c 4 := by norm_num
  simpa only [fourthOrderRichardsonEstimator_def, fourthOrderRichardson_def,
    fifthOrderRichardson_def, NumericalAnalysis.dyadicRichardson_def, hcoeff] using h

/-- Asymptotic exactness of the normalized embedded estimator:
$(Y_i^4 - Y_i^5) / h^4 \to -\frac{1}{64} c_4$ as $h \to 0^+$. -/
theorem tendsto_fourthOrderRichardsonEstimator_div (g : ℝ → ℝ) (yExact : ℝ) (c : ℕ → ℝ)
    (hO : (fun h ↦ g h - (yExact + ∑ j ∈ Finset.Icc 1 4, c j * h ^ j)) =O[𝓝[>] 0]
      (fun h ↦ h ^ 5)) :
    Tendsto (fun h ↦ fourthOrderRichardsonEstimator g h / h ^ 4) (𝓝[>] 0)
      (𝓝 (-(1 / 64 : ℝ) * c 4)) := by
  have h := NumericalAnalysis.tendsto_richardsonCombine_sub_succ_div
    (r := 1 / 2) (m := 4) (by norm_num) (by norm_num) (by norm_num) hO
  have hcoeff : (-1 : ℝ) ^ (4 - 1) * (1 / 2 : ℝ) ^ (4 * (4 - 1) / 2) * c 4 =
      -(1 / 64 : ℝ) * c 4 := by norm_num
  simpa only [fourthOrderRichardsonEstimator_def, fourthOrderRichardson_def,
    fifthOrderRichardson_def, NumericalAnalysis.dyadicRichardson_def, hcoeff] using h

/-- The discrepancy between the true fourth-order error $Y_i^4 - y_{\mathrm{exact}}$ and the
embedded estimator $Y_i^4 - Y_i^5$ is $O(h^5)$ as $h \to 0^+$. -/
theorem fourthOrderRichardson_sub_estimator_isBigO (g : ℝ → ℝ) (yExact : ℝ) (c : ℕ → ℝ)
    (hO : (fun h ↦ g h - (yExact + ∑ j ∈ Finset.Icc 1 4, c j * h ^ j)) =O[𝓝[>] 0]
      (fun h ↦ h ^ 5)) :
    (fun h ↦ (fourthOrderRichardson g h - yExact) - fourthOrderRichardsonEstimator g h)
      =O[𝓝[>] 0] (fun h ↦ h ^ 5) := by
  have h5 := fifthOrderRichardson_isBigO g yExact c hO
  refine h5.congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [fourthOrderRichardsonEstimator_def]
  ring

/-- Endpoint approximation at `x₀ + T` produced by the explicit Volterra method with step `h`. -/
noncomputable def volterraExplicitEndpointApprox (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ T : ℝ) (h : ℝ) : ℝ :=
  explicitVolterraSeq f K x₀ y₀ h (Nat.floor (T / h))

theorem volterraExplicitEndpointApprox_def (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ T : ℝ) (h : ℝ) :
    volterraExplicitEndpointApprox f K x₀ y₀ T h =
      explicitVolterraSeq f K x₀ y₀ h (Nat.floor (T / h)) := by rfl

/-- Endpoint approximation at `x₀ + T` produced by the explicit Volterra method on an `N`-step
uniform partition of `[x₀, x₀ + T]` with step `T / N`. -/
noncomputable def volterraExplicitGridEndpoint (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ T : ℝ) (N : ℕ) : ℝ :=
  explicitVolterraSeq f K x₀ y₀ (T / N) N

theorem volterraExplicitGridEndpoint_def (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ T : ℝ) (N : ℕ) :
    volterraExplicitGridEndpoint f K x₀ y₀ T N =
      explicitVolterraSeq f K x₀ y₀ (T / N) N := by rfl

/-- On dyadic refinements `(1 / 2) ^ k * (T / N₀)` of an `N₀`-step partition (`T > 0`, `N₀ ≥ 1`),
`volterraExplicitEndpointApprox` agrees with `volterraExplicitGridEndpoint` on `2 ^ k * N₀`
steps. -/
theorem volterraExplicitEndpointApprox_dyadic_eq {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ y₀ T : ℝ} (hT : 0 < T) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (k : ℕ) :
    volterraExplicitEndpointApprox f K x₀ y₀ T ((1 / 2 : ℝ) ^ k * (T / N₀)) =
      volterraExplicitGridEndpoint f K x₀ y₀ T (2 ^ k * N₀) := by
  have hN₀_ne : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT_ne : T ≠ 0 := hT.ne'
  have hstep : (1 / 2 : ℝ) ^ k * (T / (N₀ : ℝ)) = T / ((2 ^ k * N₀ : ℕ) : ℝ) := by
    push_cast
    field_simp
    rw [← mul_pow]
    norm_num
  have hdiv : T / ((1 / 2 : ℝ) ^ k * (T / (N₀ : ℝ))) = ((2 ^ k * N₀ : ℕ) : ℝ) := by
    push_cast
    field_simp
    rw [← mul_pow]
    norm_num
  rw [volterraExplicitEndpointApprox_def, volterraExplicitGridEndpoint_def, hdiv,
    Nat.floor_natCast, hstep]

/-- Quantitative $O(h^4)$ error bound for `fourthOrderRichardson` applied to
`volterraExplicitEndpointApprox` along the dyadic grid hierarchy `2 ^ k * N₀` (`k = 0, 1, 2, 3`)
with base stepsize `h = T / N₀`. -/
theorem volterraExplicitEndpointApprox_dyadic_richardson_le
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ y₀ T : ℝ} (hT : 0 < T)
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {y : ℝ → ℝ} {c : ℕ → ℝ} {C : ℝ}
    (hbound : ∀ k : Fin 4,
      |volterraExplicitGridEndpoint f K x₀ y₀ T (2 ^ (k : ℕ) * N₀) -
        (y (x₀ + T) + ∑ j ∈ Finset.Icc 1 3,
          c j * ((1 / 2 : ℝ) ^ (k : ℕ) * (T / N₀)) ^ j)| ≤
        C * ((1 / 2 : ℝ) ^ (k : ℕ) * (T / N₀)) ^ 4) :
    |fourthOrderRichardson (volterraExplicitEndpointApprox f K x₀ y₀ T) (T / N₀) -
        y (x₀ + T)| ≤
      (∑ k : Fin 4, |NumericalAnalysis.dyadicRichardsonWeight 4 k| *
        ((1 / 2 : ℝ) ^ (k : ℕ)) ^ 4) * C * (T / N₀) ^ 4 := by
  set h : ℝ := T / N₀
  have hh_pos : 0 < h := div_pos hT (Nat.cast_pos.mpr (by omega))
  have hbound' : ∀ k : Fin 4,
      |volterraExplicitEndpointApprox f K x₀ y₀ T ((1 / 2 : ℝ) ^ (k : ℕ) * h) -
        (y (x₀ + T) + ∑ j ∈ Finset.Icc 1 (4 - 1),
          c j * ((1 / 2 : ℝ) ^ (k : ℕ) * h) ^ j)| ≤
        C * |(1 / 2 : ℝ) ^ (k : ℕ) * h| ^ 4 := by
    intro k
    have hk_nn : 0 ≤ (1 / 2 : ℝ) ^ (k : ℕ) * h := by positivity
    rw [volterraExplicitEndpointApprox_dyadic_eq hT hN₀ (k : ℕ), abs_of_nonneg hk_nn]
    exact hbound k
  have hle := NumericalAnalysis.abs_richardsonCombine_sub_le
    (r := (1 / 2 : ℝ)) (m := 4) (by norm_num) (by norm_num) (by norm_num) hbound'
  rw [abs_of_nonneg hh_pos.le] at hle
  rw [fourthOrderRichardson_def, NumericalAnalysis.dyadicRichardson_def]
  simpa only [NumericalAnalysis.dyadicRichardsonWeight_def] using hle

/-- Exact embedded error-estimator identity for `fourthOrderRichardsonEstimator` applied to
`volterraExplicitEndpointApprox` along the dyadic grid hierarchy `2 ^ k * N₀` (`k = 0, ..., 4`)
with base stepsize `h = T / N₀`. -/
theorem volterraExplicitEndpointApprox_dyadic_estimator_eq
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ y₀ T : ℝ} (hT : 0 < T)
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {y R : ℝ → ℝ} {c : ℕ → ℝ}
    (hexp : ∀ k : Fin 5,
      volterraExplicitGridEndpoint f K x₀ y₀ T (2 ^ (k : ℕ) * N₀) =
        y (x₀ + T) + (∑ j ∈ Finset.Icc 1 4,
          c j * ((1 / 2 : ℝ) ^ (k : ℕ) * (T / N₀)) ^ j) +
          R ((1 / 2 : ℝ) ^ (k : ℕ) * (T / N₀))) :
    fourthOrderRichardsonEstimator (volterraExplicitEndpointApprox f K x₀ y₀ T) (T / N₀) =
      -(1 / 64 : ℝ) * c 4 * (T / N₀) ^ 4 +
        (NumericalAnalysis.richardsonCombine (1 / 2) 4 R (T / N₀) -
          NumericalAnalysis.richardsonCombine (1 / 2) 5 R (T / N₀)) := by
  set h : ℝ := T / N₀
  have hexp' : ∀ k : Fin (4 + 1),
      volterraExplicitEndpointApprox f K x₀ y₀ T ((1 / 2 : ℝ) ^ (k : ℕ) * h) =
        y (x₀ + T) + (∑ j ∈ Finset.Icc 1 4,
          c j * ((1 / 2 : ℝ) ^ (k : ℕ) * h) ^ j) +
          R ((1 / 2 : ℝ) ^ (k : ℕ) * h) := by
    intro k
    rw [volterraExplicitEndpointApprox_dyadic_eq hT hN₀ (k : ℕ)]
    exact hexp k
  have heq := NumericalAnalysis.richardsonCombine_sub_succ_eq
    (r := (1 / 2 : ℝ)) (m := 4) (by norm_num) (by norm_num) (by norm_num) hexp'
  have hcoeff : (-1 : ℝ) ^ (4 - 1) * (1 / 2 : ℝ) ^ (4 * (4 - 1) / 2) * c 4 * h ^ 4 =
      -(1 / 64 : ℝ) * c 4 * h ^ 4 := by norm_num
  rw [fourthOrderRichardsonEstimator_def, fourthOrderRichardson_def, fifthOrderRichardson_def,
    NumericalAnalysis.dyadicRichardson_def, NumericalAnalysis.dyadicRichardson_def, heq,
    hcoeff, NumericalAnalysis.richardsonCombine_def, NumericalAnalysis.richardsonCombine_def]
  ring

/-- Concrete non-vacuity witness for `fourthOrderRichardsonEstimator`: on the fourth-degree
error expansion $g(h) = 1 + h + h^2 + h^3 + h^4$ with $y_{\mathrm{exact}} = 1$ and $c_4 = 1$,
$Y^4(h) - Y^5(h) = -\frac{1}{64} h^4$ identically and
$(Y^4(h) - Y^5(h)) / h^4 \to -\frac{1}{64}$. -/
theorem fourthOrderRichardsonEstimator_witness :
    (∀ h : ℝ,
      fourthOrderRichardsonEstimator (fun t ↦ 1 + t + t ^ 2 + t ^ 3 + t ^ 4) h =
        -(1 / 64 : ℝ) * h ^ 4) ∧
      Tendsto
        (fun h : ℝ ↦
          fourthOrderRichardsonEstimator (fun t ↦ 1 + t + t ^ 2 + t ^ 3 + t ^ 4) h / h ^ 4)
        (𝓝[>] 0) (𝓝 (-(1 / 64 : ℝ))) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [fourthOrderRichardsonEstimator_def, fourthOrderRichardson_formula,
      fifthOrderRichardson_formula]
    ring
  · have hO : (fun h : ℝ ↦
        (1 + h + h ^ 2 + h ^ 3 + h ^ 4) -
          (1 + ∑ j ∈ Finset.Icc 1 4, (1 : ℝ) * h ^ j)) =O[𝓝[>] 0] (fun h ↦ h ^ 5) := by
      have hzero : (fun h : ℝ ↦
          (1 + h + h ^ 2 + h ^ 3 + h ^ 4) -
            (1 + ∑ j ∈ Finset.Icc 1 4, (1 : ℝ) * h ^ j)) = fun _ ↦ 0 := by
        ext h
        have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
        rw [hIcc]
        norm_num
        ring
      rw [hzero]
      exact Asymptotics.isBigO_zero _ _
    simpa using tendsto_fourthOrderRichardsonEstimator_div
      (fun t ↦ 1 + t + t ^ 2 + t ^ 3 + t ^ 4) 1 (fun _ ↦ 1) hO

private lemma sum_range_pow_four (N : ℕ) :
    30 * ∑ j ∈ Finset.range N, (j : ℝ) ^ 4 =
      6 * (N : ℝ) ^ 5 - 15 * (N : ℝ) ^ 4 + 10 * (N : ℝ) ^ 3 - N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma explicitVolterraSeq_quartic (h : ℝ) (i : ℕ) :
    explicitVolterraSeq (fun x _ ↦ x ^ 4) (fun _ _ _ ↦ 0) 0 0 h i =
      h * ∑ j ∈ Finset.range i, ((j : ℝ) * h) ^ 4 := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [explicitVolterraSeq_succ, explicitVolterraNext_def, ih, Finset.sum_range_succ]
    have htrap : trapeziumKernelSum (fun _ _ _ ↦ (0 : ℝ)) 0 h n (gridNode 0 h n)
        (explicitVolterraSeq (fun x _ ↦ x ^ 4) (fun _ _ _ ↦ 0) 0 0 h) = 0 := by
      simp [trapeziumKernelSum_def]
    rw [htrap, gridNode_def, zero_add]
    ring

private lemma volterraExplicitGridEndpoint_quartic {N : ℕ} (hN : 1 ≤ N) :
    volterraExplicitGridEndpoint (fun x _ ↦ x ^ 4) (fun _ _ _ ↦ 0) 0 0 1 N =
      1 / 5 - (1 / 2 : ℝ) * (1 / N) + (1 / 3 : ℝ) * (1 / N) ^ 2 -
        (1 / 30 : ℝ) * (1 / N) ^ 4 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [volterraExplicitGridEndpoint_def, explicitVolterraSeq_quartic]
  have hsum_eq : ∑ j ∈ Finset.range N, ((j : ℝ) * (1 / (N : ℝ))) ^ 4 =
      (1 / (N : ℝ)) ^ 4 * ∑ j ∈ Finset.range N, (j : ℝ) ^ 4 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum_eq]
  set S : ℝ := ∑ j ∈ Finset.range N, (j : ℝ) ^ 4
  have hfaul : 30 * S = 6 * (N : ℝ) ^ 5 - 15 * (N : ℝ) ^ 4 + 10 * (N : ℝ) ^ 3 - N :=
    sum_range_pow_four N
  field_simp
  linarith

/-- Concrete nonzero-$c_4$ Volterra/ODE witness: for $y'(x) = x^4$, $K \equiv 0$, $y(0) = 0$ on
$[0, 1]$ ($y(1) = 1 / 5$), the explicit method has asymptotic error expansion
$\frac{1}{5} - \frac{1}{2} h + \frac{1}{3} h^2 - \frac{1}{30} h^4$ ($c_4 = -\frac{1}{30} \neq 0$),
so on every dyadic grid hierarchy $h = 1 / N_0$ ($N_0 \ge 1$),
$Y^4(h) = \frac{1}{5} + \frac{1}{1920} h^4$, $Y^5(h) = \frac{1}{5}$, and
$Y^4(h) - Y^5(h) = \frac{1}{1920} h^4$. -/
theorem volterraExplicitEndpoint_quartic_witness :
    ∀ (N₀ : ℕ), 1 ≤ N₀ →
      let h : ℝ := 1 / (N₀ : ℝ)
      fourthOrderRichardson
          (volterraExplicitEndpointApprox (fun x _ ↦ x ^ 4) (fun _ _ _ ↦ 0) 0 0 1) h =
        1 / 5 + (1 / 1920 : ℝ) * h ^ 4 ∧
      fifthOrderRichardson
          (volterraExplicitEndpointApprox (fun x _ ↦ x ^ 4) (fun _ _ _ ↦ 0) 0 0 1) h =
        1 / 5 ∧
      fourthOrderRichardsonEstimator
          (volterraExplicitEndpointApprox (fun x _ ↦ x ^ 4) (fun _ _ _ ↦ 0) 0 0 1) h =
        (1 / 1920 : ℝ) * h ^ 4 := by
  intro N₀ hN₀
  dsimp only
  set h : ℝ := 1 / (N₀ : ℝ)
  set g := volterraExplicitEndpointApprox (fun x _ ↦ x ^ 4) (fun _ _ _ ↦ 0) 0 0 1
  set c : ℕ → ℝ := fun j ↦
    if j = 1 then -(1 / 2) else if j = 2 then 1 / 3 else if j = 4 then -(1 / 30) else 0
  set y : ℝ → ℝ := fun x ↦ x ^ 5 / 5
  have hgrid : ∀ k : ℕ,
      volterraExplicitGridEndpoint (fun x _ ↦ x ^ 4) (fun _ _ _ ↦ 0) 0 0 1 (2 ^ k * N₀) =
        1 / 5 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * h) +
          (1 / 3 : ℝ) * ((1 / 2 : ℝ) ^ k * h) ^ 2 -
          (1 / 30 : ℝ) * ((1 / 2 : ℝ) ^ k * h) ^ 4 := by
    intro k
    have hk_pos : 1 ≤ 2 ^ k * N₀ := Nat.mul_pos (pow_pos (by norm_num) k) (by omega)
    rw [volterraExplicitGridEndpoint_quartic hk_pos]
    have hinv : (1 : ℝ) / ((2 ^ k * N₀ : ℕ) : ℝ) = (1 / 2 : ℝ) ^ k * h := by
      simp only [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_div, mul_inv, inv_pow]
    rw [hinv]
  have hsum4 : ∀ t : ℝ,
      y (0 + 1) + (∑ j ∈ Finset.Icc 1 4, c j * t ^ j) + (0 : ℝ) =
        1 / 5 - (1 / 2 : ℝ) * t + (1 / 3 : ℝ) * t ^ 2 - (1 / 30 : ℝ) * t ^ 4 := by
    intro t
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc]
    simp [y, c]
    ring
  have hsum3 : ∀ t : ℝ,
      y (0 + 1) + (∑ j ∈ Finset.Icc 1 (4 - 1), c j * t ^ j) + c 4 * t ^ 4 + (0 : ℝ) =
        1 / 5 - (1 / 2 : ℝ) * t + (1 / 3 : ℝ) * t ^ 2 - (1 / 30 : ℝ) * t ^ 4 := by
    intro t
    have hIcc : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
    rw [hIcc]
    simp [y, c]
    ring
  have hest : fourthOrderRichardsonEstimator g h = (1 / 1920 : ℝ) * h ^ 4 := by
    have heq := volterraExplicitEndpointApprox_dyadic_estimator_eq
      (f := fun x _ ↦ x ^ 4) (K := fun _ _ _ ↦ 0) (x₀ := 0) (y₀ := 0) (T := 1)
      zero_lt_one hN₀ (y := y) (R := fun _ ↦ 0) (c := c) fun k ↦ by
        rw [hgrid (k : ℕ), ← hsum4]
    have hR4 : NumericalAnalysis.richardsonCombine (1 / 2) 4 (fun _ ↦ 0) h = 0 :=
      NumericalAnalysis.richardsonCombine_const (by norm_num) (by norm_num) (by norm_num) 0 h
    have hR5 : NumericalAnalysis.richardsonCombine (1 / 2) 5 (fun _ ↦ 0) h = 0 :=
      NumericalAnalysis.richardsonCombine_const (by norm_num) (by norm_num) (by norm_num) 0 h
    rw [hR4, hR5] at heq
    have hc4 : c 4 = -(1 / 30 : ℝ) := by simp [c]
    rw [hc4] at heq
    linarith
  have h4 : fourthOrderRichardson g h = 1 / 5 + (1 / 1920 : ℝ) * h ^ 4 := by
    have hexp4 : ∀ k : Fin 4,
        g ((1 / 2 : ℝ) ^ (k : ℕ) * h) =
          y (0 + 1) + (∑ j ∈ Finset.Icc 1 (4 - 1),
            c j * ((1 / 2 : ℝ) ^ (k : ℕ) * h) ^ j) +
            c 4 * ((1 / 2 : ℝ) ^ (k : ℕ) * h) ^ 4 + (0 : ℝ) := by
      intro k
      rw [hsum3, ← hgrid (k : ℕ)]
      exact volterraExplicitEndpointApprox_dyadic_eq zero_lt_one hN₀ (k : ℕ)
    have hsub := NumericalAnalysis.richardsonCombine_sub_eq
      (r := (1 / 2 : ℝ)) (m := 4) (by norm_num) (by norm_num) (by norm_num)
      (N := g) (R := fun _ ↦ 0) (M := y (0 + 1)) (K := c) (h := h) hexp4
    rw [fourthOrderRichardson_def, NumericalAnalysis.dyadicRichardson_def]
    have hc4 : c 4 = -(1 / 30 : ℝ) := by simp [c]
    have hy1 : y (0 + 1) = 1 / 5 := by simp [y]
    simp only [mul_zero, Finset.sum_const_zero, add_zero, hc4, hy1] at hsub
    linarith
  have h5 : fifthOrderRichardson g h = 1 / 5 := by
    have hdef := fourthOrderRichardsonEstimator_def g h
    linarith
  exact ⟨h4, h5, hest⟩

end RichardsonErrorControl

end Papers.arxiv_2306_12600
