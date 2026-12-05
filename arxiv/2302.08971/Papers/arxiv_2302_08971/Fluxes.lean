module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simon-Christian Klein and Thomas Sonar, "Entropy-aware non-oscillatory high-order finite volume
methods using the Dafermos entropy rate criterion", arXiv:2302.08971 (v1),
https://arxiv.org/abs/2302.08971. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.08971/README.md. -/

public import Papers.arxiv_2302_08971.Preliminaries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Dafermos Fluxes, Local Information Radius, and Modified Lax–Friedrichs Flux

This module formalizes Section 3 (`3_overview.tex`) of Klein and Sonar (`arXiv:2302.08971v1`):

1. **Dafermos variational fluxes (`3_overview.tex` Definitions 5–6)**:
   - `IsDafermosFluxMinimizer` over admissible flux sets $\mathcal{F}$,
   - `IsDafermosConservedMinimizer` over admissible conserved-variable sets $\mathcal{U}$,
   - Equivalence `dafermosConserved_iff_dafermosFlux` via `f '' U_ad`, and compact existence
     `exists_dafermosConservedMinimizer_of_isCompact`.
2. **Local information diameter and radius (`3_overview.tex` Definition 7)**:
   - `localInfoEDiam` and `localInfoERadius` built on `OptimalRecovery.infoFiber`,
     `targetValueSet`, and `chebyshevERadius`, with `localInfoERadius_le_infoERadius` and
     `localInfoEDiam_le_two_mul_localInfoERadius`.
3. **Modified Lax–Friedrichs flux (`3_overview.tex` Definition 8, Lemma 1, Remark 1)**:
   - `modifiedLaxFriedrichsFlux` (guarded cleanly at `dU_l = dU_r`) and `mlfAdmissibleFluxSet`,
     proving `modifiedLaxFriedrichsFlux_mem_mlfAdmissibleFluxSet`,
     `isDafermosFluxMinimizer_modifiedLaxFriedrichsFlux`, the quadratic scalar specialization
     `scalar_modifiedLaxFriedrichsFlux_quadratic`, and scalar monotonicity
     `scalar_modifiedLaxFriedrichsFlux_monotone`.
   - **Lemma 1 (`lemma_mlf_more_dissipative_than_dafermos`,
     `lemma_mlf_more_dissipative_than_dafermos_of_isCompact_convex`)**: `modifiedLaxFriedrichsFlux`
     is at least as entropy-dissipative as every `uStar ∈ U_ad` (in particular any Dafermos
     minimizer), with `lipschitzOn_of_contDiff_fderiv_bound` bridging smooth fluxes to the
     Lipschitz bound, a compact-convex version deriving `u_c ∈ U_ad` and the Lipschitz bound
     automatically, and the Burgers non-vacuity and non-realizability witness
     `mlf_burgers_witness_not_mem_image`.
   - **Remark 1 (`remark_llf_comparison`)**: classical scalar Local Lax–Friedrichs flux
     `localLaxFriedrichsFlux` is at least as dissipative as every `f uStar` on `Set.uIcc u_l u_r`.

## Main declarations

- `Papers.«arxiv-2302.08971».IsDafermosFluxMinimizer`
- `Papers.«arxiv-2302.08971».IsDafermosConservedMinimizer`
- `Papers.«arxiv-2302.08971».dafermosConserved_iff_dafermosFlux`
- `Papers.«arxiv-2302.08971».exists_dafermosConservedMinimizer_of_isCompact`
- `Papers.«arxiv-2302.08971».localInfoEDiam`
- `Papers.«arxiv-2302.08971».localInfoERadius`
- `Papers.«arxiv-2302.08971».localInfoERadius_le_infoERadius`
- `Papers.«arxiv-2302.08971».localInfoEDiam_le_two_mul_localInfoERadius`
- `Papers.«arxiv-2302.08971».modifiedLaxFriedrichsFlux`
- `Papers.«arxiv-2302.08971».mlfAdmissibleFluxSet`
- `Papers.«arxiv-2302.08971».modifiedLaxFriedrichsFlux_mem_mlfAdmissibleFluxSet`
- `Papers.«arxiv-2302.08971».isDafermosFluxMinimizer_modifiedLaxFriedrichsFlux`
- `Papers.«arxiv-2302.08971».scalar_modifiedLaxFriedrichsFlux_quadratic`
- `Papers.«arxiv-2302.08971».scalar_modifiedLaxFriedrichsFlux_monotone`
- `Papers.«arxiv-2302.08971».lipschitzOn_of_contDiff_fderiv_bound`
- `Papers.«arxiv-2302.08971».lemma_mlf_more_dissipative_than_dafermos`
- `Papers.«arxiv-2302.08971».lemma_mlf_more_dissipative_than_dafermos_of_isCompact_convex`
- `Papers.«arxiv-2302.08971».mlf_burgers_witness_not_mem_image`
- `Papers.«arxiv-2302.08971».localLaxFriedrichsFlux`
- `Papers.«arxiv-2302.08971».remark_llf_comparison`

## Source correspondence

- `3_overview.tex`:
  - Definitions 5–6 (`Dafermos' flux`): `IsDafermosFluxMinimizer`,
    `IsDafermosConservedMinimizer`, `dafermosConserved_iff_dafermosFlux`,
    `exists_dafermosConservedMinimizer_of_isCompact`.
  - Definition 7 (`Local information radius`): `localInfoEDiam`, `localInfoERadius`,
    `localInfoERadius_le_infoERadius`, `localInfoEDiam_le_two_mul_localInfoERadius`.
  - Definition 8 (`Modified Lax-Friedrichs flux`): `modifiedLaxFriedrichsFlux`,
    `mlfAdmissibleFluxSet`, `isDafermosFluxMinimizer_modifiedLaxFriedrichsFlux`,
    `scalar_modifiedLaxFriedrichsFlux_quadratic`, `scalar_modifiedLaxFriedrichsFlux_monotone`,
    `mlf_burgers_witness_not_mem_image`.
  - Lemma 1: `lipschitzOn_of_contDiff_fderiv_bound`, `lemma_mlf_more_dissipative_than_dafermos`,
    `lemma_mlf_more_dissipative_than_dafermos_of_isCompact_convex`.
  - Remark 1: `localLaxFriedrichsFlux`, `remark_llf_comparison`.
-/

@[expose] public section

namespace Papers.arxiv_2302_08971

open scoped InnerProductSpace ENNReal
open NumericalAnalysis.OptimalRecovery

/-! ### 1. Dafermos Variational Fluxes -/

section DafermosFlux

variable {k : ℕ}

/-- **Dafermos' flux with admissible flux set `fSet`** (`3_overview.tex` Definition 5): `fStar`
minimizes $\langle U'(u_r) - U'(u_l), g \rangle$ over $g \in \mathcal{F}$. -/
def IsDafermosFluxMinimizer (fSet : Set (EuclideanSpace ℝ (Fin k)))
    (dU_l dU_r fStar : EuclideanSpace ℝ (Fin k)) : Prop :=
  fStar ∈ fSet ∧ ∀ g ∈ fSet, ⟪dU_r - dU_l, fStar⟫_ℝ ≤ ⟪dU_r - dU_l, g⟫_ℝ

theorem isDafermosFluxMinimizer_iff (fSet : Set (EuclideanSpace ℝ (Fin k)))
    (dU_l dU_r fStar : EuclideanSpace ℝ (Fin k)) :
    IsDafermosFluxMinimizer fSet dU_l dU_r fStar ↔
      fStar ∈ fSet ∧ ∀ g ∈ fSet, ⟪dU_r - dU_l, fStar⟫_ℝ ≤ ⟪dU_r - dU_l, g⟫_ℝ :=
  Iff.rfl

/-- **Dafermos' flux with admissible conserved-variable set `U_ad`** (`3_overview.tex`
Definition 6): `uStar` minimizes $\langle U'(u_r) - U'(u_l), f(u) \rangle$ over $u \in \mathcal{U}$.
-/
def IsDafermosConservedMinimizer
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (U_ad : Set (EuclideanSpace ℝ (Fin k)))
    (dU_l dU_r uStar : EuclideanSpace ℝ (Fin k)) : Prop :=
  uStar ∈ U_ad ∧ ∀ u ∈ U_ad, ⟪dU_r - dU_l, f uStar⟫_ℝ ≤ ⟪dU_r - dU_l, f u⟫_ℝ

theorem isDafermosConservedMinimizer_iff
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (U_ad : Set (EuclideanSpace ℝ (Fin k)))
    (dU_l dU_r uStar : EuclideanSpace ℝ (Fin k)) :
    IsDafermosConservedMinimizer f U_ad dU_l dU_r uStar ↔
      uStar ∈ U_ad ∧ ∀ u ∈ U_ad, ⟪dU_r - dU_l, f uStar⟫_ℝ ≤ ⟪dU_r - dU_l, f u⟫_ℝ :=
  Iff.rfl

/-- Equivalence between conserved-variable minimization over `U_ad` and flux minimization over
`f '' U_ad`. -/
theorem dafermosConserved_iff_dafermosFlux
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (U_ad : Set (EuclideanSpace ℝ (Fin k)))
    (dU_l dU_r uStar : EuclideanSpace ℝ (Fin k)) :
    IsDafermosConservedMinimizer f U_ad dU_l dU_r uStar ↔
      uStar ∈ U_ad ∧ IsDafermosFluxMinimizer (f '' U_ad) dU_l dU_r (f uStar) := by
  constructor
  · rintro ⟨hu, hmin⟩
    refine ⟨hu, Set.mem_image_of_mem f hu, ?_⟩
    rintro _ ⟨u, huU, rfl⟩
    exact hmin u huU
  · rintro ⟨hu, _, hmin⟩
    exact ⟨hu, fun u huU ↦ hmin (f u) (Set.mem_image_of_mem f huU)⟩

/-- Existence of a Dafermos conserved-variable minimizer for continuous `f` on any nonempty compact
admissible set `U_ad`. -/
theorem exists_dafermosConservedMinimizer_of_isCompact
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (hf : Continuous f)
    {U_ad : Set (EuclideanSpace ℝ (Fin k))} (hU_ne : U_ad.Nonempty) (hU_comp : IsCompact U_ad)
    (dU_l dU_r : EuclideanSpace ℝ (Fin k)) :
    ∃ uStar, IsDafermosConservedMinimizer f U_ad dU_l dU_r uStar := by
  have hcont : Continuous fun u ↦ ⟪dU_r - dU_l, f u⟫_ℝ :=
    continuous_const.inner hf
  obtain ⟨uStar, huStar, hmin⟩ := hU_comp.exists_isMinOn hU_ne hcont.continuousOn
  exact ⟨uStar, huStar, fun u huU ↦ hmin huU⟩

end DafermosFlux

/-! ### 2. Local Information Diameter and Radius -/

section LocalInfoRadius

variable {V Y Z : Type*} [PseudoMetricSpace Z]

/-- Local extended diameter of information at `u : V` (`3_overview.tex` Definition 7):
$\widehat{\mathrm{diam}}(S, \mathcal{I}, W, u) = \sup_{v \in B(\mathcal{I} u)}
\mathrm{edist}(S(v), S(u))$. -/
noncomputable def localInfoEDiam (S : V → Z) (I : V → Y) (W : Set V) (u : V) : ℝ≥0∞ :=
  ⨆ v ∈ infoFiber I W (I u), edist (S v) (S u)

theorem localInfoEDiam_def (S : V → Z) (I : V → Y) (W : Set V) (u : V) :
    localInfoEDiam S I W u = ⨆ v ∈ infoFiber I W (I u), edist (S v) (S u) :=
  rfl

/-- Local extended radius of information at observation `z : Y` (`3_overview.tex` Definition 7):
$\widehat{\mathrm{rad}}(\mathcal{V}(z))$. -/
noncomputable def localInfoERadius (S : V → Z) (I : V → Y) (W : Set V) (z : Y) : ℝ≥0∞ :=
  chebyshevERadius (targetValueSet S I W z)

theorem localInfoERadius_def (S : V → Z) (I : V → Y) (W : Set V) (z : Y) :
    localInfoERadius S I W z = chebyshevERadius (targetValueSet S I W z) :=
  rfl

/-- The local extended radius of information depends solely on the datum `z = I u` and is bounded
above by the global extended radius `infoERadius S I W` whenever `u ∈ W`. -/
theorem localInfoERadius_le_infoERadius (S : V → Z) (I : V → Y) (W : Set V) {u : V} (hu : u ∈ W) :
    localInfoERadius S I W (I u) ≤ infoERadius S I W := by
  rw [localInfoERadius_def, infoERadius_def]
  exact le_iSup₂ (f := fun z _ ↦ chebyshevERadius (targetValueSet S I W z)) (I u) ⟨u, hu, rfl⟩

/-- When `u ∈ W`, the local extended information diameter is bounded above by twice the local
extended information radius. -/
theorem localInfoEDiam_le_two_mul_localInfoERadius (S : V → Z) (I : V → Y) (W : Set V) {u : V}
    (hu : u ∈ W) :
    localInfoEDiam S I W u ≤ 2 * localInfoERadius S I W (I u) := by
  let _ : Nonempty Z := ⟨S u⟩
  rw [localInfoEDiam_def, localInfoERadius_def]
  refine iSup₂_le fun v hv ↦ ?_
  have hSu : S u ∈ targetValueSet S I W (I u) := mem_targetValueSet_iff.mpr ⟨u, hu, rfl, rfl⟩
  have hSv : S v ∈ targetValueSet S I W (I u) :=
    mem_targetValueSet_iff.mpr ⟨v, hv.1, hv.2, rfl⟩
  exact (Metric.edist_le_ediam_of_mem hSv hSu).trans (ediam_le_two_mul_chebyshevERadius _)

end LocalInfoRadius

/-! ### 3. Modified Lax–Friedrichs Flux and Dissipation Comparison -/

section ModifiedLaxFriedrichs

variable {k : ℕ}

/-- **Modified Lax–Friedrichs flux (`3_overview.tex` Definition 8)**:
$f^{\mathrm{MLF}}_{\mathcal{U}}(u_l, u_r) = f(u_c) + \frac{U'(u_l) - U'(u_r)}{\|U'(u_l) - U'(u_r)\|}
L_f \mathrm{rad}(\mathcal{U})$, guarded cleanly at `dU_l = dU_r` where the dissipative correction
vanishes. -/
noncomputable def modifiedLaxFriedrichsFlux
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (u_c : EuclideanSpace ℝ (Fin k)) (r L_f : ℝ)
    (dU_l dU_r : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  if dU_l = dU_r then f u_c
  else f u_c + (L_f * r / ‖dU_l - dU_r‖) • (dU_l - dU_r)

theorem modifiedLaxFriedrichsFlux_of_eq
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (u_c : EuclideanSpace ℝ (Fin k)) (r L_f : ℝ)
    {dU_l dU_r : EuclideanSpace ℝ (Fin k)} (h : dU_l = dU_r) :
    modifiedLaxFriedrichsFlux f u_c r L_f dU_l dU_r = f u_c := by
  simp [modifiedLaxFriedrichsFlux, h]

theorem modifiedLaxFriedrichsFlux_of_ne
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (u_c : EuclideanSpace ℝ (Fin k)) (r L_f : ℝ)
    {dU_l dU_r : EuclideanSpace ℝ (Fin k)} (h : dU_l ≠ dU_r) :
    modifiedLaxFriedrichsFlux f u_c r L_f dU_l dU_r =
      f u_c + (L_f * r / ‖dU_l - dU_r‖) • (dU_l - dU_r) := by
  simp [modifiedLaxFriedrichsFlux, h]

/-- Admissible flux ball $\mathcal{F}^{\mathrm{MLF}}(\mathcal{U}) =
\{f(u_c) + g : \|g\| \le r L_f\}$ associated with the Modified Lax–Friedrichs flux. -/
def mlfAdmissibleFluxSet
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (u_c : EuclideanSpace ℝ (Fin k)) (r L_f : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {y | ∃ g : EuclideanSpace ℝ (Fin k), ‖g‖ ≤ r * L_f ∧ y = f u_c + g}

@[simp, grind =]
theorem mem_mlfAdmissibleFluxSet_iff
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    {u_c : EuclideanSpace ℝ (Fin k)} {r L_f : ℝ} {y : EuclideanSpace ℝ (Fin k)} :
    y ∈ mlfAdmissibleFluxSet f u_c r L_f ↔
      ∃ g : EuclideanSpace ℝ (Fin k), ‖g‖ ≤ r * L_f ∧ y = f u_c + g :=
  Iff.rfl

/-- `modifiedLaxFriedrichsFlux` belongs to `mlfAdmissibleFluxSet` whenever `0 ≤ r` and `0 ≤ L_f`.
-/
theorem modifiedLaxFriedrichsFlux_mem_mlfAdmissibleFluxSet
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (u_c : EuclideanSpace ℝ (Fin k)) {r L_f : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L_f)
    (dU_l dU_r : EuclideanSpace ℝ (Fin k)) :
    modifiedLaxFriedrichsFlux f u_c r L_f dU_l dU_r ∈ mlfAdmissibleFluxSet f u_c r L_f := by
  by_cases h : dU_l = dU_r
  · rw [modifiedLaxFriedrichsFlux_of_eq f u_c r L_f h]
    exact ⟨0, by simpa using mul_nonneg hr hL, by simp⟩
  · rw [modifiedLaxFriedrichsFlux_of_ne f u_c r L_f h]
    refine ⟨(L_f * r / ‖dU_l - dU_r‖) • (dU_l - dU_r), ?_, rfl⟩
    have hnorm_pos : 0 < ‖dU_l - dU_r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hcoef : 0 ≤ L_f * r / ‖dU_l - dU_r‖ :=
      div_nonneg (mul_nonneg hL hr) hnorm_pos.le
    rw [norm_smul, Real.norm_of_nonneg hcoef, div_mul_cancel₀ _ hnorm_pos.ne', mul_comm]

/-- `modifiedLaxFriedrichsFlux` is an exact Dafermos flux minimizer over `mlfAdmissibleFluxSet`. -/
theorem isDafermosFluxMinimizer_modifiedLaxFriedrichsFlux
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (u_c : EuclideanSpace ℝ (Fin k)) {r L_f : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L_f)
    (dU_l dU_r : EuclideanSpace ℝ (Fin k)) :
    IsDafermosFluxMinimizer (mlfAdmissibleFluxSet f u_c r L_f) dU_l dU_r
      (modifiedLaxFriedrichsFlux f u_c r L_f dU_l dU_r) := by
  refine ⟨modifiedLaxFriedrichsFlux_mem_mlfAdmissibleFluxSet f u_c hr hL dU_l dU_r, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  by_cases h : dU_l = dU_r
  · simp [h]
  · rw [modifiedLaxFriedrichsFlux_of_ne f u_c r L_f h, inner_add_right, inner_add_right]
    have hnorm_pos : 0 < ‖dU_l - dU_r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hmlf_inner :
        ⟪dU_r - dU_l, (L_f * r / ‖dU_l - dU_r‖) • (dU_l - dU_r)⟫_ℝ =
          -(‖dU_r - dU_l‖ * (r * L_f)) := by
      have hsub : dU_l - dU_r = -(dU_r - dU_l) := (neg_sub dU_r dU_l).symm
      rw [hsub, norm_neg, inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq]
      field_simp [hnorm_pos.ne']
    have hcs : -(‖dU_r - dU_l‖ * (r * L_f)) ≤ ⟪dU_r - dU_l, g⟫_ℝ := by
      have h1 := abs_real_inner_le_norm (dU_r - dU_l) g
      have h2 : ‖dU_r - dU_l‖ * ‖g‖ ≤ ‖dU_r - dU_l‖ * (r * L_f) :=
        mul_le_mul_of_nonneg_left hg (norm_nonneg _)
      linarith [(abs_le.mp h1).1]
    linarith

/-- Scalar quadratic-entropy specialization (`3_overview.tex` lines 38–42): for `k = 1`,
`U(u) = u^2/2` (so `U'(u) = u`), midpoint `u_c = (1/2) • (u_l + u_r)`, and radius
`r = (1/2) * ‖u_l - u_r‖`, `modifiedLaxFriedrichsFlux` recovers
$f(\frac{u_l + u_r}{2}) + L_f \cdot \frac{u_l - u_r}{2}$. -/
theorem scalar_modifiedLaxFriedrichsFlux_quadratic
    (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (L_f : ℝ) (u_l u_r : EuclideanSpace ℝ (Fin 1)) :
    modifiedLaxFriedrichsFlux f ((1 / 2 : ℝ) • (u_l + u_r))
        ((1 / 2 : ℝ) * ‖u_l - u_r‖) L_f u_l u_r =
      f ((1 / 2 : ℝ) • (u_l + u_r)) + (L_f / 2) • (u_l - u_r) := by
  by_cases h : u_l = u_r
  · simp [modifiedLaxFriedrichsFlux_of_eq, h]
  · rw [modifiedLaxFriedrichsFlux_of_ne _ _ _ _ h]
    have hnorm : ‖u_l - u_r‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    congr 1
    refine congrArg (· • (u_l - u_r)) ?_
    field_simp [hnorm]

/-- Monotonicity of the scalar modified local Lax–Friedrichs flux (`3_overview.tex` line 42):
for a differentiable scalar flux `f : ℝ → ℝ` with `|f' x| ≤ L_f` everywhere on `ℝ`, the flux
$g(u_l, u_r) = f\!\left(\frac{u_l + u_r}{2}\right) + L_f \frac{u_l - u_r}{2}$ is nondecreasing in
`u_l` and nonincreasing in `u_r`. -/
theorem scalar_modifiedLaxFriedrichsFlux_monotone {f f' : ℝ → ℝ} {L_f : ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hL : ∀ x : ℝ, |f' x| ≤ L_f) :
    let g : ℝ → ℝ → ℝ := fun u_l u_r ↦ f ((u_l + u_r) / 2) + L_f * ((u_l - u_r) / 2)
    (∀ u_l₁ u_l₂ u_r, u_l₁ ≤ u_l₂ → g u_l₁ u_r ≤ g u_l₂ u_r) ∧
      (∀ u_l u_r₁ u_r₂, u_r₁ ≤ u_r₂ → g u_l u_r₂ ≤ g u_l u_r₁) := by
  have hlip : ∀ a b : ℝ, |f a - f b| ≤ L_f * |a - b| := by
    intro a b
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hf x).differentiableAt)
      (fun x _ ↦ by
        rw [(hf x).hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton,
          Real.norm_eq_abs]
        exact hL x)
      (Set.mem_univ b) (Set.mem_univ a)
    simpa [Real.norm_eq_abs] using hmv
  refine ⟨fun u_l₁ u_l₂ u_r hle ↦ ?_, fun u_l u_r₁ u_r₂ hle ↦ ?_⟩
  · have hdiff : 0 ≤ (u_l₂ + u_r) / 2 - (u_l₁ + u_r) / 2 := by linarith
    have hb := (abs_le.mp (hlip ((u_l₂ + u_r) / 2) ((u_l₁ + u_r) / 2))).1
    rw [abs_of_nonneg hdiff] at hb
    dsimp only
    linarith
  · have hdiff : 0 ≤ (u_l + u_r₂) / 2 - (u_l + u_r₁) / 2 := by linarith
    have hb := (abs_le.mp (hlip ((u_l + u_r₂) / 2) ((u_l + u_r₁) / 2))).2
    rw [abs_of_nonneg hdiff] at hb
    dsimp only
    linarith

/-- Smooth derivative bound implies `LipschitzOnWith` on any convex admissible set `U_ad`. -/
theorem lipschitzOn_of_contDiff_fderiv_bound
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    {U_ad : Set (EuclideanSpace ℝ (Fin k))} (hf : ContDiff ℝ 1 f) (hconv : Convex ℝ U_ad)
    {L_f : ℝ} (hbound : ∀ u ∈ U_ad, ‖fderiv ℝ f u‖ ≤ L_f) :
    ∀ u ∈ U_ad, ∀ v ∈ U_ad, ‖f u - f v‖ ≤ L_f * ‖u - v‖ := by
  intro u hu v hv
  exact hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hf.differentiable one_ne_zero x) hbound hv hu

/-- **Lemma 1 (`3_overview.tex` Lemma 1)**: the Modified Lax–Friedrichs flux is at least as
entropy-dissipative as every `uStar ∈ U_ad` (and in particular at least as dissipative as the
Dafermos flux `f uStar` over `U_ad`). -/
theorem lemma_mlf_more_dissipative_than_dafermos
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    {U_ad : Set (EuclideanSpace ℝ (Fin k))} (hbdd : Bornology.IsBounded U_ad)
    {u_c : EuclideanSpace ℝ (Fin k)} (hc : IsChebyshevCenter U_ad u_c)
    {L_f : ℝ} (hL : 0 ≤ L_f)
    (hlip : ∀ u ∈ U_ad, ∀ v ∈ U_ad, ‖f u - f v‖ ≤ L_f * ‖u - v‖)
    (hc_mem : u_c ∈ U_ad) (dU_l dU_r : EuclideanSpace ℝ (Fin k))
    {uStar : EuclideanSpace ℝ (Fin k)} (huStar : uStar ∈ U_ad) :
    ⟪dU_r - dU_l,
        modifiedLaxFriedrichsFlux f u_c (chebyshevRadius U_ad) L_f dU_l dU_r⟫_ℝ ≤
      ⟪dU_r - dU_l, f uStar⟫_ℝ := by
  by_cases h : dU_l = dU_r
  · simp [modifiedLaxFriedrichsFlux_of_eq, h]
  · have hdist : dist u_c uStar ≤ chebyshevRadius U_ad :=
      dist_le_chebyshevRadius_of_isChebyshevCenter hbdd hc huStar
    have hnorm_uc : ‖f u_c - f uStar‖ ≤ L_f * chebyshevRadius U_ad := by
      calc ‖f u_c - f uStar‖
          ≤ L_f * ‖u_c - uStar‖ := hlip u_c hc_mem uStar huStar
        _ = L_f * dist u_c uStar := by rw [dist_eq_norm]
        _ ≤ L_f * chebyshevRadius U_ad := mul_le_mul_of_nonneg_left hdist hL
    have herr : |⟪dU_r - dU_l, f u_c - f uStar⟫_ℝ| ≤
        ‖dU_r - dU_l‖ * (L_f * chebyshevRadius U_ad) := by
      calc |⟪dU_r - dU_l, f u_c - f uStar⟫_ℝ|
          ≤ ‖dU_r - dU_l‖ * ‖f u_c - f uStar‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖dU_r - dU_l‖ * (L_f * chebyshevRadius U_ad) :=
            mul_le_mul_of_nonneg_left hnorm_uc (norm_nonneg _)
    have hinner_diff : ⟪dU_r - dU_l, f u_c⟫_ℝ - ⟪dU_r - dU_l, f uStar⟫_ℝ ≤
        ‖dU_r - dU_l‖ * (L_f * chebyshevRadius U_ad) := by
      rw [← inner_sub_right]
      exact (abs_le.mp herr).2
    rw [modifiedLaxFriedrichsFlux_of_ne f u_c (chebyshevRadius U_ad) L_f h, inner_add_right]
    have hnorm_pos : 0 < ‖dU_l - dU_r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hmlf_corr :
        ⟪dU_r - dU_l, (L_f * chebyshevRadius U_ad / ‖dU_l - dU_r‖) • (dU_l - dU_r)⟫_ℝ =
          -(‖dU_r - dU_l‖ * (L_f * chebyshevRadius U_ad)) := by
      have hsub : dU_l - dU_r = -(dU_r - dU_l) := (neg_sub dU_r dU_l).symm
      rw [hsub, norm_neg, inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq]
      field_simp [hnorm_pos.ne']
    linarith

/-- **Lemma 1 on compact convex admissible sets (`3_overview.tex` Lemma 1)**: for a $C^1$ flux `f`
on a nonempty compact convex admissible set `U_ad` with Chebyshev center `u_c` and Jacobian norm
bound `L_f`, the Modified Lax–Friedrichs flux is at least as entropy-dissipative as any Dafermos
conserved-variable minimizer `uStar`, deriving `u_c ∈ U_ad` via
`IsChebyshevCenter.mem_of_isClosed_convex` and the Lipschitz bound via
`lipschitzOn_of_contDiff_fderiv_bound`. -/
theorem lemma_mlf_more_dissipative_than_dafermos_of_isCompact_convex
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (hf : ContDiff ℝ 1 f)
    {U_ad : Set (EuclideanSpace ℝ (Fin k))} (hUne : U_ad.Nonempty) (hUcomp : IsCompact U_ad)
    (hUconv : Convex ℝ U_ad) {u_c : EuclideanSpace ℝ (Fin k)} (hc : IsChebyshevCenter U_ad u_c)
    {L_f : ℝ} (hL : 0 ≤ L_f) (hbound : ∀ u ∈ U_ad, ‖fderiv ℝ f u‖ ≤ L_f)
    (dU_l dU_r : EuclideanSpace ℝ (Fin k))
    {uStar : EuclideanSpace ℝ (Fin k)}
    (huStar : IsDafermosConservedMinimizer f U_ad dU_l dU_r uStar) :
    ⟪dU_r - dU_l,
        modifiedLaxFriedrichsFlux f u_c (chebyshevRadius U_ad) L_f dU_l dU_r⟫_ℝ ≤
      ⟪dU_r - dU_l, f uStar⟫_ℝ := by
  have hbdd : Bornology.IsBounded U_ad := hUcomp.isBounded
  have hc_mem : u_c ∈ U_ad := hc.mem_of_isClosed_convex hUne hbdd hUcomp.isClosed hUconv
  have hlip : ∀ u ∈ U_ad, ∀ v ∈ U_ad, ‖f u - f v‖ ≤ L_f * ‖u - v‖ :=
    lipschitzOn_of_contDiff_fderiv_bound hf hUconv hbound
  exact lemma_mlf_more_dissipative_than_dafermos hbdd hc hL hlip hc_mem dU_l dU_r huStar.1

/-- Non-vacuity and non-realizability witness for Lemma 1 (`3_overview.tex` lines 47–50): for
Burgers' flux `burgersVecFlux` on `U_ad = Metric.closedBall 0 1`, center `u_c = 0`, `L_f = 1`,
and states `u_l = (-1) • e_0`, `u_r = 1 • e_0` (with quadratic entropy `U'(u) = u`), all
hypotheses of `lemma_mlf_more_dissipative_than_dafermos_of_isCompact_convex` hold, while
`modifiedLaxFriedrichsFlux burgersVecFlux 0 1 1 u_l u_r ∉ burgersVecFlux '' U_ad`. -/
theorem mlf_burgers_witness_not_mem_image :
    let U_ad : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let u_l : EuclideanSpace ℝ (Fin 1) := (-1 : ℝ) • EuclideanSpace.single 0 1
    let u_r : EuclideanSpace ℝ (Fin 1) := (1 : ℝ) • EuclideanSpace.single 0 1
    ContDiff ℝ 1 burgersVecFlux ∧
      U_ad.Nonempty ∧
      IsCompact U_ad ∧
      Convex ℝ U_ad ∧
      IsChebyshevCenter U_ad 0 ∧
      chebyshevRadius U_ad = 1 ∧
      (∀ u ∈ U_ad, ‖fderiv ℝ burgersVecFlux u‖ ≤ 1) ∧
      IsDafermosConservedMinimizer burgersVecFlux U_ad u_l u_r 0 ∧
      modifiedLaxFriedrichsFlux burgersVecFlux 0 1 1 u_l u_r ∉ burgersVecFlux '' U_ad := by
  dsimp only
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have he_zero : e 0 = 1 := by simp [e]
  have hcoord : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) :=
    proj0.contDiff.of_le le_top
  have hf_smooth : ContDiff ℝ 1 burgersVecFlux :=
    (contDiff_const.mul (hcoord.pow 2)).smul contDiff_const
  have hbound : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ‖fderiv ℝ burgersVecFlux u‖ ≤ 1 := by
    intro u hu
    have hfd_coord : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) proj0 u :=
      proj0.hasFDerivAt
    have hfd_scalar : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (w 0) ^ 2)
        (u 0 • proj0) u := by
      refine (((hfd_coord.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_)
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have hfd : HasFDerivAt burgersVecFlux ((u 0 • proj0).smulRight e) u :=
      hfd_scalar.smul_const e
    rw [hfd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hu_le : |u 0| ≤ 1 := by
      calc |u 0| = ‖u 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖u‖ := PiLp.norm_apply_le u 0
        _ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
    have hv_le : |v 0| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    have hmul : |u 0| * |v 0| ≤ 1 * ‖v‖ :=
      mul_le_mul hu_le hv_le (abs_nonneg _) zero_le_one
    simpa [proj0, norm_smul, Real.norm_eq_abs, he_norm, abs_mul] using hmul
  have hmin : IsDafermosConservedMinimizer burgersVecFlux (Metric.closedBall 0 1)
      ((-1 : ℝ) • e) ((1 : ℝ) • e) 0 := by
    refine ⟨Metric.mem_closedBall_self zero_le_one, fun u _ ↦ ?_⟩
    have hf0 : burgersVecFlux 0 = 0 := burgersVecFlux_zero
    have hdiff : (1 : ℝ) • e - (-1 : ℝ) • e = (2 : ℝ) • e := by
      rw [← sub_smul]
      norm_num
    rw [hf0, inner_zero_right, hdiff, burgersVecFlux_eq, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, he_norm]
    simp only [conj_trivial, one_pow, mul_one]
    positivity
  have hnot_mem : modifiedLaxFriedrichsFlux burgersVecFlux 0 1 1 ((-1 : ℝ) • e) ((1 : ℝ) • e) ∉
      burgersVecFlux '' Metric.closedBall 0 1 := by
    have hne : (-1 : ℝ) • e ≠ (1 : ℝ) • e := by
      intro heq
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) heq
      simp [he_zero] at h0
      norm_num at h0
    have hdiff : (-1 : ℝ) • e - (1 : ℝ) • e = (-2 : ℝ) • e := by
      rw [← sub_smul]
      norm_num
    have hnorm : ‖(-1 : ℝ) • e - (1 : ℝ) • e‖ = 2 := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, he_norm]
      norm_num
    have hmlf : modifiedLaxFriedrichsFlux burgersVecFlux 0 1 1 ((-1 : ℝ) • e) ((1 : ℝ) • e) =
        (-1 : ℝ) • e := by
      rw [modifiedLaxFriedrichsFlux_of_ne burgersVecFlux 0 1 1 hne, hnorm, hdiff]
      have hf0 : burgersVecFlux 0 = 0 := burgersVecFlux_zero
      rw [hf0, zero_add, smul_smul]
      norm_num
    rintro ⟨u, _, hu_eq⟩
    rw [hmlf] at hu_eq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hu_eq
    simp only [burgersVecFlux_apply_zero, PiLp.smul_apply, smul_eq_mul, he_zero, mul_one] at h0
    nlinarith [sq_nonneg (u 0)]
  exact ⟨hf_smooth, ⟨0, Metric.mem_closedBall_self zero_le_one⟩, isCompact_closedBall 0 1,
    convex_closedBall 0 1, isChebyshevCenter_closedBall (0 : EuclideanSpace ℝ (Fin 1)) zero_le_one,
    chebyshevRadius_closedBall (0 : EuclideanSpace ℝ (Fin 1)) zero_le_one, hbound, hmin, hnot_mem⟩

/-- Classical scalar Local Lax–Friedrichs flux (`3_overview.tex` Remark 1):
$f^{\mathrm{LLF}}(u_l, u_r) = \frac{1}{2}\bigl(f(u_l) + f(u_r) + c_b (u_l - u_r)\bigr)$. -/
noncomputable def localLaxFriedrichsFlux (f : ℝ → ℝ) (c_b u_l u_r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (f u_l + f u_r + c_b * (u_l - u_r))

theorem localLaxFriedrichsFlux_def (f : ℝ → ℝ) (c_b u_l u_r : ℝ) :
    localLaxFriedrichsFlux f c_b u_l u_r = (1 / 2 : ℝ) * (f u_l + f u_r + c_b * (u_l - u_r)) :=
  rfl

/-- **Remark 1 (`3_overview.tex` Remark 1)**: when $c_b \ge L_f \ge \max_{u \in [u_l, u_r]} |f'(u)|$
and the entropy variable jump shares the sign of $u_r - u_l$ (`0 ≤ (dU_r - dU_l) * (u_r - u_l)`),
the classical Local Lax–Friedrichs flux is at least as entropy-dissipative as every $f(u^*)$ for
$u^* \in \mathrm{conv}(u_l, u_r)$. -/
theorem remark_llf_comparison {f f' : ℝ → ℝ} {u_l u_r L_f c_b dU_l dU_r : ℝ}
    (hf : ∀ x ∈ Set.uIcc u_l u_r, HasDerivAt f (f' x) x)
    (hL : ∀ x ∈ Set.uIcc u_l u_r, |f' x| ≤ L_f) (hcb : L_f ≤ c_b)
    (hmono : 0 ≤ (dU_r - dU_l) * (u_r - u_l)) {uStar : ℝ} (huStar : uStar ∈ Set.uIcc u_l u_r) :
    (dU_r - dU_l) * localLaxFriedrichsFlux f c_b u_l u_r ≤ (dU_r - dU_l) * f uStar := by
  have hlip : ∀ a ∈ Set.uIcc u_l u_r, ∀ b ∈ Set.uIcc u_l u_r, |f a - f b| ≤ L_f * |a - b| := by
    intro a ha b hb
    have hmv := (convex_uIcc u_l u_r).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (hf x hx).differentiableAt)
      (fun x hx ↦ by
        rw [(hf x hx).hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton,
          Real.norm_eq_abs]
        exact hL x hx)
      hb ha
    simpa [Real.norm_eq_abs] using hmv
  rcases lt_trichotomy u_l u_r with hlt | heq | hgt
  · have hu_mem : u_l ∈ Set.uIcc u_l u_r := Set.left_mem_uIcc
    have hv_mem : u_r ∈ Set.uIcc u_l u_r := Set.right_mem_uIcc
    have hIcc : u_l ≤ uStar ∧ uStar ≤ u_r := by rwa [Set.uIcc_of_le hlt.le] at huStar
    have h1 : f u_l - f uStar ≤ L_f * (uStar - u_l) := by
      have h := (abs_le.mp (hlip u_l hu_mem uStar huStar)).2
      rwa [abs_of_nonpos (sub_nonpos.mpr hIcc.1), neg_sub] at h
    have h2 : f u_r - f uStar ≤ L_f * (u_r - uStar) := by
      have h := (abs_le.mp (hlip u_r hv_mem uStar huStar)).2
      rwa [abs_of_nonneg (sub_nonneg.mpr hIcc.2)] at h
    have hllf : localLaxFriedrichsFlux f c_b u_l u_r ≤ f uStar := by
      rw [localLaxFriedrichsFlux_def]
      have hcb_mul : L_f * (u_r - u_l) ≤ c_b * (u_r - u_l) :=
        mul_le_mul_of_nonneg_right hcb (sub_pos.mpr hlt).le
      linarith
    have hdU : 0 ≤ dU_r - dU_l :=
      nonneg_of_mul_nonneg_left hmono (sub_pos.mpr hlt)
    exact mul_le_mul_of_nonneg_left hllf hdU
  · subst heq
    rw [Set.uIcc_self, Set.mem_singleton_iff] at huStar
    subst huStar
    simp [localLaxFriedrichsFlux_def]
    linarith
  · have hu_mem : u_l ∈ Set.uIcc u_l u_r := Set.left_mem_uIcc
    have hv_mem : u_r ∈ Set.uIcc u_l u_r := Set.right_mem_uIcc
    have hIcc : u_r ≤ uStar ∧ uStar ≤ u_l := by rwa [Set.uIcc_of_ge hgt.le] at huStar
    have h1 : f uStar - f u_l ≤ L_f * (u_l - uStar) := by
      have h := (abs_le.mp (hlip uStar huStar u_l hu_mem)).2
      rwa [abs_of_nonpos (sub_nonpos.mpr hIcc.2), neg_sub] at h
    have h2 : f uStar - f u_r ≤ L_f * (uStar - u_r) := by
      have h := (abs_le.mp (hlip uStar huStar u_r hv_mem)).2
      rwa [abs_of_nonneg (sub_nonneg.mpr hIcc.1)] at h
    have hllf : f uStar ≤ localLaxFriedrichsFlux f c_b u_l u_r := by
      rw [localLaxFriedrichsFlux_def]
      have hcb_mul : L_f * (u_l - u_r) ≤ c_b * (u_l - u_r) :=
        mul_le_mul_of_nonneg_right hcb (sub_pos.mpr hgt).le
      linarith
    have hdU : dU_r - dU_l ≤ 0 := by
      have hneg : 0 ≤ (-(dU_r - dU_l)) * (u_l - u_r) := by
        nlinarith
      linarith [nonneg_of_mul_nonneg_left hneg (sub_pos.mpr hgt)]
    exact mul_le_mul_of_nonpos_left hllf hdU

end ModifiedLaxFriedrichs

end Papers.arxiv_2302_08971
