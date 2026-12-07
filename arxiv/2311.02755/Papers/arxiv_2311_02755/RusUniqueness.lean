module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nourredine Houari and Faouzi Haddouchi,
   "Solvability of a sixth-order boundary value problem with multi-point and multi-term
   integral boundary conditions", arXiv:2311.02755 (v2), https://arxiv.org/abs/2311.02755.
   Original paper copyright (c) 2023 Nourredine Houari and Faouzi Haddouchi, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Topology.FixedPoint.Rus
public import Papers.arxiv_2311_02755.IntegralOperator

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Uniqueness via Rus's Two-Metric Fixed-Point Theorem

Formalizes Section 2's Hölder and Minkowski inequalities on $J = [0, 1]$ (`unitIccMeasure`), the
two-metric framework on $C([0, 1], \mathbb{R})$ (`Papers.arxiv_2311_02755.supMetric` and
`Papers.arxiv_2311_02755.lpDist`/`Papers.arxiv_2311_02755.lpMetric`), the Rus contraction
constant `Papers.arxiv_2311_02755.NonlocalBVP6.rusPhi`, the $L^p$ Minkowski bound for the full
Green's kernel `Papers.arxiv_2311_02755.NonlocalBVP6.lpNorm_fullGreenKernel_le`, the repaired Rus
two-metric contraction `Papers.arxiv_2311_02755.isRusContraction_integralOp` using the conjugate
exponent $q = p / (p - 1)$, Theorem 3.3 (`\label{thm2}`,
`Papers.arxiv_2311_02755.existsUnique_bvp6Sol_of_rus`), and explicit counterexamples documenting
the strict-inequality typo in `(H3)` and the $L^p$/$L^q$ metric mismatch in Theorem 3.3's proof.

## Main declarations

- `Papers.arxiv_2311_02755.holder_inequality_unitIcc`,
  `Papers.arxiv_2311_02755.holder_inequality_one_top_unitIcc`,
  `Papers.arxiv_2311_02755.minkowski_inequality_unitIcc`: Section 2 Hölder and Minkowski
  inequalities on $L^p([0, 1])$.
- `Papers.arxiv_2311_02755.supMetric`, `Papers.arxiv_2311_02755.supMetric_def`,
  `Papers.arxiv_2311_02755.supMetric_dist`, `Papers.arxiv_2311_02755.completeSpace_supMetric`:
  complete supremum metric $d(u_1, u_2) = \max_{t \in [0, 1]} |u_1(t) - u_2(t)|$ on
  `C(Set.Icc (0 : ℝ) 1, ℝ)`.
- `Papers.arxiv_2311_02755.lpDist`, `Papers.arxiv_2311_02755.lpDist_def`,
  `Papers.arxiv_2311_02755.lpDist_nonneg`, `Papers.arxiv_2311_02755.lpDist_self`,
  `Papers.arxiv_2311_02755.lpDist_comm`, `Papers.arxiv_2311_02755.lpDist_triangle`,
  `Papers.arxiv_2311_02755.eq_of_lpDist_eq_zero`,
  `Papers.arxiv_2311_02755.lpDist_eq_intervalIntegral`,
  `Papers.arxiv_2311_02755.lpDist_le_supDist`, `Papers.arxiv_2311_02755.lpMetric`,
  `Papers.arxiv_2311_02755.lpMetric_def`, `Papers.arxiv_2311_02755.lpMetric_dist`: $L^p([0, 1])$
  distance and metric on `C(Set.Icc (0 : ℝ) 1, ℝ)` for $1 \le p$.
- `Papers.arxiv_2311_02755.NonlocalBVP6.rusPhi`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.rusPhi_def`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.rusPhi_eq_antideriv`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.rusPhi_nonneg`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.rusPhi_pos`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.lpNorm_fullGreenKernel_le`: Rus contraction constant
  $\Phi$ and its $L^p$ kernel bound.
- `Papers.arxiv_2311_02755.NonlocalBVP6.dist_integralOp_le_rusPhi`,
  `Papers.arxiv_2311_02755.isRusContraction_integralOp`,
  `Papers.arxiv_2311_02755.existsUnique_fixedPt_integralOp_of_rus`,
  `Papers.arxiv_2311_02755.existsUnique_bvp6Sol_of_rus`: repaired Rus contraction estimate and
  Theorem 3.3.
- `Papers.arxiv_2311_02755.not_exists_strict_lipschitz_bvp6`,
  `Papers.arxiv_2311_02755.exists_counterexample_rusLpContraction_erratum`: counterexamples for
  the strict-`<` Lipschitz statement `(H3)` and the $L^p$/$L^q$ discrepancy in Theorem 3.3's proof.

## Source correspondence

All labels refer to `main.tex` (`arXiv:2311.02755v2`):
- Section 2, Theorem 2.2 (Hölder inequality, lines 117–120):
  `Papers.arxiv_2311_02755.holder_inequality_unitIcc`,
  `Papers.arxiv_2311_02755.holder_inequality_one_top_unitIcc`.
- Section 2, Theorem 2.3 (Minkowski's inequality, lines 121–123):
  `Papers.arxiv_2311_02755.minkowski_inequality_unitIcc`.
- Section 2, Theorem 2.4 (`\label{Thm Rus}`, lines 127–138): applied via
  `FixedPoint.IsRusContraction.existsUnique_fixedPt`.
- Section 3, two metrics and Theorem 3.3 (`\label{thm2}`, lines 406–471):
  `Papers.arxiv_2311_02755.supMetric`, `Papers.arxiv_2311_02755.lpMetric`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.rusPhi`,
  `Papers.arxiv_2311_02755.isRusContraction_integralOp`,
  `Papers.arxiv_2311_02755.existsUnique_fixedPt_integralOp_of_rus`,
  `Papers.arxiv_2311_02755.existsUnique_bvp6Sol_of_rus`.

## Formalization Notes

1. **Strict Lipschitz inequality in `(H3)` (Theorem 3.3, line 416)**: the source writes
   $|f(t, u_1) - f(t, u_2)| < L |u_1 - u_2|$ for all $t \in [0, 1]$ and $u_1, u_2 \in \mathbb{R}$,
   which fails at $u_1 = u_2$ (`Papers.arxiv_2311_02755.not_exists_strict_lipschitz_bvp6`).
   Replacing `<` with $\le$ matches line 438 of the proof and renders Theorem 3.3 non-vacuous.
2. **$L^p$/$L^q$ metric mismatch in Theorem 3.3's proof (lines 417, 440–470)**: after applying
   Hölder's inequality with $\lVert H(t, \cdot)\rVert_p \lVert u_1 - u_2\rVert_q$
   ($1/p + 1/q = 1$), the source replaces $\lVert u_1 - u_2\rVert_q$ by the $L^p$ metric
   $\sigma(u_1, u_2)$ and claims $A$ is a contraction in $\sigma$. Theorem
   `Papers.arxiv_2311_02755.exists_counterexample_rusLpContraction_erratum` gives a concrete
   `NonlocalBVP6` with $\mu \ne 0$, $p = 3/2$, $L$-Lipschitz $f$, and $L \Phi = 99/100 < 1$ for
   which both $d(Au_1, Au_2) \le L\Phi\,\sigma(u_1, u_2)$ and
   $\sigma(Au_1, Au_2) \le \nu\,\sigma(u_1, u_2)$ (for every $\nu < 1$) fail. Theorem
   `Papers.arxiv_2311_02755.existsUnique_bvp6Sol_of_rus` remains true as stated by instantiating
   `FixedPoint.IsRusContraction` with the conjugate $L^q$ metric `lpMetric q`.
-/

public section

namespace Papers.arxiv_2311_02755

open MeasureTheory Set Filter Function FixedPoint
open scoped BigOperators Topology ENNReal

/-! ### Hölder and Minkowski inequalities on `J = [0, 1]` -/

private lemma lpNorm_mul_le_of_holderTriple {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1]
    {f g : Set.Icc (0 : ℝ) 1 → ℝ} (hf : MemLp f p unitIccMeasure)
    (hg : MemLp g q unitIccMeasure) :
    MemLp (f * g) 1 unitIccMeasure ∧
      lpNorm (f * g) 1 unitIccMeasure ≤
        lpNorm f p unitIccMeasure * lpNorm g q unitIccMeasure := by
  refine ⟨hf.mul hg, ?_⟩
  have he := eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := unitIccMeasure) (φ := f) (f := g)
    (p := p) (q := q) (r := 1) zero_lt_one
  have hfin : eLpNorm f p unitIccMeasure * eLpNorm g q unitIccMeasure ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne
  have hreal := ENNReal.toReal_mono hfin he
  have hsmul : f • g = f * g := rfl
  rwa [hsmul, ENNReal.toReal_mul, toReal_eLpNorm, toReal_eLpNorm, toReal_eLpNorm] at hreal

/-- Hölder's inequality on $J = [0, 1]$ for conjugate exponents $p > 1$ and $q > 1$ satisfying
$\frac{1}{p} + \frac{1}{q} = 1$: if $f \in L^p(J)$ and $g \in L^q(J)$, then $f g \in L^1(J)$ and
$\lVert f g\rVert_1 \le \lVert f\rVert_p \lVert g\rVert_q$. -/
theorem holder_inequality_unitIcc {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) {f g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) unitIccMeasure)
    (hg : MemLp g (ENNReal.ofReal q) unitIccMeasure) :
    MemLp (f * g) 1 unitIccMeasure ∧
      lpNorm (f * g) 1 unitIccMeasure ≤
        lpNorm f (ENNReal.ofReal p) unitIccMeasure *
          lpNorm g (ENNReal.ofReal q) unitIccMeasure := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp0.le) (inv_nonneg.mpr hq0.le)]
    simp only [← one_div, hpq, ENNReal.ofReal_one, div_one]
  exact lpNorm_mul_le_of_holderTriple hf hg

/-- Endpoint Hölder inequality on $J = [0, 1]$: if $f \in L^1(J)$ and $g \in L^\infty(J)$, then
$f g \in L^1(J)$ and $\lVert f g\rVert_1 \le \lVert f\rVert_1 \lVert g\rVert_\infty$. -/
theorem holder_inequality_one_top_unitIcc {f g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf : MemLp f 1 unitIccMeasure) (hg : MemLp g ⊤ unitIccMeasure) :
    MemLp (f * g) 1 unitIccMeasure ∧
      lpNorm (f * g) 1 unitIccMeasure ≤
        lpNorm f 1 unitIccMeasure * lpNorm g ⊤ unitIccMeasure :=
  lpNorm_mul_le_of_holderTriple hf hg

/-- Minkowski's triangle inequality on $J = [0, 1]$: for $1 \le p < \infty$, if $f, g \in L^p(J)$,
then $f + g \in L^p(J)$ and $\lVert f + g\rVert_p \le \lVert f\rVert_p + \lVert g\rVert_p$. -/
theorem minkowski_inequality_unitIcc {p : ℝ} (hp : 1 ≤ p) {f g : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) unitIccMeasure)
    (hg : MemLp g (ENNReal.ofReal p) unitIccMeasure) :
    MemLp (f + g) (ENNReal.ofReal p) unitIccMeasure ∧
      lpNorm (f + g) (ENNReal.ofReal p) unitIccMeasure ≤
        lpNorm f (ENNReal.ofReal p) unitIccMeasure +
          lpNorm g (ENNReal.ofReal p) unitIccMeasure :=
  ⟨hf.add hg, lpNorm_add_le hf (ENNReal.one_le_ofReal.mpr hp)⟩

/-! ### Two metrics on `C(Set.Icc (0 : ℝ) 1, ℝ)` -/

/-- The standard complete supremum metric $d(u_1, u_2) = \max_{t \in [0, 1]} |u_1(t) - u_2(t)|$ on
`C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
@[instance_reducible]
noncomputable def supMetric : MetricSpace C(Set.Icc (0 : ℝ) 1, ℝ) :=
  inferInstance

/-- Explicit unfolding formula for `supMetric`. -/
lemma supMetric_def :
    supMetric = (inferInstance : MetricSpace C(Set.Icc (0 : ℝ) 1, ℝ)) := by
  rfl

/-- Distance evaluation for `supMetric`. -/
@[simp, grind =]
lemma supMetric_dist (u₁ u₂ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    supMetric.dist u₁ u₂ = dist u₁ u₂ := by
  rfl

/-- Completeness of `C(Set.Icc (0 : ℝ) 1, ℝ)` under `supMetric`. -/
lemma completeSpace_supMetric :
    @CompleteSpace C(Set.Icc (0 : ℝ) 1, ℝ) supMetric.toUniformSpace :=
  inferInstance

private lemma continuous_memLp {v : Set.Icc (0 : ℝ) 1 → ℝ} (hv : Continuous v) (q : ℝ≥0∞) :
    MemLp v q unitIccMeasure := by
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨v, hv⟩
  exact MemLp.of_bound g.continuous.measurable.aestronglyMeasurable ‖g‖
    (.of_forall fun s ↦ ContinuousMap.norm_coe_le_norm g s)

private lemma continuousOn_memLp {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) (q : ℝ≥0∞) :
    MemLp (fun s : Set.Icc (0 : ℝ) 1 ↦ f s) q unitIccMeasure :=
  continuous_memLp (continuousOn_iff_continuous_domRestrict.mp hf) q

private lemma continuous_lpNorm_eq_intervalIntegral {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) {p : ℝ} (hp : 0 < p) :
    lpNorm (fun s : Set.Icc (0 : ℝ) 1 ↦ f s) (ENNReal.ofReal p) unitIccMeasure =
      (∫ s in (0 : ℝ)..1, |f s| ^ p) ^ (1 / p) := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : AEStronglyMeasurable (fun s : Set.Icc (0 : ℝ) 1 ↦ f s) unitIccMeasure :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable.aestronglyMeasurable
  rw [lpNorm_eq_integral_norm_rpow_toReal hp₀ hp_top hm, ENNReal.toReal_ofReal hp.le, one_div]
  simp only [Real.norm_eq_abs]
  rw [integral_unitIccMeasure_eq_intervalIntegral fun s ↦ |f s| ^ p]

/-- The $L^p([0, 1])$ distance $\bigl(\int_0^1 |u_1(t) - u_2(t)|^p\,\mathrm{d}t\bigr)^{1/p}$ on
`C(Set.Icc (0 : ℝ) 1, ℝ)`, formalized via `MeasureTheory.lpNorm` against `unitIccMeasure`. -/
noncomputable def lpDist (p : ℝ) (u₁ u₂ : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  MeasureTheory.lpNorm (fun t : Set.Icc (0 : ℝ) 1 ↦ u₁ t - u₂ t)
    (ENNReal.ofReal p) unitIccMeasure

/-- Explicit unfolding formula for `lpDist`. -/
lemma lpDist_def (p : ℝ) (u₁ u₂ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    lpDist p u₁ u₂ =
      MeasureTheory.lpNorm (fun t : Set.Icc (0 : ℝ) 1 ↦ u₁ t - u₂ t)
        (ENNReal.ofReal p) unitIccMeasure := by
  rfl

/-- Nonnegativity of `lpDist`. -/
lemma lpDist_nonneg (p : ℝ) (u₁ u₂ : C(Set.Icc (0 : ℝ) 1, ℝ)) : 0 ≤ lpDist p u₁ u₂ :=
  lpNorm_nonneg

/-- Reflexivity of `lpDist`. -/
@[simp]
lemma lpDist_self (p : ℝ) (u : C(Set.Icc (0 : ℝ) 1, ℝ)) : lpDist p u u = 0 := by
  simp [lpDist_def]

/-- Symmetry of `lpDist`. -/
lemma lpDist_comm (p : ℝ) (u₁ u₂ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    lpDist p u₁ u₂ = lpDist p u₂ u₁ :=
  lpNorm_sub_comm _ _ _ _

/-- Triangle inequality for `lpDist` when `1 ≤ p`. -/
lemma lpDist_triangle {p : ℝ} (hp : 1 ≤ p) (u₁ u₂ u₃ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    lpDist p u₁ u₃ ≤ lpDist p u₁ u₂ + lpDist p u₂ u₃ := by
  have h1 : MemLp (fun t : Set.Icc (0 : ℝ) 1 ↦ u₁ t) (ENNReal.ofReal p) unitIccMeasure :=
    MemLp.of_bound u₁.continuous.measurable.aestronglyMeasurable ‖u₁‖
      (.of_forall fun t ↦ ContinuousMap.norm_coe_le_norm u₁ t)
  have h2 : MemLp (fun t : Set.Icc (0 : ℝ) 1 ↦ u₂ t) (ENNReal.ofReal p) unitIccMeasure :=
    MemLp.of_bound u₂.continuous.measurable.aestronglyMeasurable ‖u₂‖
      (.of_forall fun t ↦ ContinuousMap.norm_coe_le_norm u₂ t)
  exact lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub h1 h2 (ENNReal.one_le_ofReal.mpr hp)

/-- Definiteness of `lpDist` on continuous functions when `0 < p`. -/
lemma eq_of_lpDist_eq_zero {p : ℝ} (hp : 0 < p) {u₁ u₂ : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (h : lpDist p u₁ u₂ = 0) : u₁ = u₂ := by
  have hmem : MemLp (fun t : Set.Icc (0 : ℝ) 1 ↦ (u₁ - u₂) t)
      (ENNReal.ofReal p) unitIccMeasure :=
    MemLp.of_bound (u₁ - u₂).continuous.measurable.aestronglyMeasurable ‖u₁ - u₂‖
      (.of_forall fun t ↦ ContinuousMap.norm_coe_le_norm (u₁ - u₂) t)
  have hae : ((u₁ - u₂ : C(Set.Icc (0 : ℝ) 1, ℝ)) : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[unitIccMeasure] 0 :=
    (lpNorm_eq_zero hmem (ENNReal.ofReal_ne_zero_iff.mpr hp)).mp h
  exact sub_eq_zero.mp (continuous_eq_zero_of_ae_eq_zero_unitIcc hae)

/-- Interval-integral formula for `lpDist` when `0 < p`. -/
lemma lpDist_eq_intervalIntegral {p : ℝ} (hp : 0 < p) (u₁ u₂ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    lpDist p u₁ u₂ =
      (∫ s in (0 : ℝ)..1, |extendUnitIcc u₁ s - extendUnitIcc u₂ s| ^ p) ^ (1 / p) := by
  have hcont : ContinuousOn (fun s ↦ extendUnitIcc u₁ s - extendUnitIcc u₂ s) (Set.Icc 0 1) :=
    (continuousOn_extendUnitIcc u₁).sub (continuousOn_extendUnitIcc u₂)
  have heq : (fun t : Set.Icc (0 : ℝ) 1 ↦ u₁ t - u₂ t) =
      fun t : Set.Icc (0 : ℝ) 1 ↦ extendUnitIcc u₁ t - extendUnitIcc u₂ t := by
    ext t
    rw [extendUnitIcc_coe, extendUnitIcc_coe]
  rw [lpDist_def, heq, continuous_lpNorm_eq_intervalIntegral hcont hp]

/-- Domination of `lpDist` by `supMetric.dist` for any `0 < p`. -/
lemma lpDist_le_supDist {p : ℝ} (hp : 0 < p) (u₁ u₂ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    lpDist p u₁ u₂ ≤ supMetric.dist u₁ u₂ := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmem : MemLp (fun _ : Set.Icc (0 : ℝ) 1 ↦ dist u₁ u₂)
      (ENNReal.ofReal p) unitIccMeasure :=
    MemLp.of_bound aestronglyMeasurable_const (dist u₁ u₂)
      (.of_forall fun _ ↦ by rw [Real.norm_of_nonneg dist_nonneg])
  have hmono : lpDist p u₁ u₂ ≤
      lpNorm (fun _ : Set.Icc (0 : ℝ) 1 ↦ dist u₁ u₂) (ENNReal.ofReal p) unitIccMeasure :=
    lpNorm_mono_real hmem fun t ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist t
  have hconst : lpNorm (fun _ : Set.Icc (0 : ℝ) 1 ↦ dist u₁ u₂)
      (ENNReal.ofReal p) unitIccMeasure = dist u₁ u₂ := by
    rw [lpNorm_const' hp₀ hp_top (dist u₁ u₂), Real.norm_of_nonneg dist_nonneg]
    simp [Measure.real, unitIccMeasure_univ]
  exact hmono.trans_eq hconst

/-- Auxiliary $L^p([0, 1])$ metric on `C(Set.Icc (0 : ℝ) 1, ℝ)` for `1 ≤ p`. -/
@[instance_reducible]
noncomputable def lpMetric (p : ℝ) (hp : 1 ≤ p) : MetricSpace C(Set.Icc (0 : ℝ) 1, ℝ) where
  dist := lpDist p
  dist_self := lpDist_self p
  dist_comm := lpDist_comm p
  dist_triangle := lpDist_triangle hp
  eq_of_dist_eq_zero := eq_of_lpDist_eq_zero (lt_of_lt_of_le zero_lt_one hp)

/-- Explicit unfolding of the distance function of `lpMetric`. -/
lemma lpMetric_def (p : ℝ) (hp : 1 ≤ p) : (lpMetric p hp).dist = lpDist p := by
  rfl

/-- Distance evaluation for `lpMetric`. -/
@[simp]
lemma lpMetric_dist (p : ℝ) (hp : 1 ≤ p) (u₁ u₂ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (lpMetric p hp).dist u₁ u₂ = lpDist p u₁ u₂ := by
  rfl

/-! ### Rus contraction constant $\Phi$ and $L^p$ kernel estimate -/

namespace NonlocalBVP6

/-- Rus contraction kernel constant $\Phi$ for exponent $p > 1$:
$$\Phi = \left(\int_0^1 |G(1, s)|^p\,\mathrm{d}s\right)^{1/p}
  + \frac{1}{|\mu|} \sum_{i=1}^{m-1} |\alpha_i|
    \left(\int_0^1 \left|\int_{\eta_i}^{\eta_{i+1}} G(\tau, s)\,\mathrm{d}\tau\right|^p
      \,\mathrm{d}s\right)^{1/p}
  + \frac{1}{|\mu|} \sum_{j=1}^m |\beta_j|
    \left(\int_0^1 |G(\eta_j, s)|^p\,\mathrm{d}s\right)^{1/p}.$$ -/
noncomputable def rusPhi (P : NonlocalBVP6) (p : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, |greenKernel 1 s| ^ p) ^ (1 / p) +
    (1 / |P.mu|) * ∑ i : Fin (P.m - 1), |P.α i| *
      ((∫ s in (0 : ℝ)..1,
        |(∫ τ in P.η (P.leftIdx i)..P.η (P.rightIdx i), greenKernel τ s)| ^ p) ^ (1 / p)) +
    (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j| *
      ((∫ s in (0 : ℝ)..1, |greenKernel (P.η j) s| ^ p) ^ (1 / p))

/-- Explicit unfolding formula for `NonlocalBVP6.rusPhi`. -/
lemma rusPhi_def (P : NonlocalBVP6) (p : ℝ) :
    P.rusPhi p =
      (∫ s in (0 : ℝ)..1, |greenKernel 1 s| ^ p) ^ (1 / p) +
        (1 / |P.mu|) * ∑ i : Fin (P.m - 1), |P.α i| *
          ((∫ s in (0 : ℝ)..1,
            |(∫ τ in P.η (P.leftIdx i)..P.η (P.rightIdx i), greenKernel τ s)| ^ p) ^ (1 / p)) +
        (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j| *
          ((∫ s in (0 : ℝ)..1, |greenKernel (P.η j) s| ^ p) ^ (1 / p)) := by
  rfl

/-- Antiderivative form of `NonlocalBVP6.rusPhi`, rewriting
$\int_{\eta_i}^{\eta_{i+1}} G(\tau, s)\,\mathrm{d}\tau$ as
$K(\eta_{i+1}, s) - K(\eta_i, s)$. -/
lemma rusPhi_eq_antideriv (P : NonlocalBVP6) (p : ℝ) :
    P.rusPhi p =
      (∫ s in (0 : ℝ)..1, |greenKernel 1 s| ^ p) ^ (1 / p) +
        (1 / |P.mu|) * ∑ i : Fin (P.m - 1), |P.α i| *
          ((∫ s in (0 : ℝ)..1,
            |antiderivGreenKernel (P.η (P.rightIdx i)) s -
              antiderivGreenKernel (P.η (P.leftIdx i)) s| ^ p) ^ (1 / p)) +
        (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j| *
          ((∫ s in (0 : ℝ)..1, |greenKernel (P.η j) s| ^ p) ^ (1 / p)) := by
  rw [rusPhi_def]
  simp only [intervalIntegral_greenKernel]

private lemma rusPhi_eq_lpNorm (P : NonlocalBVP6) {p : ℝ} (hp : 0 < p) :
    P.rusPhi p =
      lpNorm (fun s : Set.Icc (0 : ℝ) 1 ↦ greenKernel 1 s) (ENNReal.ofReal p) unitIccMeasure +
        (1 / |P.mu|) * ∑ i : Fin (P.m - 1), |P.α i| *
          lpNorm (fun s : Set.Icc (0 : ℝ) 1 ↦
            antiderivGreenKernel (P.η (P.rightIdx i)) s -
              antiderivGreenKernel (P.η (P.leftIdx i)) s) (ENNReal.ofReal p) unitIccMeasure +
        (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j| *
          lpNorm (fun s : Set.Icc (0 : ℝ) 1 ↦ greenKernel (P.η j) s)
            (ENNReal.ofReal p) unitIccMeasure := by
  rw [rusPhi_eq_antideriv]
  have h1 : ContinuousOn (fun s ↦ greenKernel 1 s) (Set.Icc 0 1) :=
    (continuous_greenKernel.comp (continuous_const.prodMk continuous_id)).continuousOn
  have h2 : ∀ i : Fin (P.m - 1), ContinuousOn (fun s ↦
      antiderivGreenKernel (P.η (P.rightIdx i)) s -
        antiderivGreenKernel (P.η (P.leftIdx i)) s) (Set.Icc 0 1) := fun i ↦
    ((continuous_antiderivGreenKernel.comp (continuous_const.prodMk continuous_id)).sub
      (continuous_antiderivGreenKernel.comp (continuous_const.prodMk continuous_id))).continuousOn
  have h3 : ∀ j : Fin P.m, ContinuousOn (fun s ↦ greenKernel (P.η j) s) (Set.Icc 0 1) :=
    fun j ↦ (continuous_greenKernel.comp (continuous_const.prodMk continuous_id)).continuousOn
  rw [continuous_lpNorm_eq_intervalIntegral h1 hp]
  congr 1
  · congr 1
    refine congr_arg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [continuous_lpNorm_eq_intervalIntegral (h2 i) hp]
  · refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [continuous_lpNorm_eq_intervalIntegral (h3 j) hp]

/-- Nonnegativity of `NonlocalBVP6.rusPhi`. -/
lemma rusPhi_nonneg (P : NonlocalBVP6) (p : ℝ) : 0 ≤ P.rusPhi p := by
  rw [rusPhi_def]
  have hrpow : ∀ f : ℝ → ℝ, 0 ≤ (∫ s in (0 : ℝ)..1, |f s| ^ p) ^ (1 / p) := fun f ↦
    Real.rpow_nonneg (intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
      Real.rpow_nonneg (abs_nonneg _) p) (1 / p)
  have hsum1 : 0 ≤ ∑ i : Fin (P.m - 1), |P.α i| *
      ((∫ s in (0 : ℝ)..1,
        |(∫ τ in P.η (P.leftIdx i)..P.η (P.rightIdx i), greenKernel τ s)| ^ p) ^ (1 / p)) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hrpow _)
  have hsum2 : 0 ≤ ∑ j : Fin P.m, |P.β j| *
      ((∫ s in (0 : ℝ)..1, |greenKernel (P.η j) s| ^ p) ^ (1 / p)) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hrpow _)
  positivity [hrpow (greenKernel 1)]

/-- Strict positivity of `NonlocalBVP6.rusPhi` for every `0 < p`. -/
lemma rusPhi_pos (P : NonlocalBVP6) {p : ℝ} (hp : 0 < p) : 0 < P.rusPhi p := by
  have hcont : Continuous fun s : Set.Icc (0 : ℝ) 1 ↦ |greenKernel 1 s| ^ p :=
    ((continuous_greenKernel.comp
      (continuous_const.prodMk continuous_subtype_val)).abs).rpow_const
      fun _ ↦ Or.inr hp.le
  have hint : Integrable (fun s : Set.Icc (0 : ℝ) 1 ↦ |greenKernel 1 s| ^ p) unitIccMeasure :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn : 0 ≤ fun s : Set.Icc (0 : ℝ) 1 ↦ |greenKernel 1 s| ^ p := fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) p
  have hmid_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hmid_val : greenKernel 1 (1 / 2) = 1 / 120 * ((1 / 2 : ℝ) ^ 3 - (1 / 2 : ℝ) ^ 5) := by
    rw [greenKernel_one_of_le_one hmid_mem.2]; norm_num
  have hmid_ne : |greenKernel 1 (⟨1 / 2, hmid_mem⟩ : Set.Icc (0 : ℝ) 1)| ^ p ≠ 0 := by
    refine (Real.rpow_pos_of_pos ?_ p).ne'
    rw [abs_pos, hmid_val]
    norm_num
  have hpos_int : 0 < ∫ s in (0 : ℝ)..1, |greenKernel 1 s| ^ p := by
    rw [← integral_unitIccMeasure_eq_intervalIntegral (fun s ↦ |greenKernel 1 s| ^ p)]
    exact integral_pos_of_integrable_nonneg_ne_zero hcont hint hnn hmid_ne
  have hpos_term : 0 < (∫ s in (0 : ℝ)..1, |greenKernel 1 s| ^ p) ^ (1 / p) :=
    Real.rpow_pos_of_pos hpos_int (1 / p)
  have hsum1 : 0 ≤ (1 / |P.mu|) * ∑ i : Fin (P.m - 1), |P.α i| *
      ((∫ s in (0 : ℝ)..1,
        |(∫ τ in P.η (P.leftIdx i)..P.η (P.rightIdx i), greenKernel τ s)| ^ p) ^ (1 / p)) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) ?_)
    exact Real.rpow_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) p) (1 / p)
  have hsum2 : 0 ≤ (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j| *
      ((∫ s in (0 : ℝ)..1, |greenKernel (P.η j) s| ^ p) ^ (1 / p)) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) ?_)
    exact Real.rpow_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) p) (1 / p)
  rw [rusPhi_def]
  linarith

/-- Minkowski $L^p$ bound on the full Green's kernel: for `1 ≤ p` and $t \in [0, 1]$,
$\lVert H(t, \cdot)\rVert_{L^p([0, 1])} \le \Phi$. -/
lemma lpNorm_fullGreenKernel_le (P : NonlocalBVP6) {p : ℝ} (hp : 1 ≤ p)
    (t : Set.Icc (0 : ℝ) 1) :
    lpNorm (fun s : Set.Icc (0 : ℝ) 1 ↦ P.fullGreenKernel t s)
      (ENNReal.ofReal p) unitIccMeasure ≤ P.rusPhi p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_enn : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  let g₀ : Set.Icc (0 : ℝ) 1 → ℝ := fun s ↦ greenKernel t s
  let kDiff : Fin (P.m - 1) → Set.Icc (0 : ℝ) 1 → ℝ := fun i s ↦
    antiderivGreenKernel (P.η (P.rightIdx i)) s - antiderivGreenKernel (P.η (P.leftIdx i)) s
  let gNode : Fin P.m → Set.Icc (0 : ℝ) 1 → ℝ := fun j s ↦ greenKernel (P.η j) s
  have hg₀_mem : MemLp g₀ (ENNReal.ofReal p) unitIccMeasure :=
    continuousOn_memLp (continuous_greenKernel.comp
      (continuous_const.prodMk continuous_id)).continuousOn _
  have hkDiff_mem : ∀ i, MemLp (kDiff i) (ENNReal.ofReal p) unitIccMeasure := fun i ↦
    continuousOn_memLp ((continuous_antiderivGreenKernel.comp
      (continuous_const.prodMk continuous_id)).sub
      (continuous_antiderivGreenKernel.comp (continuous_const.prodMk continuous_id))).continuousOn _
  have hgNode_mem : ∀ j, MemLp (gNode j) (ENNReal.ofReal p) unitIccMeasure := fun j ↦
    continuousOn_memLp (continuous_greenKernel.comp
      (continuous_const.prodMk continuous_id)).continuousOn _
  have hkTerm_mem : ∀ i ∈ Finset.univ, MemLp (fun s ↦ P.α i * kDiff i s)
      (ENNReal.ofReal p) unitIccMeasure := fun i _ ↦ (hkDiff_mem i).const_mul (P.α i)
  have hgTerm_mem : ∀ j ∈ Finset.univ, MemLp (fun s ↦ P.β j * gNode j s)
      (ENNReal.ofReal p) unitIccMeasure := fun j _ ↦ (hgNode_mem j).const_mul (P.β j)
  have hsum1_mem : MemLp (fun s ↦ (1 / P.mu) * ∑ i : Fin (P.m - 1), P.α i * kDiff i s)
      (ENNReal.ofReal p) unitIccMeasure := by
    refine continuous_memLp (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_)) _
    exact continuous_const.mul ((continuous_antiderivGreenKernel.comp
      (continuous_const.prodMk continuous_subtype_val)).sub
      (continuous_antiderivGreenKernel.comp (continuous_const.prodMk continuous_subtype_val)))
  have hfull_eq : (fun s : Set.Icc (0 : ℝ) 1 ↦ P.fullGreenKernel t s) =
      g₀ + (fun s ↦ (1 / P.mu) * ∑ i : Fin (P.m - 1), P.α i * kDiff i s) +
        (fun s ↦ (1 / P.mu) * ∑ j : Fin P.m, P.β j * gNode j s) := by
    ext s
    exact P.fullGreenKernel_def t s
  have hadd1 : lpNorm (fun s : Set.Icc (0 : ℝ) 1 ↦ P.fullGreenKernel t s)
      (ENNReal.ofReal p) unitIccMeasure ≤
      lpNorm g₀ (ENNReal.ofReal p) unitIccMeasure +
        lpNorm (fun s ↦ (1 / P.mu) * ∑ i : Fin (P.m - 1), P.α i * kDiff i s)
          (ENNReal.ofReal p) unitIccMeasure +
        lpNorm (fun s ↦ (1 / P.mu) * ∑ j : Fin P.m, P.β j * gNode j s)
          (ENNReal.ofReal p) unitIccMeasure := by
    rw [hfull_eq]
    calc lpNorm (g₀ + (fun s ↦ (1 / P.mu) * ∑ i, P.α i * kDiff i s) +
          (fun s ↦ (1 / P.mu) * ∑ j, P.β j * gNode j s)) (ENNReal.ofReal p) unitIccMeasure
        ≤ lpNorm (g₀ + fun s ↦ (1 / P.mu) * ∑ i, P.α i * kDiff i s)
            (ENNReal.ofReal p) unitIccMeasure +
            lpNorm (fun s ↦ (1 / P.mu) * ∑ j, P.β j * gNode j s)
              (ENNReal.ofReal p) unitIccMeasure :=
          lpNorm_add_le (hg₀_mem.add hsum1_mem) hp_enn
      _ ≤ lpNorm g₀ (ENNReal.ofReal p) unitIccMeasure +
            lpNorm (fun s ↦ (1 / P.mu) * ∑ i, P.α i * kDiff i s)
              (ENNReal.ofReal p) unitIccMeasure +
            lpNorm (fun s ↦ (1 / P.mu) * ∑ j, P.β j * gNode j s)
              (ENNReal.ofReal p) unitIccMeasure := by
          gcongr
          exact lpNorm_add_le hg₀_mem hp_enn
  have hg₀_le : lpNorm g₀ (ENNReal.ofReal p) unitIccMeasure ≤
      lpNorm (fun s : Set.Icc (0 : ℝ) 1 ↦ greenKernel 1 s) (ENNReal.ofReal p) unitIccMeasure := by
    refine lpNorm_mono_real (continuousOn_memLp (continuous_greenKernel.comp
      (continuous_const.prodMk continuous_id)).continuousOn _) fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (greenKernel_nonneg t.2 s.2)]
    exact greenKernel_le_one t.2 s.2
  have hμ_coe : (‖1 / P.mu‖₊ : ℝ) = 1 / |P.mu| := by
    rw [coe_nnNorm, Real.norm_eq_abs, abs_div, abs_one]
  have h1_le : lpNorm (fun s ↦ (1 / P.mu) * ∑ i : Fin (P.m - 1), P.α i * kDiff i s)
      (ENNReal.ofReal p) unitIccMeasure ≤
      (1 / |P.mu|) * ∑ i : Fin (P.m - 1),
        |P.α i| * lpNorm (kDiff i) (ENNReal.ofReal p) unitIccMeasure := by
    have hsmul : (fun s ↦ (1 / P.mu) * ∑ i : Fin (P.m - 1), P.α i * kDiff i s) =
        (1 / P.mu) • (∑ i : Fin (P.m - 1), fun s ↦ P.α i * kDiff i s) := by
      ext s; simp [smul_eq_mul]
    rw [hsmul, lpNorm_const_smul, hμ_coe]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc lpNorm (∑ i : Fin (P.m - 1), fun s ↦ P.α i * kDiff i s)
          (ENNReal.ofReal p) unitIccMeasure
        ≤ ∑ i : Fin (P.m - 1),
            lpNorm (fun s ↦ P.α i * kDiff i s) (ENNReal.ofReal p) unitIccMeasure :=
          lpNorm_sum_le hkTerm_mem hp_enn
      _ = ∑ i : Fin (P.m - 1), |P.α i| * lpNorm (kDiff i) (ENNReal.ofReal p) unitIccMeasure := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsi : (fun s ↦ P.α i * kDiff i s) = P.α i • kDiff i := rfl
          rw [hsi, lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs]
  have h2_le : lpNorm (fun s ↦ (1 / P.mu) * ∑ j : Fin P.m, P.β j * gNode j s)
      (ENNReal.ofReal p) unitIccMeasure ≤
      (1 / |P.mu|) * ∑ j : Fin P.m,
        |P.β j| * lpNorm (gNode j) (ENNReal.ofReal p) unitIccMeasure := by
    have hsmul : (fun s ↦ (1 / P.mu) * ∑ j : Fin P.m, P.β j * gNode j s) =
        (1 / P.mu) • (∑ j : Fin P.m, fun s ↦ P.β j * gNode j s) := by
      ext s; simp [smul_eq_mul]
    rw [hsmul, lpNorm_const_smul, hμ_coe]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc lpNorm (∑ j : Fin P.m, fun s ↦ P.β j * gNode j s) (ENNReal.ofReal p) unitIccMeasure
        ≤ ∑ j : Fin P.m, lpNorm (fun s ↦ P.β j * gNode j s) (ENNReal.ofReal p) unitIccMeasure :=
          lpNorm_sum_le hgTerm_mem hp_enn
      _ = ∑ j : Fin P.m, |P.β j| * lpNorm (gNode j) (ENNReal.ofReal p) unitIccMeasure := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsj : (fun s ↦ P.β j * gNode j s) = P.β j • gNode j := rfl
          rw [hsj, lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs]
  rw [P.rusPhi_eq_lpNorm hp_pos]
  exact hadd1.trans (add_le_add (add_le_add hg₀_le h1_le) h2_le)

/-! ### Rus two-metric contraction and uniqueness (Theorem 3.3) -/

/-- Coupling inequality for `NonlocalBVP6.integralOp`: under $p > 1$ and the $L$-Lipschitz
condition $|f(t, u_1) - f(t, u_2)| \le L |u_1 - u_2|$,
$$d(A u_1, A u_2) \le L \Phi \, \lVert u_1 - u_2\rVert_{L^q([0, 1])},$$
where $q = p / (p - 1)$ is the conjugate exponent of $p$. -/
theorem dist_integralOp_le_rusPhi (P : NonlocalBVP6) {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u₁ u₂ : ℝ, |f t u₁ - f t u₂| ≤ L * |u₁ - u₂|)
    (u₁ u₂ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    supMetric.dist (P.integralOp f hf u₁) (P.integralOp f hf u₂) ≤
      (L * P.rusPhi p) * lpDist (Real.conjExponent p) u₁ u₂ := by
  let q : ℝ := Real.conjExponent p
  have hconj : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq_pos : 0 < q := hconj.symm.pos
  have hp_pos : 0 < p := hconj.pos
  have hrhs_nn : 0 ≤ (L * P.rusPhi p) * lpDist q u₁ u₂ :=
    mul_nonneg (mul_nonneg hL (P.rusPhi_nonneg p)) (lpDist_nonneg q u₁ u₂)
  rw [supMetric_dist, ContinuousMap.dist_le hrhs_nn]
  intro t
  rw [Real.dist_eq, P.integralOp_apply, P.integralOp_apply]
  have hint₁ : IntervalIntegrable
      (fun s ↦ P.fullGreenKernel t s * f s (extendUnitIcc u₁ s)) volume 0 1 :=
    ((P.continuous_fullGreenKernel.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      (hf.comp (continuousOn_id.prodMk (continuousOn_extendUnitIcc u₁))
        fun s hs ↦ ⟨hs, Set.mem_univ _⟩)).intervalIntegrable_of_Icc zero_le_one
  have hint₂ : IntervalIntegrable
      (fun s ↦ P.fullGreenKernel t s * f s (extendUnitIcc u₂ s)) volume 0 1 :=
    ((P.continuous_fullGreenKernel.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      (hf.comp (continuousOn_id.prodMk (continuousOn_extendUnitIcc u₂))
        fun s hs ↦ ⟨hs, Set.mem_univ _⟩)).intervalIntegrable_of_Icc zero_le_one
  have hint_abs : IntervalIntegrable
      (fun s ↦ |P.fullGreenKernel t s| * |f s (extendUnitIcc u₁ s) - f s (extendUnitIcc u₂ s)|)
      volume 0 1 :=
    (((P.continuous_fullGreenKernel.comp
        (continuous_const.prodMk continuous_id)).continuousOn.abs).mul
      (((hf.comp (continuousOn_id.prodMk (continuousOn_extendUnitIcc u₁))
          fun s hs ↦ ⟨hs, Set.mem_univ _⟩).sub
        (hf.comp (continuousOn_id.prodMk (continuousOn_extendUnitIcc u₂))
          fun s hs ↦ ⟨hs, Set.mem_univ _⟩)).abs)).intervalIntegrable_of_Icc zero_le_one
  have hint_lip : IntervalIntegrable
      (fun s ↦ L * (|P.fullGreenKernel t s| * |extendUnitIcc u₁ s - extendUnitIcc u₂ s|))
      volume 0 1 :=
    (continuousOn_const.mul
      (((P.continuous_fullGreenKernel.comp
          (continuous_const.prodMk continuous_id)).continuousOn.abs).mul
        ((continuousOn_extendUnitIcc u₁).sub (continuousOn_extendUnitIcc u₂)).abs)
      ).intervalIntegrable_of_Icc zero_le_one
  have hf_mem : MemLp (fun s : Set.Icc (0 : ℝ) 1 ↦ |P.fullGreenKernel t s|)
      (ENNReal.ofReal p) unitIccMeasure :=
    continuousOn_memLp (P.continuous_fullGreenKernel.comp
      (continuous_const.prodMk continuous_id)).continuousOn.abs _
  have hg_mem : MemLp (fun s : Set.Icc (0 : ℝ) 1 ↦ |u₁ s - u₂ s|)
      (ENNReal.ofReal q) unitIccMeasure :=
    continuous_memLp (u₁ - u₂).continuous.abs _
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall fun s : Set.Icc (0 : ℝ) 1 ↦ abs_nonneg (P.fullGreenKernel t s))
    (Eventually.of_forall fun s : Set.Icc (0 : ℝ) 1 ↦ abs_nonneg (u₁ s - u₂ s)) hf_mem hg_mem
  have hnorm_H : (∫ s : Set.Icc (0 : ℝ) 1, |P.fullGreenKernel t s| ^ p ∂unitIccMeasure) ^
      (1 / p) = lpNorm (fun s : Set.Icc (0 : ℝ) 1 ↦ P.fullGreenKernel t s)
        (ENNReal.ofReal p) unitIccMeasure := by
    have hm : AEStronglyMeasurable (fun s : Set.Icc (0 : ℝ) 1 ↦ P.fullGreenKernel t s)
        unitIccMeasure :=
      (P.continuous_fullGreenKernel.comp
        (continuous_const.prodMk continuous_subtype_val)).measurable.aestronglyMeasurable
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp_pos)
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp_pos.le, one_div]
    simp only [Real.norm_eq_abs]
  have hnorm_u : (∫ s : Set.Icc (0 : ℝ) 1, |u₁ s - u₂ s| ^ q ∂unitIccMeasure) ^ (1 / q) =
      lpDist q u₁ u₂ := by
    have hm : AEStronglyMeasurable (fun s : Set.Icc (0 : ℝ) 1 ↦ u₁ s - u₂ s) unitIccMeasure :=
      (u₁ - u₂).continuous.measurable.aestronglyMeasurable
    rw [lpDist_def, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq_pos)
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hq_pos.le, one_div]
    simp only [Real.norm_eq_abs]
  have hint_sub_eq : ∫ s in (0 : ℝ)..1,
      (P.fullGreenKernel t s * f s (extendUnitIcc u₁ s) -
        P.fullGreenKernel t s * f s (extendUnitIcc u₂ s)) =
      (∫ s in (0 : ℝ)..1, P.fullGreenKernel t s * f s (extendUnitIcc u₁ s)) -
        ∫ s in (0 : ℝ)..1, P.fullGreenKernel t s * f s (extendUnitIcc u₂ s) :=
    intervalIntegral.integral_sub hint₁ hint₂
  have hsub_abs : ∫ s in (0 : ℝ)..1,
      |P.fullGreenKernel t s * f s (extendUnitIcc u₁ s) -
        P.fullGreenKernel t s * f s (extendUnitIcc u₂ s)| =
      ∫ s in (0 : ℝ)..1,
        |P.fullGreenKernel t s| * |f s (extendUnitIcc u₁ s) - f s (extendUnitIcc u₂ s)| :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [← mul_sub, abs_mul]
  have hunit_eq : ∫ s : Set.Icc (0 : ℝ) 1, |P.fullGreenKernel t s| * |u₁ s - u₂ s| ∂unitIccMeasure =
      ∫ s in (0 : ℝ)..1, |P.fullGreenKernel t s| * |extendUnitIcc u₁ s - extendUnitIcc u₂ s| := by
    have heq_sub : (fun s : Set.Icc (0 : ℝ) 1 ↦ |P.fullGreenKernel t s| * |u₁ s - u₂ s|) =
        fun s : Set.Icc (0 : ℝ) 1 ↦
          |P.fullGreenKernel t s| * |extendUnitIcc u₁ s - extendUnitIcc u₂ s| := by
      ext s
      rw [extendUnitIcc_coe, extendUnitIcc_coe]
    rw [heq_sub]
    exact integral_unitIccMeasure_eq_intervalIntegral
      fun s ↦ |P.fullGreenKernel t s| * |extendUnitIcc u₁ s - extendUnitIcc u₂ s|
  calc |(∫ s in (0 : ℝ)..1, P.fullGreenKernel t s * f s (extendUnitIcc u₁ s)) -
        ∫ s in (0 : ℝ)..1, P.fullGreenKernel t s * f s (extendUnitIcc u₂ s)|
      = |∫ s in (0 : ℝ)..1,
          (P.fullGreenKernel t s * f s (extendUnitIcc u₁ s) -
            P.fullGreenKernel t s * f s (extendUnitIcc u₂ s))| := by rw [← hint_sub_eq]
    _ ≤ ∫ s in (0 : ℝ)..1,
          |P.fullGreenKernel t s * f s (extendUnitIcc u₁ s) -
            P.fullGreenKernel t s * f s (extendUnitIcc u₂ s)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ = ∫ s in (0 : ℝ)..1,
          |P.fullGreenKernel t s| * |f s (extendUnitIcc u₁ s) - f s (extendUnitIcc u₂ s)| :=
        hsub_abs
    _ ≤ ∫ s in (0 : ℝ)..1,
          L * (|P.fullGreenKernel t s| * |extendUnitIcc u₁ s - extendUnitIcc u₂ s|) := by
        refine intervalIntegral.integral_mono_on zero_le_one hint_abs hint_lip fun s hs ↦ ?_
        have hstep := mul_le_mul_of_nonneg_left
          (hlip s hs (extendUnitIcc u₁ s) (extendUnitIcc u₂ s))
          (abs_nonneg (P.fullGreenKernel t s))
        linarith
    _ = L * ∫ s in (0 : ℝ)..1,
          |P.fullGreenKernel t s| * |extendUnitIcc u₁ s - extendUnitIcc u₂ s| :=
        intervalIntegral.integral_const_mul _ _
    _ = L * ∫ s : Set.Icc (0 : ℝ) 1,
          |P.fullGreenKernel t s| * |u₁ s - u₂ s| ∂unitIccMeasure := by rw [hunit_eq]
    _ ≤ L * (lpNorm (fun s : Set.Icc (0 : ℝ) 1 ↦ P.fullGreenKernel t s)
          (ENNReal.ofReal p) unitIccMeasure * lpDist q u₁ u₂) := by
        rw [← hnorm_H, ← hnorm_u]
        exact mul_le_mul_of_nonneg_left hholder hL
    _ ≤ L * (P.rusPhi p * lpDist q u₁ u₂) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (P.lpNorm_fullGreenKernel_le hp.le t) (lpDist_nonneg q u₁ u₂))
          hL
    _ = (L * P.rusPhi p) * lpDist q u₁ u₂ := by ring

end NonlocalBVP6

/-- `NonlocalBVP6.integralOp` is a `IsRusContraction` with respect to the complete supremum metric
`supMetric` and the conjugate $L^q$ auxiliary metric `lpMetric (Real.conjExponent p)` whenever
$p > 1$, $f$ is $L$-Lipschitz on $[0, 1] \times \mathbb{R}$, and $L \Phi < 1$. -/
theorem isRusContraction_integralOp (P : NonlocalBVP6) {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u₁ u₂ : ℝ, |f t u₁ - f t u₂| ≤ L * |u₁ - u₂|)
    (hΦ : L * P.rusPhi p < 1) :
    IsRusContraction supMetric
      (lpMetric (Real.conjExponent p) (Real.HolderConjugate.conjExponent hp).symm.lt.le)
      (L * P.rusPhi p) (L * P.rusPhi p) (P.integralOp f hf) := by
  have hq_pos : 0 < Real.conjExponent p := (Real.HolderConjugate.conjExponent hp).symm.pos
  have hν_nn : 0 ≤ L * P.rusPhi p := mul_nonneg hL.le (P.rusPhi_nonneg p)
  have hcont : Continuous[supMetric.toUniformSpace.toTopologicalSpace,
      supMetric.toUniformSpace.toTopologicalSpace] (P.integralOp f hf) :=
    (isCompletelyContinuousMap_integralOp P hf).continuous
  rw [isRusContraction_iff]
  refine ⟨hν_nn, hν_nn, hΦ, hcont, ?_, ?_⟩
  · intro u₁ u₂
    exact P.dist_integralOp_le_rusPhi hp hf hL.le hlip u₁ u₂
  · intro u₁ u₂
    rw [lpMetric_dist, lpMetric_dist]
    exact (lpDist_le_supDist hq_pos _ _).trans (P.dist_integralOp_le_rusPhi hp hf hL.le hlip u₁ u₂)

/-- Unique fixed point of `P.integralOp f hf` in `C(Set.Icc (0 : ℝ) 1, ℝ)` via Rus's two-metric
fixed-point theorem. -/
theorem existsUnique_fixedPt_integralOp_of_rus (P : NonlocalBVP6) {p : ℝ} (hp : 1 < p)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u₁ u₂ : ℝ, |f t u₁ - f t u₂| ≤ L * |u₁ - u₂|)
    (hΦ : L * P.rusPhi p < 1) :
    ∃! v : C(Set.Icc (0 : ℝ) 1, ℝ), IsFixedPt (P.integralOp f hf) v :=
  (isRusContraction_integralOp P hp hf hL hlip hΦ).existsUnique_fixedPt completeSpace_supMetric

/-- Under $\mu \ne 0$, $p > 1$, continuity of $f$ on $[0, 1] \times \mathbb{R}$, the Lipschitz
condition $|f(t, u_1) - f(t, u_2)| \le L |u_1 - u_2|$ for $L > 0$, and $L \Phi < 1$, the
sixth-order nonlocal boundary value problem admits a $C^6([0, 1])$ solution that is unique on
`[0, 1]`. -/
theorem existsUnique_bvp6Sol_of_rus (P : NonlocalBVP6) (hμ : P.mu ≠ 0) {p : ℝ} (hp : 1 < p)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u₁ u₂ : ℝ, |f t u₁ - f t u₂| ≤ L * |u₁ - u₂|)
    (hΦ : L * P.rusPhi p < 1) :
    ∃ u : ℝ → ℝ, IsBVP6Sol P f u ∧ ∀ w : ℝ → ℝ, IsBVP6Sol P f w → Set.EqOn w u (Set.Icc 0 1) :=
  (existsUniqueOn_isBVP6Sol_iff_existsUnique_isFixedPt P hμ hf).mpr
    (existsUnique_fixedPt_integralOp_of_rus P hp hf hL hlip hΦ)

/-! ### Source discrepancy counterexamples -/

/-- No pair `(f, L)` satisfies the strict-inequality Lipschitz condition
$|f(t, u_1) - f(t, u_2)| < L |u_1 - u_2|$ for all $t \in [0, 1]$ and $u_1, u_2 \in \mathbb{R}$,
because specializing to $u_1 = u_2 = 0$ yields $0 < 0$. -/
theorem not_exists_strict_lipschitz_bvp6 :
    ¬ ∃ (f : ℝ → ℝ → ℝ) (L : ℝ),
      0 < L ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u₁ u₂ : ℝ,
        |f t u₁ - f t u₂| < L * |u₁ - u₂| := by
  rintro ⟨f, L, -, hstrict⟩
  have h0 := hstrict 0 ⟨le_rfl, zero_le_one⟩ 0 0
  simp at h0

private lemma integral_one_sub_pow (n : ℕ) :
    ∫ s in (0 : ℝ)..1, (1 - s) ^ n = 1 / ((n : ℝ) + 1) := by
  have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n) (1 : ℝ) (a := 0) (b := 1)
  rw [sub_zero, sub_self] at hcomp
  rw [hcomp, integral_pow]
  simp

private lemma sq_integral_greenKernel_one_rpow_le :
    (∫ s in (0 : ℝ)..1, |greenKernel 1 s| ^ (3 / 2 : ℝ)) ^ 2 ≤
      1 / (1440 * 1247400 : ℝ) := by
  have hcs_int_G2 : ∫ s in (0 : ℝ)..1, greenKernel 1 s ^ 2 = 1 / 1247400 := by
    have heq : Set.EqOn (fun s ↦ greenKernel 1 s ^ 2)
        (fun s ↦ (1 / 14400 : ℝ) *
          ((1 - s) ^ 6 - 2 * (1 - s) ^ 8 + (1 - s) ^ 10)) (Set.uIcc 0 1) := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      dsimp only
      rw [greenKernel_one_of_le_one hs.2]
      ring
    have hi6 : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ 6) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hi8 : IntervalIntegrable (fun s : ℝ ↦ 2 * (1 - s) ^ 8) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hi10 : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ 10) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi6.sub hi8) hi10, intervalIntegral.integral_sub hi6 hi8,
      intervalIntegral.integral_const_mul, integral_one_sub_pow 6, integral_one_sub_pow 8,
      integral_one_sub_pow 10]
    norm_num
  let f₁ : Set.Icc (0 : ℝ) 1 → ℝ := fun s ↦ greenKernel 1 s
  let g₁ : Set.Icc (0 : ℝ) 1 → ℝ := fun s ↦ (greenKernel 1 s) ^ (1 / 2 : ℝ)
  have hf₁_nn : 0 ≤ f₁ := fun s ↦ greenKernel_nonneg ⟨zero_le_one, le_rfl⟩ s.2
  have hg₁_nn : 0 ≤ g₁ := fun s ↦ Real.rpow_nonneg (hf₁_nn s) (1 / 2)
  have hf₁_mem : MemLp f₁ (ENNReal.ofReal 2) unitIccMeasure :=
    continuousOn_memLp (continuous_greenKernel.comp
      (continuous_const.prodMk continuous_id)).continuousOn _
  have hg₁_mem : MemLp g₁ (ENNReal.ofReal 2) unitIccMeasure := by
    have hg_cont : Continuous g₁ :=
      ((continuous_greenKernel.comp
        (continuous_const.prodMk continuous_subtype_val)).rpow_const
        fun _ ↦ Or.inr (by norm_num))
    exact MemLp.of_bound hg_cont.measurable.aestronglyMeasurable
      (sSup (Set.range fun s ↦ |g₁ s|) + 1)
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs]
        have hbdd : BddAbove (Set.range fun s ↦ |g₁ s|) :=
          (isCompact_range hg_cont.abs).bddAbove
        exact (le_csSup hbdd ⟨s, rfl⟩).trans (le_add_of_nonneg_right zero_le_one))
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall hf₁_nn) (.of_forall hg₁_nn) hf₁_mem hg₁_mem
  have hlhs_eq : ∫ s : Set.Icc (0 : ℝ) 1, f₁ s * g₁ s ∂unitIccMeasure =
      ∫ s in (0 : ℝ)..1, |greenKernel 1 s| ^ (3 / 2 : ℝ) := by
    have heq_sub : (fun s : Set.Icc (0 : ℝ) 1 ↦ f₁ s * g₁ s) =
        fun s : Set.Icc (0 : ℝ) 1 ↦ |greenKernel 1 s| ^ (3 / 2 : ℝ) := by
      ext s
      have hs_nn : 0 ≤ greenKernel 1 s := hf₁_nn s
      rw [abs_of_nonneg hs_nn]
      dsimp only [f₁, g₁]
      rcases eq_or_lt_of_le hs_nn with h0 | hpos
      · rw [← h0, zero_mul, Real.zero_rpow (by norm_num)]
      · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one]
    rw [heq_sub]
    exact integral_unitIccMeasure_eq_intervalIntegral fun s ↦ |greenKernel 1 s| ^ (3 / 2 : ℝ)
  have hf_int_eq : ∫ s : Set.Icc (0 : ℝ) 1, f₁ s ^ (2 : ℝ) ∂unitIccMeasure = 1 / 1247400 := by
    have heq_sub : (fun s : Set.Icc (0 : ℝ) 1 ↦ f₁ s ^ (2 : ℝ)) =
        fun s : Set.Icc (0 : ℝ) 1 ↦ greenKernel 1 s ^ 2 := by
      ext s
      dsimp only [f₁]
      exact Real.rpow_two (greenKernel 1 s)
    rw [heq_sub, integral_unitIccMeasure_eq_intervalIntegral (fun s ↦ greenKernel 1 s ^ 2),
      hcs_int_G2]
  have hg_int_eq : ∫ s : Set.Icc (0 : ℝ) 1, g₁ s ^ (2 : ℝ) ∂unitIccMeasure = 1 / 1440 := by
    have heq_sub : (fun s : Set.Icc (0 : ℝ) 1 ↦ g₁ s ^ (2 : ℝ)) =
        fun s : Set.Icc (0 : ℝ) 1 ↦ greenKernel 1 s := by
      ext s
      dsimp only [g₁]
      rw [← Real.rpow_mul (greenKernel_nonneg ⟨zero_le_one, le_rfl⟩ s.2)]
      norm_num
    rw [heq_sub, integral_unitIccMeasure_eq_intervalIntegral (fun s ↦ greenKernel 1 s),
      integral_greenKernel_one]
  rw [hlhs_eq, hf_int_eq, hg_int_eq] at hcs
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..1, |greenKernel 1 s| ^ (3 / 2 : ℝ) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hsq := pow_le_pow_left₀ hint_nn hcs 2
  have hrpow_sq : ∀ x : ℝ, 0 ≤ x → ((x ^ (1 / 2 : ℝ)) ^ 2 = x) := fun x hx ↦ by
    rw [← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx]
    norm_num
  calc (∫ s in (0 : ℝ)..1, |greenKernel 1 s| ^ (3 / 2 : ℝ)) ^ 2
      ≤ ((1 / 1247400 : ℝ) ^ (1 / 2 : ℝ) * (1 / 1440 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := hsq
    _ = ((1 / 1247400 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 * ((1 / 1440 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by ring
    _ = (1 / 1247400 : ℝ) * (1 / 1440 : ℝ) := by
        rw [hrpow_sq _ (by norm_num), hrpow_sq _ (by norm_num)]
    _ = 1 / (1440 * 1247400 : ℝ) := by ring

/-- There exist `NonlocalBVP6` with `P.mu ≠ 0`, $p = 3/2 > 1$, $L > 0$ satisfying $L \Phi < 1$,
an $L$-Lipschitz continuous forcing $f$, and $u_1, u_2 \in C([0, 1])$ violating both
$d(Au_1, Au_2) \le L\Phi\,\sigma(u_1, u_2)$ and $\sigma(Au_1, Au_2) \le L\Phi\,\sigma(u_1, u_2)$
for $\sigma = \mathrm{lpMetric}\,p$. Moreover, $A$ fails
`IsRusContraction supMetric (lpMetric p _) ξ ν` for all $\xi, \nu \in \mathbb{R}$. -/
theorem exists_counterexample_rusLpContraction_erratum :
    ∃ (P : NonlocalBVP6) (p L : ℝ) (hp : 1 < p) (f : ℝ → ℝ → ℝ)
      (hf : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
      (u₁ u₂ : C(Set.Icc (0 : ℝ) 1, ℝ)),
      P.mu ≠ 0 ∧ 0 < L ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ y₂ : ℝ, |f t y₁ - f t y₂| ≤ L * |y₁ - y₂|) ∧
        L * P.rusPhi p < 1 ∧
        (L * P.rusPhi p) * lpDist p u₁ u₂ <
          supMetric.dist (P.integralOp f hf u₁) (P.integralOp f hf u₂) ∧
        (L * P.rusPhi p) * lpDist p u₁ u₂ <
          lpDist p (P.integralOp f hf u₁) (P.integralOp f hf u₂) ∧
        ∀ ξ ν : ℝ, ¬ IsRusContraction supMetric (lpMetric p hp.le) ξ ν (P.integralOp f hf) := by
  let P : NonlocalBVP6 :=
    { m := 2
      hm := le_rfl
      α := ![0]
      β := ![0, 100 / 101]
      η := ![1 / 2, 1]
      η_pos := by norm_num
      η_strictMono := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp at hab ⊢
        norm_num
      η_le_one := by norm_num }
  have hp : (1 : ℝ) < 3 / 2 := by norm_num
  have hP_mu : P.mu = 1 / 101 := by
    rw [NonlocalBVP6.mu_def]
    simp [P, Fin.sum_univ_two]
    norm_num
  have hμ_ne : P.mu ≠ 0 := by rw [hP_mu]; norm_num
  have hphi_pos : 0 < P.rusPhi (3 / 2) := P.rusPhi_pos (by norm_num)
  let L : ℝ := (99 / 100 : ℝ) / P.rusPhi (3 / 2)
  have hL_pos : 0 < L := div_pos (by norm_num) hphi_pos
  have hΦ : L * P.rusPhi (3 / 2) < 1 := by
    dsimp only [L]
    rw [div_mul_cancel₀ _ hphi_pos.ne']
    norm_num
  let f : ℝ → ℝ → ℝ := fun _ y ↦ L * y
  have hf_cont : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    (continuous_const.mul continuous_snd).continuousOn
  have hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ y₂ : ℝ, |f t y₁ - f t y₂| ≤ L * |y₁ - y₂| :=
    fun _ _ y₁ y₂ ↦ by
      dsimp only [f]
      rw [← mul_sub, abs_mul, abs_of_pos hL_pos]
  let u₁ : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ (1 - (t : ℝ)) ^ 2, by fun_prop⟩
  let u₂ : C(Set.Icc (0 : ℝ) 1, ℝ) := 0
  have hu₁_ext : ∀ s ∈ Set.Icc (0 : ℝ) 1, extendUnitIcc u₁ s = (1 - s) ^ 2 := fun s hs ↦ by
    rw [extendUnitIcc_of_mem _ hs]; rfl
  have hu₁_lp : lpDist (3 / 2) u₁ u₂ = (1 / 4 : ℝ) ^ (2 / 3 : ℝ) := by
    have heq_u : Set.EqOn (fun s ↦ |extendUnitIcc u₁ s - extendUnitIcc u₂ s| ^ (3 / 2 : ℝ))
        (fun s ↦ (1 - s) ^ 3) (Set.uIcc 0 1) := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      dsimp only
      rw [hu₁_ext s hs, extendUnitIcc_zero, sub_zero, abs_of_nonneg (sq_nonneg _),
        ← Real.rpow_natCast (1 - s) 2, ← Real.rpow_mul (sub_nonneg.mpr hs.2)]
      norm_num
    rw [lpDist_eq_intervalIntegral (by norm_num), intervalIntegral.integral_congr heq_u,
      integral_one_sub_pow 3]
    norm_num
  have hphi_eq : P.rusPhi (3 / 2) =
      101 * (∫ s in (0 : ℝ)..1, |greenKernel 1 s| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
    rw [NonlocalBVP6.rusPhi_def, hP_mu]
    simp [P, Fin.sum_univ_two]
    norm_num
    ring
  have hphi_pow3 : P.rusPhi (3 / 2) ^ 3 ≤ 101 ^ 3 * (1 / (1440 * 1247400 : ℝ)) := by
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..1, |greenKernel 1 s| ^ (3 / 2 : ℝ) :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hrpow_cube : ((∫ s in (0 : ℝ)..1, |greenKernel 1 s| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 =
        (∫ s in (0 : ℝ)..1, |greenKernel 1 s| ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hint_nn]
      norm_num
    rw [hphi_eq, mul_pow, hrpow_cube]
    exact mul_le_mul_of_nonneg_left sq_integral_greenKernel_one_rpow_le (by norm_num)
  have hlow_const : lpDist (3 / 2) u₁ u₂ < 100 * L / 2880 := by
    have hcube_lt : lpDist (3 / 2) u₁ u₂ ^ 3 < (100 * L / 2880) ^ 3 := by
      have hu_cube : lpDist (3 / 2) u₁ u₂ ^ 3 = 1 / 16 := by
        rw [hu₁_lp, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hL_cube : (100 * L / 2880) ^ 3 = 99 ^ 3 / (2880 ^ 3 * P.rusPhi (3 / 2) ^ 3) := by
        dsimp only [L]
        field_simp [hphi_pos.ne']
      have hdenom_pos : 0 < 2880 ^ 3 * P.rusPhi (3 / 2) ^ 3 := by positivity
      have hdenom_le : 2880 ^ 3 * P.rusPhi (3 / 2) ^ 3 ≤
          2880 ^ 3 * (101 ^ 3 * (1 / (1440 * 1247400 : ℝ))) :=
        mul_le_mul_of_nonneg_left hphi_pow3 (by positivity)
      have hratio_ge : 99 ^ 3 / (2880 ^ 3 * (101 ^ 3 * (1 / (1440 * 1247400 : ℝ)))) ≤
          (100 * L / 2880) ^ 3 := by
        rw [hL_cube]
        exact div_le_div_of_nonneg_left (by norm_num) hdenom_pos hdenom_le
      have hnum_lt : (1 / 16 : ℝ) <
          99 ^ 3 / (2880 ^ 3 * (101 ^ 3 * (1 / (1440 * 1247400 : ℝ)))) := by
        norm_num
      linarith
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hcube_lt
  have hfull_eq : ∀ t s : ℝ, P.fullGreenKernel t s = greenKernel t s + 100 * greenKernel 1 s :=
    fun t s ↦ by
      rw [NonlocalBVP6.fullGreenKernel_def, hP_mu]
      simp [P, Fin.sum_univ_two]
      ring
  have hInt_G1u : ∫ s in (0 : ℝ)..1, greenKernel 1 s * (1 - s) ^ 2 = 1 / 2880 := by
    have heq : Set.EqOn (fun s ↦ greenKernel 1 s * (1 - s) ^ 2)
        (fun s ↦ (1 / 120 : ℝ) * ((1 - s) ^ 5 - (1 - s) ^ 7)) (Set.uIcc 0 1) := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      dsimp only
      rw [greenKernel_one_of_le_one hs.2]
      ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      integral_one_sub_pow 5, integral_one_sub_pow 7]
    norm_num
  have hAu₂ : P.integralOp f hf_cont u₂ = 0 := by
    ext t
    simp [u₂, f]
  have hAu₁_ge : ∀ t : Set.Icc (0 : ℝ) 1, 100 * L / 2880 ≤ P.integralOp f hf_cont u₁ t :=
    fun t ↦ by
      rw [NonlocalBVP6.integralOp_apply]
      have heq_f : Set.EqOn (fun s ↦ P.fullGreenKernel t s * f s (extendUnitIcc u₁ s))
          (fun s ↦ L * (P.fullGreenKernel t s * (1 - s) ^ 2)) (Set.uIcc 0 1) := fun s hs ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hs
        dsimp only [f]
        rw [hu₁_ext s hs]
        ring
      have hint_lhs : IntervalIntegrable (fun s : ℝ ↦ 100 * L * (greenKernel 1 s * (1 - s) ^ 2))
          volume 0 1 :=
        (continuous_const.mul ((continuous_greenKernel.comp
          (continuous_const.prodMk continuous_id)).mul (by fun_prop))).intervalIntegrable 0 1
      have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ L * (P.fullGreenKernel t s * (1 - s) ^ 2))
          volume 0 1 :=
        (continuous_const.mul ((P.continuous_fullGreenKernel.comp
          (continuous_const.prodMk continuous_id)).mul (by fun_prop))).intervalIntegrable 0 1
      calc 100 * L / 2880
          = 100 * L * ∫ s in (0 : ℝ)..1, greenKernel 1 s * (1 - s) ^ 2 := by
            rw [hInt_G1u]; ring
        _ = ∫ s in (0 : ℝ)..1, 100 * L * (greenKernel 1 s * (1 - s) ^ 2) :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ s in (0 : ℝ)..1, L * (P.fullGreenKernel t s * (1 - s) ^ 2) := by
            refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun s hs ↦ ?_
            rw [hfull_eq t s]
            have hG_nn : 0 ≤ greenKernel t s := greenKernel_nonneg t.2 hs
            have hsq_nn : 0 ≤ (1 - s) ^ 2 := sq_nonneg _
            nlinarith [mul_nonneg hL_pos.le (mul_nonneg hG_nn hsq_nn)]
        _ = ∫ s in (0 : ℝ)..1, P.fullGreenKernel t s * f s (extendUnitIcc u₁ s) :=
            (intervalIntegral.integral_congr heq_f).symm
  have hlt_sup : lpDist (3 / 2) u₁ u₂ <
      supMetric.dist (P.integralOp f hf_cont u₁) (P.integralOp f hf_cont u₂) := by
    let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    have hpt := (hAu₁_ge t₁).trans (le_abs_self (P.integralOp f hf_cont u₁ t₁))
    have hdist_pt : |P.integralOp f hf_cont u₁ t₁ - P.integralOp f hf_cont u₂ t₁| ≤
        supMetric.dist (P.integralOp f hf_cont u₁) (P.integralOp f hf_cont u₂) := by
      rw [← Real.dist_eq, supMetric_dist]
      exact ContinuousMap.dist_apply_le_dist t₁
    nth_rw 1 [hAu₂] at hdist_pt
    rw [ContinuousMap.zero_apply, sub_zero] at hdist_pt
    exact hlow_const.trans_le (hpt.trans hdist_pt)
  have hlt_lp : lpDist (3 / 2) u₁ u₂ <
      lpDist (3 / 2) (P.integralOp f hf_cont u₁) (P.integralOp f hf_cont u₂) := by
    have hmem : MemLp
        (fun t : Set.Icc (0 : ℝ) 1 ↦
          |P.integralOp f hf_cont u₁ t - P.integralOp f hf_cont u₂ t|)
        (ENNReal.ofReal (3 / 2)) unitIccMeasure :=
      continuous_memLp (P.integralOp f hf_cont u₁ - P.integralOp f hf_cont u₂).continuous.abs _
    have hmono : lpNorm (fun _ : Set.Icc (0 : ℝ) 1 ↦ 100 * L / 2880)
        (ENNReal.ofReal (3 / 2)) unitIccMeasure ≤
        lpNorm (fun t : Set.Icc (0 : ℝ) 1 ↦
            |P.integralOp f hf_cont u₁ t - P.integralOp f hf_cont u₂ t|)
          (ENNReal.ofReal (3 / 2)) unitIccMeasure := by
      refine lpNorm_mono_real hmem fun t ↦ ?_
      rw [Real.norm_of_nonneg (by positivity), hAu₂, ContinuousMap.zero_apply, sub_zero]
      exact (hAu₁_ge t).trans (le_abs_self _)
    have hconst : lpNorm (fun _ : Set.Icc (0 : ℝ) 1 ↦ 100 * L / 2880)
        (ENNReal.ofReal (3 / 2)) unitIccMeasure = 100 * L / 2880 := by
      rw [lpNorm_const' (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)) ENNReal.ofReal_ne_top,
        Real.norm_of_nonneg (by positivity)]
      simp [Measure.real, unitIccMeasure_univ]
    have habs : lpNorm (fun t : Set.Icc (0 : ℝ) 1 ↦
          |P.integralOp f hf_cont u₁ t - P.integralOp f hf_cont u₂ t|)
        (ENNReal.ofReal (3 / 2)) unitIccMeasure =
        lpDist (3 / 2) (P.integralOp f hf_cont u₁) (P.integralOp f hf_cont u₂) :=
      lpNorm_abs (P.integralOp f hf_cont u₁ -
        P.integralOp f hf_cont u₂).continuous.measurable.aestronglyMeasurable _
    rw [hconst, habs] at hmono
    exact hlow_const.trans_le hmono
  have hmul_le : (L * P.rusPhi (3 / 2)) * lpDist (3 / 2) u₁ u₂ ≤ lpDist (3 / 2) u₁ u₂ := by
    calc (L * P.rusPhi (3 / 2)) * lpDist (3 / 2) u₁ u₂
        ≤ 1 * lpDist (3 / 2) u₁ u₂ :=
          mul_le_mul_of_nonneg_right hΦ.le (lpDist_nonneg _ _ _)
      _ = lpDist (3 / 2) u₁ u₂ := one_mul _
  refine ⟨P, 3 / 2, L, hp, f, hf_cont, u₁, u₂, hμ_ne, hL_pos, hlip, hΦ,
    hmul_le.trans_lt hlt_sup, hmul_le.trans_lt hlt_lp, fun ξ ν hrus ↦ ?_⟩
  rcases isRusContraction_iff.mp hrus with ⟨-, -, hν1, -, -, hcontr⟩
  have hν_le : lpDist (3 / 2) (P.integralOp f hf_cont u₁) (P.integralOp f hf_cont u₂) ≤
      ν * lpDist (3 / 2) u₁ u₂ := hcontr u₁ u₂
  have hle_lp : ν * lpDist (3 / 2) u₁ u₂ ≤ lpDist (3 / 2) u₁ u₂ := by
    calc ν * lpDist (3 / 2) u₁ u₂ ≤ 1 * lpDist (3 / 2) u₁ u₂ :=
          mul_le_mul_of_nonneg_right hν1.le (lpDist_nonneg _ _ _)
      _ = lpDist (3 / 2) u₁ u₂ := one_mul _
  linarith

end Papers.arxiv_2311_02755
