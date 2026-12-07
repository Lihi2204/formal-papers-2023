module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alissen Peterson, Jhoana P. Romero-Leiton,
   Pablo Aguirre, Kamal R. Acharya, Bouchra Nasri, "Assessing the Impact of Mutations and
   Horizontal Gene Transfer on the AMR Control: A Mathematical Model", arXiv:2302.02280,
   https://arxiv.org/abs/2302.02280. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Optimization.Control.FilippovCesari
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Antimicrobial Resistance Model, Nondimensionalization, and Forward Trapping

Dimensional and dimensionless ordinary differential equation models for antimicrobial resistance
(AMR) under natural mutations and horizontal gene transfer, together with admissible control sets,
quadratic education-cost functionals, nondimensionalization equivalences, boundary inward-pointing
estimates, autonomous forward trapping on the biological simplex, and non-autonomous Carathéodory
well-posedness and simplex invariance, formalized under standard Lean axioms.

## Main declarations

* **Dimensional AMR model and control set**: `admissibleControls`, `amrDimField`,
  `amrDimField_controlAffine`, `amrDimControlField`, `amrCostIntegrand`, `amrCostFunctional`,
  `dimSimplex`.
* **Nondimensionalization and trajectory equivalence**: `dimlessBetaS`, `dimlessBetaR`, `dimlessQ`,
  `dimlessAlpha`, `dimlessGamma`, `toDimlessState`, `fromDimlessState`, `dimlessStateCLE`,
  `amrDimlessField`, `amrDimField_eq_scale_amrDimlessField`,
  `amrDimField_eq_zero_iff_amrDimlessField_eq_zero`,
  `isGlobalForwardODESol_amrDimField_iff_amrDimlessField`.
* **Dimensionless biological region and boundary geometry**: `omegaRegion`,
  `mem_omegaRegion_iff_simplex`, `toDimlessState_mem_omegaRegion_iff`, `amrDimlessField_green_fst`,
  `amrDimlessField_zero_one`, `amrDimlessField_blue_snd`, `amrDimlessField_blue_snd_nonneg`,
  `amrDimlessField_blue_snd_pos`, `amrDimlessField_blue_snd_eq_zero_of_h1_eq_one`,
  `amrDimlessField_hypotenuse_normal`, `amrDimlessField_hypotenuse_normal_pos`,
  `amrDimlessField_one_zero`, `amrDimlessField_one_zero_slope_bounds`.
* **Forward trapping and global well-posedness**: `mem_omegaRegion_of_isLocalForwardODESol`,
  `omegaRegion_isPositivelyInvariant`, `existsUnique_globalForwardODESol_omegaRegion`,
  `yAxis_isPositivelyInvariant`, `xAxis_isPositivelyInvariant_of_h1_eq_one`,
  `existsUnique_caratheodory_dimSimplex`, `mem_dimSimplex_of_caratheodory_integral`.

## Source correspondence

* `Main.tex` (`arXiv:2302.02280v2`):
  * Section 2: dimensional state
    equations, quadratic cost functional, admissible controls $\mathcal{U}$, and parameter
    positivity.
  * Section 3: dimensionless variables and
    parameters, dimensionless autonomous ODE, biological region $\Omega$, and forward trapping.
  * Appendix A.1: inward-pointing normal components along the green
    ($x = 0$), blue ($y = 0$), and black ($y = 1 - x$) boundary segments and vertex $(1, 0)$,
    noting that $(1 - h_1) q x$ vanishes at $h_1 = 1$ (rendering the $x$-axis invariant at
    $h_1 = 1$) and is strictly positive for $h_1 < 1$, $q > 0$, $x > 0$.
  * Section 4: Carathéodory state existence, uniqueness, and simplex
    confinement on $[0, T]$ for measurable controls $h_1, h_2 \in \mathcal{U}$.

## Formalization Notes

In Appendix A.1 (`Main.tex`, lines 856–857), the prose writes `h_1 > 0` and `h_1 = 0` after
displaying $f_2(x, 0) = (1 - h_1) q x \ge 0$; algebraically $(1 - h_1) q x > 0$ holds for
$h_1 < 1$ (with $q > 0$, $x > 0$) and $x$-axis invariance $f_2(x, 0) = 0$ holds at $h_1 = 1$
rather than $h_1 = 0$. The trapping statement of Lemma 1 holds unconditionally for all
$h_1 \in [0, 1]$ (in fact all $h_1 \le 1$).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2302_02280

/-! ## 1. Dimensional AMR Model, Admissible Controls, Cost Functional, and Simplex -/

section DimensionalModel

/-- The set $\mathcal{U}$ of admissible scalar controls on $[0, T]$: Lebesgue a.e.-measurable
functions $h : \mathbb{R} \to \mathbb{R}$ on $[0, T]$ taking values in $[0, 1]$ at every
$t \in [0, T]$, defined via the canonical `ODE.IsAdmissibleControlOn` predicate. -/
def admissibleControls (T : ℝ) : Set (ℝ → ℝ) :=
  {h | ODE.IsAdmissibleControlOn (Icc (0 : ℝ) 1) 0 T h}

/-- Defining equality for `admissibleControls`. -/
theorem admissibleControls_def (T : ℝ) :
    admissibleControls T = {h | ODE.IsAdmissibleControlOn (Icc (0 : ℝ) 1) 0 T h} := rfl

theorem mem_admissibleControls_iff_isAdmissibleControlOn {T : ℝ} {h : ℝ → ℝ} :
    h ∈ admissibleControls T ↔ ODE.IsAdmissibleControlOn (Icc (0 : ℝ) 1) 0 T h := Iff.rfl

@[simp, grind =]
theorem mem_admissibleControls_iff {T : ℝ} {h : ℝ → ℝ} :
    h ∈ admissibleControls T ↔
      AEMeasurable h (volume.restrict (Icc 0 T)) ∧ ∀ t ∈ Icc 0 T, h t ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- Any Borel-measurable function taking values in $[0, 1]$ on $[0, T]$ belongs to
`admissibleControls T`. -/
theorem mem_admissibleControls_of_measurable {T : ℝ} {h : ℝ → ℝ} (hm : Measurable h)
    (hbnd : ∀ t ∈ Icc 0 T, h t ∈ Icc (0 : ℝ) 1) : h ∈ admissibleControls T :=
  ⟨hm.aemeasurable, hbnd⟩

/-- Any function continuous on $[0, T]$ and taking values in $[0, 1]$ on $[0, T]$ belongs to
`admissibleControls T`. -/
theorem mem_admissibleControls_of_continuousOn {T : ℝ} {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 T))
    (hbnd : ∀ t ∈ Icc 0 T, h t ∈ Icc (0 : ℝ) 1) : h ∈ admissibleControls T :=
  ⟨(hc.aestronglyMeasurable measurableSet_Icc).aemeasurable, hbnd⟩

/-- Constant controls with value $c \in [0, 1]$ are admissible on $[0, T]$. -/
theorem const_mem_admissibleControls {T c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (fun _ ↦ c) ∈ admissibleControls T :=
  ⟨aemeasurable_const, fun _ _ ↦ hc⟩

/-- The identically zero control belongs to `admissibleControls T`. -/
theorem zero_mem_admissibleControls (T : ℝ) : (fun _ ↦ (0 : ℝ)) ∈ admissibleControls T :=
  const_mem_admissibleControls ⟨le_rfl, zero_le_one⟩

/-- The identically unit control belongs to `admissibleControls T`. -/
theorem one_mem_admissibleControls (T : ℝ) : (fun _ ↦ (1 : ℝ)) ∈ admissibleControls T :=
  const_mem_admissibleControls ⟨zero_le_one, le_rfl⟩

/-- The admissible control set `admissibleControls T` is convex over $\mathbb{R}$. -/
theorem convex_admissibleControls (T : ℝ) : Convex ℝ (admissibleControls T) := fun _ hh₁ _ hh₂ a b
    ha hb hab ↦
  ⟨(hh₁.1.const_smul a).add (hh₂.1.const_smul b),
    fun t ht ↦ convex_Icc (0 : ℝ) 1 (hh₁.2 t ht) (hh₂.2 t ht) ha hb hab⟩

/-- Every admissible control $h \in \mathrm{admissibleControls}(T)$ is Lebesgue integrable on
$[0, T]$. -/
theorem integrableOn_of_mem_admissibleControls {T : ℝ} {h : ℝ → ℝ} (hh : h ∈ admissibleControls T) :
    IntegrableOn h (Icc 0 T) := by
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
    hh.1.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (hh.2 t ht).1]
  exact (hh.2 t ht).2

/-- Dimensional AMR vector field on $\mathbb{R} \times \mathbb{R}$ with state $X = (S, R)$ and
instantaneous mutation and HGT control values $(h_1, h_2)$:
$$\dot{S} = \beta_S S\left(1 - \frac{S + R}{K}\right) - (\bar{\alpha}\Lambda + \bar{\gamma}) S
  - (1 - h_1)\bar{q}\Lambda S - (1 - h_2) a R S,$$
$$\dot{R} = \beta_R R\left(1 - \frac{S + R}{K}\right) + (1 - h_1)\bar{q}\Lambda S
  + (1 - h_2) a R S - \bar{\gamma} R.$$ -/
noncomputable def amrDimField (betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 : ℝ)
    (X : ℝ × ℝ) : ℝ × ℝ :=
  (betaS * X.1 * (1 - (X.1 + X.2) / K) - (alphaBar * Lambda + gammaBar) * X.1 -
      (1 - h1) * qBar * Lambda * X.1 - (1 - h2) * a * X.2 * X.1,
   betaR * X.2 * (1 - (X.1 + X.2) / K) + (1 - h1) * qBar * Lambda * X.1 +
      (1 - h2) * a * X.2 * X.1 - gammaBar * X.2)

/-- Defining equality for `amrDimField`. -/
theorem amrDimField_def (betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 : ℝ) (X : ℝ × ℝ) :
    amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 X =
      (betaS * X.1 * (1 - (X.1 + X.2) / K) - (alphaBar * Lambda + gammaBar) * X.1 -
          (1 - h1) * qBar * Lambda * X.1 - (1 - h2) * a * X.2 * X.1,
       betaR * X.2 * (1 - (X.1 + X.2) / K) + (1 - h1) * qBar * Lambda * X.1 +
          (1 - h2) * a * X.2 * X.1 - gammaBar * X.2) := rfl

@[simp, grind =]
theorem amrDimField_fst (betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 : ℝ) (X : ℝ × ℝ) :
    (amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 X).1 =
      betaS * X.1 * (1 - (X.1 + X.2) / K) - (alphaBar * Lambda + gammaBar) * X.1 -
        (1 - h1) * qBar * Lambda * X.1 - (1 - h2) * a * X.2 * X.1 := rfl

@[simp, grind =]
theorem amrDimField_snd (betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 : ℝ) (X : ℝ × ℝ) :
    (amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 X).2 =
      betaR * X.2 * (1 - (X.1 + X.2) / K) + (1 - h1) * qBar * Lambda * X.1 +
        (1 - h2) * a * X.2 * X.1 - gammaBar * X.2 := rfl

@[simp]
theorem amrDimField_zero (betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 : ℝ) :
    amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 0 = 0 := by
  ext <;> simp

/-- Control-affine decomposition of `amrDimField` into uncontrolled drift plus terms linear in
$h_1$ and $h_2$. -/
theorem amrDimField_controlAffine
    (betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 : ℝ) (X : ℝ × ℝ) :
    amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 X =
      amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K 0 0 X +
        h1 • (qBar * Lambda * X.1, -(qBar * Lambda * X.1)) +
        h2 • (a * X.2 * X.1, -(a * X.2 * X.1)) := by
  ext <;> simp <;> ring

/-- Smoothness ($C^\infty$) of the polynomial dimensional AMR vector field `amrDimField`. -/
theorem contDiff_amrDimField (betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 : ℝ) :
    ContDiff ℝ ⊤ (amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2) := by
  have hlog : ContDiff ℝ ⊤ (fun X : ℝ × ℝ ↦ 1 - (X.1 + X.2) / K) :=
    contDiff_const.sub ((contDiff_fst.add contDiff_snd).div_const K)
  have hmut : ContDiff ℝ ⊤ (fun X : ℝ × ℝ ↦ (1 - h1) * qBar * Lambda * X.1) :=
    contDiff_const.mul contDiff_fst
  have hhgt : ContDiff ℝ ⊤ (fun X : ℝ × ℝ ↦ (1 - h2) * a * X.2 * X.1) :=
    (contDiff_const.mul contDiff_snd).mul contDiff_fst
  exact ContDiff.prodMk
    (((((contDiff_const.mul contDiff_fst).mul hlog).sub (contDiff_const.mul contDiff_fst)).sub
      hmut).sub hhgt)
    (((((contDiff_const.mul contDiff_snd).mul hlog).add hmut).add hhgt).sub
      (contDiff_const.mul contDiff_snd))

/-- Local Lipschitz continuity of `amrDimField` on $\mathbb{R} \times \mathbb{R}$. -/
theorem locallyLipschitz_amrDimField (betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 : ℝ) :
    LocallyLipschitz (amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2) := fun X ↦
  (((contDiff_amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2).contDiffAt (x := X)
    ).of_le (by simp)).exists_lipschitzOnWith

/-- Non-autonomous controlled dimensional AMR vector field with time-varying controls
$h_1, h_2 : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def amrDimControlField (betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (h1 h2 : ℝ → ℝ) (t : ℝ) (X : ℝ × ℝ) : ℝ × ℝ :=
  amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K (h1 t) (h2 t) X

/-- Defining equality for `amrDimControlField`. -/
theorem amrDimControlField_def (betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (h1 h2 : ℝ → ℝ) (t : ℝ) (X : ℝ × ℝ) :
    amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 t X =
      amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K (h1 t) (h2 t) X := rfl

@[simp, grind =]
theorem amrDimControlField_apply (betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ)
    (h1 h2 : ℝ → ℝ) (t : ℝ) (X : ℝ × ℝ) :
    amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 t X =
      amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K (h1 t) (h2 t) X := rfl

/-- Instantaneous cost integrand $L(R, h_1, h_2) = c R + (w_1 + w_2 h_1) h_1 + (b_1 + b_2 h_2) h_2$
measuring resistant bacterial burden and quadratic intervention costs. -/
def amrCostIntegrand (c w1 w2 b1 b2 R h1 h2 : ℝ) : ℝ :=
  c * R + (w1 + w2 * h1) * h1 + (b1 + b2 * h2) * h2

/-- Defining equality for `amrCostIntegrand`. -/
@[grind =]
theorem amrCostIntegrand_def (c w1 w2 b1 b2 R h1 h2 : ℝ) :
    amrCostIntegrand c w1 w2 b1 b2 R h1 h2 =
      c * R + (w1 + w2 * h1) * h1 + (b1 + b2 * h2) * h2 := rfl

@[simp, grind =]
theorem amrCostIntegrand_zero_controls (c w1 w2 b1 b2 R : ℝ) :
    amrCostIntegrand c w1 w2 b1 b2 R 0 0 = c * R := by
  simp [amrCostIntegrand]

/-- Objective cost functional
$$J[h_1, h_2] = \int_0^T \bigl(c R(t) + (w_1 + w_2 h_1(t)) h_1(t)
  + (b_1 + b_2 h_2(t)) h_2(t)\bigr)\, dt.$$ -/
noncomputable def amrCostFunctional (T c w1 w2 b1 b2 : ℝ) (R h1 h2 : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, amrCostIntegrand c w1 w2 b1 b2 (R t) (h1 t) (h2 t)

/-- Defining equality for `amrCostFunctional`. -/
@[grind =]
theorem amrCostFunctional_def (T c w1 w2 b1 b2 : ℝ) (R h1 h2 : ℝ → ℝ) :
    amrCostFunctional T c w1 w2 b1 b2 R h1 h2 =
      ∫ t in (0 : ℝ)..T, amrCostIntegrand c w1 w2 b1 b2 (R t) (h1 t) (h2 t) := rfl

@[simp, grind =]
theorem amrCostFunctional_zero_horizon (c w1 w2 b1 b2 : ℝ) (R h1 h2 : ℝ → ℝ) :
    amrCostFunctional 0 c w1 w2 b1 b2 R h1 h2 = 0 :=
  intervalIntegral.integral_same

/-- Dimensional biological simplex $\Delta_K = \{(S, R) \in \mathbb{R}^2 : S \ge 0,\; R \ge 0,\;
S + R \le K\}$ bounded by the bacterial carrying capacity $K$. -/
def dimSimplex (K : ℝ) : Set (ℝ × ℝ) :=
  {X | 0 ≤ X.1 ∧ 0 ≤ X.2 ∧ X.1 + X.2 ≤ K}

/-- Defining equality for `dimSimplex`. -/
theorem dimSimplex_def (K : ℝ) :
    dimSimplex K = {X | 0 ≤ X.1 ∧ 0 ≤ X.2 ∧ X.1 + X.2 ≤ K} := rfl

@[simp, grind =]
theorem mem_dimSimplex_iff {K : ℝ} {X : ℝ × ℝ} :
    X ∈ dimSimplex K ↔ 0 ≤ X.1 ∧ 0 ≤ X.2 ∧ X.1 + X.2 ≤ K := Iff.rfl

/-- `dimSimplex K` is closed in $\mathbb{R} \times \mathbb{R}$. -/
theorem isClosed_dimSimplex (K : ℝ) : IsClosed (dimSimplex K) :=
  (isClosed_le continuous_const continuous_fst).inter <|
    (isClosed_le continuous_const continuous_snd).inter <|
      isClosed_le (continuous_fst.add continuous_snd) continuous_const

/-- `dimSimplex K` is compact in $\mathbb{R} \times \mathbb{R}$. -/
theorem isCompact_dimSimplex (K : ℝ) : IsCompact (dimSimplex K) :=
  (isCompact_Icc (a := (0 : ℝ)) (b := K) |>.prod (isCompact_Icc (a := (0 : ℝ)) (b := K))
    ).of_isClosed_subset (isClosed_dimSimplex K) fun _ ⟨h1, h2, hsum⟩ ↦
      ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

/-- `dimSimplex K` is convex in $\mathbb{R} \times \mathbb{R}$. -/
theorem convex_dimSimplex (K : ℝ) : Convex ℝ (dimSimplex K) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hX.1) (mul_nonneg hb hY.1),
    add_nonneg (mul_nonneg ha hX.2.1) (mul_nonneg hb hY.2.1), ?_⟩
  calc (a • X + b • Y).1 + (a • X + b • Y).2
      = a * (X.1 + X.2) + b * (Y.1 + Y.2) := by simp [Prod.smul_fst, Prod.smul_snd]; ring
    _ ≤ a * K + b * K := add_le_add (mul_le_mul_of_nonneg_left hX.2.2 ha)
        (mul_le_mul_of_nonneg_left hY.2.2 hb)
    _ = (a + b) * K := by ring
    _ = K := by rw [hab, one_mul]

/-- For $K \ge 0$, the origin belongs to `dimSimplex K`. -/
theorem zero_mem_dimSimplex {K : ℝ} (hK : 0 ≤ K) : (0 : ℝ × ℝ) ∈ dimSimplex K :=
  ⟨le_rfl, le_rfl, by simpa using hK⟩

end DimensionalModel

/-! ## 2. Nondimensionalization and Change-of-Variables Equivalence -/

section Nondimensionalization

/-- Dimensionless sensitive bacterial growth parameter $\beta_s = \beta_S / (a K)$. -/
noncomputable def dimlessBetaS (betaS a K : ℝ) : ℝ := betaS / (a * K)

/-- Dimensionless resistant bacterial growth parameter $\beta_r = \beta_R / (a K)$. -/
noncomputable def dimlessBetaR (betaR a K : ℝ) : ℝ := betaR / (a * K)

/-- Dimensionless antibiotic-induced mutation parameter $q = \bar{q} \Lambda / (a K)$. -/
noncomputable def dimlessQ (qBar Lambda a K : ℝ) : ℝ := qBar * Lambda / (a * K)

/-- Dimensionless antibiotic elimination parameter $\alpha = \bar{\alpha} \Lambda / (a K)$. -/
noncomputable def dimlessAlpha (alphaBar Lambda a K : ℝ) : ℝ := alphaBar * Lambda / (a * K)

/-- Dimensionless immune elimination parameter $\gamma = \bar{\gamma} / (a K)$. -/
noncomputable def dimlessGamma (gammaBar a K : ℝ) : ℝ := gammaBar / (a * K)

/-- Defining equality for `dimlessBetaS`. -/
@[grind =] theorem dimlessBetaS_def (betaS a K : ℝ) :
    dimlessBetaS betaS a K = betaS / (a * K) := rfl

/-- Defining equality for `dimlessBetaR`. -/
@[grind =] theorem dimlessBetaR_def (betaR a K : ℝ) :
    dimlessBetaR betaR a K = betaR / (a * K) := rfl

/-- Defining equality for `dimlessQ`. -/
@[grind =] theorem dimlessQ_def (qBar Lambda a K : ℝ) :
    dimlessQ qBar Lambda a K = qBar * Lambda / (a * K) := rfl

/-- Defining equality for `dimlessAlpha`. -/
@[grind =] theorem dimlessAlpha_def (alphaBar Lambda a K : ℝ) :
    dimlessAlpha alphaBar Lambda a K = alphaBar * Lambda / (a * K) := rfl

/-- Defining equality for `dimlessGamma`. -/
@[grind =] theorem dimlessGamma_def (gammaBar a K : ℝ) :
    dimlessGamma gammaBar a K = gammaBar / (a * K) := rfl

/-- Positivity of $\beta_s$ when $\beta_S > 0$, $a > 0$, and $K > 0$. -/
theorem dimlessBetaS_pos {betaS a K : ℝ} (hb : 0 < betaS) (ha : 0 < a) (hK : 0 < K) :
    0 < dimlessBetaS betaS a K := div_pos hb (mul_pos ha hK)

/-- Positivity of $\beta_r$ when $\beta_R > 0$, $a > 0$, and $K > 0$. -/
theorem dimlessBetaR_pos {betaR a K : ℝ} (hb : 0 < betaR) (ha : 0 < a) (hK : 0 < K) :
    0 < dimlessBetaR betaR a K := div_pos hb (mul_pos ha hK)

/-- Positivity of $q$ when $\bar{q} > 0$, $\Lambda > 0$, $a > 0$, and $K > 0$. -/
theorem dimlessQ_pos {qBar Lambda a K : ℝ} (hq : 0 < qBar) (hL : 0 < Lambda) (ha : 0 < a)
    (hK : 0 < K) : 0 < dimlessQ qBar Lambda a K := div_pos (mul_pos hq hL) (mul_pos ha hK)

/-- Positivity of $\alpha$ when $\bar{\alpha} > 0$, $\Lambda > 0$, $a > 0$, and $K > 0$. -/
theorem dimlessAlpha_pos {alphaBar Lambda a K : ℝ} (hal : 0 < alphaBar) (hL : 0 < Lambda)
    (ha : 0 < a) (hK : 0 < K) : 0 < dimlessAlpha alphaBar Lambda a K :=
  div_pos (mul_pos hal hL) (mul_pos ha hK)

/-- Positivity of $\gamma$ when $\bar{\gamma} > 0$, $a > 0$, and $K > 0$. -/
theorem dimlessGamma_pos {gammaBar a K : ℝ} (hg : 0 < gammaBar) (ha : 0 < a) (hK : 0 < K) :
    0 < dimlessGamma gammaBar a K := div_pos hg (mul_pos ha hK)

/-- Under $\beta_R \le \beta_S$ and $a, K > 0$, the dimensionless growth rates satisfy
$\beta_r \le \beta_s$. -/
theorem dimlessBetaR_le_dimlessBetaS {betaS betaR a K : ℝ} (hle : betaR ≤ betaS) (ha : 0 < a)
    (hK : 0 < K) : dimlessBetaR betaR a K ≤ dimlessBetaS betaS a K :=
  div_le_div_of_nonneg_right hle (mul_pos ha hK).le

/-- State rescaling $(S, R) \mapsto (S / K, R / K)$ to dimensionless bacterial fractions. -/
noncomputable def toDimlessState (K : ℝ) (X : ℝ × ℝ) : ℝ × ℝ := (X.1 / K, X.2 / K)

/-- Inverse state rescaling $(x, y) \mapsto (K x, K y)$ from dimensionless fractions to populations.
-/
def fromDimlessState (K : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (K * p.1, K * p.2)

/-- Defining equality for `toDimlessState`. -/
theorem toDimlessState_def (K : ℝ) (X : ℝ × ℝ) :
    toDimlessState K X = (X.1 / K, X.2 / K) := rfl

@[simp, grind =] theorem toDimlessState_fst (K : ℝ) (X : ℝ × ℝ) :
    (toDimlessState K X).1 = X.1 / K := rfl

@[simp, grind =] theorem toDimlessState_snd (K : ℝ) (X : ℝ × ℝ) :
    (toDimlessState K X).2 = X.2 / K := rfl

@[simp] theorem toDimlessState_zero (K : ℝ) : toDimlessState K 0 = 0 := by ext <;> simp

@[simp] theorem toDimlessState_zero_zero (K : ℝ) : toDimlessState K (0, 0) = (0, 0) := by
  ext <;> simp

/-- Defining equality for `fromDimlessState`. -/
theorem fromDimlessState_def (K : ℝ) (p : ℝ × ℝ) :
    fromDimlessState K p = (K * p.1, K * p.2) := rfl

@[simp, grind =] theorem fromDimlessState_fst (K : ℝ) (p : ℝ × ℝ) :
    (fromDimlessState K p).1 = K * p.1 := rfl

@[simp, grind =] theorem fromDimlessState_snd (K : ℝ) (p : ℝ × ℝ) :
    (fromDimlessState K p).2 = K * p.2 := rfl

@[simp] theorem fromDimlessState_zero (K : ℝ) : fromDimlessState K 0 = 0 := by ext <;> simp

@[simp] theorem fromDimlessState_zero_zero (K : ℝ) : fromDimlessState K (0, 0) = (0, 0) := by
  ext <;> simp

@[simp, grind =]
theorem toDimlessState_fromDimlessState {K : ℝ} (hK : K ≠ 0) (p : ℝ × ℝ) :
    toDimlessState K (fromDimlessState K p) = p := by
  ext <;> simp [mul_div_cancel_left₀ _ hK]

@[simp, grind =]
theorem fromDimlessState_toDimlessState {K : ℝ} (hK : K ≠ 0) (X : ℝ × ℝ) :
    fromDimlessState K (toDimlessState K X) = X := by
  ext <;> simp [mul_div_cancel₀ _ hK]

/-- Continuous linear equivalence $(S, R) \mapsto (S / K, R / K)$ on $\mathbb{R} \times \mathbb{R}$
for $K \ne 0$, with inverse $(x, y) \mapsto (K x, K y)$. -/
noncomputable def dimlessStateCLE (K : ℝ) (hK : K ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (K⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (K • ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (fun X ↦ by ext <;> simp [inv_mul_cancel_left₀ hK])
    (fun p ↦ by ext <;> simp [mul_inv_cancel_left₀ hK])

@[simp, grind =]
theorem dimlessStateCLE_apply (K : ℝ) (hK : K ≠ 0) (X : ℝ × ℝ) :
    dimlessStateCLE K hK X = toDimlessState K X := by
  ext <;> simp [dimlessStateCLE, div_eq_inv_mul]

@[simp, grind =]
theorem dimlessStateCLE_symm_apply (K : ℝ) (hK : K ≠ 0) (p : ℝ × ℝ) :
    (dimlessStateCLE K hK).symm p = fromDimlessState K p := rfl

/-- Dimensionless autonomous AMR vector field on $\mathbb{R} \times \mathbb{R}$ with state
$p = (x, y)$ and constant preventive controls $(h_1, h_2)$:
$$\dot{x} = \beta_s x (1 - (x + y)) - (\alpha + \gamma) x - (1 - h_1) q x - (1 - h_2) x y,$$
$$\dot{y} = \beta_r y (1 - (x + y)) + (1 - h_1) q x + (1 - h_2) x y - \gamma y.$$ -/
def amrDimlessField (betas betar alpha gamma q h1 h2 : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (betas * p.1 * (1 - (p.1 + p.2)) - (alpha + gamma) * p.1 -
      (1 - h1) * q * p.1 - (1 - h2) * p.1 * p.2,
   betar * p.2 * (1 - (p.1 + p.2)) + (1 - h1) * q * p.1 +
      (1 - h2) * p.1 * p.2 - gamma * p.2)

/-- Defining equality for `amrDimlessField`. -/
theorem amrDimlessField_def (betas betar alpha gamma q h1 h2 : ℝ) (p : ℝ × ℝ) :
    amrDimlessField betas betar alpha gamma q h1 h2 p =
      (betas * p.1 * (1 - (p.1 + p.2)) - (alpha + gamma) * p.1 -
          (1 - h1) * q * p.1 - (1 - h2) * p.1 * p.2,
       betar * p.2 * (1 - (p.1 + p.2)) + (1 - h1) * q * p.1 +
          (1 - h2) * p.1 * p.2 - gamma * p.2) := rfl

@[simp, grind =]
theorem amrDimlessField_fst (betas betar alpha gamma q h1 h2 : ℝ) (p : ℝ × ℝ) :
    (amrDimlessField betas betar alpha gamma q h1 h2 p).1 =
      betas * p.1 * (1 - (p.1 + p.2)) - (alpha + gamma) * p.1 -
        (1 - h1) * q * p.1 - (1 - h2) * p.1 * p.2 := rfl

@[simp, grind =]
theorem amrDimlessField_snd (betas betar alpha gamma q h1 h2 : ℝ) (p : ℝ × ℝ) :
    (amrDimlessField betas betar alpha gamma q h1 h2 p).2 =
      betar * p.2 * (1 - (p.1 + p.2)) + (1 - h1) * q * p.1 +
        (1 - h2) * p.1 * p.2 - gamma * p.2 := rfl

@[simp]
theorem amrDimlessField_zero (betas betar alpha gamma q h1 h2 : ℝ) :
    amrDimlessField betas betar alpha gamma q h1 h2 0 = 0 := by
  ext <;> simp

private lemma amrDimlessField_eq_amrDimField_unit (betas betar alpha gamma q h1 h2 : ℝ) :
    amrDimlessField betas betar alpha gamma q h1 h2 =
      amrDimField betas betar alpha 1 gamma q 1 1 h1 h2 := by
  ext p <;> simp <;> ring

/-- Smoothness ($C^\infty$) of the polynomial dimensionless AMR vector field `amrDimlessField`. -/
theorem contDiff_amrDimlessField (betas betar alpha gamma q h1 h2 : ℝ) :
    ContDiff ℝ ⊤ (amrDimlessField betas betar alpha gamma q h1 h2) := by
  rw [amrDimlessField_eq_amrDimField_unit]
  exact contDiff_amrDimField betas betar alpha 1 gamma q 1 1 h1 h2

/-- Local Lipschitz continuity of `amrDimlessField` on $\mathbb{R} \times \mathbb{R}$. -/
theorem locallyLipschitz_amrDimlessField (betas betar alpha gamma q h1 h2 : ℝ) :
    LocallyLipschitz (amrDimlessField betas betar alpha gamma q h1 h2) := by
  rw [amrDimlessField_eq_amrDimField_unit]
  exact locallyLipschitz_amrDimField betas betar alpha 1 gamma q 1 1 h1 h2

/-- Exact algebraic rescaling identity between the dimensional vector field `amrDimField` and the
dimensionless vector field `amrDimlessField` for $a \ne 0$ and $K \ne 0$:
$$\mathrm{amrDimField}(X) = a K^2 \cdot \mathrm{amrDimlessField}(X / K).$$ -/
theorem amrDimField_eq_scale_amrDimlessField
    {betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 : ℝ} (ha : a ≠ 0) (hK : K ≠ 0)
    (X : ℝ × ℝ) :
    amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 X =
      (a * K ^ 2 *
          (amrDimlessField (dimlessBetaS betaS a K) (dimlessBetaR betaR a K)
            (dimlessAlpha alphaBar Lambda a K) (dimlessGamma gammaBar a K)
            (dimlessQ qBar Lambda a K) h1 h2 (toDimlessState K X)).1,
       a * K ^ 2 *
          (amrDimlessField (dimlessBetaS betaS a K) (dimlessBetaR betaR a K)
            (dimlessAlpha alphaBar Lambda a K) (dimlessGamma gammaBar a K)
            (dimlessQ qBar Lambda a K) h1 h2 (toDimlessState K X)).2) := by
  ext <;> simp [dimlessBetaS, dimlessBetaR, dimlessAlpha, dimlessGamma, dimlessQ] <;>
    field_simp [ha, hK]

/-- Rescaled form of `amrDimField_eq_scale_amrDimlessField`: dividing `amrDimField` by $K$ yields
$(a K)$ times `amrDimlessField` evaluated at `toDimlessState K X`. -/
theorem toDimlessState_amrDimField
    (betaS betaR alphaBar Lambda gammaBar qBar : ℝ) {a K : ℝ} (h1 h2 : ℝ)
    (ha : a ≠ 0) (hK : K ≠ 0) (X : ℝ × ℝ) :
    toDimlessState K (amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 X) =
      (a * K) • amrDimlessField (dimlessBetaS betaS a K) (dimlessBetaR betaR a K)
        (dimlessAlpha alphaBar Lambda a K) (dimlessGamma gammaBar a K)
        (dimlessQ qBar Lambda a K) h1 h2 (toDimlessState K X) := by
  rw [amrDimField_eq_scale_amrDimlessField ha hK X]
  ext <;> simp <;> field_simp [hK]

/-- Bijection between dimensional equilibria of `amrDimField` and dimensionless equilibria of
`amrDimlessField` when $a > 0$ and $K > 0$. -/
theorem amrDimField_eq_zero_iff_amrDimlessField_eq_zero
    {betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 : ℝ} (ha : 0 < a) (hK : 0 < K)
    (X : ℝ × ℝ) :
    amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 X = (0, 0) ↔
      amrDimlessField (dimlessBetaS betaS a K) (dimlessBetaR betaR a K)
        (dimlessAlpha alphaBar Lambda a K) (dimlessGamma gammaBar a K)
        (dimlessQ qBar Lambda a K) h1 h2 (toDimlessState K X) = (0, 0) := by
  have hc : a * K ^ 2 ≠ 0 := mul_ne_zero ha.ne' (pow_ne_zero 2 hK.ne')
  rw [amrDimField_eq_scale_amrDimlessField ha.ne' hK.ne' X, Prod.mk.injEq, Prod.ext_iff,
    mul_eq_zero_iff_left hc, mul_eq_zero_iff_left hc]

/-- Global forward trajectory equivalence between the dimensional autonomous ODE (`amrDimField` in
physical time $t$) and the dimensionless autonomous ODE (`amrDimlessField` in rescaled time
$\tau = a K t$) for $a > 0$ and $K > 0$. -/
theorem isGlobalForwardODESol_amrDimField_iff_amrDimlessField
    {betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 : ℝ} (ha : 0 < a) (hK : 0 < K)
    (X₀ : ℝ × ℝ) (X : ℝ → ℝ × ℝ) :
    ODE.IsGlobalForwardODESol
        (amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2) univ X₀ X ↔
      ODE.IsGlobalForwardODESol
        (amrDimlessField (dimlessBetaS betaS a K) (dimlessBetaR betaR a K)
          (dimlessAlpha alphaBar Lambda a K) (dimlessGamma gammaBar a K)
          (dimlessQ qBar Lambda a K) h1 h2)
        univ (toDimlessState K X₀) (fun τ ↦ toDimlessState K (X (τ / (a * K)))) := by
  have haK : 0 < a * K := mul_pos ha hK
  let e := dimlessStateCLE K hK.ne'
  let vDim := amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2
  let vLess := amrDimlessField (dimlessBetaS betaS a K) (dimlessBetaR betaR a K)
    (dimlessAlpha alphaBar Lambda a K) (dimlessGamma gammaBar a K)
    (dimlessQ qBar Lambda a K) h1 h2
  constructor
  · intro hX
    refine ⟨by simp [hX.apply_zero], fun _ _ ↦ mem_univ _, fun τ hτ ↦ ?_⟩
    have hmaps : MapsTo (fun u : ℝ ↦ u / (a * K)) (Ici 0) (Ici 0) :=
      fun _ hu ↦ div_nonneg hu haK.le
    have hinner : HasDerivWithinAt (fun u : ℝ ↦ u / (a * K)) (a * K)⁻¹ (Ici 0) τ := by
      simpa only [one_div] using ((hasDerivAt_id' τ).div_const (a * K)).hasDerivWithinAt
    have hcomp := (hX.hasDerivWithinAt (hmaps hτ)).scomp τ hinner hmaps
    have hcle : HasDerivWithinAt (fun u ↦ toDimlessState K (X (u / (a * K))))
        (toDimlessState K ((a * K)⁻¹ • vDim (X (τ / (a * K))))) (Ici 0) τ := by
      simpa only [Function.comp_def, e, ContinuousLinearEquiv.coe_coe, dimlessStateCLE_apply]
        using (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hcomp
    refine hcle.congr_deriv ?_
    have hscale := toDimlessState_amrDimField betaS betaR alphaBar Lambda gammaBar qBar h1 h2
      ha.ne' hK.ne' (X (τ / (a * K)))
    have h1s := congrArg Prod.fst hscale
    have h2s := congrArg Prod.snd hscale
    simp only [toDimlessState_fst, toDimlessState_snd, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at h1s h2s
    ext
    · simp only [vDim, toDimlessState_fst, Prod.smul_fst, smul_eq_mul, mul_div_assoc, h1s,
        inv_mul_cancel_left₀ haK.ne']
    · simp only [vDim, toDimlessState_snd, Prod.smul_snd, smul_eq_mul, mul_div_assoc, h2s,
        inv_mul_cancel_left₀ haK.ne']
  · intro hz
    have hX0 : X 0 = X₀ := by
      have hz0 := congrArg (fromDimlessState K) hz.apply_zero
      simpa only [zero_div, fromDimlessState_toDimlessState hK.ne'] using hz0
    refine ⟨hX0, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hmaps : MapsTo (fun u : ℝ ↦ a * K * u) (Ici 0) (Ici 0) :=
      fun _ hu ↦ mul_nonneg haK.le hu
    have hinner : HasDerivWithinAt (fun u : ℝ ↦ a * K * u) (a * K) (Ici 0) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (a * K)).hasDerivWithinAt
    have hcomp := (hz.hasDerivWithinAt (hmaps ht)).scomp t hinner hmaps
    have hcle : HasDerivWithinAt
        (fun u ↦ fromDimlessState K (toDimlessState K (X (a * K * u / (a * K)))))
        (fromDimlessState K ((a * K) • vLess (toDimlessState K (X (a * K * t / (a * K))))))
        (Ici 0) t := by
      simpa only [Function.comp_def, e, ContinuousLinearEquiv.coe_coe,
        dimlessStateCLE_symm_apply] using
        (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hcomp
    have hfun : (fun u ↦ fromDimlessState K (toDimlessState K (X (a * K * u / (a * K))))) = X := by
      ext u <;> simp [mul_div_cancel_left₀ _ haK.ne', fromDimlessState_toDimlessState hK.ne']
    rw [hfun] at hcle
    refine hcle.congr_deriv ?_
    simp only [mul_div_cancel_left₀ _ haK.ne']
    rw [amrDimField_eq_scale_amrDimlessField ha.ne' hK.ne' (X t)]
    ext <;> simp [fromDimlessState, vLess] <;> ring

end Nondimensionalization

/-! ## 3. Dimensionless Region `omegaRegion` and Appendix A.1 Boundary Estimates -/

section OmegaAndBoundary

/-- Dimensionless region of biological interest
$$\Omega = \{(x, y) \in \mathbb{R}^2 : y \le -x + 1,\; 0 \le x \le 1,\; 0 \le y \le 1\}.$$ -/
def omegaRegion : Set (ℝ × ℝ) :=
  {p | p.2 ≤ -p.1 + 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

/-- Defining equality for `omegaRegion`. -/
theorem omegaRegion_def :
    omegaRegion = {p | p.2 ≤ -p.1 + 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} := rfl

@[simp, grind =]
theorem mem_omegaRegion_iff {p : ℝ × ℝ} :
    p ∈ omegaRegion ↔ p.2 ≤ -p.1 + 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := Iff.rfl

/-- Simplex characterization of `omegaRegion`: $(x, y) \in \Omega$ if and only if $x \ge 0$,
$y \ge 0$, and $x + y \le 1$. -/
theorem mem_omegaRegion_iff_simplex {p : ℝ × ℝ} :
    p ∈ omegaRegion ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 := by
  rw [mem_omegaRegion_iff]
  exact ⟨fun ⟨h1, h2, _, h4, _⟩ ↦ ⟨h2, h4, by linarith⟩,
    fun ⟨h1, h2, hsum⟩ ↦ ⟨by linarith, h1, by linarith, h2, by linarith⟩⟩

/-- `omegaRegion` coincides with the unit simplex `dimSimplex 1`. -/
theorem omegaRegion_eq_dimSimplex_one : omegaRegion = dimSimplex 1 := by
  ext p; rw [mem_omegaRegion_iff_simplex, mem_dimSimplex_iff]

/-- For $K > 0$, `toDimlessState K` maps `dimSimplex K` bijectively onto `omegaRegion`. -/
theorem toDimlessState_mem_omegaRegion_iff {K : ℝ} (hK : 0 < K) (X : ℝ × ℝ) :
    toDimlessState K X ∈ omegaRegion ↔ X ∈ dimSimplex K := by
  rw [mem_omegaRegion_iff_simplex, mem_dimSimplex_iff, toDimlessState_fst, toDimlessState_snd,
    ← add_div, div_le_one hK]
  refine ⟨fun ⟨h1, h2, hsum⟩ ↦ ⟨?_, ?_, hsum⟩,
    fun ⟨h1, h2, hsum⟩ ↦ ⟨div_nonneg h1 hK.le, div_nonneg h2 hK.le, hsum⟩⟩
  · have hm := mul_nonneg h1 hK.le; rwa [div_mul_cancel₀ _ hK.ne'] at hm
  · have hm := mul_nonneg h2 hK.le; rwa [div_mul_cancel₀ _ hK.ne'] at hm

/-- For $K > 0$, `fromDimlessState K` maps `omegaRegion` bijectively onto `dimSimplex K`. -/
theorem fromDimlessState_mem_dimSimplex_iff {K : ℝ} (hK : 0 < K) (p : ℝ × ℝ) :
    fromDimlessState K p ∈ dimSimplex K ↔ p ∈ omegaRegion := by
  rw [← toDimlessState_mem_omegaRegion_iff hK, toDimlessState_fromDimlessState hK.ne']

/-- `omegaRegion` is closed in $\mathbb{R} \times \mathbb{R}$. -/
theorem isClosed_omegaRegion : IsClosed omegaRegion := by
  rw [omegaRegion_eq_dimSimplex_one]; exact isClosed_dimSimplex 1

/-- `omegaRegion` is compact in $\mathbb{R} \times \mathbb{R}$. -/
theorem isCompact_omegaRegion : IsCompact omegaRegion := by
  rw [omegaRegion_eq_dimSimplex_one]; exact isCompact_dimSimplex 1

/-- `omegaRegion` is convex in $\mathbb{R} \times \mathbb{R}$. -/
theorem convex_omegaRegion : Convex ℝ omegaRegion := by
  rw [omegaRegion_eq_dimSimplex_one]; exact convex_dimSimplex 1

/-- The origin $(0, 0)$ belongs to `omegaRegion`. -/
theorem zero_mem_omegaRegion : (0 : ℝ × ℝ) ∈ omegaRegion := by
  rw [omegaRegion_eq_dimSimplex_one]; exact zero_mem_dimSimplex zero_le_one

/-- Along the green left boundary $x = 0$, the horizontal component $f_1(0, y)$ vanishes
identically. -/
theorem amrDimlessField_green_fst (betas betar alpha gamma q h1 h2 y : ℝ) :
    (amrDimlessField betas betar alpha gamma q h1 h2 (0, y)).1 = 0 := by simp

/-- The origin $(0, 0)$ is an equilibrium of `amrDimlessField`. -/
theorem amrDimlessField_origin (betas betar alpha gamma q h1 h2 : ℝ) :
    amrDimlessField betas betar alpha gamma q h1 h2 (0, 0) = (0, 0) := by ext <;> simp

/-- At the upper vertex $(0, 1)$, `amrDimlessField` equals $(0, -\gamma)$, pointing downward along
the $y$-axis when $\gamma > 0$. -/
theorem amrDimlessField_zero_one (betas betar alpha gamma q h1 h2 : ℝ) :
    amrDimlessField betas betar alpha gamma q h1 h2 (0, 1) = (0, -gamma) := by ext <;> simp

/-- Along the blue bottom boundary $y = 0$, the vertical component $f_2(x, 0)$ equals
$(1 - h_1) q x$. -/
theorem amrDimlessField_blue_snd (betas betar alpha gamma q h1 h2 x : ℝ) :
    (amrDimlessField betas betar alpha gamma q h1 h2 (x, 0)).2 = (1 - h1) * q * x := by simp

/-- Along the bottom boundary $y = 0$ with $x \ge 0$, $f_2(x, 0) \ge 0$ whenever $h_1 \le 1$ and
$q \ge 0$. -/
theorem amrDimlessField_blue_snd_nonneg {betas betar alpha gamma q h1 h2 x : ℝ}
    (hh1 : h1 ≤ 1) (hq : 0 ≤ q) (hx : 0 ≤ x) :
    0 ≤ (amrDimlessField betas betar alpha gamma q h1 h2 (x, 0)).2 := by
  rw [amrDimlessField_blue_snd]; exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hh1) hq) hx

/-- Along the open bottom boundary $y = 0$ with $x > 0$, $f_2(x, 0) > 0$ whenever $h_1 < 1$ and
$q > 0$, so the vector field points strictly into the interior of $\Omega$. -/
theorem amrDimlessField_blue_snd_pos {betas betar alpha gamma q h1 h2 x : ℝ}
    (hh1 : h1 < 1) (hq : 0 < q) (hx : 0 < x) :
    0 < (amrDimlessField betas betar alpha gamma q h1 h2 (x, 0)).2 := by
  rw [amrDimlessField_blue_snd]; exact mul_pos (mul_pos (sub_pos.mpr hh1) hq) hx

/-- When $h_1 = 1$ (full mutation control), $f_2(x, 0) = 0$ for all $x \in \mathbb{R}$. -/
theorem amrDimlessField_blue_snd_eq_zero_of_h1_eq_one (betas betar alpha gamma q h2 x : ℝ) :
    (amrDimlessField betas betar alpha gamma q 1 h2 (x, 0)).2 = 0 := by simp

/-- Along the hypotenuse $y = 1 - x$, the inward normal component
$(f_1(x, 1 - x), f_2(x, 1 - x)) \cdot (-1, -1) = -f_1(x, 1 - x) - f_2(x, 1 - x)$ equals
$x \alpha + \gamma$. -/
theorem amrDimlessField_hypotenuse_normal (betas betar alpha gamma q h1 h2 x : ℝ) :
    -(amrDimlessField betas betar alpha gamma q h1 h2 (x, 1 - x)).1 -
      (amrDimlessField betas betar alpha gamma q h1 h2 (x, 1 - x)).2 = x * alpha + gamma := by
  simp [amrDimlessField]; ring

/-- Along $y = 1 - x$ with $x \ge 0$, $\alpha \ge 0$, and $\gamma > 0$, the inward normal component
$-f_1(x, 1 - x) - f_2(x, 1 - x)$ is strictly positive. -/
theorem amrDimlessField_hypotenuse_normal_pos_of_nonneg {betas betar alpha gamma q h1 h2 x : ℝ}
    (hx : 0 ≤ x) (halpha : 0 ≤ alpha) (hgamma : 0 < gamma) :
    0 < -(amrDimlessField betas betar alpha gamma q h1 h2 (x, 1 - x)).1 -
      (amrDimlessField betas betar alpha gamma q h1 h2 (x, 1 - x)).2 := by
  rw [amrDimlessField_hypotenuse_normal]; linarith [mul_nonneg hx halpha]

/-- Along the open hypotenuse $y = 1 - x$ ($0 < x$) with $\alpha > 0$ and $\gamma > 0$, the inward
normal component $-f_1(x, 1 - x) - f_2(x, 1 - x)$ is strictly positive. -/
theorem amrDimlessField_hypotenuse_normal_pos {betas betar alpha gamma q h1 h2 x : ℝ}
    (hx : 0 < x) (halpha : 0 < alpha) (hgamma : 0 < gamma) :
    0 < -(amrDimlessField betas betar alpha gamma q h1 h2 (x, 1 - x)).1 -
      (amrDimlessField betas betar alpha gamma q h1 h2 (x, 1 - x)).2 :=
  amrDimlessField_hypotenuse_normal_pos_of_nonneg hx.le halpha.le hgamma

/-- At the lower-right vertex $(1, 0)$, `amrDimlessField` evaluates to
$(-(\alpha + \gamma) - (1 - h_1) q,\; (1 - h_1) q)$. -/
theorem amrDimlessField_one_zero (betas betar alpha gamma q h1 h2 : ℝ) :
    amrDimlessField betas betar alpha gamma q h1 h2 (1, 0) =
      (-(alpha + gamma) - (1 - h1) * q, (1 - h1) * q) := by ext <;> simp

/-- At the vertex $(1, 0)$, for $\alpha > 0$, $\gamma > 0$, $q > 0$, and $h_1 \in [0, 1]$, the
vector-field slope satisfies
$$-1 < \frac{(1 - h_1) q}{-(\alpha + \gamma) - (1 - h_1) q} \le 0,$$
confirming that the vector field points into $\Omega$ from $(1, 0)$. -/
theorem amrDimlessField_one_zero_slope_bounds {alpha gamma q h1 : ℝ}
    (halpha : 0 < alpha) (hgamma : 0 < gamma) (hq : 0 < q) (hh1 : h1 ∈ Icc (0 : ℝ) 1) :
    -1 < ((1 - h1) * q) / (-(alpha + gamma) - (1 - h1) * q) ∧
      ((1 - h1) * q) / (-(alpha + gamma) - (1 - h1) * q) ≤ 0 := by
  have hnum : 0 ≤ (1 - h1) * q := mul_nonneg (sub_nonneg.mpr hh1.2) hq.le
  have hden_pos : 0 < alpha + gamma + (1 - h1) * q := by linarith
  have hden_neg : -(alpha + gamma) - (1 - h1) * q < 0 := by linarith
  refine ⟨?_, div_nonpos_of_nonneg_of_nonpos hnum hden_neg.le⟩
  have hden_eq : -(alpha + gamma) - (1 - h1) * q = -(alpha + gamma + (1 - h1) * q) := by ring
  rw [hden_eq, div_neg, neg_lt_neg_iff, div_lt_one hden_pos]
  linarith

end OmegaAndBoundary

/-! ## 4. Smooth Penalty Machinery, Simplex Retraction, and Lemma 1 -/

section PenaltyAndTrapping

private lemma abs_fst_le_norm (Z : ℝ × ℝ) : |Z.1| ≤ ‖Z‖ := le_max_left _ _

private lemma abs_snd_le_norm (Z : ℝ × ℝ) : |Z.2| ≤ ‖Z‖ := le_max_right _ _

private def negPartSq (u : ℝ) : ℝ := (min u 0) ^ 2

private def posPartSq (u : ℝ) : ℝ := (max u 0) ^ 2

private lemma negPartSq_nonneg (u : ℝ) : 0 ≤ negPartSq u := sq_nonneg _

private lemma posPartSq_nonneg (u : ℝ) : 0 ≤ posPartSq u := sq_nonneg _

private lemma negPartSq_eq_zero_iff {u : ℝ} : negPartSq u = 0 ↔ 0 ≤ u := by
  rw [negPartSq, sq_eq_zero_iff, min_eq_right_iff]

private lemma posPartSq_eq_zero_iff {u : ℝ} : posPartSq u = 0 ↔ u ≤ 0 := by
  rw [posPartSq, sq_eq_zero_iff, max_eq_right_iff]

private lemma abs_min_zero_le (u : ℝ) : |min u 0| ≤ |u| := by
  rcases le_total u 0 with hu | hu
  · rw [min_eq_left hu]
  · rw [min_eq_right hu, abs_zero]; exact abs_nonneg u

private lemma hasDerivAt_negPartSq (u : ℝ) : HasDerivAt negPartSq (2 * min u 0) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [min_eq_left hu.le]
    have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    refine hsq.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with v hv
    simp only [negPartSq, min_eq_left hv.le]
  · rw [min_self, mul_zero, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with v hv
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hv
    simp only [negPartSq, min_self, sq, zero_mul, sub_zero, smul_zero, Real.norm_eq_abs]
    calc |min v 0 * min v 0| = |min v 0| * |min v 0| := abs_mul _ _
      _ ≤ |v| * |v| := mul_le_mul (abs_min_zero_le v) (abs_min_zero_le v) (abs_nonneg _)
          (abs_nonneg _)
      _ ≤ c * |v| := mul_le_mul_of_nonneg_right hv.le (abs_nonneg _)
  · rw [min_eq_right hu.le, mul_zero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with v hv
    simp [negPartSq, min_eq_right hv.le]

private lemma posPartSq_eq_negPartSq_neg (u : ℝ) : posPartSq u = negPartSq (-u) := by
  have hmax : max u 0 = -min (-u) 0 := by
    rcases le_total u 0 with hu | hu
    · rw [max_eq_right hu, min_eq_right (neg_nonneg.mpr hu), neg_zero]
    · rw [max_eq_left hu, min_eq_left (neg_nonpos.mpr hu), neg_neg]
  simp only [posPartSq, negPartSq, hmax, neg_sq]

private lemma hasDerivAt_posPartSq (u : ℝ) : HasDerivAt posPartSq (2 * max u 0) u := by
  have hEq : posPartSq = fun v ↦ negPartSq (-v) := funext posPartSq_eq_negPartSq_neg
  rw [hEq]
  refine ((hasDerivAt_negPartSq (-u)).comp u (hasDerivAt_neg u)).congr_deriv ?_
  rcases le_total u 0 with hu | hu
  · rw [min_eq_right (neg_nonneg.mpr hu), max_eq_right hu]; ring
  · rw [min_eq_left (neg_nonpos.mpr hu), max_eq_left hu]; ring

private lemma abs_max_sub_max_le (c u v : ℝ) : |max c u - max c v| ≤ |u - v| := by
  rcases le_total c u with hu | hu <;> rcases le_total c v with hv | hv
  · rw [max_eq_right hu, max_eq_right hv]
  · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _

private lemma min_eq_neg_max_neg (c u : ℝ) : min c u = -max (-c) (-u) := by
  rcases le_total c u with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

private lemma abs_min_sub_min_le (c u v : ℝ) : |min c u - min c v| ≤ |u - v| := by
  rw [min_eq_neg_max_neg c u, min_eq_neg_max_neg c v,
    show -max (-c) (-u) - -max (-c) (-v) = -(max (-c) (-u) - max (-c) (-v)) by ring, abs_neg]
  simpa only [neg_sub_neg, abs_sub_comm] using abs_max_sub_max_le (-c) (-u) (-v)

private lemma locallyLipschitzOn_negPartSq : LocallyLipschitzOn univ negPartSq := by
  intro u _
  let M : ℝ := |u| + 1
  refine ⟨Real.toNNReal (2 * M), Metric.ball u 1,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds u zero_lt_one),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at hx hy
  have hxM : |min x 0| ≤ M := (abs_min_zero_le x).trans (by linarith [abs_sub_abs_le_abs_sub x u])
  have hyM : |min y 0| ≤ M := (abs_min_zero_le y).trans (by linarith [abs_sub_abs_le_abs_sub y u])
  have hdiff : |min x 0 - min y 0| ≤ |x - y| := by
    simpa only [min_comm (0 : ℝ)] using abs_min_sub_min_le 0 x y
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.coe_toNNReal _ (by positivity)]
  calc |(min x 0) ^ 2 - (min y 0) ^ 2|
      = |(min x 0 + min y 0) * (min x 0 - min y 0)| := by ring_nf
    _ = |min x 0 + min y 0| * |min x 0 - min y 0| := abs_mul _ _
    _ ≤ (|min x 0| + |min y 0|) * |min x 0 - min y 0| :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
    _ ≤ (2 * M) * |x - y| := mul_le_mul (by linarith) hdiff (abs_nonneg _) (by positivity)

private lemma locallyLipschitzOn_posPartSq : LocallyLipschitzOn univ posPartSq := by
  intro u _
  obtain ⟨L, U, hU, hLip⟩ := locallyLipschitzOn_negPartSq (mem_univ (-u))
  rw [nhdsWithin_univ] at hU
  refine ⟨L, Neg.neg ⁻¹' U,
    mem_nhdsWithin_of_mem_nhds (continuous_neg.continuousAt.preimage_mem_nhds hU),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [posPartSq_eq_negPartSq_neg, posPartSq_eq_negPartSq_neg]
  simpa only [dist_neg_neg] using hLip.dist_le_mul (-x) hx (-y) hy

private def simplexPenalty (K : ℝ) (X : ℝ × ℝ) : ℝ :=
  negPartSq X.1 + negPartSq X.2 + posPartSq (X.1 + X.2 - K)

private lemma simplexPenalty_nonneg (K : ℝ) (X : ℝ × ℝ) : 0 ≤ simplexPenalty K X :=
  add_nonneg (add_nonneg (negPartSq_nonneg _) (negPartSq_nonneg _)) (posPartSq_nonneg _)

private lemma simplexPenalty_eq_zero_iff {K : ℝ} {X : ℝ × ℝ} :
    simplexPenalty K X = 0 ↔ X ∈ dimSimplex K := by
  have h1 := negPartSq_nonneg X.1
  have h2 := negPartSq_nonneg X.2
  have h3 := posPartSq_nonneg (X.1 + X.2 - K)
  constructor
  · intro h0
    simp only [simplexPenalty] at h0
    exact ⟨negPartSq_eq_zero_iff.mp (by linarith), negPartSq_eq_zero_iff.mp (by linarith),
      by linarith [posPartSq_eq_zero_iff.mp (show posPartSq (X.1 + X.2 - K) = 0 by linarith)]⟩
  · rintro ⟨hx1, hx2, hsum⟩
    simp only [simplexPenalty, negPartSq_eq_zero_iff.mpr hx1, negPartSq_eq_zero_iff.mpr hx2,
      posPartSq_eq_zero_iff.mpr (sub_nonpos.mpr hsum), add_zero]

private def simplexPenaltyDeriv (K : ℝ) (X d : ℝ × ℝ) : ℝ :=
  2 * min X.1 0 * d.1 + 2 * min X.2 0 * d.2 + 2 * max (X.1 + X.2 - K) 0 * (d.1 + d.2)

private lemma hasDerivWithinAt_simplexPenalty_comp {K : ℝ} {z : ℝ → ℝ × ℝ} {d : ℝ × ℝ}
    {s : Set ℝ} {t : ℝ} (hz : HasDerivWithinAt z d s t) :
    HasDerivWithinAt (fun u ↦ simplexPenalty K (z u)) (simplexPenaltyDeriv K (z t) d) s t := by
  have hz1 : HasDerivWithinAt (fun u ↦ (z u).1) d.1 s t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hz
  have hz2 : HasDerivWithinAt (fun u ↦ (z u).2) d.2 s t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hz
  have hsum : HasDerivWithinAt (fun u ↦ (z u).1 + (z u).2 - K) (d.1 + d.2) s t :=
    (hz1.add hz2).sub_const K
  exact (((hasDerivAt_negPartSq (z t).1).comp_hasDerivWithinAt t hz1).add
    ((hasDerivAt_negPartSq (z t).2).comp_hasDerivWithinAt t hz2)).add
    ((hasDerivAt_posPartSq ((z t).1 + (z t).2 - K)).comp_hasDerivWithinAt t hsum)

private lemma hasDerivAt_simplexPenalty_comp {K : ℝ} {z : ℝ → ℝ × ℝ} {d : ℝ × ℝ} {t : ℝ}
    (hz : HasDerivAt z d t) :
    HasDerivAt (fun u ↦ simplexPenalty K (z u)) (simplexPenaltyDeriv K (z t) d) t := by
  rw [← hasDerivWithinAt_univ] at hz ⊢
  exact hasDerivWithinAt_simplexPenalty_comp hz

/-- Lipschitz retraction of $\mathbb{R} \times \mathbb{R}$ onto `dimSimplex K` ($K > 0$) preserving
the coordinate axes and mapping $\{X : X_1 + X_2 > K\}$ onto the hypotenuse $X_1 + X_2 = K$. -/
private noncomputable def simplexRetract (K : ℝ) (X : ℝ × ℝ) : ℝ × ℝ :=
  (K * max X.1 0 / max K (max X.1 0 + max X.2 0),
   K * max X.2 0 / max K (max X.1 0 + max X.2 0))

private lemma simplexRetract_mem {K : ℝ} (hK : 0 < K) (X : ℝ × ℝ) :
    simplexRetract K X ∈ dimSimplex K := by
  set u := max X.1 0; set v := max X.2 0; set denom := max K (u + v)
  have hden : 0 < denom := hK.trans_le (le_max_left _ _)
  refine ⟨div_nonneg (mul_nonneg hK.le (le_max_right _ _)) hden.le,
    div_nonneg (mul_nonneg hK.le (le_max_right _ _)) hden.le, ?_⟩
  change K * u / denom + K * v / denom ≤ K
  rw [← add_div, ← mul_add, div_le_iff₀ hden]
  exact mul_le_mul_of_nonneg_left (le_max_right K (u + v)) hK.le

private lemma simplexRetract_of_mem {K : ℝ} (hK : 0 < K) {X : ℝ × ℝ} (hX : X ∈ dimSimplex K) :
    simplexRetract K X = X := by
  have hu : max X.1 0 = X.1 := max_eq_left hX.1
  have hv : max X.2 0 = X.2 := max_eq_left hX.2.1
  have hden : max K (X.1 + X.2) = K := max_eq_left hX.2.2
  ext <;> simp only [simplexRetract, hu, hv, hden, mul_div_cancel_left₀ _ hK.ne']

private lemma simplexRetract_zero {K : ℝ} (hK : 0 < K) : simplexRetract K 0 = 0 :=
  simplexRetract_of_mem hK (zero_mem_dimSimplex hK.le)

private lemma simplexRetract_fst_of_nonpos (K : ℝ) {X : ℝ × ℝ} (h1 : X.1 ≤ 0) :
    (simplexRetract K X).1 = 0 := by simp [simplexRetract, max_eq_right h1]

private lemma simplexRetract_snd_of_nonpos (K : ℝ) {X : ℝ × ℝ} (h2 : X.2 ≤ 0) :
    (simplexRetract K X).2 = 0 := by simp [simplexRetract, max_eq_right h2]

private lemma simplexRetract_sum_of_gt {K : ℝ} (hK : 0 < K) {X : ℝ × ℝ} (hgt : K < X.1 + X.2) :
    (simplexRetract K X).1 + (simplexRetract K X).2 = K := by
  set u := max X.1 0; set v := max X.2 0
  have huv : K < u + v := hgt.trans_le (add_le_add (le_max_left _ _) (le_max_left _ _))
  have hden : max K (u + v) = u + v := max_eq_right huv.le
  change K * u / max K (u + v) + K * v / max K (u + v) = K
  rw [hden, ← add_div, ← mul_add, mul_div_cancel_right₀ K (hK.trans huv).ne']

private lemma abs_retract_coord_sub_le {K u₁ v₁ u₂ v₂ : ℝ} (hK : 0 < K) (hu₂ : 0 ≤ u₂)
    (hv₂ : 0 ≤ v₂) :
    |K * u₁ / max K (u₁ + v₁) - K * u₂ / max K (u₂ + v₂)| ≤
      |u₁ - u₂| + |(u₁ + v₁) - (u₂ + v₂)| := by
  set D₁ := max K (u₁ + v₁); set D₂ := max K (u₂ + v₂)
  have hD₁ : 0 < D₁ := hK.trans_le (le_max_left _ _)
  have hD₂ : 0 < D₂ := hK.trans_le (le_max_left _ _)
  have hquot : K * u₁ / D₁ - K * u₂ / D₂ =
      (K / D₁) * (u₁ - u₂) + (K / D₁) * (u₂ / D₂) * (D₂ - D₁) := by
    field_simp [hD₁.ne', hD₂.ne']; ring
  have hc1 : K / D₁ ≤ 1 := (div_le_one hD₁).mpr (le_max_left _ _)
  have hc2 : u₂ / D₂ ≤ 1 := (div_le_one hD₂).mpr (by linarith [le_max_right K (u₂ + v₂)])
  have hprod : (K / D₁) * (u₂ / D₂) ≤ 1 := by
    nlinarith [div_nonneg hK.le hD₁.le, div_nonneg hu₂ hD₂.le]
  have hDdiff : |D₂ - D₁| ≤ |(u₁ + v₁) - (u₂ + v₂)| := by
    rw [abs_sub_comm]; exact abs_max_sub_max_le K (u₁ + v₁) (u₂ + v₂)
  rw [hquot]
  calc |(K / D₁) * (u₁ - u₂) + (K / D₁) * (u₂ / D₂) * (D₂ - D₁)|
      ≤ |(K / D₁) * (u₁ - u₂)| + |(K / D₁) * (u₂ / D₂) * (D₂ - D₁)| := abs_add_le _ _
    _ = (K / D₁) * |u₁ - u₂| + ((K / D₁) * (u₂ / D₂)) * |D₂ - D₁| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hK.le hD₁.le),
          abs_of_nonneg (mul_nonneg (div_nonneg hK.le hD₁.le) (div_nonneg hu₂ hD₂.le))]
    _ ≤ 1 * |u₁ - u₂| + 1 * |(u₁ + v₁) - (u₂ + v₂)| := by gcongr
    _ = |u₁ - u₂| + |(u₁ + v₁) - (u₂ + v₂)| := by ring

private lemma norm_simplexRetract_sub_le {K : ℝ} (hK : 0 < K) (X Y : ℝ × ℝ) :
    ‖simplexRetract K X - simplexRetract K Y‖ ≤ 3 * ‖X - Y‖ := by
  set u₁ := max X.1 0; set v₁ := max X.2 0
  set u₂ := max Y.1 0; set v₂ := max Y.2 0
  have hu_diff : |u₁ - u₂| ≤ ‖X - Y‖ := by
    simpa only [max_comm (0 : ℝ)] using
      (abs_max_sub_max_le 0 X.1 Y.1).trans (abs_fst_le_norm (X - Y))
  have hv_diff : |v₁ - v₂| ≤ ‖X - Y‖ := by
    simpa only [max_comm (0 : ℝ)] using
      (abs_max_sub_max_le 0 X.2 Y.2).trans (abs_snd_le_norm (X - Y))
  have hsum_diff : |(u₁ + v₁) - (u₂ + v₂)| ≤ 2 * ‖X - Y‖ := by
    calc |(u₁ + v₁) - (u₂ + v₂)| = |(u₁ - u₂) + (v₁ - v₂)| := by ring_nf
      _ ≤ |u₁ - u₂| + |v₁ - v₂| := abs_add_le _ _
      _ ≤ ‖X - Y‖ + ‖X - Y‖ := add_le_add hu_diff hv_diff
      _ = 2 * ‖X - Y‖ := by ring
  have h1 : |(simplexRetract K X).1 - (simplexRetract K Y).1| ≤ 3 * ‖X - Y‖ := by
    have hb := abs_retract_coord_sub_le hK (u₁ := u₁) (v₁ := v₁) (u₂ := u₂) (v₂ := v₂)
      (le_max_right _ _) (le_max_right _ _)
    change |K * u₁ / max K (u₁ + v₁) - K * u₂ / max K (u₂ + v₂)| ≤ 3 * ‖X - Y‖
    linarith
  have h2 : |(simplexRetract K X).2 - (simplexRetract K Y).2| ≤ 3 * ‖X - Y‖ := by
    have hb := abs_retract_coord_sub_le hK (u₁ := v₁) (v₁ := u₁) (u₂ := v₂) (v₂ := u₂)
      (le_max_right _ _) (le_max_right _ _)
    change |K * v₁ / max K (u₁ + v₁) - K * v₂ / max K (u₂ + v₂)| ≤ 3 * ‖X - Y‖
    rw [add_comm u₁ v₁, add_comm u₂ v₂]
    have hsum_comm : |(v₁ + u₁) - (v₂ + u₂)| = |(u₁ + v₁) - (u₂ + v₂)| := by ring_nf
    linarith [hsum_comm ▸ hb]
  exact max_le h1 h2

private lemma simplexPenaltyDeriv_amrDimField_retract_nonpos
    {betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 : ℝ}
    (halpha : 0 ≤ alphaBar) (hLambda : 0 ≤ Lambda) (hgamma : 0 ≤ gammaBar)
    (hq : 0 ≤ qBar) (hK : 0 < K) (hh1 : h1 ≤ 1) (X : ℝ × ℝ) :
    simplexPenaltyDeriv K X
      (amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2
        (simplexRetract K X)) ≤ 0 := by
  set P := simplexRetract K X
  set d := amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 P
  have hP := simplexRetract_mem hK X
  have ht1 : 2 * min X.1 0 * d.1 ≤ 0 := by
    rcases le_or_gt X.1 0 with hx1 | hx1
    · have hP1 : P.1 = 0 := simplexRetract_fst_of_nonpos K hx1
      have hd1 : d.1 = 0 := by simp [d, amrDimField, hP1]
      rw [hd1, mul_zero]
    · rw [min_eq_right hx1.le, mul_zero, zero_mul]
  have ht2 : 2 * min X.2 0 * d.2 ≤ 0 := by
    rcases le_or_gt X.2 0 with hx2 | hx2
    · have hP2 : P.2 = 0 := simplexRetract_snd_of_nonpos K hx2
      have hd2 : 0 ≤ d.2 := by
        have h : d.2 = (1 - h1) * qBar * Lambda * P.1 := by simp [d, amrDimField, hP2]
        rw [h]
        exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hh1) hq) hLambda) hP.1
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [min_le_right X.2 0]) hd2
    · rw [min_eq_right hx2.le, mul_zero, zero_mul]
  have ht3 : 2 * max (X.1 + X.2 - K) 0 * (d.1 + d.2) ≤ 0 := by
    rcases le_or_gt (X.1 + X.2) K with hsum | hsum
    · rw [max_eq_right (sub_nonpos.mpr hsum), mul_zero, zero_mul]
    · have hPsum : P.1 + P.2 = K := simplexRetract_sum_of_gt hK hsum
      have hdsum : d.1 + d.2 ≤ 0 := by
        have h : d.1 + d.2 = -(alphaBar * Lambda) * P.1 - gammaBar * P.1 - gammaBar * P.2 := by
          simp only [d, amrDimField_fst, amrDimField_snd, hPsum, div_self hK.ne', sub_self,
            mul_zero]
          ring
        linarith [mul_nonneg (mul_nonneg halpha hLambda) hP.1, mul_nonneg hgamma hP.1,
          mul_nonneg hgamma hP.2.1]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdsum
  unfold simplexPenaltyDeriv
  linarith

private lemma locallyLipschitz_amrDimlessField_retract (betas betar alpha gamma q h1 h2 : ℝ) :
    LocallyLipschitz (fun p ↦
      amrDimlessField betas betar alpha gamma q h1 h2 (simplexRetract 1 p)) := by
  obtain ⟨L, hL⟩ := (locallyLipschitz_amrDimlessField betas betar alpha gamma q h1 h2
    ).locallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_omegaRegion
  refine (LipschitzWith.of_dist_le_mul (K := L * 3) fun p₁ p₂ ↦ ?_).locallyLipschitz
  have hm₁ : simplexRetract 1 p₁ ∈ omegaRegion := by
    rw [omegaRegion_eq_dimSimplex_one]; exact simplexRetract_mem zero_lt_one p₁
  have hm₂ : simplexRetract 1 p₂ ∈ omegaRegion := by
    rw [omegaRegion_eq_dimSimplex_one]; exact simplexRetract_mem zero_lt_one p₂
  calc dist (amrDimlessField betas betar alpha gamma q h1 h2 (simplexRetract 1 p₁))
          (amrDimlessField betas betar alpha gamma q h1 h2 (simplexRetract 1 p₂))
      ≤ (L : ℝ) * dist (simplexRetract 1 p₁) (simplexRetract 1 p₂) :=
        hL.dist_le_mul _ hm₁ _ hm₂
    _ = (L : ℝ) * ‖simplexRetract 1 p₁ - simplexRetract 1 p₂‖ := by rw [dist_eq_norm]
    _ ≤ (L : ℝ) * (3 * ‖p₁ - p₂‖) :=
        mul_le_mul_of_nonneg_left (norm_simplexRetract_sub_le zero_lt_one p₁ p₂) L.coe_nonneg
    _ = ↑(L * 3) * dist p₁ p₂ := by rw [dist_eq_norm]; push_cast; ring

private lemma exists_global_retracted_omegaRegion {betas betar alpha gamma q h1 h2 : ℝ}
    {p₀ : ℝ × ℝ} (halpha : 0 ≤ alpha) (hgamma : 0 ≤ gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1)
    (hp₀ : p₀ ∈ omegaRegion) :
    ∃ w : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (amrDimlessField betas betar alpha gamma q h1 h2) univ p₀ w ∧
      ∀ t ∈ Ici 0, w t ∈ omegaRegion := by
  let fRet : ℝ × ℝ → ℝ × ℝ :=
    fun p ↦ amrDimlessField betas betar alpha gamma q h1 h2 (simplexRetract 1 p)
  have hfRet : LocallyLipschitzOn univ fRet :=
    (locallyLipschitz_amrDimlessField_retract betas betar alpha gamma q h1 h2).locallyLipschitzOn
  have htrap : ∀ T ≥ 0, ∀ w : ℝ → ℝ × ℝ, ODE.IsLocalForwardODESol fRet univ p₀ T w →
      ∀ t ∈ Icc 0 T, w t ∈ omegaRegion := by
    intro T _ w hw t ht
    let V : ℝ → ℝ := fun s ↦ simplexPenalty 1 (w s)
    let V' : ℝ → ℝ := fun s ↦ simplexPenaltyDeriv 1 (w s) (fRet (w s))
    have hw1 : ContinuousOn (fun s ↦ (w s).1) (Icc 0 T) :=
      continuous_fst.comp_continuousOn hw.continuousOn
    have hw2 : ContinuousOn (fun s ↦ (w s).2) (Icc 0 T) :=
      continuous_snd.comp_continuousOn hw.continuousOn
    have hV_cont : ContinuousOn V (Icc 0 T) :=
      ((locallyLipschitzOn_negPartSq.continuousOn.comp hw1 fun _ _ ↦ mem_univ _).add
        (locallyLipschitzOn_negPartSq.continuousOn.comp hw2 fun _ _ ↦ mem_univ _)).add
        (locallyLipschitzOn_posPartSq.continuousOn.comp ((hw1.add hw2).sub continuousOn_const)
          fun _ _ ↦ mem_univ _)
    have hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s :=
      fun s hs ↦ hasDerivWithinAt_simplexPenalty_comp (hw.hasDerivWithinAt_Ici hs)
    have hle : ∀ s ∈ Ico 0 T, V' s ≤ -(0 : ℝ) * V s := fun s _ ↦ by
      dsimp only [V', fRet]
      rw [amrDimlessField_eq_amrDimField_unit]
      simpa using simplexPenaltyDeriv_amrDimField_retract_nonpos halpha zero_le_one hgamma hq
        zero_lt_one hh1 (w s)
    have hVt_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hVd hle ht
    have hV0 : V 0 = 0 := by
      change simplexPenalty 1 (w 0) = 0
      rw [hw.apply_zero, simplexPenalty_eq_zero_iff, ← omegaRegion_eq_dimSimplex_one]; exact hp₀
    rw [hV0, zero_mul] at hVt_le
    rw [omegaRegion_eq_dimSimplex_one, ← simplexPenalty_eq_zero_iff]
    exact le_antisymm hVt_le (simplexPenalty_nonneg 1 (w t))
  obtain ⟨w, hw, hw_mem⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_univ hfRet
    isCompact_omegaRegion (subset_univ _) hp₀ htrap
  refine ⟨w, ⟨hw.apply_zero, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩, hw_mem⟩
  have hmem1 : w t ∈ dimSimplex 1 := omegaRegion_eq_dimSimplex_one ▸ hw_mem t ht
  have heq : fRet (w t) = amrDimlessField betas betar alpha gamma q h1 h2 (w t) := by
    simp only [fRet, simplexRetract_of_mem zero_lt_one hmem1]
  rw [← heq]; exact hw.hasDerivWithinAt ht

/-- Local forward trapping of `omegaRegion` for `amrDimlessField`: for $\alpha \ge 0$,
$\gamma \ge 0$, $q \ge 0$, and $h_1 \le 1$, every local forward ODE solution on $[0, T]$ starting
at $p_0 \in \Omega$ remains inside $\Omega$ throughout $[0, T]$. -/
theorem mem_omegaRegion_of_isLocalForwardODESol
    {betas betar alpha gamma q h1 h2 T : ℝ} {p₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (halpha : 0 ≤ alpha) (hgamma : 0 ≤ gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1)
    (hp₀ : p₀ ∈ omegaRegion)
    (hz : ODE.IsLocalForwardODESol (amrDimlessField betas betar alpha gamma q h1 h2) univ p₀ T z) :
    ∀ t ∈ Icc 0 T, z t ∈ omegaRegion := by
  obtain ⟨w, hw, hw_mem⟩ := exists_global_retracted_omegaRegion (betas := betas) (betar := betar)
    (h2 := h2) halpha hgamma hq hh1 hp₀
  have heq := ODE.eqOn_Icc_of_locallyLipschitzOn
    (locallyLipschitz_amrDimlessField betas betar alpha gamma q h1 h2).locallyLipschitzOn
    hz (hw.restrict_Icc hz.nonneg)
  exact fun t ht ↦ heq ht ▸ hw_mem t ht.1

/-- `omegaRegion` is positively invariant for `amrDimlessField` whenever $\alpha \ge 0$,
$\gamma \ge 0$, $q \ge 0$, and $h_1 \le 1$. -/
theorem omegaRegion_isPositivelyInvariant {betas betar alpha gamma q h1 h2 : ℝ}
    (halpha : 0 ≤ alpha) (hgamma : 0 ≤ gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1) :
    ODE.IsPositivelyInvariant (amrDimlessField betas betar alpha gamma q h1 h2) omegaRegion :=
  fun _ hz hz0 t ht ↦ mem_omegaRegion_of_isLocalForwardODESol halpha hgamma hq hh1 hz0
    (hz.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Global forward existence, uniqueness, nonnegativity, and boundedness on `omegaRegion` for
`amrDimlessField`: for $\alpha \ge 0$, $\gamma \ge 0$, $q \ge 0$, $h_1 \le 1$, and every
$p_0 \in \Omega$, there exists a unique global forward ODE solution $z$ on $[0, \infty)$, and $z(t)$
remains in $\Omega$ for all $t \ge 0$. -/
theorem existsUnique_globalForwardODESol_omegaRegion
    {betas betar alpha gamma q h1 h2 : ℝ} {p₀ : ℝ × ℝ}
    (halpha : 0 ≤ alpha) (hgamma : 0 ≤ gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1)
    (hp₀ : p₀ ∈ omegaRegion) :
    ∃ z : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (amrDimlessField betas betar alpha gamma q h1 h2) univ p₀ z ∧
      (∀ t ≥ 0, z t ∈ omegaRegion) ∧
      ∀ w : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (amrDimlessField betas betar alpha gamma q h1 h2) univ p₀ w →
        EqOn w z (Ici 0) :=
  ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitz_amrDimlessField betas betar alpha gamma q h1 h2).locallyLipschitzOn
    isCompact_omegaRegion (subset_univ _) hp₀
    fun _ _ _ hz ↦ mem_omegaRegion_of_isLocalForwardODESol halpha hgamma hq hh1 hp₀ hz

private lemma sq_coord_eq_zero_of_factor {z : ℝ → ℝ × ℝ} {v : ℝ × ℝ → ℝ × ℝ}
    {π : (ℝ × ℝ) →L[ℝ] ℝ} {g : ℝ × ℝ → ℝ} {T : ℝ}
    (hz : ODE.IsGlobalForwardODESol v univ (z 0) z) (hz0 : π (z 0) = 0)
    (hg : Continuous g) (hfac : ∀ p, π (v p) = g p * π p) (hT : 0 ≤ T) :
    π (z T) = 0 := by
  let hzT := hz.restrict_Icc hT
  obtain ⟨M, hM⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hg.comp_continuousOn hzT.continuousOn)
  let L : ℝ := 2 * max M 0
  let V : ℝ → ℝ := fun s ↦ (π (z s)) ^ 2
  let V' : ℝ → ℝ := fun s ↦ 2 * π (z s) * π (v (z s))
  have hV_cont : ContinuousOn V (Icc 0 T) := (π.continuous.comp_continuousOn hzT.continuousOn).pow 2
  have hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    have hzπ := π.hasFDerivAt.comp_hasDerivWithinAt s (hzT.hasDerivWithinAt_Ici hs)
    have hcomp : HasDerivWithinAt V ((2 : ℕ) * π (z s) ^ (2 - 1) * π (v (z s))) (Ici s) s := by
      simpa only [V, Function.comp_def] using
        (hasDerivAt_pow 2 (π (z s))).comp_hasDerivWithinAt s hzπ
    exact hcomp.congr_deriv (by simp [V'])
  have hle : ∀ s ∈ Ico 0 T, V' s ≤ -(-L) * V s := fun s hs ↦ by
    have hv_eq : V' s = 2 * g (z s) * V s := by simp only [V', V, hfac (z s)]; ring
    have hgs : g (z s) ≤ max M 0 := (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸ hM s (Ico_subset_Icc_self hs)).trans (le_max_left _ _))
    rw [hv_eq, neg_neg]
    exact mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (sq_nonneg _)
  have hVT := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hVd hle ⟨hT, le_rfl⟩
  have hV0 : V 0 = 0 := by dsimp only [V]; rw [hz0, sq_eq_zero_iff]
  rw [hV0, zero_mul] at hVT
  exact sq_eq_zero_iff.mp (le_antisymm hVT (sq_nonneg _))

/-- Positive invariance of the $y$-axis $\{p \in \mathbb{R}^2 : p_1 = 0\}$ for `amrDimlessField`. -/
theorem yAxis_isPositivelyInvariant (betas betar alpha gamma q h1 h2 : ℝ) :
    ODE.IsPositivelyInvariant (amrDimlessField betas betar alpha gamma q h1 h2)
      {p : ℝ × ℝ | p.1 = 0} :=
  fun _ hz hz0 _ hT ↦ sq_coord_eq_zero_of_factor (π := ContinuousLinearMap.fst ℝ ℝ ℝ)
    (g := fun p ↦ betas * (1 - (p.1 + p.2)) - (alpha + gamma) - (1 - h1) * q - (1 - h2) * p.2)
    hz hz0
    ((((continuous_const.mul (continuous_const.sub (continuous_fst.add continuous_snd))).sub
      continuous_const).sub continuous_const).sub (continuous_const.mul continuous_snd))
    (fun p ↦ by simp [amrDimlessField]; ring) hT

/-- Positive invariance of the $x$-axis $\{p \in \mathbb{R}^2 : p_2 = 0\}$ for `amrDimlessField`
when $h_1 = 1$ (full mutation prevention). -/
theorem xAxis_isPositivelyInvariant_of_h1_eq_one (betas betar alpha gamma q h2 : ℝ) :
    ODE.IsPositivelyInvariant (amrDimlessField betas betar alpha gamma q 1 h2)
      {p : ℝ × ℝ | p.2 = 0} :=
  fun _ hz hz0 _ hT ↦ sq_coord_eq_zero_of_factor (π := ContinuousLinearMap.snd ℝ ℝ ℝ)
    (g := fun p ↦ betar * (1 - (p.1 + p.2)) + (1 - h2) * p.1 - gamma)
    hz hz0
    (((continuous_const.mul (continuous_const.sub (continuous_fst.add continuous_snd))).add
      (continuous_const.mul continuous_fst)).sub continuous_const)
    (fun p ↦ by simp [amrDimlessField]; ring) hT

end PenaltyAndTrapping

/-! ## 5. Time-Dependent Carathéodory Well-Posedness and `dimSimplex K` Invariance -/

section CaratheodoryWellPosedness

private def boxClamp (B : ℝ) (X : ℝ × ℝ) : ℝ × ℝ :=
  (max (-B) (min B X.1), max (-B) (min B X.2))

private lemma boxClamp_zero {B : ℝ} (hB : 0 ≤ B) : boxClamp B 0 = 0 := by
  ext <;> simp [boxClamp, min_eq_right hB, max_eq_right (neg_nonpos.mpr hB)]

private lemma boxClamp_mem_closedBall {B : ℝ} (hB : 0 ≤ B) (X : ℝ × ℝ) :
    boxClamp B X ∈ Metric.closedBall (0 : ℝ × ℝ) B := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact max_le (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)

private lemma boxClamp_of_abs_le {B : ℝ} {X : ℝ × ℝ} (h1 : |X.1| ≤ B) (h2 : |X.2| ≤ B) :
    boxClamp B X = X := by
  rw [abs_le] at h1 h2
  ext <;> simp [boxClamp, min_eq_right h1.2, max_eq_right h1.1, min_eq_right h2.2,
    max_eq_right h2.1]

private lemma norm_boxClamp_sub_le (B : ℝ) (X Y : ℝ × ℝ) :
    ‖boxClamp B X - boxClamp B Y‖ ≤ 1 * ‖X - Y‖ := by
  rw [one_mul]
  exact max_le
    ((abs_max_sub_max_le (-B) _ _).trans
      ((abs_min_sub_min_le B X.1 Y.1).trans (abs_fst_le_norm (X - Y))))
    ((abs_max_sub_max_le (-B) _ _).trans
      ((abs_min_sub_min_le B X.2 Y.2).trans (abs_snd_le_norm (X - Y))))

private lemma isCaratheodoryLipschitzOn_comp_bounded
    {T betaS betaR alphaBar Lambda gammaBar qBar a K B M_lip : ℝ}
    {h1 h2 : ℝ → ℝ} {φ : ℝ × ℝ → ℝ × ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M_lip)
    (hh1 : h1 ∈ admissibleControls T) (hh2 : h2 ∈ admissibleControls T)
    (hφ0 : φ 0 = 0)
    (hφ_bnd : ∀ P, φ P ∈ Metric.closedBall (0 : ℝ × ℝ) B)
    (hφ_lip : ∀ P Q, ‖φ P - φ Q‖ ≤ M_lip * ‖P - Q‖) :
    ∃ L ≥ 0, ODE.IsCaratheodoryLipschitzOn
      (fun t P ↦ amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 t (φ P))
      0 T (fun _ ↦ L) := by
  let f₀ := amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K 0 0
  let g₁ : ℝ × ℝ → ℝ × ℝ := fun P ↦ (qBar * Lambda * P.1, -(qBar * Lambda * P.1))
  let g₂ : ℝ × ℝ → ℝ × ℝ := fun P ↦ (a * P.2 * P.1, -(a * P.2 * P.1))
  have hg₁_cd : ContDiff ℝ ⊤ g₁ :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_fst).neg
  have hg₂_cd : ContDiff ℝ ⊤ g₂ :=
    ((contDiff_const.mul contDiff_snd).mul contDiff_fst).prodMk
      ((contDiff_const.mul contDiff_snd).mul contDiff_fst).neg
  have hg₁_ll : LocallyLipschitz g₁ :=
    fun P ↦ ((hg₁_cd.contDiffAt (x := P)).of_le (by simp)).exists_lipschitzOnWith
  have hg₂_ll : LocallyLipschitz g₂ :=
    fun P ↦ ((hg₂_cd.contDiffAt (x := P)).of_le (by simp)).exists_lipschitzOnWith
  obtain ⟨L₀, hL₀⟩ := (locallyLipschitz_amrDimField betaS betaR alphaBar Lambda gammaBar qBar a K
    0 0).locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 B)
  obtain ⟨L₁, hL₁⟩ := hg₁_ll.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 B)
  obtain ⟨L₂, hL₂⟩ := hg₂_ll.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 B)
  let Lsum : ℝ := (L₀ : ℝ) + L₁ + L₂
  have hLsum : 0 ≤ Lsum := by positivity
  refine ⟨Lsum * M_lip, mul_nonneg hLsum hM, hT,
    integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ mul_nonneg hLsum hM, fun P ↦ ?_, ?_, ?_⟩
  · have hm1 : AEMeasurable (fun t ↦ (1 - h1 t) * qBar * Lambda * (φ P).1)
        (volume.restrict (Icc 0 T)) :=
      (((aemeasurable_const.sub hh1.1).mul_const qBar).mul_const Lambda).mul_const (φ P).1
    have hm2 : AEMeasurable (fun t ↦ (1 - h2 t) * a * (φ P).2 * (φ P).1)
        (volume.restrict (Icc 0 T)) :=
      (((aemeasurable_const.sub hh2.1).mul_const a).mul_const (φ P).2).mul_const (φ P).1
    exact (AEMeasurable.prodMk
      ((aemeasurable_const.sub hm1).sub hm2)
      (((aemeasurable_const.add hm1).add hm2).sub aemeasurable_const)).aestronglyMeasurable
  · have hzero : (fun t ↦
        amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 t (φ 0)) =
        fun _ ↦ (0 : ℝ × ℝ) := by ext t <;> simp [amrDimControlField, hφ0]
    rw [hzero]; exact integrableOn_zero
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht P Q
    have hh1t := hh1.2 t ht
    have hh2t := hh2.2 t ht
    have hdecomp : amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 t (φ P) -
        amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 t (φ Q) =
        (f₀ (φ P) - f₀ (φ Q)) + h1 t • (g₁ (φ P) - g₁ (φ Q)) +
          h2 t • (g₂ (φ P) - g₂ (φ Q)) := by
      rw [amrDimControlField_apply, amrDimControlField_apply,
        amrDimField_controlAffine _ _ _ _ _ _ _ _ (h1 t) (h2 t) (φ P),
        amrDimField_controlAffine _ _ _ _ _ _ _ _ (h1 t) (h2 t) (φ Q)]
      ext <;> simp [f₀, g₁, g₂] <;> ring
    have hd0 : ‖f₀ (φ P) - f₀ (φ Q)‖ ≤ (L₀ : ℝ) * ‖φ P - φ Q‖ := by
      simpa only [dist_eq_norm] using hL₀.dist_le_mul _ (hφ_bnd P) _ (hφ_bnd Q)
    have hd1 : ‖g₁ (φ P) - g₁ (φ Q)‖ ≤ (L₁ : ℝ) * ‖φ P - φ Q‖ := by
      simpa only [dist_eq_norm] using hL₁.dist_le_mul _ (hφ_bnd P) _ (hφ_bnd Q)
    have hd2 : ‖g₂ (φ P) - g₂ (φ Q)‖ ≤ (L₂ : ℝ) * ‖φ P - φ Q‖ := by
      simpa only [dist_eq_norm] using hL₂.dist_le_mul _ (hφ_bnd P) _ (hφ_bnd Q)
    calc ‖amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 t (φ P) -
            amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 t (φ Q)‖
        ≤ ‖f₀ (φ P) - f₀ (φ Q) + h1 t • (g₁ (φ P) - g₁ (φ Q))‖ +
            ‖h2 t • (g₂ (φ P) - g₂ (φ Q))‖ := by rw [hdecomp]; exact norm_add_le _ _
      _ ≤ ‖f₀ (φ P) - f₀ (φ Q)‖ + ‖h1 t • (g₁ (φ P) - g₁ (φ Q))‖ +
            ‖h2 t • (g₂ (φ P) - g₂ (φ Q))‖ := by gcongr; exact norm_add_le _ _
      _ = ‖f₀ (φ P) - f₀ (φ Q)‖ + h1 t * ‖g₁ (φ P) - g₁ (φ Q)‖ +
            h2 t * ‖g₂ (φ P) - g₂ (φ Q)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hh1t.1, Real.norm_of_nonneg hh2t.1]
      _ ≤ (L₀ : ℝ) * ‖φ P - φ Q‖ + 1 * ((L₁ : ℝ) * ‖φ P - φ Q‖) +
            1 * ((L₂ : ℝ) * ‖φ P - φ Q‖) :=
          add_le_add (add_le_add hd0 (mul_le_mul hh1t.2 hd1 (norm_nonneg _) zero_le_one))
            (mul_le_mul hh2t.2 hd2 (norm_nonneg _) zero_le_one)
      _ = Lsum * ‖φ P - φ Q‖ := by dsimp only [Lsum]; ring
      _ ≤ Lsum * (M_lip * ‖P - Q‖) := mul_le_mul_of_nonneg_left (hφ_lip P Q) hLsum
      _ = (Lsum * M_lip) * ‖P - Q‖ := by ring

/-- Carathéodory well-posedness and `dimSimplex K` invariance on $[0, T]$ for the controlled
dimensional AMR model: for $T \ge 0$, $\bar{\alpha} \ge 0$, $\Lambda \ge 0$, $\bar{\gamma} \ge 0$,
$\bar{q} \ge 0$, $K > 0$, initial state $X_0 \in \Delta_K$, and admissible controls
$h_1, h_2 \in \mathcal{U}$, there exists a unique continuous (and absolutely continuous) state
trajectory $X : \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ on $[0, T]$ satisfying the integral
and almost-everywhere differential equations of `amrDimControlField`, and $X(t) \in \Delta_K$ for
every $t \in [0, T]$. -/
theorem existsUnique_caratheodory_dimSimplex
    {T betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ}
    {X₀ : ℝ × ℝ} {h1 h2 : ℝ → ℝ}
    (hT : 0 ≤ T) (halpha : 0 ≤ alphaBar) (hLambda : 0 ≤ Lambda) (hgamma : 0 ≤ gammaBar)
    (hq : 0 ≤ qBar) (hK : 0 < K) (hX₀ : X₀ ∈ dimSimplex K)
    (hh1 : h1 ∈ admissibleControls T) (hh2 : h2 ∈ admissibleControls T) :
    ∃ X : ℝ → ℝ × ℝ,
      AbsolutelyContinuousOnInterval X 0 T ∧ X 0 = X₀ ∧
      (∀ t ∈ Icc 0 T,
        X t = X₀ + ∫ s in (0 : ℝ)..t,
          amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 s (X s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt X
          (amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 t (X t)) t) ∧
      (∀ t ∈ Icc 0 T, X t ∈ dimSimplex K) ∧
      ∀ Y : ℝ → ℝ × ℝ, ContinuousOn Y (Icc 0 T) →
        (∀ t ∈ Icc 0 T,
          Y t = X₀ + ∫ s in (0 : ℝ)..t,
            amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 s (Y s)) →
        EqOn Y X (Icc 0 T) := by
  have hret_bnd : ∀ P, simplexRetract K P ∈ Metric.closedBall (0 : ℝ × ℝ) K := fun P ↦ by
    have hm := simplexRetract_mem hK P
    rw [Metric.mem_closedBall, dist_zero_right]
    exact max_le (abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2.1, hm.2.2]⟩)
      (abs_le.mpr ⟨by linarith [hm.2.1], by linarith [hm.1, hm.2.2]⟩)
  obtain ⟨L, _, hf_ret⟩ := isCaratheodoryLipschitzOn_comp_bounded (betaS := betaS)
    (betaR := betaR) (alphaBar := alphaBar) (Lambda := Lambda) (gammaBar := gammaBar)
    (qBar := qBar) (a := a) (K := K) hT (by norm_num : (0 : ℝ) ≤ 3) hh1 hh2
    (simplexRetract_zero hK) hret_bnd (norm_simplexRetract_sub_le hK)
  set X := hf_ret.forwardSol X₀
  have hX_ac : AbsolutelyContinuousOnInterval X 0 T :=
    hf_ret.absolutelyContinuousOnInterval_forwardSol X₀
  have hX0 : X 0 = X₀ := hf_ret.forwardSol_initial X₀
  have hX_ae_ret : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt X
      (amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 t
        (simplexRetract K (X t))) t :=
    hf_ret.ae_hasDerivAt_forwardSol X₀
  have hX_mem : ∀ t ∈ Icc 0 T, X t ∈ dimSimplex K := by
    intro t ht
    let E : ℝ → ℝ := fun s ↦ simplexPenalty K (X s)
    have hX1_ac : AbsolutelyContinuousOnInterval (fun s ↦ (X s).1) 0 T :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).lipschitzWith.lipschitzOnWith
        |>.comp_absolutelyContinuousOnInterval (fun _ _ ↦ mem_univ _) hX_ac
    have hX2_ac : AbsolutelyContinuousOnInterval (fun s ↦ (X s).2) 0 T :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).lipschitzWith.lipschitzOnWith
        |>.comp_absolutelyContinuousOnInterval (fun _ _ ↦ mem_univ _) hX_ac
    have hsum_ac : AbsolutelyContinuousOnInterval (fun s ↦ (X s).1 + (X s).2 - K) 0 T :=
      (hX1_ac.add hX2_ac).sub
        (LipschitzWith.const K).lipschitzOnWith.absolutelyContinuousOnInterval
    have hE_ac : AbsolutelyContinuousOnInterval E 0 T :=
      ((locallyLipschitzOn_negPartSq.comp_absolutelyContinuousOnInterval (fun _ _ ↦ mem_univ _)
          hX1_ac).add
        (locallyLipschitzOn_negPartSq.comp_absolutelyContinuousOnInterval (fun _ _ ↦ mem_univ _)
          hX2_ac)).add
        (locallyLipschitzOn_posPartSq.comp_absolutelyContinuousOnInterval (fun _ _ ↦ mem_univ _)
          hsum_ac)
    have hE_ac_t : AbsolutelyContinuousOnInterval E 0 t :=
      hE_ac.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
    have hd_nonpos : ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv E s ≤ 0 := by
      have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hX_ae_ret,
        ae_restrict_mem measurableSet_Icc] with s hs_deriv hst
      have hsT : s ∈ Icc 0 T := hsub hst
      have hdE := hasDerivAt_simplexPenalty_comp (K := K) hs_deriv
      rw [hdE.deriv]
      exact simplexPenaltyDeriv_amrDimField_retract_nonpos halpha hLambda hgamma hq hK
        (hh1.2 s hsT).2 (X s)
    have hint_le : E t - E 0 ≤ 0 := by
      calc E t - E 0 = ∫ u in (0 : ℝ)..t, deriv E u := hE_ac_t.integral_deriv_eq_sub.symm
        _ ≤ ∫ _ in (0 : ℝ)..t, (0 : ℝ) := intervalIntegral.integral_mono_ae_restrict ht.1
            hE_ac_t.intervalIntegrable_deriv intervalIntegrable_const hd_nonpos
        _ = 0 := intervalIntegral.integral_zero
    have hE0 : E 0 = 0 := by
      change simplexPenalty K (X 0) = 0
      rw [hX0, simplexPenalty_eq_zero_iff]; exact hX₀
    exact simplexPenalty_eq_zero_iff.mp (le_antisymm (by linarith) (simplexPenalty_nonneg K (X t)))
  have hX_int : ∀ t ∈ Icc 0 T,
      X t = X₀ + ∫ s in (0 : ℝ)..t,
        amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 s (X s) := by
    intro t ht
    have hft := hf_ret.forwardSol_eq_add_intervalIntegral X₀ t ht
    change X t = X₀ + ∫ s in (0 : ℝ)..t,
      amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 s
        (simplexRetract K (X s)) at hft
    rw [hft]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [simplexRetract_of_mem hK (hX_mem s ⟨hs.1, hs.2.trans ht.2⟩)]
  have hX_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt X
        (amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 t (X t)) t := by
    filter_upwards [hX_ae_ret, ae_restrict_mem measurableSet_Icc] with t ht_d ht
    rwa [simplexRetract_of_mem hK (hX_mem t ht)] at ht_d
  refine ⟨X, hX_ac, hX0, hX_int, hX_ae, hX_mem, fun Y hY_cont hY_int ↦ ?_⟩
  obtain ⟨MY, hMY⟩ := isCompact_Icc.exists_bound_of_continuousOn hY_cont
  let B : ℝ := max (max MY 0) K
  have hB : 0 ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨L_box, _, hf_box⟩ := isCaratheodoryLipschitzOn_comp_bounded (betaS := betaS)
    (betaR := betaR) (alphaBar := alphaBar) (Lambda := Lambda) (gammaBar := gammaBar)
    (qBar := qBar) (a := a) (K := K) hT zero_le_one hh1 hh2 (boxClamp_zero hB)
    (boxClamp_mem_closedBall hB) (norm_boxClamp_sub_le B)
  have hY_clamp : ∀ s ∈ Icc 0 T, boxClamp B (Y s) = Y s := fun s hs ↦ by
    have hnorm : ‖Y s‖ ≤ B :=
      (hMY s hs).trans ((le_max_left MY 0).trans (le_max_left _ K))
    exact boxClamp_of_abs_le ((abs_fst_le_norm _).trans hnorm) ((abs_snd_le_norm _).trans hnorm)
  have hX_clamp : ∀ s ∈ Icc 0 T, boxClamp B (X s) = X s := fun s hs ↦ by
    have hm := hX_mem s hs
    have hKB : K ≤ B := le_max_right _ _
    exact boxClamp_of_abs_le (abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2.1, hm.2.2]⟩)
      (abs_le.mpr ⟨by linarith [hm.2.1], by linarith [hm.1, hm.2.2]⟩)
  have hY_eq := hf_box.eqOn_forwardSol_of_eq_add_intervalIntegral hY_cont fun t ht ↦ by
    rw [hY_int t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [hY_clamp s ⟨hs.1, hs.2.trans ht.2⟩]
  have hX_cont : ContinuousOn X (Icc 0 T) := hf_ret.continuousOn_forwardSol X₀
  have hX_eq := hf_box.eqOn_forwardSol_of_eq_add_intervalIntegral hX_cont fun t ht ↦ by
    rw [hX_int t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [hX_clamp s ⟨hs.1, hs.2.trans ht.2⟩]
  exact fun t ht ↦ (hY_eq ht).trans (hX_eq ht).symm

/-- Every continuous Carathéodory integral solution of `amrDimControlField` on $[0, T]$ starting in
`dimSimplex K` (under $\bar{\alpha}, \Lambda, \bar{\gamma}, \bar{q} \ge 0$, $K > 0$, and admissible
controls $h_1, h_2 \in \mathcal{U}$) remains in `dimSimplex K` for all $t \in [0, T]$ and is
absolutely continuous on $[0, T]$. -/
theorem mem_dimSimplex_of_caratheodory_integral
    {T betaS betaR alphaBar Lambda gammaBar qBar a K : ℝ}
    {X₀ : ℝ × ℝ} {h1 h2 : ℝ → ℝ} {Y : ℝ → ℝ × ℝ}
    (hT : 0 ≤ T) (halpha : 0 ≤ alphaBar) (hLambda : 0 ≤ Lambda) (hgamma : 0 ≤ gammaBar)
    (hq : 0 ≤ qBar) (hK : 0 < K) (hX₀ : X₀ ∈ dimSimplex K)
    (hh1 : h1 ∈ admissibleControls T) (hh2 : h2 ∈ admissibleControls T)
    (hY_cont : ContinuousOn Y (Icc 0 T))
    (hY_int : ∀ t ∈ Icc 0 T,
      Y t = X₀ + ∫ s in (0 : ℝ)..t,
        amrDimControlField betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 s (Y s)) :
    AbsolutelyContinuousOnInterval Y 0 T ∧ ∀ t ∈ Icc 0 T, Y t ∈ dimSimplex K := by
  obtain ⟨X, hX_ac, _, _, _, hX_mem, huniq⟩ := existsUnique_caratheodory_dimSimplex hT halpha
    hLambda hgamma hq hK hX₀ hh1 hh2
  have heq := huniq Y hY_cont hY_int
  refine ⟨hX_ac.congr fun t ht ↦ (heq (uIcc_of_le hT ▸ ht)).symm,
    fun t ht ↦ heq ht ▸ hX_mem t ht⟩

end CaratheodoryWellPosedness

end Papers.arxiv_2302_02280
