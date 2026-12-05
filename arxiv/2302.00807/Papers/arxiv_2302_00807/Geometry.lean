module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Khemraj Shukla, Vivek Oommen, Ahmad Peyvan, Michael Penwarden, Luis Bravo, Anindya Ghoshal,
Robert M. Kirby, and George Em Karniadakis, "Deep neural operators can serve as accurate surrogates
for shape optimization: A case study for airfoils", arXiv:2302.00807 (v1),
https://arxiv.org/abs/2302.00807v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2302_00807.Defs
public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.Approximation.BSplineCurve
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# NACA 4-Digit Airfoil Geometry, Cosine Spacing, NURBS Parameterization, and CFD Domains

Formalization of the geometric parameterization, surface sampling, design space, train–test split,
planar cubic NURBS representation, and nested computational domains from Shukla, Oommen, Peyvan,
Penwarden, Bravo, Ghoshal, Kirby, and Karniadakis, *Deep neural operators can serve as accurate
surrogates for shape optimization: A case study for airfoils* (`arXiv:2302.00807v1`, Sections
2.1.1–2.1.2, Section 3.2, and Appendix A), built over the shared definitions in
`Papers.arxiv_2302_00807.Defs`:

1. **NACA 4-digit airfoil equations**: standard half-thickness distribution `nacaThickness` (with
   nonnegativity, strict interior positivity, chordwise upper bound, and derivative
   `hasDerivAt_nacaThickness`), repaired $C^1$ mean camber line `nacaCamber` and camber slope
   `nacaCamberSlope` (including differentiability across the junction $x = p$ where both one-sided
   derivatives vanish, and trailing-edge vanishing `nacaCamber_one_of_admissible`), camber angle
   `nacaCamberAngle`, upper and lower surface maps `nacaUpper` and `nacaLower` in
   `EuclideanSpace ℝ (Fin 2)`, exact normal thickness separation
   `‖nacaUpper A x - nacaLower A x‖ = 2 * |nacaThickness A.thickness x|` (and trailing-edge
   separation `norm_nacaUpper_one_sub_nacaLower_one`), and admissibility proofs for the benchmark
   airfoils (`naca0020Spec`, `naca4402Spec`, `naca7315Spec`, `optimalAirfoilSpec`).
2. **Cosine spacing and 200-point surface cloud**: $100$-point cosine-spaced chordwise grid
   `cosineSpacing` (endpoints, strict monotonicity, chordwise symmetry, and both leading- and
   trailing-edge clustering `cosineSpacing_one_lt` and `cosineSpacing_trailing_cluster`) and
   $200$-point combined surface cloud `nacaPointCloud`.
3. **Design space, 40/10 train–test split, and 30-control-point planar NURBS**: feasible design box
   `designParamBox = [0.2, 0.5] × [0, 0.09]`, $50$-sample `TrainTestSplit` with combined lookup
   `TrainTestSplit.combined` and explicit witness `sampleTrainTestSplit`, and $30$-control-point
   planar cubic NURBS curve `nurbsAirfoilCurve` built over
   `PaperLib.NumericalAnalysis.Approximation.BSpline` and `BSplineCurve`, with convex-hull
   containment, endpoint interpolation, unit-weight reduction to `BSpline.clampedUniformCurve`,
   and a concrete witness around `optimalAirfoilSpec`.
4. **Nested computational domains $\Omega_W \subset \Omega_T \subset \Omega_S$**: full CFD
   simulation domain `fullFlowDomain = [-3, 11] × [-3, 3]`, DeepONet training subdomain
   `trainingSubdomain = [-1, 6] × [-1, 1]`, wake-refinement subdomain
   `wakeRefinementDomain = [-0.2, 1.4] × [-0.4, 0.4]`, strict inclusions, compactness, convexity,
   nonemptiness, containment of all design-box NACA airfoil surfaces in `wakeRefinementDomain`, and
   containment and downstream placement of `sampleWakeHistoryProbes` in `fullFlowDomain`.

## Main declarations

* `nacaAdmissible_def`, `nacaAdmissible_iff`, `inDesignBox_def`, `inDesignBox_iff`,
  `nacaAdmissible_of_inDesignBox`
* `nacaThickness`, `nacaThickness_zero`, `nacaThickness_one`, `nacaThickness_nonneg`,
  `nacaThickness_pos`, `nacaThickness_le`, `hasDerivAt_nacaThickness`
* `nacaCamber`, `nacaCamberSlope`, `nacaCamberAngle`, `nacaCamber_one_of_admissible`,
  `hasDerivAt_nacaCamber`, `continuous_nacaCamber`, `continuous_nacaCamberSlope`
* `nacaUpper`, `nacaLower`, `nacaUpper_zero`, `nacaLower_zero`, `nacaUpper_symmetric`,
  `nacaLower_symmetric`, `norm_nacaUpper_sub_nacaLower`, `norm_nacaUpper_one_sub_nacaLower_one`
* `cosineSpacing`, `cosineSpacing_zero`, `cosineSpacing_last`, `cosineSpacing_mem_Icc`,
  `strictMono_cosineSpacing`, `cosineSpacing_symm`, `cosineSpacing_one_lt`,
  `cosineSpacing_trailing_cluster`, `nacaUpperCloud`, `nacaLowerCloud`, `nacaPointCloud`
* `designParamBox_def`, `mem_designParamBox_iff`, `convex_designParamBox`,
  `isCompact_designParamBox`, `nonempty_designParamBox`, `TrainTestSplit.combined`,
  `sampleTrainTestSplit`, `sampleTrainTestSplit_combined_injective`
* `nurbsAirfoilCurve`, `nurbsAirfoilCurve_mem_convexHull`, `nurbsAirfoilCurve_zero`,
  `nurbsAirfoilCurve_one`, `nurbsAirfoilCurve_unitWeights_eq_clampedUniformCurve`,
  `optimalAirfoilCtrl`, `optimalAirfoilWeights`, `nurbsAirfoilCurve_optimal_mem_convexHull`,
  `nurbsAirfoilCurve_optimal_zero`, `nurbsAirfoilCurve_optimal_one`
* `fullFlowDomain_def`, `mem_fullFlowDomain_iff`, `trainingSubdomain_def`,
  `mem_trainingSubdomain_iff`, `wakeRefinementDomain_def`, `mem_wakeRefinementDomain_iff`,
  `wakeRefinementDomain_ssubset_trainingSubdomain`, `trainingSubdomain_ssubset_fullFlowDomain`,
  `nacaUpper_mem_wakeRefinementDomain`, `nacaLower_mem_wakeRefinementDomain`,
  `nacaPointCloud_mem_wakeRefinementDomain`, `nurbsAirfoilCurve_optimal_mem_wakeRefinementDomain`,
  `sampleWakeHistoryProbes_mem_fullFlowDomain`, `sampleWakeHistoryProbes_downstream`,
  `validWakeProbes_sampleWakeHistoryProbes`

## Source correspondence

* `methodology.tex` (Section 2.1.1, lines 16–33):
  - Eq. `\eqref{eq:y_t}`: `nacaA0`–`nacaA4` (from `Defs.lean`), `nacaThickness`,
    `hasDerivAt_nacaThickness`.
  - Unnumbered camber equation (lines 22–25): `nacaCamber` (with continuous/smooth junction at
    $x = p$).
  - Eq. `\eqref{eq:xy_l}` (lines 26–28): `nacaCamberSlope`, `nacaCamberAngle`, `nacaUpper`,
    `nacaLower`.
  - Lines 30–33 & Fig. `fig:dataset`: `cosineSpacing`, `nacaUpperCloud`, `nacaLowerCloud`,
    `nacaPointCloud`, `designParamBox`, `InDesignBox`, `TrainTestSplit`, `nurbsAirfoilCurve`.
* `methodology.tex` (Section 2.1.2 & 2.1.3, lines 48–56, 101 & Fig.
  `fig:mesh`): `fullFlowDomain` ($\Omega_S$), `trainingSubdomain` ($\Omega_T$),
  `wakeRefinementDomain` ($\Omega_W$).
* `results.tex` (lines 32, 54–62, 98, 129 & Table `tb:geo_optim`)
  and `appendix.tex` (lines 4, 34, 43, 102,
  Fig. `fig:historypoints`): `naca0020Spec`, `naca4402Spec`, `naca7315Spec`, `optimalAirfoilSpec`,
  `ValidWakeProbes`, `sampleWakeHistoryProbes`.

## Formalization Notes

* In `methodology.tex` (line 20, Eq. `\eqref{eq:y_t}`), the quartic
  thickness term is printed as $a_x x^4$ rather than $a_4 x^4$ (with $a_4 = -0.1015$ listed on line
  30); `nacaThickness` uses $a_4 x^4$.
* In `methodology.tex` (lines 22–25), the piecewise definition of
  $y_c$ specifies $x < p$ and $x > p$ without explicitly writing $x = p$; since both branches
  evaluate to $m$ with derivative $0$ at $x = p$ when $0 < p < 1$, `nacaCamber` includes $x \le p$
  and is $C^1$ across $x = p$.
-/

@[expose] public section

namespace Papers.arxiv_2302_00807

/-! ### 1. NACA 4-Digit Airfoil Equations -/

/-- Definitional characterization of `NacaAdmissible`. -/
theorem nacaAdmissible_def (A : NacaAirfoilSpec) :
    NacaAdmissible A ↔
      0 < A.thickness ∧ 0 ≤ A.maxCamber ∧ (A.maxCamber = 0 ∨ (0 < A.camberPos ∧ A.camberPos < 1)) :=
  Iff.rfl

/-- Simp normal form for `NacaAdmissible`. -/
@[simp, grind =]
theorem nacaAdmissible_iff (A : NacaAirfoilSpec) :
    NacaAdmissible A ↔
      0 < A.thickness ∧ 0 ≤ A.maxCamber ∧ (A.maxCamber = 0 ∨ (0 < A.camberPos ∧ A.camberPos < 1)) :=
  Iff.rfl

/-- Definitional characterization of `InDesignBox`. -/
theorem inDesignBox_def (A : NacaAirfoilSpec) :
    InDesignBox A ↔
      A.thickness = 0.15 ∧ 0.2 ≤ A.camberPos ∧ A.camberPos ≤ 0.5 ∧
        0 ≤ A.maxCamber ∧ A.maxCamber ≤ 0.09 :=
  Iff.rfl

/-- Simp normal form for `InDesignBox`. -/
@[simp, grind =]
theorem inDesignBox_iff (A : NacaAirfoilSpec) :
    InDesignBox A ↔
      A.thickness = 0.15 ∧ 0.2 ≤ A.camberPos ∧ A.camberPos ≤ 0.5 ∧
        0 ≤ A.maxCamber ∧ A.maxCamber ≤ 0.09 :=
  Iff.rfl

/-- Every airfoil specification in `InDesignBox` satisfies `NacaAdmissible`. -/
theorem nacaAdmissible_of_inDesignBox {A : NacaAirfoilSpec} (hA : InDesignBox A) :
    NacaAdmissible A := by
  rcases hA with ⟨ht, hp0, hp1, hm0, _⟩
  exact ⟨by linarith, hm0, Or.inr ⟨by linarith, by linarith⟩⟩

private lemma nacaA0_def : nacaA0 = 0.2969 := rfl
private lemma nacaA1_def : nacaA1 = -0.1260 := rfl
private lemma nacaA2_def : nacaA2 = -0.3516 := rfl
private lemma nacaA3_def : nacaA3 = 0.2843 := rfl
private lemma nacaA4_def : nacaA4 = -0.1015 := rfl
private lemma naca0020Spec_def : naca0020Spec = ⟨0.20, 0, 0⟩ := rfl
private lemma naca4402Spec_def : naca4402Spec = ⟨0.02, 0.4, 0.04⟩ := rfl
private lemma naca7315Spec_def : naca7315Spec = ⟨0.15, 0.3, 0.07⟩ := rfl
private lemma optimalAirfoilSpec_def : optimalAirfoilSpec = ⟨0.15, 0.2, 0.067⟩ := rfl

/-- Admissibility of `naca0020Spec`. -/
theorem nacaAdmissible_naca0020 : NacaAdmissible naca0020Spec := by
  rw [nacaAdmissible_def, naca0020Spec_def]
  norm_num

/-- Admissibility of `naca4402Spec`. -/
theorem nacaAdmissible_naca4402 : NacaAdmissible naca4402Spec := by
  rw [nacaAdmissible_def, naca4402Spec_def]
  norm_num

/-- Admissibility of `naca7315Spec`. -/
theorem nacaAdmissible_naca7315 : NacaAdmissible naca7315Spec := by
  rw [nacaAdmissible_def, naca7315Spec_def]
  norm_num

/-- Admissibility of `optimalAirfoilSpec`. -/
theorem nacaAdmissible_optimalAirfoil : NacaAdmissible optimalAirfoilSpec := by
  rw [nacaAdmissible_def, optimalAirfoilSpec_def]
  norm_num

/-- Membership of `naca7315Spec` in `InDesignBox`. -/
theorem inDesignBox_naca7315 : InDesignBox naca7315Spec := by
  rw [inDesignBox_def, naca7315Spec_def]
  norm_num

/-- Membership of `optimalAirfoilSpec` in `InDesignBox`. -/
theorem inDesignBox_optimalAirfoil : InDesignBox optimalAirfoilSpec := by
  rw [inDesignBox_def, optimalAirfoilSpec_def]
  norm_num

/-- Half-thickness distribution $y_t(x)$ of a NACA 4-digit airfoil with maximum thickness $t$ at
chordwise coordinate $x \in [0, 1]$. -/
noncomputable def nacaThickness (t x : ℝ) : ℝ :=
  (t / 0.2) * (nacaA0 * Real.sqrt x + nacaA1 * x + nacaA2 * x ^ 2 +
    nacaA3 * x ^ 3 + nacaA4 * x ^ 4)

/-- Definitional formula for `nacaThickness`. -/
theorem nacaThickness_def (t x : ℝ) :
    nacaThickness t x =
      (t / 0.2) * (nacaA0 * Real.sqrt x + nacaA1 * x + nacaA2 * x ^ 2 +
        nacaA3 * x ^ 3 + nacaA4 * x ^ 4) := rfl

/-- Pointwise evaluation of `nacaThickness`. -/
@[simp, grind =]
theorem nacaThickness_apply (t x : ℝ) :
    nacaThickness t x =
      (t / 0.2) * (nacaA0 * Real.sqrt x + nacaA1 * x + nacaA2 * x ^ 2 +
        nacaA3 * x ^ 3 + nacaA4 * x ^ 4) := rfl

/-- Leading-edge half-thickness vanishes: `nacaThickness t 0 = 0`. -/
theorem nacaThickness_zero (t : ℝ) : nacaThickness t 0 = 0 := by
  simp

/-- Trailing-edge half-thickness at unit chord equals `(21 / 2000 : ℝ) * t`. -/
theorem nacaThickness_one (t : ℝ) : nacaThickness t 1 = (21 / 2000 : ℝ) * t := by
  rw [nacaThickness_def, nacaA0_def, nacaA1_def, nacaA2_def, nacaA3_def, nacaA4_def]
  norm_num
  ring

private lemma thicknessReducedPoly_decomp (s : ℝ) :
    nacaA0 + nacaA1 * s + nacaA2 * s ^ 3 + nacaA3 * s ^ 5 + nacaA4 * s ^ 7 =
      (2969 * (1 - s) ^ 7 + 19523 * s * (1 - s) ^ 6 + 54789 * s ^ 2 * (1 - s) ^ 5 +
        81499 * s ^ 3 * (1 - s) ^ 4 + 64651 * s ^ 4 * (1 - s) ^ 3 +
        25196 * s ^ 5 * (1 - s) ^ 2 + 4845 * s ^ 6 * (1 - s) + 21 * s ^ 7) / 10000 := by
  rw [nacaA0_def, nacaA1_def, nacaA2_def, nacaA3_def, nacaA4_def]
  norm_num
  ring

private lemma thicknessReducedPoly_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < nacaA0 + nacaA1 * s + nacaA2 * s ^ 3 + nacaA3 * s ^ 5 + nacaA4 * s ^ 7 := by
  rw [thicknessReducedPoly_decomp]
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hmid : 0 ≤ 19523 * s * (1 - s) ^ 6 + 54789 * s ^ 2 * (1 - s) ^ 5 +
      81499 * s ^ 3 * (1 - s) ^ 4 + 64651 * s ^ 4 * (1 - s) ^ 3 +
      25196 * s ^ 5 * (1 - s) ^ 2 + 4845 * s ^ 6 * (1 - s) := by positivity
  have hend : 0 < 2969 * (1 - s) ^ 7 + 21 * s ^ 7 := by
    rcases lt_or_eq_of_le hs1 with hlt | rfl
    · have ha : 0 < 2969 * (1 - s) ^ 7 := by positivity
      have hb : 0 ≤ 21 * s ^ 7 := by positivity
      linarith
    · norm_num
  linarith

private lemma nacaThickness_eq_sqrt_mul {t x : ℝ} (hx0 : 0 ≤ x) :
    nacaThickness t x =
      (t / 0.2) * (Real.sqrt x * (nacaA0 + nacaA1 * Real.sqrt x + nacaA2 * Real.sqrt x ^ 3 +
        nacaA3 * Real.sqrt x ^ 5 + nacaA4 * Real.sqrt x ^ 7)) := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
  rw [nacaThickness_def]
  calc
    (t / 0.2) * (nacaA0 * Real.sqrt x + nacaA1 * x + nacaA2 * x ^ 2 +
        nacaA3 * x ^ 3 + nacaA4 * x ^ 4)
        = (t / 0.2) * (nacaA0 * Real.sqrt x + nacaA1 * Real.sqrt x ^ 2 +
            nacaA2 * (Real.sqrt x ^ 2) ^ 2 + nacaA3 * (Real.sqrt x ^ 2) ^ 3 +
            nacaA4 * (Real.sqrt x ^ 2) ^ 4) := by rw [hsq]
    _ = (t / 0.2) * (Real.sqrt x * (nacaA0 + nacaA1 * Real.sqrt x + nacaA2 * Real.sqrt x ^ 3 +
          nacaA3 * Real.sqrt x ^ 5 + nacaA4 * Real.sqrt x ^ 7)) := by ring

/-- Nonnegativity of `nacaThickness t x` for `0 ≤ t` and `x ∈ [0, 1]`. -/
theorem nacaThickness_nonneg {t x : ℝ} (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ nacaThickness t x := by
  rw [nacaThickness_eq_sqrt_mul hx0]
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hs1 : Real.sqrt x ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hx1⟩
  have hpos := thicknessReducedPoly_pos hs0 hs1
  positivity

/-- Strict positivity of `nacaThickness t x` for `0 < t` and `x ∈ (0, 1]`. -/
theorem nacaThickness_pos {t x : ℝ} (ht : 0 < t) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < nacaThickness t x := by
  rw [nacaThickness_eq_sqrt_mul hx0.le]
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs1 : Real.sqrt x ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hx1⟩
  have hpos := thicknessReducedPoly_pos hs_pos.le hs1
  positivity

/-- Upper bound `nacaThickness t x ≤ (3 / 5 : ℝ) * t` for `0 ≤ t` and `x ∈ [0, 1]`. -/
theorem nacaThickness_le {t x : ℝ} (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    nacaThickness t x ≤ (3 / 5 : ℝ) * t := by
  rw [nacaThickness_eq_sqrt_mul hx0]
  set s := Real.sqrt x
  have hs0 : 0 ≤ s := Real.sqrt_nonneg x
  have hs1 : s ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hx1⟩
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hdiff :
      3 / 25 - s * (nacaA0 + nacaA1 * s + nacaA2 * s ^ 3 + nacaA3 * s ^ 5 + nacaA4 * s ^ 7) =
        (1200 * (1 - s) ^ 8 + 6631 * s * (1 - s) ^ 7 + 14077 * s ^ 2 * (1 - s) ^ 6 +
          12411 * s ^ 3 * (1 - s) ^ 5 + 2501 * s ^ 4 * (1 - s) ^ 4 +
          2549 * s ^ 5 * (1 - s) ^ 3 + 8404 * s ^ 6 * (1 - s) ^ 2 +
          4755 * s ^ 7 * (1 - s) + 1179 * s ^ 8) / 10000 := by
    rw [nacaA0_def, nacaA1_def, nacaA2_def, nacaA3_def, nacaA4_def]
    norm_num
    ring
  have hpoly_le :
      s * (nacaA0 + nacaA1 * s + nacaA2 * s ^ 3 + nacaA3 * s ^ 5 + nacaA4 * s ^ 7) ≤ 3 / 25 := by
    have hnn : 0 ≤ 3 / 25 -
        s * (nacaA0 + nacaA1 * s + nacaA2 * s ^ 3 + nacaA3 * s ^ 5 + nacaA4 * s ^ 7) := by
      rw [hdiff]
      positivity
    linarith
  have ht5 : 0 ≤ t / 0.2 := by positivity
  calc
    (t / 0.2) * (s * (nacaA0 + nacaA1 * s + nacaA2 * s ^ 3 + nacaA3 * s ^ 5 + nacaA4 * s ^ 7))
        ≤ (t / 0.2) * (3 / 25) := mul_le_mul_of_nonneg_left hpoly_le ht5
    _ = (3 / 5 : ℝ) * t := by ring

/-- Chordwise derivative of the NACA 4-digit half-thickness distribution `nacaThickness t` for
`0 < x`. -/
theorem hasDerivAt_nacaThickness {t x : ℝ} (hx : 0 < x) :
    HasDerivAt (nacaThickness t)
      ((t / 0.2) * (nacaA0 / (2 * Real.sqrt x) + nacaA1 + 2 * nacaA2 * x +
        3 * nacaA3 * x ^ 2 + 4 * nacaA4 * x ^ 3)) x := by
  have hrpow : HasDerivAt (fun z : ℝ ↦ z ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
    refine (hrpow.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall Real.sqrt_eq_rpow)
    have hpow_neg : x ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt x)⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
    rw [hpow_neg]
    ring
  have h0 : HasDerivAt (fun z : ℝ ↦ nacaA0 * Real.sqrt z) (nacaA0 / (2 * Real.sqrt x)) x := by
    convert hsqrt.const_mul nacaA0 using 1
    ring
  have h1 : HasDerivAt (fun z : ℝ ↦ nacaA1 * z) nacaA1 x := by
    simpa using (hasDerivAt_id x).const_mul nacaA1
  have h2 : HasDerivAt (fun z : ℝ ↦ nacaA2 * z ^ 2) (2 * nacaA2 * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul nacaA2 using 1
    norm_num
    ring
  have h3 : HasDerivAt (fun z : ℝ ↦ nacaA3 * z ^ 3) (3 * nacaA3 * x ^ 2) x := by
    convert (hasDerivAt_pow 3 x).const_mul nacaA3 using 1
    norm_num
    ring
  have h4 : HasDerivAt (fun z : ℝ ↦ nacaA4 * z ^ 4) (4 * nacaA4 * x ^ 3) x := by
    convert (hasDerivAt_pow 4 x).const_mul nacaA4 using 1
    norm_num
    ring
  have hsum :
      HasDerivAt (fun z : ℝ ↦ nacaA0 * Real.sqrt z + nacaA1 * z + nacaA2 * z ^ 2 +
          nacaA3 * z ^ 3 + nacaA4 * z ^ 4)
        (nacaA0 / (2 * Real.sqrt x) + nacaA1 + 2 * nacaA2 * x +
          3 * nacaA3 * x ^ 2 + 4 * nacaA4 * x ^ 3) x :=
    (((h0.add h1).add h2).add h3).add h4
  have hmul := hsum.const_mul (t / 0.2)
  have hfun :
      (fun z : ℝ ↦ (t / 0.2) * (nacaA0 * Real.sqrt z + nacaA1 * z + nacaA2 * z ^ 2 +
        nacaA3 * z ^ 3 + nacaA4 * z ^ 4)) = nacaThickness t := rfl
  rwa [hfun] at hmul

/-- Mean camber line $y_c(x)$ of a NACA 4-digit airfoil with maximum camber $m$ at chordwise
position $p$, extended continuously across the junction $x = p$ and vanishing identically when
$m = 0$. -/
noncomputable def nacaCamber (m p x : ℝ) : ℝ :=
  if m = 0 then 0
  else if x ≤ p then (m / p ^ 2) * (2 * p * x - x ^ 2)
  else (m / (1 - p) ^ 2) * (1 - 2 * p + 2 * p * x - x ^ 2)

/-- Definitional formula for `nacaCamber`. -/
theorem nacaCamber_def (m p x : ℝ) :
    nacaCamber m p x =
      if m = 0 then 0
      else if x ≤ p then (m / p ^ 2) * (2 * p * x - x ^ 2)
      else (m / (1 - p) ^ 2) * (1 - 2 * p + 2 * p * x - x ^ 2) := rfl

/-- Vanishing of `nacaCamber` when maximum camber is zero. -/
@[simp]
theorem nacaCamber_zero_camber (p x : ℝ) : nacaCamber 0 p x = 0 := by
  simp [nacaCamber]

/-- Forward-segment evaluation of `nacaCamber` on `x ≤ p`. -/
theorem nacaCamber_of_le {m p x : ℝ} (hxp : x ≤ p) :
    nacaCamber m p x = (m / p ^ 2) * (2 * p * x - x ^ 2) := by
  rw [nacaCamber_def]
  split_ifs with hm
  · simp [hm]
  · rfl

/-- Aft-segment evaluation of `nacaCamber` on `p ≤ x` when `0 < p < 1`. -/
theorem nacaCamber_of_ge {m p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hpx : p ≤ x) :
    nacaCamber m p x = (m / (1 - p) ^ 2) * (1 - 2 * p + 2 * p * x - x ^ 2) := by
  rw [nacaCamber_def]
  split_ifs with hm hxp
  · simp [hm]
  · obtain rfl : p = x := le_antisymm hpx hxp
    have hpne : p ≠ 0 := hp0.ne'
    have h1pne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
    field_simp
    ring
  · rfl

/-- Leading-edge camber vanishes: `nacaCamber m p 0 = 0` for `0 < p`. -/
theorem nacaCamber_zero {m p : ℝ} (hp : 0 < p) : nacaCamber m p 0 = 0 := by
  rw [nacaCamber_of_le hp.le]
  ring

/-- Trailing-edge camber vanishes: `nacaCamber m p 1 = 0` for `p < 1`. -/
theorem nacaCamber_one {m p : ℝ} (hp : p < 1) : nacaCamber m p 1 = 0 := by
  rw [nacaCamber_def]
  split_ifs with hm h1p
  · rfl
  · exact absurd h1p (not_le_of_gt hp)
  · ring

/-- Trailing-edge camber vanishes for every admissible NACA 4-digit airfoil specification. -/
theorem nacaCamber_one_of_admissible {A : NacaAirfoilSpec} (hA : NacaAdmissible A) :
    nacaCamber A.maxCamber A.camberPos 1 = 0 := by
  rcases hA with ⟨_, _, hm | ⟨_, hp1⟩⟩
  · simp [hm]
  · exact nacaCamber_one hp1

/-- At `x = p`, the mean camber line attains its maximum camber `m` when `0 < p < 1`. -/
theorem nacaCamber_at_p {m p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : nacaCamber m p p = m := by
  rw [nacaCamber_of_ge hp0 hp1 le_rfl]
  have h1pne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  field_simp
  ring

/-- Nonnegativity of `nacaCamber m p x` for `0 ≤ m`, `0 < p < 1`, and `x ∈ [0, 1]`. -/
theorem nacaCamber_nonneg {m p x : ℝ} (hm : 0 ≤ m) (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ nacaCamber m p x := by
  rcases le_total x p with hxp | hpx
  · rw [nacaCamber_of_le hxp]
    have hquad : 0 ≤ 2 * p * x - x ^ 2 := by
      have hfac : 2 * p * x - x ^ 2 = x * (2 * p - x) := by ring
      rw [hfac]
      exact mul_nonneg hx0 (by linarith)
    positivity
  · rw [nacaCamber_of_ge hp0 hp1 hpx]
    have hquad : 0 ≤ 1 - 2 * p + 2 * p * x - x ^ 2 := by
      have hfac : 1 - 2 * p + 2 * p * x - x ^ 2 = (1 - x) * (1 - 2 * p + x) := by ring
      rw [hfac]
      exact mul_nonneg (sub_nonneg.mpr hx1) (by linarith)
    positivity

/-- Global upper bound `nacaCamber m p x ≤ m` for `0 ≤ m` and `0 < p < 1`. -/
theorem nacaCamber_le {m p x : ℝ} (hm : 0 ≤ m) (hp0 : 0 < p) (hp1 : p < 1) :
    nacaCamber m p x ≤ m := by
  rcases le_total x p with hxp | hpx
  · rw [nacaCamber_of_le hxp]
    have hpne : p ≠ 0 := hp0.ne'
    have hdiff : m - (m / p ^ 2) * (2 * p * x - x ^ 2) = m * (p - x) ^ 2 / p ^ 2 := by
      field_simp
      ring
    have hnn : 0 ≤ m - (m / p ^ 2) * (2 * p * x - x ^ 2) := by
      rw [hdiff]
      positivity
    linarith
  · rw [nacaCamber_of_ge hp0 hp1 hpx]
    have h1pne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
    have hdiff :
        m - (m / (1 - p) ^ 2) * (1 - 2 * p + 2 * p * x - x ^ 2) =
          m * (x - p) ^ 2 / (1 - p) ^ 2 := by
      field_simp
      ring
    have hnn : 0 ≤ m - (m / (1 - p) ^ 2) * (1 - 2 * p + 2 * p * x - x ^ 2) := by
      rw [hdiff]
      positivity
    linarith

/-- Chordwise camber slope $\frac{dy_c}{dx}$ of a NACA 4-digit airfoil with maximum camber $m$
at chordwise position $p$. -/
noncomputable def nacaCamberSlope (m p x : ℝ) : ℝ :=
  if m = 0 then 0
  else if x ≤ p then (2 * m / p ^ 2) * (p - x)
  else (2 * m / (1 - p) ^ 2) * (p - x)

/-- Definitional formula for `nacaCamberSlope`. -/
theorem nacaCamberSlope_def (m p x : ℝ) :
    nacaCamberSlope m p x =
      if m = 0 then 0
      else if x ≤ p then (2 * m / p ^ 2) * (p - x)
      else (2 * m / (1 - p) ^ 2) * (p - x) := rfl

/-- Vanishing of `nacaCamberSlope` when maximum camber is zero. -/
@[simp]
theorem nacaCamberSlope_zero_camber (p x : ℝ) : nacaCamberSlope 0 p x = 0 := by
  simp [nacaCamberSlope]

/-- Forward-segment evaluation of `nacaCamberSlope` on `x ≤ p`. -/
theorem nacaCamberSlope_of_le {m p x : ℝ} (hxp : x ≤ p) :
    nacaCamberSlope m p x = (2 * m / p ^ 2) * (p - x) := by
  rw [nacaCamberSlope_def]
  split_ifs with hm
  · simp [hm]
  · rfl

/-- Aft-segment evaluation of `nacaCamberSlope` on `p ≤ x`. -/
theorem nacaCamberSlope_of_ge {m p x : ℝ} (hpx : p ≤ x) :
    nacaCamberSlope m p x = (2 * m / (1 - p) ^ 2) * (p - x) := by
  rw [nacaCamberSlope_def]
  split_ifs with hm hxp
  · simp [hm]
  · obtain rfl : p = x := le_antisymm hpx hxp
    simp
  · rfl

/-- Camber slope vanishes at the maximum-camber location `x = p`. -/
@[simp]
theorem nacaCamberSlope_at_p (m p : ℝ) : nacaCamberSlope m p p = 0 := by
  rw [nacaCamberSlope_of_le le_rfl]
  simp

private lemma hasDerivAt_sq (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
  convert (hasDerivAt_id y).mul (hasDerivAt_id y) using 1
  · ext z
    dsimp
    ring
  · dsimp
    ring

private lemma hasDerivAt_camberLeft (m p y : ℝ) :
    HasDerivAt (fun z ↦ (m / p ^ 2) * (2 * p * z - z ^ 2)) ((2 * m / p ^ 2) * (p - y)) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ 2 * p * z - z ^ 2) (2 * p - 2 * y) y := by
    convert ((hasDerivAt_id y).const_mul (2 * p)).sub (hasDerivAt_sq y) using 1
    · ext z
      rfl
    · ring
  convert h1.const_mul (m / p ^ 2) using 1
  ring

private lemma hasDerivAt_camberRight (m p y : ℝ) :
    HasDerivAt (fun z ↦ (m / (1 - p) ^ 2) * (1 - 2 * p + 2 * p * z - z ^ 2))
      ((2 * m / (1 - p) ^ 2) * (p - y)) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ 1 - 2 * p + 2 * p * z - z ^ 2) (2 * p - 2 * y) y := by
    convert (((hasDerivAt_const y (1 - 2 * p)).add
      ((hasDerivAt_id y).const_mul (2 * p))).sub (hasDerivAt_sq y)) using 1
    · ext z
      rfl
    · ring
  convert h1.const_mul (m / (1 - p) ^ 2) using 1
  ring

/-- Global $C^1$ differentiability of the repaired NACA 4-digit mean camber line for all `x : ℝ`
whenever `0 < p < 1`, including across the junction `x = p` where both left and right derivatives
vanish. -/
theorem hasDerivAt_nacaCamber {m p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    HasDerivAt (nacaCamber m p) (nacaCamberSlope m p x) x := by
  rcases lt_trichotomy x p with hlt | rfl | hgt
  · rw [nacaCamberSlope_of_le hlt.le]
    refine (hasDerivAt_camberLeft m p x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy
    exact nacaCamber_of_le (le_of_lt hy)
  · rw [nacaCamberSlope_at_p]
    have hL : HasDerivWithinAt (nacaCamber m x) 0 (Set.Iic x) x := by
      have hd : HasDerivWithinAt (fun z ↦ (m / x ^ 2) * (2 * x * z - z ^ 2)) 0 (Set.Iic x) x := by
        simpa using (hasDerivAt_camberLeft m x x).hasDerivWithinAt
      exact hd.congr (fun y hy ↦ nacaCamber_of_le hy) (nacaCamber_of_le le_rfl)
    have hR : HasDerivWithinAt (nacaCamber m x) 0 (Set.Ici x) x := by
      have hd : HasDerivWithinAt
          (fun z ↦ (m / (1 - x) ^ 2) * (1 - 2 * x + 2 * x * z - z ^ 2)) 0 (Set.Ici x) x := by
        simpa using (hasDerivAt_camberRight m x x).hasDerivWithinAt
      exact hd.congr (fun y hy ↦ nacaCamber_of_ge hp0 hp1 hy) (nacaCamber_of_ge hp0 hp1 le_rfl)
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    exact hL.union hR
  · rw [nacaCamberSlope_of_ge hgt.le]
    refine (hasDerivAt_camberRight m p x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    exact nacaCamber_of_ge hp0 hp1 (le_of_lt hy)

/-- Global continuity of `nacaCamber m p` when `0 < p < 1`. -/
theorem continuous_nacaCamber {m p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Continuous (nacaCamber m p) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_nacaCamber hp0 hp1 x).continuousAt

/-- Global continuity of `nacaCamberSlope m p` for all `m, p : ℝ`. -/
theorem continuous_nacaCamberSlope (m p : ℝ) :
    Continuous (nacaCamberSlope m p) := by
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := p)]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · have hc : Continuous (fun x : ℝ ↦ (2 * m / p ^ 2) * (p - x)) := by fun_prop
    exact hc.continuousOn.congr fun x hx ↦ nacaCamberSlope_of_le hx
  · have hc : Continuous (fun x : ℝ ↦ (2 * m / (1 - p) ^ 2) * (p - x)) := by fun_prop
    exact hc.continuousOn.congr fun x hx ↦ nacaCamberSlope_of_ge hx

/-- Local camber-line inclination angle $\theta(x) = \arctan(dy_c/dx)$. -/
noncomputable def nacaCamberAngle (m p x : ℝ) : ℝ :=
  Real.arctan (nacaCamberSlope m p x)

/-- Definitional formula for `nacaCamberAngle`. -/
theorem nacaCamberAngle_def (m p x : ℝ) :
    nacaCamberAngle m p x = Real.arctan (nacaCamberSlope m p x) := rfl

/-- Pointwise evaluation of `nacaCamberAngle`. -/
@[simp, grind =]
theorem nacaCamberAngle_apply (m p x : ℝ) :
    nacaCamberAngle m p x = Real.arctan (nacaCamberSlope m p x) := rfl

/-- Upper airfoil surface point $(x_u, y_u)$ in $\mathbb{R}^2$ at chordwise coordinate $x$ for
NACA 4-digit specification $A = (t, p, m)$. -/
noncomputable def nacaUpper (A : NacaAirfoilSpec) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let yt := nacaThickness A.thickness x
  let yc := nacaCamber A.maxCamber A.camberPos x
  let θ := nacaCamberAngle A.maxCamber A.camberPos x
  !₂[x - yt * Real.sin θ, yc + yt * Real.cos θ]

/-- Definitional formula for `nacaUpper`. -/
theorem nacaUpper_def (A : NacaAirfoilSpec) (x : ℝ) :
    nacaUpper A x =
      !₂[x - nacaThickness A.thickness x * Real.sin (nacaCamberAngle A.maxCamber A.camberPos x),
         nacaCamber A.maxCamber A.camberPos x +
           nacaThickness A.thickness x * Real.cos (nacaCamberAngle A.maxCamber A.camberPos x)] :=
  rfl

/-- First coordinate ($x_u$) of `nacaUpper A x`. -/
@[simp, grind =]
theorem nacaUpper_apply_zero (A : NacaAirfoilSpec) (x : ℝ) :
    nacaUpper A x 0 =
      x - nacaThickness A.thickness x * Real.sin (nacaCamberAngle A.maxCamber A.camberPos x) :=
  rfl

/-- Second coordinate ($y_u$) of `nacaUpper A x`. -/
@[simp, grind =]
theorem nacaUpper_apply_one (A : NacaAirfoilSpec) (x : ℝ) :
    nacaUpper A x 1 =
      nacaCamber A.maxCamber A.camberPos x +
        nacaThickness A.thickness x * Real.cos (nacaCamberAngle A.maxCamber A.camberPos x) :=
  rfl

/-- Lower airfoil surface point $(x_l, y_l)$ in $\mathbb{R}^2$ at chordwise coordinate $x$ for
NACA 4-digit specification $A = (t, p, m)$. -/
noncomputable def nacaLower (A : NacaAirfoilSpec) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let yt := nacaThickness A.thickness x
  let yc := nacaCamber A.maxCamber A.camberPos x
  let θ := nacaCamberAngle A.maxCamber A.camberPos x
  !₂[x + yt * Real.sin θ, yc - yt * Real.cos θ]

/-- Definitional formula for `nacaLower`. -/
theorem nacaLower_def (A : NacaAirfoilSpec) (x : ℝ) :
    nacaLower A x =
      !₂[x + nacaThickness A.thickness x * Real.sin (nacaCamberAngle A.maxCamber A.camberPos x),
         nacaCamber A.maxCamber A.camberPos x -
           nacaThickness A.thickness x * Real.cos (nacaCamberAngle A.maxCamber A.camberPos x)] :=
  rfl

/-- First coordinate ($x_l$) of `nacaLower A x`. -/
@[simp, grind =]
theorem nacaLower_apply_zero (A : NacaAirfoilSpec) (x : ℝ) :
    nacaLower A x 0 =
      x + nacaThickness A.thickness x * Real.sin (nacaCamberAngle A.maxCamber A.camberPos x) :=
  rfl

/-- Second coordinate ($y_l$) of `nacaLower A x`. -/
@[simp, grind =]
theorem nacaLower_apply_one (A : NacaAirfoilSpec) (x : ℝ) :
    nacaLower A x 1 =
      nacaCamber A.maxCamber A.camberPos x -
        nacaThickness A.thickness x * Real.cos (nacaCamberAngle A.maxCamber A.camberPos x) :=
  rfl

private lemma camber_zero_of_zero_or_pos {m p : ℝ} (h : m = 0 ∨ 0 < p) :
    nacaCamber m p 0 = 0 := by
  rcases h with rfl | hp
  · exact nacaCamber_zero_camber p 0
  · exact nacaCamber_zero hp

/-- At the leading edge `x = 0`, the upper surface point is the origin whenever `m = 0` or
`0 < p`. -/
theorem nacaUpper_zero {A : NacaAirfoilSpec} (hA : A.maxCamber = 0 ∨ 0 < A.camberPos) :
    nacaUpper A 0 = 0 := by
  ext i
  fin_cases i
  · simp
  · simp [camber_zero_of_zero_or_pos hA]

/-- At the leading edge `x = 0`, the lower surface point is the origin whenever `m = 0` or
`0 < p`. -/
theorem nacaLower_zero {A : NacaAirfoilSpec} (hA : A.maxCamber = 0 ∨ 0 < A.camberPos) :
    nacaLower A 0 = 0 := by
  ext i
  fin_cases i
  · simp
  · simp [camber_zero_of_zero_or_pos hA]

/-- For symmetric airfoils (`A.maxCamber = 0`), the upper surface reduces to
`!₂[x, nacaThickness A.thickness x]`. -/
theorem nacaUpper_symmetric {A : NacaAirfoilSpec} (hm : A.maxCamber = 0) (x : ℝ) :
    nacaUpper A x = !₂[x, nacaThickness A.thickness x] := by
  ext i
  fin_cases i <;> simp [hm]

/-- For symmetric airfoils (`A.maxCamber = 0`), the lower surface reduces to
`!₂[x, -nacaThickness A.thickness x]`. -/
theorem nacaLower_symmetric {A : NacaAirfoilSpec} (hm : A.maxCamber = 0) (x : ℝ) :
    nacaLower A x = !₂[x, -nacaThickness A.thickness x] := by
  ext i
  fin_cases i <;> simp [hm]

/-- Exact Euclidean distance between upper and lower NACA 4-digit surface points at chordwise
coordinate `x`: `‖nacaUpper A x - nacaLower A x‖ = 2 * |nacaThickness A.thickness x|`. -/
theorem norm_nacaUpper_sub_nacaLower (A : NacaAirfoilSpec) (x : ℝ) :
    ‖nacaUpper A x - nacaLower A x‖ = 2 * |nacaThickness A.thickness x| := by
  set yt := nacaThickness A.thickness x
  set θ := nacaCamberAngle A.maxCamber A.camberPos x
  have hsq : ‖nacaUpper A x - nacaLower A x‖ ^ 2 = (2 * |yt|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, nacaUpper_apply_zero, nacaLower_apply_zero,
      nacaUpper_apply_one, nacaLower_apply_one, Real.norm_eq_abs, sq_abs]
    calc
      (x - yt * Real.sin θ - (x + yt * Real.sin θ)) ^ 2 +
          (nacaCamber A.maxCamber A.camberPos x + yt * Real.cos θ -
            (nacaCamber A.maxCamber A.camberPos x - yt * Real.cos θ)) ^ 2
          = 4 * yt ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = 4 * yt ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = (2 * |yt|) ^ 2 := by rw [mul_one, mul_pow, sq_abs]; ring
  have h1 : 0 ≤ ‖nacaUpper A x - nacaLower A x‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |yt| := by positivity
  nlinarith

/-- Trailing-edge normal separation between upper and lower NACA 4-digit surfaces at `x = 1`. -/
theorem norm_nacaUpper_one_sub_nacaLower_one (A : NacaAirfoilSpec) :
    ‖nacaUpper A 1 - nacaLower A 1‖ = (21 / 1000 : ℝ) * |A.thickness| := by
  rw [norm_nacaUpper_sub_nacaLower, nacaThickness_one, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 21 / 2000)]
  ring

/-! ### 2. Cosine Spacing and 200-Point Surface Point Cloud -/

/-- Cosine-spaced chordwise grid coordinate $x_i = \frac{1 - \cos(\pi i / 99)}{2}$ for
$i \in \mathrm{Fin}\,100$, clustering points near the leading and trailing edges. -/
noncomputable def cosineSpacing (i : Fin 100) : ℝ :=
  (1 - Real.cos (Real.pi * (i : ℝ) / 99)) / 2

/-- Definitional formula for `cosineSpacing`. -/
theorem cosineSpacing_def (i : Fin 100) :
    cosineSpacing i = (1 - Real.cos (Real.pi * (i : ℝ) / 99)) / 2 := rfl

/-- Pointwise evaluation of `cosineSpacing`. -/
@[simp, grind =]
theorem cosineSpacing_apply (i : Fin 100) :
    cosineSpacing i = (1 - Real.cos (Real.pi * (i : ℝ) / 99)) / 2 := rfl

/-- Initial cosine-spacing point at the leading edge: `cosineSpacing 0 = 0`. -/
theorem cosineSpacing_zero : cosineSpacing 0 = 0 := by
  simp

/-- Final cosine-spacing point at the trailing edge: `cosineSpacing ⟨99, _⟩ = 1`. -/
theorem cosineSpacing_last : cosineSpacing ⟨99, by decide⟩ = 1 := by
  rw [cosineSpacing_def]
  have harg : Real.pi * ((99 : ℕ) : ℝ) / 99 = Real.pi := by norm_num
  rw [harg, Real.cos_pi]
  norm_num

/-- Every cosine-spaced coordinate lies in `[0, 1]`. -/
theorem cosineSpacing_mem_Icc (i : Fin 100) : cosineSpacing i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [cosineSpacing_def, Set.mem_Icc]
  have hlo : -1 ≤ Real.cos (Real.pi * (i : ℝ) / 99) := Real.neg_one_le_cos _
  have hhi : Real.cos (Real.pi * (i : ℝ) / 99) ≤ 1 := Real.cos_le_one _
  constructor <;> linarith

/-- Strict monotonicity of `cosineSpacing` along the chord. -/
theorem strictMono_cosineSpacing : StrictMono cosineSpacing := by
  intro i j hij
  rw [cosineSpacing_def, cosineSpacing_def]
  have hi0 : 0 ≤ Real.pi * (i : ℝ) / 99 := by positivity
  have hjpi : Real.pi * (j : ℝ) / 99 ≤ Real.pi := by
    have hj99 : (j : ℝ) ≤ 99 := by exact_mod_cast (by omega : j.1 ≤ 99)
    nlinarith [Real.pi_pos]
  have harg : Real.pi * (i : ℝ) / 99 < Real.pi * (j : ℝ) / 99 := by
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hij' Real.pi_pos) (by norm_num)
  linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hi0 hjpi harg]

/-- Chordwise reflection symmetry of `cosineSpacing`: `x_i + x_{99 - i} = 1`. -/
theorem cosineSpacing_symm (i : Fin 100) :
    cosineSpacing i + cosineSpacing ⟨99 - i.1, by omega⟩ = 1 := by
  rw [cosineSpacing_def, cosineSpacing_def]
  have hcast : ((99 - i.1 : ℕ) : ℝ) = 99 - (i : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have harg : Real.pi * ((99 - i.1 : ℕ) : ℝ) / 99 = Real.pi - Real.pi * (i : ℝ) / 99 := by
    rw [hcast]
    ring
  rw [harg, Real.cos_pi_sub]
  ring

/-- Leading-edge clustering of cosine spacing: the first interior spacing satisfies
`cosineSpacing ⟨1, _⟩ < 1 / 99`. -/
theorem cosineSpacing_one_lt : cosineSpacing ⟨1, by decide⟩ < 1 / 99 := by
  rw [cosineSpacing_def]
  have harg : Real.pi * ((1 : ℕ) : ℝ) / 99 = 2 * (Real.pi / 198) := by ring
  rw [harg, Real.cos_two_mul']
  have hhalf : (1 - (Real.cos (Real.pi / 198) ^ 2 - Real.sin (Real.pi / 198) ^ 2)) / 2 =
      Real.sin (Real.pi / 198) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 198)]
  rw [hhalf]
  have hu0 : 0 ≤ Real.pi / 198 := by positivity
  have hsin_le : Real.sin (Real.pi / 198) ≤ Real.pi / 198 := Real.sin_le hu0
  have hsin_nn : 0 ≤ Real.sin (Real.pi / 198) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hsq : Real.sin (Real.pi / 198) ^ 2 ≤ (Real.pi / 198) ^ 2 :=
    sq_le_sq' (by linarith) hsin_le
  have hpi4 : (Real.pi / 198) ^ 2 < 1 / 99 := by
    have hlt : Real.pi < 4 := Real.pi_lt_four
    nlinarith [Real.pi_pos]
  linarith

/-- Trailing-edge clustering of cosine spacing: the final interior spacing satisfies
`1 - cosineSpacing ⟨98, _⟩ < 1 / 99`. -/
theorem cosineSpacing_trailing_cluster : 1 - cosineSpacing ⟨98, by decide⟩ < 1 / 99 := by
  have hsymm := cosineSpacing_symm ⟨98, by decide⟩
  have hidx : (⟨99 - 98, by omega⟩ : Fin 100) = ⟨1, by decide⟩ := rfl
  rw [hidx] at hsymm
  linarith [cosineSpacing_one_lt]

/-- Cosine-spaced $100$-point discretization of the upper airfoil surface. -/
noncomputable def nacaUpperCloud (A : NacaAirfoilSpec) (i : Fin 100) :
    EuclideanSpace ℝ (Fin 2) :=
  nacaUpper A (cosineSpacing i)

/-- Definitional formula for `nacaUpperCloud`. -/
theorem nacaUpperCloud_def (A : NacaAirfoilSpec) (i : Fin 100) :
    nacaUpperCloud A i = nacaUpper A (cosineSpacing i) := rfl

/-- Pointwise evaluation of `nacaUpperCloud`. -/
@[simp, grind =]
theorem nacaUpperCloud_apply (A : NacaAirfoilSpec) (i : Fin 100) :
    nacaUpperCloud A i = nacaUpper A (cosineSpacing i) := rfl

/-- Cosine-spaced $100$-point discretization of the lower airfoil surface. -/
noncomputable def nacaLowerCloud (A : NacaAirfoilSpec) (i : Fin 100) :
    EuclideanSpace ℝ (Fin 2) :=
  nacaLower A (cosineSpacing i)

/-- Definitional formula for `nacaLowerCloud`. -/
theorem nacaLowerCloud_def (A : NacaAirfoilSpec) (i : Fin 100) :
    nacaLowerCloud A i = nacaLower A (cosineSpacing i) := rfl

/-- Pointwise evaluation of `nacaLowerCloud`. -/
@[simp, grind =]
theorem nacaLowerCloud_apply (A : NacaAirfoilSpec) (i : Fin 100) :
    nacaLowerCloud A i = nacaLower A (cosineSpacing i) := rfl

/-- Combined $200$-point airfoil surface cloud indexed by `Fin 200`, concatenating the $100$
upper-surface points (`k < 100`) and $100$ lower-surface points (`100 ≤ k`). -/
noncomputable def nacaPointCloud (A : NacaAirfoilSpec) (k : Fin 200) :
    EuclideanSpace ℝ (Fin 2) :=
  if h : k.1 < 100 then nacaUpperCloud A ⟨k.1, h⟩
  else nacaLowerCloud A ⟨k.1 - 100, by omega⟩

/-- Definitional formula for `nacaPointCloud`. -/
theorem nacaPointCloud_def (A : NacaAirfoilSpec) (k : Fin 200) :
    nacaPointCloud A k =
      if h : k.1 < 100 then nacaUpperCloud A ⟨k.1, h⟩
      else nacaLowerCloud A ⟨k.1 - 100, by omega⟩ := rfl

/-- Evaluation of `nacaPointCloud` on the upper-surface block `Fin.castAdd 100 i`. -/
@[simp, grind =]
theorem nacaPointCloud_castAdd (A : NacaAirfoilSpec) (i : Fin 100) :
    nacaPointCloud A (Fin.castAdd 100 i) = nacaUpperCloud A i := by
  rw [nacaPointCloud_def]
  simp [i.isLt]

/-- Evaluation of `nacaPointCloud` on the lower-surface block `i.addNat 100`. -/
@[simp, grind =]
theorem nacaPointCloud_addNat (A : NacaAirfoilSpec) (i : Fin 100) :
    nacaPointCloud A (i.addNat 100) = nacaLowerCloud A i := by
  rw [nacaPointCloud_def]
  simp

/-- Evaluation of `nacaPointCloud` on the lower-surface block `Fin.natAdd 100 i`. -/
theorem nacaPointCloud_natAdd (A : NacaAirfoilSpec) (i : Fin 100) :
    nacaPointCloud A (Fin.natAdd 100 i) = nacaLowerCloud A i := by
  rw [Fin.natAdd_eq_addNat]
  exact nacaPointCloud_addNat A i

/-! ### 3. Design Parameter Box, 40/10 Train–Test Split, and 30-Control-Point Planar NURBS -/

/-- Definitional formula for `designParamBox`. -/
theorem designParamBox_def :
    designParamBox = Set.Icc (0.2 : ℝ) 0.5 ×ˢ Set.Icc (0 : ℝ) 0.09 := rfl

/-- Membership characterization for `designParamBox`. -/
@[simp, grind =]
theorem mem_designParamBox_iff (q : ℝ × ℝ) :
    q ∈ designParamBox ↔ (0.2 ≤ q.1 ∧ q.1 ≤ 0.5) ∧ (0 ≤ q.2 ∧ q.2 ≤ 0.09) :=
  Iff.rfl

/-- Convexity of `designParamBox`. -/
theorem convex_designParamBox : Convex ℝ designParamBox :=
  (convex_Icc (0.2 : ℝ) 0.5).prod (convex_Icc (0 : ℝ) 0.09)

/-- Compactness of `designParamBox`. -/
theorem isCompact_designParamBox : IsCompact designParamBox :=
  isCompact_Icc.prod isCompact_Icc

/-- Nonemptiness of `designParamBox`. -/
theorem nonempty_designParamBox : designParamBox.Nonempty :=
  ⟨(0.3, 0.07), by norm_num⟩

/-- Membership of the NACA 7315 parameters `(0.3, 0.07)` in `designParamBox`. -/
theorem naca7315_params_mem_designParamBox : ((0.3 : ℝ), (0.07 : ℝ)) ∈ designParamBox := by
  norm_num

/-- Membership of the optimal airfoil parameters `(0.2, 0.067)` in `designParamBox`. -/
theorem optimalAirfoil_params_mem_designParamBox :
    ((0.2 : ℝ), (0.067 : ℝ)) ∈ designParamBox := by
  norm_num

/-- Equivalence between `InDesignBox A` and having `A.thickness = 0.15` together with
`(A.camberPos, A.maxCamber) ∈ designParamBox`. -/
theorem inDesignBox_iff_thickness_and_mem_designParamBox (A : NacaAirfoilSpec) :
    InDesignBox A ↔ A.thickness = 0.15 ∧ (A.camberPos, A.maxCamber) ∈ designParamBox := by
  rw [inDesignBox_iff, mem_designParamBox_iff]
  tauto

/-- Definitional formula for `trainTestSumEquiv`. -/
theorem trainTestSumEquiv_def :
    (trainTestSumEquiv : Fin 40 ⊕ Fin 10 ≃ Fin 50) = finSumFinEquiv := rfl

/-- Combined $50$-element sample family associated with a `TrainTestSplit` via
`trainTestSumEquiv`. -/
def TrainTestSplit.combined (S : TrainTestSplit) : Fin 50 → ℝ × ℝ :=
  Sum.elim S.train S.test ∘ trainTestSumEquiv.symm

/-- Definitional formula for `TrainTestSplit.combined`. -/
theorem TrainTestSplit.combined_def (S : TrainTestSplit) :
    S.combined = Sum.elim S.train S.test ∘ trainTestSumEquiv.symm := rfl

/-- Evaluation of `TrainTestSplit.combined` on training indices. -/
@[simp, grind =]
theorem TrainTestSplit.combined_inl (S : TrainTestSplit) (i : Fin 40) :
    S.combined (trainTestSumEquiv (Sum.inl i)) = S.train i := by
  simp [TrainTestSplit.combined]

/-- Evaluation of `TrainTestSplit.combined` on testing indices. -/
@[simp, grind =]
theorem TrainTestSplit.combined_inr (S : TrainTestSplit) (j : Fin 10) :
    S.combined (trainTestSumEquiv (Sum.inr j)) = S.test j := by
  simp [TrainTestSplit.combined]

/-- Every sample in `S.combined` lies in `designParamBox`. -/
theorem TrainTestSplit.combined_mem (S : TrainTestSplit) (k : Fin 50) :
    S.combined k ∈ designParamBox := by
  rcases trainTestSumEquiv.surjective k with ⟨s, rfl⟩
  cases s with
  | inl i => simpa using S.train_mem i
  | inr j => simpa using S.test_mem j

/-- Training and testing entries of `S.combined` are always distinct. -/
theorem TrainTestSplit.combined_inl_ne_inr (S : TrainTestSplit) (i : Fin 40) (j : Fin 10) :
    S.combined (trainTestSumEquiv (Sum.inl i)) ≠ S.combined (trainTestSumEquiv (Sum.inr j)) := by
  simpa using S.disjoint i j

/-- Explicit non-degenerate $40/10$ dataset split inside `designParamBox` containing
`naca7315Spec` (`(0.3, 0.07)`) in the test set and `optimalAirfoilSpec` (`(0.2, 0.067)`) in the
training set. -/
noncomputable def sampleTrainTestSplit : TrainTestSplit where
  train i :=
    if i.1 = 0 then (0.2, 0.067)
    else (0.2 + 0.3 * (i.1 : ℝ) / 39, 0.09 * (i.1 : ℝ) / 39)
  test j :=
    if j.1 = 0 then (0.3, 0.07)
    else (0.2 + 0.3 * (j.1 : ℝ) / 9, 0.09 * (1 - (j.1 : ℝ) / 9))
  train_mem i := by
    split_ifs
    · exact optimalAirfoil_params_mem_designParamBox
    · have hi : (i.1 : ℝ) ≤ 39 := by exact_mod_cast (by omega : i.1 ≤ 39)
      have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
      have hterm : 0 ≤ 0.3 * (i.1 : ℝ) / 39 := by positivity
      rw [mem_designParamBox_iff]
      refine ⟨⟨by linarith, by linarith⟩, ⟨by positivity, by linarith⟩⟩
  test_mem j := by
    split_ifs
    · exact naca7315_params_mem_designParamBox
    · have hj : (j.1 : ℝ) ≤ 9 := by exact_mod_cast (by omega : j.1 ≤ 9)
      have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
      have hterm : 0 ≤ 0.3 * (j.1 : ℝ) / 9 := by positivity
      have hle : (j.1 : ℝ) / 9 ≤ 1 := (div_le_one (by norm_num)).mpr hj
      have hnn : 0 ≤ (j.1 : ℝ) / 9 := by positivity
      rw [mem_designParamBox_iff]
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  disjoint i j hij := by
    have h1 := congrArg Prod.fst hij
    have h2 := congrArg Prod.snd hij
    split_ifs at h1 h2 with hi0 hj0 hj0'
    · norm_num at h1
    · have hj1 : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ j.1)
      linarith
    · have hi13 : (i.1 : ℝ) = 13 := by linarith
      have hnat : i.1 = 13 := by exact_mod_cast hi13
      have h2' : (0.09 : ℝ) * (13 : ℝ) / 39 = 0.07 := by
        simpa [hnat] using h2
      norm_num at h2'
    · have h1' : (3 : ℝ) * (i.1 : ℝ) = 13 * (j.1 : ℝ) := by linarith
      have h2' : (3 : ℝ) * (i.1 : ℝ) + 13 * (j.1 : ℝ) = 117 := by linarith
      have hj' : (26 : ℝ) * (j.1 : ℝ) = 117 := by linarith
      have hnat : 26 * j.1 = 117 := by exact_mod_cast hj'
      omega

/-- All 50 sampled geometries in `sampleTrainTestSplit.combined` are pairwise distinct. -/
theorem sampleTrainTestSplit_combined_injective :
    Function.Injective sampleTrainTestSplit.combined := by
  have htr : Function.Injective sampleTrainTestSplit.train := by
    intro i j hij
    have h1 := congrArg Prod.fst hij
    have h2 := congrArg Prod.snd hij
    dsimp only [sampleTrainTestSplit] at h1 h2
    split_ifs at h1 h2 with hi0 hj0 hj0'
    · exact Fin.ext (hi0.trans hj0.symm)
    · have hm : (90 : ℝ) * (j.1 : ℝ) = 2613 := by linarith
      have hnat : 90 * j.1 = 2613 := by exact_mod_cast hm
      omega
    · have hm : (90 : ℝ) * (i.1 : ℝ) = 2613 := by linarith
      have hnat : 90 * i.1 = 2613 := by exact_mod_cast hm
      omega
    · have : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective this)
  have hte : Function.Injective sampleTrainTestSplit.test := by
    intro i j hij
    have h1 := congrArg Prod.fst hij
    have h2 := congrArg Prod.snd hij
    dsimp only [sampleTrainTestSplit] at h1 h2
    split_ifs at h1 h2 with hi0 hj0 hj0'
    · exact Fin.ext (hi0.trans hj0.symm)
    · have hj3 : (j.1 : ℝ) = 3 := by linarith
      rw [hj3] at h2; norm_num at h2
    · have hi3 : (i.1 : ℝ) = 3 := by linarith
      rw [hi3] at h2; norm_num at h2
    · have : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective this)
  intro a b hab
  rw [TrainTestSplit.combined_def, Function.comp_apply, Function.comp_apply] at hab
  apply trainTestSumEquiv.symm.injective
  cases ha : trainTestSumEquiv.symm a <;> cases hb : trainTestSumEquiv.symm b <;>
    simp only [ha, hb, Sum.elim_inl, Sum.elim_inr] at hab
  · exact congrArg Sum.inl (htr hab)
  · exact False.elim (sampleTrainTestSplit.disjoint _ _ hab)
  · exact False.elim (sampleTrainTestSplit.disjoint _ _ hab.symm)
  · exact congrArg Sum.inr (hte hab)

/-- Planar cubic NURBS curve with $30$ control points `ctrl : Fin 30 → EuclideanSpace ℝ (Fin 2)` and
weights `w : Fin 30 → ℝ` over the clamped uniform knot vector on `[0, 1]`. -/
noncomputable def nurbsAirfoilCurve (ctrl : Fin 30 → EuclideanSpace ℝ (Fin 2))
    (w : Fin 30 → ℝ) (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  NURBS.point w (fun i ↦ BSpline.clampedBasis (BSpline.clampedUniformKnot 29 3 0 1) 3 29 i u) ctrl

/-- Definitional formula for `nurbsAirfoilCurve`. -/
theorem nurbsAirfoilCurve_def (ctrl : Fin 30 → EuclideanSpace ℝ (Fin 2))
    (w : Fin 30 → ℝ) (u : ℝ) :
    nurbsAirfoilCurve ctrl w u =
      NURBS.point w (fun i ↦ BSpline.clampedBasis (BSpline.clampedUniformKnot 29 3 0 1) 3 29 i u)
        ctrl := rfl

/-- Strong convex-hull containment for `nurbsAirfoilCurve`: for any positive weights `∀ i, 0 < w i`
and parameter `u ∈ [0, 1]`, `nurbsAirfoilCurve ctrl w u` lies in the convex hull of the $30$
control points. -/
theorem nurbsAirfoilCurve_mem_convexHull {ctrl : Fin 30 → EuclideanSpace ℝ (Fin 2)}
    {w : Fin 30 → ℝ} (hw : ∀ i, 0 < w i) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    nurbsAirfoilCurve ctrl w u ∈ convexHull ℝ (Set.range ctrl) := by
  rw [nurbsAirfoilCurve_def]
  set k := BSpline.clampedUniformKnot 29 3 0 1
  set b : Fin 30 → ℝ := fun i ↦ BSpline.clampedBasis k 3 29 i u
  have hk_mono : Monotone k := BSpline.monotone_clampedUniformKnot 29 3 zero_le_one
  have hb_nonneg : ∀ i, 0 ≤ b i := fun i ↦ BSpline.clampedBasis_nonneg hk_mono 3 29 i u
  have hb_sum : ∑ i : Fin 30, b i = 1 :=
    BSpline.sum_clampedBasis_clampedUniformKnot_eq_one (by decide) zero_lt_one hu
  have hW_pos : 0 < NURBS.weightSum w b := NURBS.weightSum_pos_of_sum_eq_one hw hb_nonneg hb_sum
  exact NURBS.point_mem_convexHull (fun i ↦ (hw i).le) hb_nonneg hW_pos.ne' ctrl

private lemma nurbs_point_eq_of_kronecker {w b : Fin 30 → ℝ}
    (ctrl : Fin 30 → EuclideanSpace ℝ (Fin 2)) (i₀ : Fin 30) (hw : w i₀ ≠ 0)
    (hb : ∀ i : Fin 30, b i = if i = i₀ then 1 else 0) :
    NURBS.point w b ctrl = ctrl i₀ := by
  have hW : NURBS.weightSum w b = w i₀ := by
    rw [NURBS.weightSum_def]
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hb j, hj])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp [hb i₀]
  have hbasis : ∀ i : Fin 30, NURBS.basis w b i = if i = i₀ then 1 else 0 := by
    intro i
    rw [NURBS.basis_apply, hW, hb i]
    split_ifs with h
    · rw [h, mul_one, div_self hw]
    · simp
  rw [NURBS.point_def]
  rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [hbasis j, ite_eq_right hj, zero_smul])
    (fun h ↦ absurd (Finset.mem_univ i₀) h)]
  rw [hbasis i₀, ite_eq_left rfl, one_smul]

private lemma clampedUniformKnot29_step_zero {k : ℕ → ℝ} (hk_le : ∀ j ≤ 3, k j = 0)
    (hk4 : k 4 = 1 / 27) {d : ℕ} (hd : d ≤ 2)
    (hprev : ∀ j : ℕ, BSpline.basis k d j 0 = if j = 3 - d then 1 else 0) :
    ∀ j : ℕ, BSpline.basis k (d + 1) j 0 = if j = 3 - (d + 1) then 1 else 0 := by
  intro j
  rw [BSpline.basis_succ_apply, hprev j, hprev (j + 1)]
  have hfirst :
      (if k (j + d + 1) = k j then 0
        else ((0 - k j) / (k (j + d + 1) - k j)) * (if j = 3 - d then 1 else 0)) = 0 := by
    by_cases hj : j = 3 - d
    · subst hj
      rw [hk_le (3 - d) (by omega)]
      simp
    · rw [ite_eq_right hj, mul_zero, ite_self]
  rw [hfirst, zero_add]
  by_cases hj' : j = 3 - (d + 1)
  · have hj1 : j + 1 = 3 - d := by omega
    have hj2 : j + d + 2 = 4 := by omega
    rw [ite_eq_left hj1, ite_eq_left hj', hj1, hj2, hk_le (3 - d) (by omega), hk4]
    norm_num
  · have hj1 : j + 1 ≠ 3 - d := by omega
    rw [ite_eq_right hj1, ite_eq_right hj', mul_zero, ite_self]

/-- Left-endpoint interpolation for `nurbsAirfoilCurve`: at `u = 0`, the curve equals `ctrl 0`
whenever `w 0 ≠ 0`. -/
theorem nurbsAirfoilCurve_zero (ctrl : Fin 30 → EuclideanSpace ℝ (Fin 2)) {w : Fin 30 → ℝ}
    (hw0 : w 0 ≠ 0) : nurbsAirfoilCurve ctrl w 0 = ctrl 0 := by
  rw [nurbsAirfoilCurve_def]
  set k := BSpline.clampedUniformKnot 29 3 0 1
  have hk_mono : Monotone k := BSpline.monotone_clampedUniformKnot 29 3 zero_le_one
  have hk_le : ∀ j ≤ 3, k j = 0 :=
    fun j hj ↦ BSpline.clampedUniformKnot_of_le 29 3 0 1 hj
  have hk4 : k 4 = 1 / 27 := by
    change BSpline.clampedUniformKnot 29 3 0 1 4 = 1 / 27
    rw [BSpline.clampedUniformKnot_def]
    norm_num
  have hk30 : k 30 = 1 := BSpline.clampedUniformKnot_of_ge (by decide) 0 1 le_rfl
  have hb0 : ∀ j : ℕ, BSpline.basis k 0 j 0 = if j = 3 then 1 else 0 := by
    intro j
    rw [BSpline.basis_zero_apply]
    rcases lt_trichotomy j 3 with hj | rfl | hj
    · have hk_succ : k (j + 1) = 0 := hk_le (j + 1) (by omega)
      simp [hk_succ, hj.ne]
    · simp [hk_le 3 le_rfl, hk4]
    · have hk_ge : 1 / 27 ≤ k j := hk4 ▸ hk_mono (by omega)
      have hnot : ¬ (k j ≤ 0) := by linarith
      simp [hnot, hj.ne']
  have hb1 := clampedUniformKnot29_step_zero hk_le hk4 (by decide : 0 ≤ 2) hb0
  have hb2 := clampedUniformKnot29_step_zero hk_le hk4 (by decide : 1 ≤ 2) hb1
  have hb3 := clampedUniformKnot29_step_zero hk_le hk4 (by decide : 2 ≤ 2) hb2
  refine nurbs_point_eq_of_kronecker ctrl 0 hw0 fun i ↦ ?_
  rw [BSpline.clampedBasis_eq_basis_of_lt k 3 29 i (by rw [hk30]; exact zero_lt_one), hb3 i.1]
  simp only [Fin.ext_iff, Fin.val_zero]

/-- Right-endpoint interpolation for `nurbsAirfoilCurve`: at `u = 1`, the curve equals
`ctrl ⟨29, _⟩` whenever `w ⟨29, _⟩ ≠ 0`. -/
theorem nurbsAirfoilCurve_one (ctrl : Fin 30 → EuclideanSpace ℝ (Fin 2)) {w : Fin 30 → ℝ}
    (hw29 : w ⟨29, by decide⟩ ≠ 0) :
    nurbsAirfoilCurve ctrl w 1 = ctrl ⟨29, by decide⟩ := by
  rw [nurbsAirfoilCurve_def]
  set k := BSpline.clampedUniformKnot 29 3 0 1
  have hk3 : k 3 = 0 := BSpline.clampedUniformKnot_of_le 29 3 0 1 le_rfl
  have hk30 : k 30 = 1 := BSpline.clampedUniformKnot_of_ge (by decide) 0 1 le_rfl
  have hk_lt : k 3 < k 30 := by rw [hk3, hk30]; exact zero_lt_one
  refine nurbs_point_eq_of_kronecker ctrl ⟨29, by decide⟩ hw29 fun i ↦ ?_
  have hcb := BSpline.clampedBasis_right hk_lt i.1
  rw [hk30] at hcb
  exact hcb.trans (by simp only [Fin.ext_iff])

/-- Under unit weights `fun _ ↦ 1` on `u ∈ [0, 1]`, `nurbsAirfoilCurve` reduces to the planar
clamped uniform cubic B-spline curve `BSpline.clampedUniformCurve 3 29 0 1 ctrl u`. -/
theorem nurbsAirfoilCurve_unitWeights_eq_clampedUniformCurve
    (ctrl : Fin 30 → EuclideanSpace ℝ (Fin 2)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    nurbsAirfoilCurve ctrl (fun _ ↦ 1) u = BSpline.clampedUniformCurve 3 29 0 1 ctrl u := by
  rw [nurbsAirfoilCurve_def, BSpline.clampedUniformCurve_apply]
  exact NURBS.point_const_weights_eq one_ne_zero
    (BSpline.sum_clampedBasis_clampedUniformKnot_eq_one (by decide) zero_lt_one hu) ctrl

/-- Concrete $30$-point planar control polygon sampled along the upper and lower surfaces of
`optimalAirfoilSpec` ($t = 0.15, p = 0.2, m = 0.067$) from the upper trailing edge (`i = 0`) around
the leading edge (`i = 14, 15`) to the lower trailing edge (`i = 29`). -/
noncomputable def optimalAirfoilCtrl (i : Fin 30) : EuclideanSpace ℝ (Fin 2) :=
  if i.1 < 15 then nacaUpper optimalAirfoilSpec ((14 - i.1 : ℕ) / 14 : ℝ)
  else nacaLower optimalAirfoilSpec ((i.1 - 15 : ℕ) / 14 : ℝ)

/-- Non-constant positive rational NURBS weights on `Fin 30` emphasizing leading-edge curvature
around `optimalAirfoilSpec`. -/
noncomputable def optimalAirfoilWeights (i : Fin 30) : ℝ :=
  if i.1 = 14 ∨ i.1 = 15 then 2 else 1

/-- Strict positivity of `optimalAirfoilWeights`. -/
theorem optimalAirfoilWeights_pos (i : Fin 30) : 0 < optimalAirfoilWeights i := by
  rw [optimalAirfoilWeights]
  split_ifs <;> norm_num

/-- Convex-hull containment of the `optimalAirfoilSpec` $30$-control-point NURBS curve for all
`u ∈ [0, 1]`. -/
theorem nurbsAirfoilCurve_optimal_mem_convexHull {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    nurbsAirfoilCurve optimalAirfoilCtrl optimalAirfoilWeights u ∈
      convexHull ℝ (Set.range optimalAirfoilCtrl) :=
  nurbsAirfoilCurve_mem_convexHull optimalAirfoilWeights_pos hu

/-- Left-endpoint interpolation of the `optimalAirfoilSpec` NURBS curve at the upper trailing edge
`nacaUpper optimalAirfoilSpec 1`. -/
theorem nurbsAirfoilCurve_optimal_zero :
    nurbsAirfoilCurve optimalAirfoilCtrl optimalAirfoilWeights 0 =
      nacaUpper optimalAirfoilSpec 1 := by
  rw [nurbsAirfoilCurve_zero optimalAirfoilCtrl (optimalAirfoilWeights_pos 0).ne']
  norm_num [optimalAirfoilCtrl]

/-- Right-endpoint interpolation of the `optimalAirfoilSpec` NURBS curve at the lower trailing edge
`nacaLower optimalAirfoilSpec 1`. -/
theorem nurbsAirfoilCurve_optimal_one :
    nurbsAirfoilCurve optimalAirfoilCtrl optimalAirfoilWeights 1 =
      nacaLower optimalAirfoilSpec 1 := by
  rw [nurbsAirfoilCurve_one optimalAirfoilCtrl (optimalAirfoilWeights_pos ⟨29, by decide⟩).ne']
  norm_num [optimalAirfoilCtrl]

/-! ### 4. Nested Computational Domains $\Omega_W \subset \Omega_T \subset \Omega_S$ -/

/-- Definitional formula for `fullFlowDomain`. -/
theorem fullFlowDomain_def :
    fullFlowDomain = {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Icc (-3 : ℝ) 11 ∧ x 1 ∈ Set.Icc (-3 : ℝ) 3} := rfl

/-- Membership characterization for `fullFlowDomain`. -/
@[simp, grind =]
theorem mem_fullFlowDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ fullFlowDomain ↔ (-3 ≤ x 0 ∧ x 0 ≤ 11) ∧ (-3 ≤ x 1 ∧ x 1 ≤ 3) :=
  Iff.rfl

/-- Definitional formula for `trainingSubdomain`. -/
theorem trainingSubdomain_def :
    trainingSubdomain = {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Icc (-1 : ℝ) 6 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} := rfl

/-- Membership characterization for `trainingSubdomain`. -/
@[simp, grind =]
theorem mem_trainingSubdomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ trainingSubdomain ↔ (-1 ≤ x 0 ∧ x 0 ≤ 6) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 1) :=
  Iff.rfl

/-- Definitional formula for `wakeRefinementDomain`. -/
theorem wakeRefinementDomain_def :
    wakeRefinementDomain = {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Icc (-0.2 : ℝ) 1.4 ∧ x 1 ∈ Set.Icc (-0.4 : ℝ) 0.4} := rfl

/-- Membership characterization for `wakeRefinementDomain`. -/
@[simp, grind =]
theorem mem_wakeRefinementDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ wakeRefinementDomain ↔ (-0.2 ≤ x 0 ∧ x 0 ≤ 1.4) ∧ (-0.4 ≤ x 1 ∧ x 1 ≤ 0.4) :=
  Iff.rfl

/-- Strict inclusion $\Omega_W \subset \Omega_T$ of the wake-refinement domain inside the
DeepONet training subdomain. -/
theorem wakeRefinementDomain_ssubset_trainingSubdomain :
    wakeRefinementDomain ⊂ trainingSubdomain := by
  refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_wakeRefinementDomain_iff] at hx
    rw [mem_trainingSubdomain_iff]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hmem : !₂[(2 : ℝ), 0] ∈ trainingSubdomain := by
      rw [mem_trainingSubdomain_iff]
      norm_num
    have hnot := hsub hmem
    rw [mem_wakeRefinementDomain_iff] at hnot
    norm_num at hnot

/-- Strict inclusion $\Omega_T \subset \Omega_S$ of the DeepONet training subdomain inside the
full CFD simulation domain. -/
theorem trainingSubdomain_ssubset_fullFlowDomain :
    trainingSubdomain ⊂ fullFlowDomain := by
  refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_trainingSubdomain_iff] at hx
    rw [mem_fullFlowDomain_iff]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hmem : !₂[(7 : ℝ), 0] ∈ fullFlowDomain := by
      rw [mem_fullFlowDomain_iff]
      norm_num
    have hnot := hsub hmem
    rw [mem_trainingSubdomain_iff] at hnot
    norm_num at hnot

private lemma convex_box2D (a b c d : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy α β hα hβ hαβ
  refine ⟨convex_Icc a b hx.1 hy.1 hα.le hβ.le hαβ,
    convex_Icc c d hx.2 hy.2 hα.le hβ.le hαβ⟩

private lemma isCompact_box2D (a b c d : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d} := by
  let f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ !₂[p.1, p.2]
  have hf_cont : Continuous f :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i : Fin 2 ↦ by fin_cases i <;> fun_prop)
  have himg : f '' (Set.Icc a b ×ˢ Set.Icc c d) =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d} := by
    ext x
    simp only [Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨⟨p1, p2⟩, ⟨hp1, hp2⟩, rfl⟩
      exact ⟨hp1, hp2⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨(x 0, x 1), ⟨hx0, hx1⟩, ?_⟩
      ext i
      fin_cases i <;> rfl
  rw [← himg]
  exact (isCompact_Icc.prod isCompact_Icc).image hf_cont

/-- Convexity of `fullFlowDomain`. -/
theorem convex_fullFlowDomain : Convex ℝ fullFlowDomain :=
  convex_box2D (-3) 11 (-3) 3

/-- Convexity of `trainingSubdomain`. -/
theorem convex_trainingSubdomain : Convex ℝ trainingSubdomain :=
  convex_box2D (-1) 6 (-1) 1

/-- Convexity of `wakeRefinementDomain`. -/
theorem convex_wakeRefinementDomain : Convex ℝ wakeRefinementDomain :=
  convex_box2D (-0.2) 1.4 (-0.4) 0.4

/-- Compactness of `fullFlowDomain`. -/
theorem isCompact_fullFlowDomain : IsCompact fullFlowDomain :=
  isCompact_box2D (-3) 11 (-3) 3

/-- Compactness of `trainingSubdomain`. -/
theorem isCompact_trainingSubdomain : IsCompact trainingSubdomain :=
  isCompact_box2D (-1) 6 (-1) 1

/-- Compactness of `wakeRefinementDomain`. -/
theorem isCompact_wakeRefinementDomain : IsCompact wakeRefinementDomain :=
  isCompact_box2D (-0.2) 1.4 (-0.4) 0.4

/-- Nonemptiness of `fullFlowDomain`. -/
theorem nonempty_fullFlowDomain : fullFlowDomain.Nonempty :=
  ⟨0, by norm_num⟩

/-- Nonemptiness of `trainingSubdomain`. -/
theorem nonempty_trainingSubdomain : trainingSubdomain.Nonempty :=
  ⟨0, by norm_num⟩

/-- Nonemptiness of `wakeRefinementDomain`. -/
theorem nonempty_wakeRefinementDomain : wakeRefinementDomain.Nonempty :=
  ⟨0, by norm_num⟩

private lemma designBox_surface_bounds {A : NacaAirfoilSpec} (hA : InDesignBox A) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    let yt := nacaThickness A.thickness x
    let yc := nacaCamber A.maxCamber A.camberPos x
    let θ := nacaCamberAngle A.maxCamber A.camberPos x
    (-0.09 ≤ yt * Real.sin θ ∧ yt * Real.sin θ ≤ 0.09) ∧
      (-0.09 ≤ yt * Real.cos θ ∧ yt * Real.cos θ ≤ 0.09) ∧
      (0 ≤ yc ∧ yc ≤ 0.09) := by
  rcases hA with ⟨ht, hp0, hp1, hm0, hm1⟩
  have hyt0 : 0 ≤ nacaThickness A.thickness x :=
    nacaThickness_nonneg (by linarith) hx.1 hx.2
  have hyt1 : nacaThickness A.thickness x ≤ 0.09 := by
    have hle := nacaThickness_le (by linarith : 0 ≤ A.thickness) hx.1 hx.2
    linarith
  have hyc0 : 0 ≤ nacaCamber A.maxCamber A.camberPos x :=
    nacaCamber_nonneg hm0 (by linarith) (by linarith) hx.1 hx.2
  have hyc1 : nacaCamber A.maxCamber A.camberPos x ≤ 0.09 :=
    (nacaCamber_le hm0 (by linarith) (by linarith)).trans hm1
  set yt := nacaThickness A.thickness x
  set θ := nacaCamberAngle A.maxCamber A.camberPos x
  have hsin : |yt * Real.sin θ| ≤ yt := by
    rw [abs_mul, abs_of_nonneg hyt0]
    exact mul_le_of_le_one_right hyt0 (Real.abs_sin_le_one θ)
  have hcos : |yt * Real.cos θ| ≤ yt := by
    rw [abs_mul, abs_of_nonneg hyt0]
    exact mul_le_of_le_one_right hyt0 (Real.abs_cos_le_one θ)
  have hsin_b := abs_le.mp hsin
  have hcos_b := abs_le.mp hcos
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨hyc0, hyc1⟩⟩

/-- Every upper-surface point of an airfoil in `InDesignBox` over `x ∈ [0, 1]` lies inside the
wake-refinement subdomain `wakeRefinementDomain`. -/
theorem nacaUpper_mem_wakeRefinementDomain {A : NacaAirfoilSpec} (hA : InDesignBox A) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : nacaUpper A x ∈ wakeRefinementDomain := by
  obtain ⟨⟨hs0, hs1⟩, ⟨hc0, hc1⟩, ⟨hyc0, hyc1⟩⟩ := designBox_surface_bounds hA hx
  rw [mem_wakeRefinementDomain_iff, nacaUpper_apply_zero, nacaUpper_apply_one]
  refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩

/-- Every lower-surface point of an airfoil in `InDesignBox` over `x ∈ [0, 1]` lies inside the
wake-refinement subdomain `wakeRefinementDomain`. -/
theorem nacaLower_mem_wakeRefinementDomain {A : NacaAirfoilSpec} (hA : InDesignBox A) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : nacaLower A x ∈ wakeRefinementDomain := by
  obtain ⟨⟨hs0, hs1⟩, ⟨hc0, hc1⟩, ⟨hyc0, hyc1⟩⟩ := designBox_surface_bounds hA hx
  rw [mem_wakeRefinementDomain_iff, nacaLower_apply_zero, nacaLower_apply_one]
  refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩

/-- Every point of the $200$-point surface cloud `nacaPointCloud A` for an airfoil in `InDesignBox`
lies inside `wakeRefinementDomain`. -/
theorem nacaPointCloud_mem_wakeRefinementDomain {A : NacaAirfoilSpec} (hA : InDesignBox A)
    (k : Fin 200) : nacaPointCloud A k ∈ wakeRefinementDomain := by
  rw [nacaPointCloud_def]
  split_ifs
  · exact nacaUpper_mem_wakeRefinementDomain hA (cosineSpacing_mem_Icc _)
  · exact nacaLower_mem_wakeRefinementDomain hA (cosineSpacing_mem_Icc _)

/-- The entire $30$-control-point planar NURBS curve around `optimalAirfoilSpec` over `u ∈ [0, 1]`
lies inside `wakeRefinementDomain`. -/
theorem nurbsAirfoilCurve_optimal_mem_wakeRefinementDomain {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    nurbsAirfoilCurve optimalAirfoilCtrl optimalAirfoilWeights u ∈ wakeRefinementDomain := by
  refine convexHull_min ?_ convex_wakeRefinementDomain (nurbsAirfoilCurve_optimal_mem_convexHull hu)
  rintro _ ⟨i, rfl⟩
  rw [optimalAirfoilCtrl]
  split_ifs
  · refine nacaUpper_mem_wakeRefinementDomain inDesignBox_optimalAirfoil ⟨by positivity, ?_⟩
    exact (div_le_one (by norm_num)).mpr (by exact_mod_cast (by omega : 14 - i.1 ≤ 14))
  · refine nacaLower_mem_wakeRefinementDomain inDesignBox_optimalAirfoil ⟨by positivity, ?_⟩
    exact (div_le_one (by norm_num)).mpr (by exact_mod_cast (by omega : i.1 - 15 ≤ 14))

private lemma sampleWakeHistoryProbes_eq (k : Fin 6) :
    sampleWakeHistoryProbes k = match k with
      | ⟨0, _⟩ => WithLp.toLp 2 ![1.5, 0.1]
      | ⟨1, _⟩ => WithLp.toLp 2 ![2.5, 0.0]
      | ⟨2, _⟩ => WithLp.toLp 2 ![4.0, 0.15]
      | ⟨3, _⟩ => WithLp.toLp 2 ![6.0, 0.0]
      | ⟨4, _⟩ => WithLp.toLp 2 ![8.0, 0.2]
      | ⟨5, _⟩ => WithLp.toLp 2 ![10.0, 0.0] := by
  fin_cases k <;> rfl

/-- All six illustrative wake history probes lie inside `fullFlowDomain`. -/
theorem sampleWakeHistoryProbes_mem_fullFlowDomain :
    ∀ k : Fin 6, sampleWakeHistoryProbes k ∈ fullFlowDomain := by
  intro k
  fin_cases k <;> simp [sampleWakeHistoryProbes_eq, mem_fullFlowDomain_iff] <;> norm_num

/-- All six illustrative wake history probes lie strictly downstream of `x = 1`. -/
theorem sampleWakeHistoryProbes_downstream : ∀ k : Fin 6, 1 < sampleWakeHistoryProbes k 0 := by
  intro k
  fin_cases k <;> simp [sampleWakeHistoryProbes_eq] <;> norm_num

/-- The illustrative `sampleWakeHistoryProbes` configuration satisfies `ValidWakeProbes`. -/
theorem validWakeProbes_sampleWakeHistoryProbes : ValidWakeProbes sampleWakeHistoryProbes := by
  refine ⟨fun i j hij ↦ ?_, fun k ↦
    ⟨sampleWakeHistoryProbes_mem_fullFlowDomain k, sampleWakeHistoryProbes_downstream k⟩⟩
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hij
  fin_cases i <;> fin_cases j <;> simp [sampleWakeHistoryProbes_eq] at h0 ⊢ <;> norm_num at h0

end Papers.arxiv_2302_00807

end
