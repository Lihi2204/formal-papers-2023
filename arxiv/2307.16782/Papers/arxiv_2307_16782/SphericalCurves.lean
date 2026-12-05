module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Aykut Has, Beyhan
   Yilmaz, "A non-Newtonian approach in differential geometry of curves: multiplicative
   rectifying curves", arXiv:2307.16782 (arXiv:2307.16782v1), https://arxiv.org/abs/2307.16782.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16782.FrenetPlanes

import PaperLib.Geometry.DifferentialGeometry.CurveExistence
import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Multiplicative Fundamental Theorem of Space Curves and Spherical Curves

This module formalizes Section 3 (lines 295–407) of `arXiv:2307.16782v1` in $\mathbb{E}_*^3$
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Fundamental Theorem of Space Curves in $\mathbb{E}_*^3$**: Cauchy initial-value uniqueness,
   existence for prescribed $C^1_*$ positive multiplicative curvature and continuous
   multiplicative torsion (both initial-value and interval forms), uniqueness up to proper
   multiplicative rigid motion, and a counterexample showing that uniqueness fails without
   prescribed initial data.
2. **Regularity helpers**: $C^1_*$ regularity of $\kappa$ and multiplicative differentiability of
   the principal normal $\mathbf{n}$ for $C^3_*$ unit-speed space curves with $\kappa \neq 0_*$.
3. **Multiplicative spherical curves (Proposition `\ref{prop1}`)**: vector, classical coordinate,
   and radius characterizations for twisted spherical curves centered at $\mathbf{0}_*$, together
   with the planar ($\tau = 0_*$) specialization, sharp repair via osculating-plane passage
   through $\mathbf{0}_*$, and explicit counterexamples.
4. **Multiplicative great circle**: the equator $\Gamma \cap \mathbb{S}_*^2$ (`mulGreatCircle`),
   its unit-speed parametrization, $\kappa = 1_*$, $\tau = 0_*$, principal normal, and
   $\mathbf{x}(s) = e^{-1} \cdot_* \mathbf{n}(s)$.

## Main declarations

* `eqOn_mulUnitSpeed_curve_of_mulCurvature_torsion_ivp`,
  `exists_mulUnitSpeed_curve_of_mulCurvature_torsion_ivp`,
  `exists_mulUnitSpeed_curve_of_mulCurvature_torsion_on_Ioo`,
  `existsUnique_properMulRigidMotion_of_frenet_eqOn_Ioo`,
  `counterexample_existence_not_unique_without_ivp`: Fundamental Theorem of Space Curves in
  $\mathbb{E}_*^3$ and initial-data counterexample.
* `mulCurvature_mulContDiffOn_one_of_unitSpeed`, `mulPrincipalNormal_mulVecDifferentiableAt`:
  differentiability of curvature and principal normal.
* `mulTanComp_eq_zero_of_isMulSphericalOn`, `mulPrinNormComp_eq_neg_one_div_of_isMulSphericalOn`,
  `mulBinormComp_eq_of_isMulSphericalOn_twisted`, `eq_of_isMulSphericalOn_twisted`,
  `mulLog_mulDeriv_neg_one_div_mulCurvature`, `val_coord_of_isMulSphericalOn_twisted`,
  `radius_eq_of_isMulSphericalOn_twisted`, `log_radius_sq_eq_of_isMulSphericalOn_twisted`,
  `eq_of_isMulSphericalOn_torsion_zero`: Proposition `\ref{prop1}` and spherical consequences.
* `mulGreatCircle`, `range_mulGreatCircle`, `isMulUnitSpeedOn_mulGreatCircle`,
  `mulCurvature_mulGreatCircle`, `mulTorsion_mulGreatCircle`, `mulPrincipalNormal_mulGreatCircle`,
  `mulGreatCircle_eq_neg_one_smul_mulPrincipalNormal`: multiplicative great circle example.
* `counterexample_prop1_classical_exp_typo`, `counterexample_torsion_zero_spherical_small_circle`:
  explicit spherical counterexamples to the compiled source discrepancies in Section 3.

## Source correspondence

* `Manuscript-Aydin,Has,Yilmaz.tex`:
  * Section 3, Existence & Uniqueness Theorems (lines 295–301):
    `eqOn_mulUnitSpeed_curve_of_mulCurvature_torsion_ivp`,
    `exists_mulUnitSpeed_curve_of_mulCurvature_torsion_ivp`,
    `exists_mulUnitSpeed_curve_of_mulCurvature_torsion_on_Ioo`,
    `existsUnique_properMulRigidMotion_of_frenet_eqOn_Ioo`.
  * `\label{prop1}`, lines 332–396: `eq_of_isMulSphericalOn_twisted`,
    `val_coord_of_isMulSphericalOn_twisted`, `radius_eq_of_isMulSphericalOn_twisted`,
    `log_radius_sq_eq_of_isMulSphericalOn_twisted`, `eq_of_isMulSphericalOn_torsion_zero`.
  * Lines 398–407, `\label{fig4}`: `mulGreatCircle`, `range_mulGreatCircle`,
    `mulCurvature_mulGreatCircle`, `mulPrincipalNormal_mulGreatCircle`,
    `mulGreatCircle_eq_neg_one_smul_mulPrincipalNormal`.

## Formalization Notes

* Section 3, Existence Theorem (lines 295–297): literal uniqueness fails without prescribing
  initial position and right-handed Frenet frame; see
  `counterexample_existence_not_unique_without_ivp`.
* Section 3, `\label{prop1}` and spherical radius formula (lines 339 and 389–390): the classical
  exponential formulas write `(-1 / \log \kappa(s))^*` and `e^{s(-1 / \log \kappa(s))'}` in place
  of `\log((e^{-1} /_* \kappa(s))^*) = s(-1 / \log \kappa(s))'`; see
  `counterexample_prop1_classical_exp_typo`.
* Section 3, vanishing-torsion spherical remark (lines 393–396): $\tau = 0_*$ on
  $\mathbb{S}_*^2(0_*, r)$ implies $\kappa$ and $\langle \mathbf{x}, \mathbf{b} \rangle_*$ are
  constant, not $\langle \mathbf{x}, \mathbf{b} \rangle_* = 0_*$; the conclusion
  $\mathbf{x} = (e^{-1} /_* \kappa) \cdot_* \mathbf{n}$ holds iff the osculating plane passes
  through $\mathbf{0}_*$ (`0 ∈ mulOsculatingPlane x s₀`) and fails on multiplicative small
  circles; see `eq_of_isMulSphericalOn_torsion_zero` and
  `counterexample_torsion_zero_spherical_small_circle`.
-/

public section

namespace Papers.arxiv_2307_16782

open Filter Set WithLp
open scoped EuclideanSpace RealInnerProductSpace Topology

/-! ### 1. Multiplicative Fundamental Theorem of Space Curves -/

section FundamentalTheorem

/-- Cauchy initial-value uniqueness in $\mathbb{E}_*^3$: two $C^3_*$ unit-speed space curves on
$(p, q)$ with matching strictly positive curvature, matching torsion, and identical position,
tangent, and principal normal at $s_0 \in (p, q)$ coincide everywhere on $(p, q)$. -/
theorem eqOn_mulUnitSpeed_curve_of_mulCurvature_torsion_ivp
    {p q s₀ : MulReal} (hs₀ : s₀ ∈ Set.Ioo p q)
    {γ₁ γ₂ : MulReal → MulEuclideanSpace 3}
    (hγ₁ : MulVecContDiffOn 3 γ₁ (Set.Ioo p q))
    (hγ₂ : MulVecContDiffOn 3 γ₂ (Set.Ioo p q))
    (hs₁ : IsMulUnitSpeedOn γ₁ (Set.Ioo p q))
    (hs₂ : IsMulUnitSpeedOn γ₂ (Set.Ioo p q))
    (hκpos : ∀ s ∈ Set.Ioo p q, 0 < mulCurvature γ₁ s)
    (hκeq : ∀ s ∈ Set.Ioo p q, mulCurvature γ₁ s = mulCurvature γ₂ s)
    (hτeq : ∀ s ∈ Set.Ioo p q, mulTorsion γ₁ s = mulTorsion γ₂ s)
    (hp₀ : γ₁ s₀ = γ₂ s₀)
    (ht₀ : mulTangent γ₁ s₀ = mulTangent γ₂ s₀)
    (hn₀ : mulPrincipalNormal γ₁ s₀ = mulPrincipalNormal γ₂ s₀) :
    ∀ s ∈ Set.Ioo p q, γ₁ s = γ₂ s := by
  have hX₁ := (mulVecContDiffOn_Ioo_iff 3 γ₁ p q).mp hγ₁
  have hX₂ := (mulVecContDiffOn_Ioo_iff 3 γ₂ p q).mp hγ₂
  have hu₁ : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q), ‖deriv (toEuclideanCurve γ₁) u‖ = 1 :=
    fun u hu ↦ by
      have h := (isMulUnitSpeedOn_iff_euclidean
        (fun s hs ↦ hγ₁.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs)).mp hs₁
        (mulOfReal u) (mem_Ioo_of_mulLog hu)
      rwa [mulLog_mulOfReal] at h
  have hu₂ : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q), ‖deriv (toEuclideanCurve γ₂) u‖ = 1 :=
    fun u hu ↦ by
      have h := (isMulUnitSpeedOn_iff_euclidean
        (fun s hs ↦ hγ₂.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs)).mp hs₂
        (mulOfReal u) (mem_Ioo_of_mulLog hu)
      rwa [mulLog_mulOfReal] at h
  have hκposX : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q),
      0 < InnerProductGeometry.frenetCurvature (toEuclideanCurve γ₁) u := fun u hu ↦ by
    have h := hκpos (mulOfReal u) (mem_Ioo_of_mulLog hu)
    rwa [← mulLog_lt_iff, mulLog_zero, mulLog_mulCurvature, mulLog_mulOfReal] at h
  have hκeqX : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q),
      InnerProductGeometry.frenetCurvature (toEuclideanCurve γ₁) u =
        InnerProductGeometry.frenetCurvature (toEuclideanCurve γ₂) u := fun u hu ↦ by
    have h := congrArg mulLog (hκeq (mulOfReal u) (mem_Ioo_of_mulLog hu))
    simpa [mulLog_mulCurvature] using h
  have hτeqX : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q),
      InnerProductGeometry.frenetTorsion (toEuclideanCurve γ₁) u =
        InnerProductGeometry.frenetTorsion (toEuclideanCurve γ₂) u := fun u hu ↦ by
    have h := congrArg mulLog (hτeq (mulOfReal u) (mem_Ioo_of_mulLog hu))
    simpa [mulLog_mulTorsion] using h
  have hp₀X : toEuclideanCurve γ₁ (mulLog s₀) = toEuclideanCurve γ₂ (mulLog s₀) := by
    simp [toEuclideanCurve_mulLog, hp₀]
  have ht₀X : InnerProductGeometry.curveTangent (toEuclideanCurve γ₁) (mulLog s₀) =
      InnerProductGeometry.curveTangent (toEuclideanCurve γ₂) (mulLog s₀) := by
    simpa [toEuclidean_mulTangent] using congrArg toEuclidean ht₀
  have hn₀X : InnerProductGeometry.principalNormal (toEuclideanCurve γ₁) (mulLog s₀) =
      InnerProductGeometry.principalNormal (toEuclideanCurve γ₂) (mulLog s₀) := by
    simpa [toEuclidean_mulPrincipalNormal] using congrArg toEuclidean hn₀
  have heq := InnerProductGeometry.eqOn_unitSpeed_curve_of_curvature_torsion_ivp
    (mulLog_mem_Ioo hs₀) hX₁ hX₂ hu₁ hu₂ hκposX hκeqX hτeqX hp₀X ht₀X hn₀X
  intro s hs
  have h := heq (mulLog s) (mulLog_mem_Ioo hs)
  simp only [toEuclideanCurve_mulLog, toEuclidean_inj] at h
  exact h

/-- Existence part of the multiplicative Fundamental Theorem of Space Curves for the Cauchy
initial-value problem on $(p, q)$. -/
theorem exists_mulUnitSpeed_curve_of_mulCurvature_torsion_ivp
    {p q s₀ : MulReal} (hs₀ : s₀ ∈ Set.Ioo p q)
    {f g : MulReal → MulReal}
    (hf : MulContDiffOn 1 f (Set.Ioo p q)) (hf_pos : ∀ s ∈ Set.Ioo p q, 0 < f s)
    (hg : ContinuousOn g (Set.Ioo p q))
    (p₀ : MulEuclideanSpace 3) {t₀ n₀ b₀ : MulEuclideanSpace 3}
    (hf₀ : IsMulRightHandedFrame t₀ n₀ b₀) :
    ∃ γ : MulReal → MulEuclideanSpace 3,
      MulVecContDiffOn 3 γ (Set.Ioo p q) ∧
      IsMulUnitSpeedOn γ (Set.Ioo p q) ∧
      γ s₀ = p₀ ∧
      mulTangent γ s₀ = t₀ ∧
      mulPrincipalNormal γ s₀ = n₀ ∧
      mulBinormal γ s₀ = b₀ ∧
      (∀ s ∈ Set.Ioo p q, mulCurvature γ s = f s) ∧
      (∀ s ∈ Set.Ioo p q, mulTorsion γ s = g s) := by
  let κ : ℝ → ℝ := fun u ↦ mulLog (f (mulOfReal u))
  let τ : ℝ → ℝ := fun u ↦ mulLog (g (mulOfReal u))
  have hκ : ContDiffOn ℝ 1 κ (Set.Ioo (mulLog p) (mulLog q)) := by
    simpa [mulContDiffOn_def, mulLog_image_Ioo] using hf
  have hκ_pos : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q), 0 < κ u := fun u hu ↦ by
    have h := hf_pos (mulOfReal u) (mem_Ioo_of_mulLog hu)
    rwa [← mulLog_lt_iff, mulLog_zero] at h
  have hτ : ContinuousOn τ (Set.Ioo (mulLog p) (mulLog q)) :=
    (PaperLib.NonNewtonianReal.isometry_toReal _).continuous.comp_continuousOn
      (hg.comp (PaperLib.NonNewtonianReal.isometry_ofReal _).continuous.continuousOn
        fun u hu ↦ mem_Ioo_of_mulLog hu)
  obtain ⟨X, hX_cd, hX_unit, hXp, hXt, hXn, hXb, hXκ, hXτ⟩ :=
    InnerProductGeometry.exists_unitSpeed_curve_of_curvature_torsion_ivp
      (mulLog_mem_Ioo hs₀) hκ hκ_pos hτ (toEuclidean p₀)
      ((isMulRightHandedFrame_iff_euclidean t₀ n₀ b₀).mp hf₀)
  let γ : MulReal → MulEuclideanSpace 3 := ofEuclideanCurve X
  have hγ_cd : MulVecContDiffOn 3 γ (Set.Ioo p q) := by
    rwa [mulVecContDiffOn_Ioo_iff, toEuclideanCurve_ofEuclideanCurve]
  refine ⟨γ, hγ_cd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isMulUnitSpeedOn_iff_euclidean
      (fun s hs ↦ hγ_cd.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs)]
    intro s hs; rw [toEuclideanCurve_ofEuclideanCurve]
    exact hX_unit (mulLog s) (mulLog_mem_Ioo hs)
  · rw [← toEuclidean_inj, toEuclidean_ofEuclideanCurve]; exact hXp
  · rw [← toEuclidean_inj, toEuclidean_mulTangent, toEuclideanCurve_ofEuclideanCurve]; exact hXt
  · rw [← toEuclidean_inj, toEuclidean_mulPrincipalNormal, toEuclideanCurve_ofEuclideanCurve]
    exact hXn
  · rw [← toEuclidean_inj, toEuclidean_mulBinormal, toEuclideanCurve_ofEuclideanCurve]; exact hXb
  · intro s hs
    rw [← mulLog_inj, mulLog_mulCurvature, toEuclideanCurve_ofEuclideanCurve]
    simpa [κ, mulOfReal_mulLog] using hXκ (mulLog s) (mulLog_mem_Ioo hs)
  · intro s hs
    rw [← mulLog_inj, mulLog_mulTorsion, toEuclideanCurve_ofEuclideanCurve]
    simpa [τ, mulOfReal_mulLog] using hXτ (mulLog s) (mulLog_mem_Ioo hs)

/-- Unconditional existence of a $C^3_*$ unit-speed space curve on $(p, q)$ realizing prescribed
$C^1_*$ positive multiplicative curvature and continuous multiplicative torsion. -/
theorem exists_mulUnitSpeed_curve_of_mulCurvature_torsion_on_Ioo
    {p q : MulReal} (hpq : p < q) {f g : MulReal → MulReal}
    (hf : MulContDiffOn 1 f (Set.Ioo p q)) (hf_pos : ∀ s ∈ Set.Ioo p q, 0 < f s)
    (hg : ContinuousOn g (Set.Ioo p q)) :
    ∃ γ : MulReal → MulEuclideanSpace 3,
      MulVecContDiffOn 3 γ (Set.Ioo p q) ∧
      IsMulUnitSpeedOn γ (Set.Ioo p q) ∧
      (∀ s ∈ Set.Ioo p q, mulCurvature γ s = f s) ∧
      (∀ s ∈ Set.Ioo p q, mulTorsion γ s = g s) := by
  let s₀ : MulReal := mulOfReal ((mulLog p + mulLog q) / 2)
  have hs₀ : s₀ ∈ Set.Ioo p q := by
    have hlog := mulLog_lt_iff.mpr hpq
    exact ⟨mulLog_lt_iff.mp (by dsimp [s₀]; rw [mulLog_mulOfReal]; linarith),
      mulLog_lt_iff.mp (by dsimp [s₀]; rw [mulLog_mulOfReal]; linarith)⟩
  obtain ⟨γ, hγ, hunit, _, _, _, _, hκ, hτ⟩ :=
    exists_mulUnitSpeed_curve_of_mulCurvature_torsion_ivp hs₀ hf hf_pos hg 0
      isMulRightHandedFrame_stdBasis
  exact ⟨γ, hγ, hunit, hκ, hτ⟩

/-- Uniqueness up to proper multiplicative rigid motion (Section 3, Theorem [Uniqueness]):
two $C^3_*$ unit-speed space curves on $(p, q)$ with equal strictly positive curvature and equal
torsion differ by a unique proper multiplicative rigid motion. -/
theorem existsUnique_properMulRigidMotion_of_frenet_eqOn_Ioo
    {p q s₀ : MulReal} (hs₀ : s₀ ∈ Set.Ioo p q)
    {x y : MulReal → MulEuclideanSpace 3}
    (hx : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hy : MulVecContDiffOn 3 y (Set.Ioo p q))
    (hsx : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hsy : IsMulUnitSpeedOn y (Set.Ioo p q))
    (hκpos : ∀ s ∈ Set.Ioo p q, 0 < mulCurvature x s)
    (hκeq : ∀ s ∈ Set.Ioo p q, mulCurvature x s = mulCurvature y s)
    (hτeq : ∀ s ∈ Set.Ioo p q, mulTorsion x s = mulTorsion y s) :
    ∃! F : MulEuclideanSpace 3 → MulEuclideanSpace 3,
      IsProperMulRigidMotion F ∧ ∀ s ∈ Set.Ioo p q, y s = F (x s) := by
  have hX := (mulVecContDiffOn_Ioo_iff 3 x p q).mp hx
  have hY := (mulVecContDiffOn_Ioo_iff 3 y p q).mp hy
  have huX : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q), ‖deriv (toEuclideanCurve x) u‖ = 1 :=
    fun u hu ↦ by
      have h := (isMulUnitSpeedOn_iff_euclidean
        (fun s hs ↦ hx.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs)).mp hsx
        (mulOfReal u) (mem_Ioo_of_mulLog hu)
      rwa [mulLog_mulOfReal] at h
  have huY : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q), ‖deriv (toEuclideanCurve y) u‖ = 1 :=
    fun u hu ↦ by
      have h := (isMulUnitSpeedOn_iff_euclidean
        (fun s hs ↦ hy.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs)).mp hsy
        (mulOfReal u) (mem_Ioo_of_mulLog hu)
      rwa [mulLog_mulOfReal] at h
  have hκposX : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q),
      0 < InnerProductGeometry.frenetCurvature (toEuclideanCurve x) u := fun u hu ↦ by
    have h := hκpos (mulOfReal u) (mem_Ioo_of_mulLog hu)
    rwa [← mulLog_lt_iff, mulLog_zero, mulLog_mulCurvature, mulLog_mulOfReal] at h
  have hκeqX : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q),
      InnerProductGeometry.frenetCurvature (toEuclideanCurve x) u =
        InnerProductGeometry.frenetCurvature (toEuclideanCurve y) u := fun u hu ↦ by
    have h := congrArg mulLog (hκeq (mulOfReal u) (mem_Ioo_of_mulLog hu))
    simpa [mulLog_mulCurvature] using h
  have hτeqX : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q),
      InnerProductGeometry.frenetTorsion (toEuclideanCurve x) u =
        InnerProductGeometry.frenetTorsion (toEuclideanCurve y) u := fun u hu ↦ by
    have h := congrArg mulLog (hτeq (mulOfReal u) (mem_Ioo_of_mulLog hu))
    simpa [mulLog_mulTorsion] using h
  obtain ⟨⟨L, c⟩, ⟨hdet, hXY⟩, huniq⟩ :=
    InnerProductGeometry.existsUnique_rigidMotion_of_frenet_eqOn_Ioo
      (mulLog_mem_Ioo hs₀) hX hY huX huY hκposX hκeqX hτeqX
  let F : MulEuclideanSpace 3 → MulEuclideanSpace 3 := fun v ↦ ofEuclidean (L (toEuclidean v) + c)
  have hF_prop : IsProperMulRigidMotion F := by
    rw [isProperMulRigidMotion_iff_euclidean]
    refine ⟨L, ofEuclidean c, hdet, fun v ↦ ?_⟩
    rw [← toEuclidean_inj, toEuclidean_add, toEuclidean_ofEuclidean, toEuclidean_ofEuclidean]
    simp
  have hF_eq : ∀ s ∈ Set.Ioo p q, y s = F (x s) := fun s hs ↦ by
    rw [← toEuclidean_inj]
    simpa [F, toEuclideanCurve_mulLog] using hXY (mulLog s) (mulLog_mem_Ioo hs)
  refine ⟨F, ⟨hF_prop, hF_eq⟩, ?_⟩
  rintro G ⟨hG_prop, hG_eq⟩
  obtain ⟨L', b', hdet', hG_repr⟩ := (isProperMulRigidMotion_iff_euclidean G).mp hG_prop
  have hXY' : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q),
      toEuclideanCurve y u = L' (toEuclideanCurve x u) + toEuclidean b' := fun u hu ↦ by
    have h := congrArg toEuclidean (hG_eq (mulOfReal u) (mem_Ioo_of_mulLog hu))
    simpa [toEuclideanCurve_def, hG_repr] using h
  have hpair : (L', toEuclidean b') = (L, c) := huniq (L', toEuclidean b') ⟨hdet', hXY'⟩
  have hL_eq : L' = L := congrArg Prod.fst hpair
  have hc_eq : toEuclidean b' = c := congrArg Prod.snd hpair
  funext v
  rw [hG_repr v, hL_eq, ← toEuclidean_inj, toEuclidean_add, toEuclidean_ofEuclidean, hc_eq]
  simp [F]

/-- Counterexample to literal uniqueness without initial data in Theorem [Existence]
(Section 3, lines 295–297): distinct global $C^3_*$ unit-speed space curves share constant
$\kappa = 1_*$ and $\tau = 1_*$. -/
theorem counterexample_existence_not_unique_without_ivp :
    ∃ γ₁ γ₂ : MulReal → MulEuclideanSpace 3,
      MulVecContDiffOn 3 γ₁ Set.univ ∧ MulVecContDiffOn 3 γ₂ Set.univ ∧
      IsMulUnitSpeedOn γ₁ Set.univ ∧ IsMulUnitSpeedOn γ₂ Set.univ ∧
      (∀ s : MulReal, mulCurvature γ₁ s = 1) ∧ (∀ s : MulReal, mulCurvature γ₂ s = 1) ∧
      (∀ s : MulReal, mulTorsion γ₁ s = 1) ∧ (∀ s : MulReal, mulTorsion γ₂ s = 1) ∧
      γ₁ ≠ γ₂ := by
  obtain ⟨X₁, X₂, hX₁, hX₂, hu₁, hu₂, hκ₁, hκ₂, hτ₁, hτ₂, hne⟩ :=
    InnerProductGeometry.exists_ne_unitSpeed_curves_same_curvature_torsion
  let γ₁ : MulReal → MulEuclideanSpace 3 := ofEuclideanCurve X₁
  let γ₂ : MulReal → MulEuclideanSpace 3 := ofEuclideanCurve X₂
  have hγ₁ : MulVecContDiffOn 3 γ₁ Set.univ := by
    rw [mulVecContDiffOn_ofEuclideanCurve_iff, mulLog_image_univ, contDiffOn_univ]; exact hX₁
  have hγ₂ : MulVecContDiffOn 3 γ₂ Set.univ := by
    rw [mulVecContDiffOn_ofEuclideanCurve_iff, mulLog_image_univ, contDiffOn_univ]; exact hX₂
  refine ⟨γ₁, γ₂, hγ₁, hγ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isMulUnitSpeedOn_iff_euclidean
      (fun s _ ↦ hγ₁.mulVecDifferentiableAt isOpen_univ (by norm_num) trivial)]
    intro s _; rw [toEuclideanCurve_ofEuclideanCurve]; exact hu₁ (mulLog s)
  · rw [isMulUnitSpeedOn_iff_euclidean
      (fun s _ ↦ hγ₂.mulVecDifferentiableAt isOpen_univ (by norm_num) trivial)]
    intro s _; rw [toEuclideanCurve_ofEuclideanCurve]; exact hu₂ (mulLog s)
  · intro s; rw [← mulLog_inj, mulLog_mulCurvature, toEuclideanCurve_ofEuclideanCurve, mulLog_one]
    exact hκ₁ (mulLog s)
  · intro s; rw [← mulLog_inj, mulLog_mulCurvature, toEuclideanCurve_ofEuclideanCurve, mulLog_one]
    exact hκ₂ (mulLog s)
  · intro s; rw [← mulLog_inj, mulLog_mulTorsion, toEuclideanCurve_ofEuclideanCurve, mulLog_one]
    exact hτ₁ (mulLog s)
  · intro s; rw [← mulLog_inj, mulLog_mulTorsion, toEuclideanCurve_ofEuclideanCurve, mulLog_one]
    exact hτ₂ (mulLog s)
  · intro heq; apply hne
    calc X₁ = toEuclideanCurve γ₁ := (toEuclideanCurve_ofEuclideanCurve X₁).symm
      _ = toEuclideanCurve γ₂ := congrArg toEuclideanCurve heq
      _ = X₂ := toEuclideanCurve_ofEuclideanCurve X₂

end FundamentalTheorem

/-! ### 2. Regularity and Differentiability Helpers for $C^3_*$ Unit-Speed Curves -/

section SphericalRegularityHelpers

private lemma hasMulDerivAt_congr_on_Ioo {f g : MulReal → MulReal} {g' p q s : MulReal}
    (hs : s ∈ Set.Ioo p q) (heq : ∀ u ∈ Set.Ioo p q, f u = g u) (hg : HasMulDerivAt g g' s) :
    HasMulDerivAt f g' s := by
  rw [hasMulDerivAt_iff_hasDerivAt_log] at hg ⊢
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds (mulLog_mem_Ioo hs)] with u hu
  rw [heq (mulOfReal u) (mem_Ioo_of_mulLog hu)]

/-- For a $C^3_*$ unit-speed space curve $x$ on $(p, q)$ with nonvanishing curvature, the
multiplicative curvature $\kappa_x$ is $C^1_*$ on $(p, q)$. -/
theorem mulCurvature_mulContDiffOn_one_of_unitSpeed
    {x : MulReal → MulEuclideanSpace 3} {p q : MulReal}
    (hx : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hκ : ∀ s ∈ Set.Ioo p q, mulCurvature x s ≠ 0) :
    MulContDiffOn 1 (mulCurvature x) (Set.Ioo p q) := by
  rw [mulContDiffOn_def, mulLog_image_Ioo]
  let X := toEuclideanCurve x
  have hX : ContDiffOn ℝ 3 X (Set.Ioo (mulLog p) (mulLog q)) :=
    (mulVecContDiffOn_Ioo_iff 3 x p q).mp hx
  have hd1 : ContDiffOn ℝ 2 (deriv X) (Set.Ioo (mulLog p) (mulLog q)) :=
    hX.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd2 : ContDiffOn ℝ 1 (deriv (deriv X)) (Set.Ioo (mulLog p) (mulLog q)) :=
    hd1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hunitX : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q), ‖deriv X u‖ = 1 := fun u hu ↦ by
    have h := (isMulUnitSpeedOn_iff_euclidean
      (fun s hs ↦ hx.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs)).mp hunit
      (mulOfReal u) (mem_Ioo_of_mulLog hu)
    rwa [mulLog_mulOfReal] at h
  have hκ_eq : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q),
      mulLog (mulCurvature x (mulOfReal u)) = ‖deriv (deriv X) u‖ := fun u hu ↦ by
    have hev : ∀ᶠ r in 𝓝 u, ‖deriv X r‖ = 1 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) hunitX
    have hX2 : ContDiffAt ℝ 2 X u := (hX.contDiffAt (isOpen_Ioo.mem_nhds hu)).of_le (by norm_num)
    rw [mulLog_mulCurvature, mulLog_mulOfReal]
    exact InnerProductGeometry.frenetCurvature_of_unitSpeed hX2 hev
  have hne : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q), deriv (deriv X) u ≠ 0 := fun u hu h0 ↦ by
    have hk := hκ (mulOfReal u) (mem_Ioo_of_mulLog hu)
    apply hk; rw [← mulLog_inj, mulLog_zero, hκ_eq u hu, h0, norm_zero]
  exact (hd2.norm ℝ hne).congr hκ_eq

/-- For a $C^3_*$ unit-speed space curve $x$ on $(p, q)$ with nonvanishing curvature,
`mulCurvature x` is multiplicatively differentiable at every $s \in (p, q)$. -/
theorem mulCurvature_mulDifferentiableAt_of_unitSpeed
    {x : MulReal → MulEuclideanSpace 3} {p q s : MulReal}
    (hx : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hκ : ∀ u ∈ Set.Ioo p q, mulCurvature x u ≠ 0) (hs : s ∈ Set.Ioo p q) :
    MulDifferentiableAt (mulCurvature x) s :=
  (mulCurvature_mulContDiffOn_one_of_unitSpeed hx hunit hκ).mulDifferentiableAt
    isOpen_Ioo le_rfl hs

/-- For a $C^3_*$ space curve $x$ on $(p, q)$ with `mulCurvature x s ≠ 0`, the multiplicative
principal normal `mulPrincipalNormal x` is multiplicatively differentiable at $s$. -/
theorem mulPrincipalNormal_mulVecDifferentiableAt
    {x : MulReal → MulEuclideanSpace 3} {p q s : MulReal}
    (hx : MulVecContDiffOn 3 x (Set.Ioo p q)) (hs : s ∈ Set.Ioo p q)
    (hκ : mulCurvature x s ≠ 0) :
    MulVecDifferentiableAt (mulPrincipalNormal x) s :=
  (hasMulVecDerivAt_mulPrincipalNormal isOpen_Ioo hx hs
    ((mulCurvature_pos_iff_ne_zero x s).mpr hκ)).mulVecDifferentiableAt

end SphericalRegularityHelpers

/-! ### 3. Proposition `\ref{prop1}` and Multiplicative Spherical Curve Identities -/

section SphericalCurvesProp1

/-- On any open interval $(p, q)$, a $C^1_*$ unit-speed curve lying on a multiplicative sphere
centered at $\mathbf{0}_*$ has vanishing multiplicative tangential component. -/
theorem mulTanComp_eq_zero_of_isMulSphericalOn
    {x : MulReal → MulEuclideanSpace 3} {p q r s : MulReal}
    (hx : MulVecContDiffOn 1 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hsph : IsMulSphericalOn x (Set.Ioo p q) 0 r) (hs : s ∈ Set.Ioo p q) :
    mulTanComp x s = 0 := by
  have hconst : ∀ u ∈ Set.Ioo p q, mulInner (x u) (x u) = r ^ 2 := fun u hu ↦ by
    have hnorm := (isMulSphericalOn_iff_mulNorm x (Set.Ioo p q) 0 r).mp hsph u hu
    rw [sub_zero] at hnorm; rw [← mulNorm_sq, hnorm]
  have hd_zero : HasMulDerivAt (fun u ↦ mulInner (x u) (x u)) 0 s :=
    hasMulDerivAt_congr_on_Ioo hs hconst (hasMulDerivAt_const (r ^ 2) s)
  have hxs := (hx.mulVecDifferentiableAt isOpen_Ioo le_rfl hs).hasMulVecDerivAt
  have hd_inner := hasMulDerivAt_mulInner hxs hxs
  have hsum : mulInner (mulVecDeriv x s) (x s) + mulInner (x s) (mulVecDeriv x s) = 0 :=
    hd_inner.unique hd_zero
  rw [mulInner_comm (mulVecDeriv x s) (x s), ← two_mul] at hsum
  have hperp := (mul_eq_zero.mp hsum).resolve_left two_ne_zero
  rw [mulTanComp_def, mulTangent_of_unitSpeed
    (hx.mulVecDifferentiableAt isOpen_Ioo le_rfl hs) (hunit s hs)]
  exact hperp

/-- For a $C^2_*$ unit-speed spherical curve centered at $\mathbf{0}_*$ with
$0_* < \kappa(s)$, $\langle \mathbf{x}(s), \mathbf{n}(s) \rangle_* = e^{-1} /_* \kappa(s)$. -/
theorem mulPrinNormComp_eq_neg_one_div_of_isMulSphericalOn
    {x : MulReal → MulEuclideanSpace 3} {p q r s : MulReal}
    (hx : MulVecContDiffOn 2 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hsph : IsMulSphericalOn x (Set.Ioo p q) 0 r)
    (hs : s ∈ Set.Ioo p q) (hκ : 0 < mulCurvature x s) :
    mulPrinNormComp x s = (-1 : MulReal) / mulCurvature x s := by
  have htan_zero : ∀ u ∈ Set.Ioo p q, mulTanComp x u = 0 := fun u hu ↦
    mulTanComp_eq_zero_of_isMulSphericalOn (hx.of_le (by norm_num)) hunit hsph hu
  have hd_zero : HasMulDerivAt (mulTanComp x) 0 s :=
    hasMulDerivAt_congr_on_Ioo hs htan_zero (hasMulDerivAt_const 0 s)
  have hx1 : MulVecDifferentiableAt x s := hx.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs
  have ht_deriv := hasMulVecDerivAt_mulTangent isOpen_Ioo hx hs (hunit.isMulRegularOn s hs)
  have hd_inner := hasMulDerivAt_mulInner hx1.hasMulVecDerivAt ht_deriv
  have hval : mulInner (mulVecDeriv x s) (mulTangent x s) +
      mulInner (x s) ((mulNorm (mulVecDeriv x s) * mulCurvature x s) • mulPrincipalNormal x s) =
      0 :=
    hd_inner.unique hd_zero
  rw [mulTangent_of_unitSpeed hx1 (hunit s hs), ← mulNorm_sq, hunit s hs, one_pow, one_mul,
    mulInner_smul_right, ← mulPrinNormComp_def] at hval
  exact eq_div_of_mul_eq hκ.ne' (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_right hval)

/-- Fundamental differential relation on a multiplicative sphere centered at $\mathbf{0}_*$:
$(e^{-1} /_* \kappa(s))^* = \tau(s) \cdot_* \langle \mathbf{x}(s), \mathbf{b}(s) \rangle_*$. -/
theorem mulDeriv_neg_one_div_mulCurvature_eq_mulTorsion_mul_mulBinormComp
    {x : MulReal → MulEuclideanSpace 3} {p q r s : MulReal}
    (hx : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hsph : IsMulSphericalOn x (Set.Ioo p q) 0 r)
    (hκ : ∀ u ∈ Set.Ioo p q, 0 < mulCurvature x u) (hs : s ∈ Set.Ioo p q) :
    mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s =
      mulTorsion x s * mulBinormComp x s := by
  have hne : ∀ u ∈ Set.Ioo p q, mulCurvature x u ≠ 0 := fun u hu ↦ (hκ u hu).ne'
  have hκ_diff := mulCurvature_mulDifferentiableAt_of_unitSpeed hx hunit hne hs
  have hf_has : HasMulDerivAt (fun u ↦ (-1 : MulReal) / mulCurvature x u)
      (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s) s :=
    ((hasMulDerivAt_const (-1 : MulReal) s).div hκ_diff.hasMulDerivAt
      (hne s hs)).mulDifferentiableAt.hasMulDerivAt
  have heq : ∀ u ∈ Set.Ioo p q,
      mulPrinNormComp x u = (-1 : MulReal) / mulCurvature x u := fun u hu ↦
    mulPrinNormComp_eq_neg_one_div_of_isMulSphericalOn (hx.of_le (by norm_num)) hunit hsph hu
      (hκ u hu)
  have hd_lhs := hasMulDerivAt_congr_on_Ioo hs heq hf_has
  have hx1 : MulVecDifferentiableAt x s := hx.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs
  have hn_deriv := hasMulVecDerivAt_mulPrincipalNormal isOpen_Ioo hx hs (hκ s hs)
  have hd_rhs := hasMulDerivAt_mulInner hx1.hasMulVecDerivAt hn_deriv
  have hres := hd_lhs.unique hd_rhs
  have hf := isMulRightHandedFrame_frenet (hκ s hs)
  have ht_eq := mulTangent_of_unitSpeed hx1 (hunit s hs)
  rw [hunit s hs, one_mul, one_mul, ← ht_eq, hf.mulInner_t_n, zero_add, mulInner_add_right,
    mulInner_smul_right, mulInner_smul_right, ← mulTanComp_def, ← mulBinormComp_def,
    mulTanComp_eq_zero_of_isMulSphericalOn (hx.of_le (by norm_num)) hunit hsph hs,
    mul_zero, zero_add] at hres
  exact hres

/-- For a $C^3_*$ unit-speed twisted spherical curve centered at $\mathbf{0}_*$,
$\langle \mathbf{x}(s), \mathbf{b}(s) \rangle_* = (e^{-1} /_* \kappa(s))^* /_* \tau(s)$. -/
theorem mulBinormComp_eq_of_isMulSphericalOn_twisted
    {x : MulReal → MulEuclideanSpace 3} {p q r s : MulReal}
    (hx : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hsph : IsMulSphericalOn x (Set.Ioo p q) 0 r)
    (htw : IsMulTwistedOn x (Set.Ioo p q)) (hs : s ∈ Set.Ioo p q) :
    mulBinormComp x s =
      mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s / mulTorsion x s := by
  have hκ : ∀ u ∈ Set.Ioo p q, 0 < mulCurvature x u := fun u hu ↦
    (mulCurvature_pos_iff_ne_zero x u).mpr (htw u hu).1
  have hrel := mulDeriv_neg_one_div_mulCurvature_eq_mulTorsion_mul_mulBinormComp
    hx hunit hsph hκ hs
  exact (eq_div_iff (htw s hs).2).mpr (by rw [mul_comm, ← hrel])

/-- **Proposition `\ref{prop1}` (vector form, line 335)**: a $C^3_*$ unit-speed multiplicative
twisted spherical curve centered at $\mathbf{0}_*$ satisfies
$\mathbf{x}(s) = (e^{-1} /_* \kappa(s)) \cdot_* \mathbf{n}(s) +_*
((e^{-1} /_* \kappa(s))^* /_* \tau(s)) \cdot_* \mathbf{b}(s)$. -/
theorem eq_of_isMulSphericalOn_twisted
    {x : MulReal → MulEuclideanSpace 3} {p q r s : MulReal}
    (hx : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hsph : IsMulSphericalOn x (Set.Ioo p q) 0 r)
    (htw : IsMulTwistedOn x (Set.Ioo p q)) (hs : s ∈ Set.Ioo p q) :
    x s = ((-1 : MulReal) / mulCurvature x s) • mulPrincipalNormal x s +
      (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s / mulTorsion x s) •
        mulBinormal x s := by
  have hκ : 0 < mulCurvature x s := (mulCurvature_pos_iff_ne_zero x s).mpr (htw s hs).1
  rw [mul_decomp_eq hκ,
    mulTanComp_eq_zero_of_isMulSphericalOn (hx.of_le (by norm_num)) hunit hsph hs,
    zero_smul, zero_add,
    mulPrinNormComp_eq_neg_one_div_of_isMulSphericalOn (hx.of_le (by norm_num)) hunit hsph hs hκ,
    mulBinormComp_eq_of_isMulSphericalOn_twisted hx hunit hsph htw hs]

/-- Classical logarithmic expression for `mulLog (mulDeriv (fun u ↦ -1 / mulCurvature x u) s)`. -/
theorem mulLog_mulDeriv_neg_one_div_mulCurvature
    (x : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulLog (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s) =
      s.val * deriv (fun t : ℝ ↦
        if ht : 0 < t then -1 / Real.log (mulCurvature x (ofPosReal t ht)).val else 0) s.val := by
  let φ : ℝ → ℝ := fun u ↦ mulLog (((-1 : MulReal) / mulCurvature x (mulOfReal u)))
  let ψ : ℝ → ℝ := fun t ↦
    if ht : 0 < t then -1 / Real.log (mulCurvature x (ofPosReal t ht)).val else 0
  have hψ_exp : ∀ u : ℝ, ψ (Real.exp u) = φ u := fun u ↦ by
    dsimp [ψ, φ]
    split_ifs with h
    · rw [ofPosReal_eq_mulOfReal _ h, Real.log_exp, mulLog_div, mulLog_neg, mulLog_one,
        mulLog_eq_log_val]
    · exact absurd (Real.exp_pos u) h
  have hψ_ev : ψ =ᶠ[𝓝 s.val] (φ ∘ Real.log) := by
    filter_upwards [isOpen_Ioi.mem_nhds (val_pos s)] with t ht
    dsimp [ψ, φ]
    split_ifs with h
    · rw [ofPosReal_eq_mulOfReal t h, mulLog_div, mulLog_neg, mulLog_one, mulLog_eq_log_val]
    · exact absurd ht h
  rw [mulDeriv_def, mulLog_mulOfReal]
  change deriv φ (mulLog s) = s.val * deriv ψ s.val
  by_cases hφ : DifferentiableAt ℝ φ (mulLog s)
  · have hφ' : HasDerivAt φ (deriv φ (mulLog s)) (Real.log s.val) := by
      rw [← mulLog_eq_log_val]; exact hφ.hasDerivAt
    have hψ_has : HasDerivAt ψ (deriv φ (mulLog s) * (s.val)⁻¹) s.val :=
      (hφ'.comp s.val (Real.hasDerivAt_log (val_pos s).ne')).congr_of_eventuallyEq hψ_ev
    rw [hψ_has.deriv, mul_left_comm, mul_inv_cancel₀ (val_pos s).ne', mul_one]
  · have hψ_nd : ¬ DifferentiableAt ℝ ψ s.val := fun hψ ↦ hφ <| by
      have hexp : s.val = Real.exp (mulLog s) := (exp_mulLog s).symm
      rw [hexp] at hψ
      exact (hψ.comp (mulLog s) (Real.hasDerivAt_exp _).differentiableAt).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ (hψ_exp u).symm)
    rw [deriv_zero_of_not_differentiableAt hφ, deriv_zero_of_not_differentiableAt hψ_nd, mul_zero]

/-- **Proposition `\ref{prop1}` (repaired classical coordinate form, line 339)**. -/
theorem val_coord_of_isMulSphericalOn_twisted
    {x : MulReal → MulEuclideanSpace 3} {p q r s : MulReal}
    (hx : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hsph : IsMulSphericalOn x (Set.Ioo p q) 0 r)
    (htw : IsMulTwistedOn x (Set.Ioo p q)) (hs : s ∈ Set.Ioo p q) (i : Fin 3) :
    ((x s).coord i).val =
      Real.exp (-Real.log ((mulPrincipalNormal x s).coord i).val /
          Real.log (mulCurvature x s).val +
        mulLog (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s) *
          Real.log ((mulBinormal x s).coord i).val / Real.log (mulTorsion x s).val) := by
  have hc := congrArg (fun v : MulEuclideanSpace 3 ↦ (v.coord i).val)
    (eq_of_isMulSphericalOn_twisted hx hunit hsph htw hs)
  rw [add_coord, val_add_eq_exp, smul_coord, smul_coord, val_mul_eq_exp, val_mul_eq_exp,
    Real.log_exp, Real.log_exp, ← mulLog_eq_log_val ((-1 : MulReal) / _), mulLog_div, mulLog_neg,
    mulLog_one, mulLog_eq_log_val (mulCurvature x s),
    ← mulLog_eq_log_val (mulDeriv _ _ / _), mulLog_div, mulLog_eq_log_val (mulTorsion x s)] at hc
  refine hc.trans ?_
  congr 1; ring

/-- Classical `s.val * deriv ...` coordinate form of Proposition `\ref{prop1}`. -/
theorem val_coord_of_isMulSphericalOn_twisted_classical
    {x : MulReal → MulEuclideanSpace 3} {p q r s : MulReal}
    (hx : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hsph : IsMulSphericalOn x (Set.Ioo p q) 0 r)
    (htw : IsMulTwistedOn x (Set.Ioo p q)) (hs : s ∈ Set.Ioo p q) (i : Fin 3) :
    ((x s).coord i).val =
      Real.exp (-Real.log ((mulPrincipalNormal x s).coord i).val /
          Real.log (mulCurvature x s).val +
        (s.val * deriv (fun t : ℝ ↦
          if ht : 0 < t then -1 / Real.log (mulCurvature x (ofPosReal t ht)).val else 0)
            s.val) *
          Real.log ((mulBinormal x s).coord i).val / Real.log (mulTorsion x s).val) := by
  rw [← mulLog_mulDeriv_neg_one_div_mulCurvature x s]
  exact val_coord_of_isMulSphericalOn_twisted hx hunit hsph htw hs i

/-- Multiplicative spherical radius formula (Section 3, line 385). -/
theorem radius_eq_of_isMulSphericalOn_twisted
    {x : MulReal → MulEuclideanSpace 3} {p q r s : MulReal}
    (hx : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hsph : IsMulSphericalOn x (Set.Ioo p q) 0 r)
    (htw : IsMulTwistedOn x (Set.Ioo p q)) (hs : s ∈ Set.Ioo p q) :
    r = mulSqrt (((-1 : MulReal) / mulCurvature x s) ^ 2 +
      (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s / mulTorsion x s) ^ 2) := by
  have hnorm : mulNorm (x s) = r := by
    have h := (isMulSphericalOn_iff_mulNorm x (Set.Ioo p q) 0 r).mp hsph s hs
    rwa [sub_zero] at h
  have hr : 0 ≤ r := hnorm ▸ mulNorm_nonneg (x s)
  have hκ : 0 < mulCurvature x s := (mulCurvature_pos_iff_ne_zero x s).mpr (htw s hs).1
  have hsq : r ^ 2 = ((-1 : MulReal) / mulCurvature x s) ^ 2 +
      (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s / mulTorsion x s) ^ 2 := by
    rw [← hnorm, mulNorm_sq,
      mulInner_self_eq_mulTanComp_sq_add_mulNorm_mulNormalProj_sq
        (hx.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs) (hunit.isMulRegularOn s hs),
      mulTanComp_eq_zero_of_isMulSphericalOn (hx.of_le (by norm_num)) hunit hsph hs,
      zero_pow two_ne_zero, zero_add, mulNorm_mulNormalProj_sq_of_biregular hκ,
      mulPrinNormComp_eq_neg_one_div_of_isMulSphericalOn (hx.of_le (by norm_num)) hunit
        hsph hs hκ,
      mulBinormComp_eq_of_isMulSphericalOn_twisted hx hunit hsph htw hs]
  rw [← hsq, mulSqrt_sq, abs_of_nonneg hr]

/-- Repaired classical logarithmic radius formula (Section 3, line 389). -/
theorem log_radius_sq_eq_of_isMulSphericalOn_twisted
    {x : MulReal → MulEuclideanSpace 3} {p q r s : MulReal}
    (hx : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hsph : IsMulSphericalOn x (Set.Ioo p q) 0 r)
    (htw : IsMulTwistedOn x (Set.Ioo p q)) (hs : s ∈ Set.Ioo p q) :
    (Real.log r.val) ^ 2 = (1 / Real.log (mulCurvature x s).val) ^ 2 +
      (mulLog (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s) /
        Real.log (mulTorsion x s).val) ^ 2 := by
  have hr_eq := radius_eq_of_isMulSphericalOn_twisted hx hunit hsph htw hs
  have hsq : r ^ 2 = ((-1 : MulReal) / mulCurvature x s) ^ 2 +
      (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s / mulTorsion x s) ^ 2 := by
    have hnn : 0 ≤ ((-1 : MulReal) / mulCurvature x s) ^ 2 +
        (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s / mulTorsion x s) ^ 2 := by
      positivity
    rw [hr_eq, sq_mulSqrt hnn]
  have hlog := congrArg mulLog hsq
  simp only [mulLog_pow, mulLog_add, mulLog_div, mulLog_neg, mulLog_one] at hlog
  simp only [mulLog_eq_log_val] at hlog ⊢
  rw [hlog, neg_div, neg_sq]

/-- Classical `s.val * deriv ...` logarithmic radius formula of Proposition `\ref{prop1}`. -/
theorem log_radius_sq_eq_of_isMulSphericalOn_twisted_classical
    {x : MulReal → MulEuclideanSpace 3} {p q r s : MulReal}
    (hx : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hsph : IsMulSphericalOn x (Set.Ioo p q) 0 r)
    (htw : IsMulTwistedOn x (Set.Ioo p q)) (hs : s ∈ Set.Ioo p q) :
    (Real.log r.val) ^ 2 = (1 / Real.log (mulCurvature x s).val) ^ 2 +
      ((s.val * deriv (fun t : ℝ ↦
          if ht : 0 < t then -1 / Real.log (mulCurvature x (ofPosReal t ht)).val else 0) s.val) /
        Real.log (mulTorsion x s).val) ^ 2 := by
  rw [← mulLog_mulDeriv_neg_one_div_mulCurvature x s]
  exact log_radius_sq_eq_of_isMulSphericalOn_twisted hx hunit hsph htw hs

/-- When a $C^3_*$ unit-speed spherical curve centered at $\mathbf{0}_*$ has vanishing torsion on
$(p, q)$ and $0_* < \kappa$, both $\kappa$ and $\langle \mathbf{x}, \mathbf{b} \rangle_*$ are
constant on $(p, q)$. -/
theorem mulCurvature_const_of_isMulSphericalOn_torsion_zero
    {x : MulReal → MulEuclideanSpace 3} {p q r s₁ s₂ : MulReal}
    (hx : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hsph : IsMulSphericalOn x (Set.Ioo p q) 0 r)
    (hκ : ∀ u ∈ Set.Ioo p q, 0 < mulCurvature x u)
    (hτ : ∀ u ∈ Set.Ioo p q, mulTorsion x u = 0)
    (hs₁ : s₁ ∈ Set.Ioo p q) (hs₂ : s₂ ∈ Set.Ioo p q) :
    mulCurvature x s₁ = mulCurvature x s₂ := by
  have hne : ∀ u ∈ Set.Ioo p q, mulCurvature x u ≠ 0 := fun u hu ↦ (hκ u hu).ne'
  have hhas : ∀ u ∈ Set.Ioo p q,
      HasMulDerivAt (fun t ↦ (-1 : MulReal) / mulCurvature x t) 0 u := fun u hu ↦ by
    have hd := mulCurvature_mulDifferentiableAt_of_unitSpeed hx hunit hne hu
    have hf := ((hasMulDerivAt_const (-1 : MulReal) u).div hd.hasMulDerivAt
      (hne u hu)).mulDifferentiableAt.hasMulDerivAt
    have h0 := mulDeriv_neg_one_div_mulCurvature_eq_mulTorsion_mul_mulBinormComp
      hx hunit hsph hκ hu
    rw [hτ u hu, zero_mul] at h0
    rwa [h0] at hf
  have hdiv := eq_of_hasMulDerivAt_zero_on_Ioo hhas hs₁ hs₂
  have h1 : (-1 : MulReal) / mulCurvature x s₁ = (-1 : MulReal) / mulCurvature x s₂ := hdiv
  rw [div_eq_div_iff (hne s₁ hs₁) (hne s₂ hs₂)] at h1
  exact (mul_left_cancel₀ (neg_ne_zero.mpr one_ne_zero) h1).symm

/-- On a multiplicative sphere with $\tau = 0_*$, the binormal component
$\langle \mathbf{x}, \mathbf{b} \rangle_*$ is constant on $(p, q)$. -/
theorem mulBinormComp_const_of_isMulSphericalOn_torsion_zero
    {x : MulReal → MulEuclideanSpace 3} {p q s₁ s₂ : MulReal}
    (hx : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hκ : ∀ u ∈ Set.Ioo p q, 0 < mulCurvature x u)
    (hτ : ∀ u ∈ Set.Ioo p q, mulTorsion x u = 0)
    (hs₁ : s₁ ∈ Set.Ioo p q) (hs₂ : s₂ ∈ Set.Ioo p q) :
    mulBinormComp x s₁ = mulBinormComp x s₂ := by
  refine eq_of_hasMulDerivAt_zero_on_Ioo (fun u hu ↦ ?_) hs₁ hs₂
  have hx1 := (hx.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hu).hasMulVecDerivAt
  have hb := hasMulVecDerivAt_mulBinormal isOpen_Ioo hx hu (hκ u hu)
  rw [hτ u hu, mul_zero, neg_zero, zero_smul] at hb
  have hd := hasMulDerivAt_mulInner hx1 hb
  have hz : mulInner (mulVecDeriv x u) (mulBinormal x u) + mulInner (x u) 0 = 0 := by
    rw [mulInner_zero_right, add_zero,
      ← mulTangent_of_unitSpeed (hx.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hu)
        (hunit u hu),
      (isMulRightHandedFrame_frenet (hκ u hu)).mulInner_t_b]
  rwa [hz] at hd

/-- Squared-radius identity for a $C^3_*$ unit-speed spherical curve with $\tau = 0_*$
(generalizing both great and small circles on $\mathbb{S}_*^2(\mathbf{0}_*, r)$). -/
theorem radius_sq_eq_of_isMulSphericalOn_torsion_zero
    {x : MulReal → MulEuclideanSpace 3} {p q r s : MulReal}
    (hx : MulVecContDiffOn 2 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hsph : IsMulSphericalOn x (Set.Ioo p q) 0 r)
    (hs : s ∈ Set.Ioo p q) (hκ : 0 < mulCurvature x s) :
    r ^ 2 = ((-1 : MulReal) / mulCurvature x s) ^ 2 + mulBinormComp x s ^ 2 := by
  have hnorm : mulNorm (x s) = r := by
    have h := (isMulSphericalOn_iff_mulNorm x (Set.Ioo p q) 0 r).mp hsph s hs
    rwa [sub_zero] at h
  rw [← hnorm, mulNorm_sq,
    mulInner_self_eq_mulTanComp_sq_add_mulNorm_mulNormalProj_sq
      (hx.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs) (hunit.isMulRegularOn s hs),
    mulTanComp_eq_zero_of_isMulSphericalOn (hx.of_le (by norm_num)) hunit hsph hs,
    zero_pow two_ne_zero, zero_add, mulNorm_mulNormalProj_sq_of_biregular hκ,
    mulPrinNormComp_eq_neg_one_div_of_isMulSphericalOn hx hunit hsph hs hκ]

/-- **Sharp repair of lines 393–396 (vanishing torsion on $\mathbb{S}_*^2$)**: for a $C^3_*$
unit-speed spherical curve centered at $\mathbf{0}_*$ with $\kappa > 0_*$ and $\tau = 0_*$ on
$(p, q)$, if its multiplicative osculating plane passes through $\mathbf{0}_*$ at some
$s_0 \in (p, q)$ (great-circle condition), then $\langle \mathbf{x}(s), \mathbf{b}(s) \rangle_*
= 0_*$, $\mathbf{x}(s) = (e^{-1} /_* \kappa(s)) \cdot_* \mathbf{n}(s)$, and
$r = |e^{-1} /_* \kappa(s)|_*$ (together with the coordinate and radius `.val` identities). -/
theorem eq_of_isMulSphericalOn_torsion_zero
    {x : MulReal → MulEuclideanSpace 3} {p q r s₀ s : MulReal}
    (hx : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hsph : IsMulSphericalOn x (Set.Ioo p q) 0 r)
    (hκ : ∀ u ∈ Set.Ioo p q, 0 < mulCurvature x u)
    (hτ : ∀ u ∈ Set.Ioo p q, mulTorsion x u = 0)
    (hs₀ : s₀ ∈ Set.Ioo p q) (hgreat : 0 ∈ mulOsculatingPlane x s₀)
    (hs : s ∈ Set.Ioo p q) :
    mulBinormComp x s = 0 ∧
      x s = ((-1 : MulReal) / mulCurvature x s) • mulPrincipalNormal x s ∧
      r = |(-1 : MulReal) / mulCurvature x s| ∧
      (∀ i : Fin 3, ((x s).coord i).val =
        Real.exp ((-1 / Real.log (mulCurvature x s).val) *
          Real.log ((mulPrincipalNormal x s).coord i).val)) ∧
      r.val = Real.exp |(-1 : ℝ) / Real.log (mulCurvature x s).val| := by
  have hb₀ : mulBinormComp x s₀ = 0 := by
    rw [mem_mulOsculatingPlane_iff, zero_sub, mulInner_neg_left, neg_eq_zero] at hgreat
    exact hgreat
  have hbs : mulBinormComp x s = 0 :=
    (mulBinormComp_const_of_isMulSphericalOn_torsion_zero hx hunit hκ hτ hs hs₀).trans hb₀
  have hxs : x s = ((-1 : MulReal) / mulCurvature x s) • mulPrincipalNormal x s := by
    rw [mul_decomp_eq (hκ s hs),
      mulTanComp_eq_zero_of_isMulSphericalOn (hx.of_le (by norm_num)) hunit hsph hs,
      zero_smul, zero_add,
      mulPrinNormComp_eq_neg_one_div_of_isMulSphericalOn (hx.of_le (by norm_num)) hunit hsph hs
        (hκ s hs),
      hbs, zero_smul, add_zero]
  have hnorm : mulNorm (x s) = r := by
    have h := (isMulSphericalOn_iff_mulNorm x (Set.Ioo p q) 0 r).mp hsph s hs
    rwa [sub_zero] at h
  have hr : r = |(-1 : MulReal) / mulCurvature x s| := by
    rw [← hnorm, hxs, mulNorm_smul,
      (isMulUnitary_def _).mp (isMulRightHandedFrame_frenet (hκ s hs)).isMulUnitary_n, mul_one]
  refine ⟨hbs, hxs, hr, fun i ↦ ?_, ?_⟩
  · have hc := congrArg (fun v : MulEuclideanSpace 3 ↦ (v.coord i).val) hxs
    rw [smul_coord, val_mul_eq_exp, ← mulLog_eq_log_val, mulLog_div, mulLog_neg, mulLog_one,
      mulLog_eq_log_val] at hc
    exact hc
  · rw [hr, ← exp_mulLog, mulLog_abs, mulLog_div, mulLog_neg, mulLog_one, mulLog_eq_log_val]

end SphericalCurvesProp1

/-! ### 4. Multiplicative Great Circle Example (Lines 398–407, Figure `fig4`) -/

private lemma hasDerivAt_euclidean3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ u : ℝ}
    (h₀ : HasDerivAt f₀ d₀ u) (h₁ : HasDerivAt f₁ d₁ u) (h₂ : HasDerivAt f₂ d₂ u) :
    HasDerivAt (fun t : ℝ ↦ (toLp 2 ![f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3)))
      (toLp 2 ![d₀, d₁, d₂]) u := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ
        (toLp 2 ![d₀, d₁, d₂] : EuclideanSpace ℝ (Fin 3)) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![d₀, d₁, d₂] : Fin 3 → ℝ) i) := by
    ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> assumption

section MulGreatCircle

/-- The multiplicative great circle (equator)
$\mathbf{x}(s) = (e^{\cos(\log s)}, e^{\sin(\log s)}, 1) \in \mathbb{E}_*^3$. -/
@[expose] noncomputable def mulGreatCircle (s : MulReal) : MulEuclideanSpace 3 :=
  ⟨![mulCos s, mulSin s, 0]⟩

theorem mulGreatCircle_def (s : MulReal) :
    mulGreatCircle s = ⟨![mulCos s, mulSin s, 0]⟩ := rfl

@[simp] theorem mulGreatCircle_coord_zero (s : MulReal) :
    (mulGreatCircle s).coord 0 = mulCos s := rfl
@[simp] theorem mulGreatCircle_coord_one (s : MulReal) :
    (mulGreatCircle s).coord 1 = mulSin s := rfl
@[simp] theorem mulGreatCircle_coord_two (s : MulReal) :
    (mulGreatCircle s).coord 2 = 0 := rfl

theorem val_mulGreatCircle (s : MulReal) :
    ((mulGreatCircle s).coord 0).val = Real.exp (Real.cos (Real.log s.val)) ∧
      ((mulGreatCircle s).coord 1).val = Real.exp (Real.sin (Real.log s.val)) ∧
      ((mulGreatCircle s).coord 2).val = 1 :=
  ⟨val_mulCos s, val_mulSin s, val_zero⟩

/-- Classical coordinate characterization of the multiplicative equator
$\Gamma \cap \mathbb{S}_*^2$. -/
theorem mem_mulPlane_e3_inter_unitMulSphere2_iff (Q : MulEuclideanSpace 3) :
    Q ∈ mulPlane 0 (mulStdBasis 3 2) ∩ unitMulSphere2 ↔
      (Real.log (Q.coord 0).val) ^ 2 + (Real.log (Q.coord 1).val) ^ 2 = 1 ∧
        (Q.coord 2).val = 1 := by
  rw [Set.mem_inter_iff, mem_mulPlane_iff, sub_zero, mem_unitMulSphere2_iff]
  have hpl : mulInner Q (mulStdBasis 3 2) = 0 ↔ (Q.coord 2).val = 1 := by
    rw [← mulLog_inj, mulLog_zero, mulLog_mulInner, PiLp.inner_apply, Fin.sum_univ_three]
    simp [mulLog_eq_log_val]
  have hsp : mulNorm Q = 1 ↔ mulNorm Q ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by
      rw [← abs_of_nonneg (mulNorm_nonneg Q), ← mulSqrt_sq (mulNorm Q), h, mulSqrt_one]⟩
  rw [hpl, hsp, mulNorm_sq, ← mulLog_inj, mulLog_one, mulLog_mulInner, PiLp.inner_apply,
    Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, toEuclidean_apply, mulLog_eq_log_val, ← sq]
  constructor
  · rintro ⟨h2, hsum⟩; rw [h2, Real.log_one, zero_pow two_ne_zero, add_zero] at hsum
    exact ⟨hsum, h2⟩
  · rintro ⟨hsum, h2⟩; refine ⟨h2, ?_⟩
    rw [h2, Real.log_one, zero_pow two_ne_zero, add_zero]; exact hsum

/-- The range of `mulGreatCircle` equals the multiplicative equator
$\Gamma \cap \mathbb{S}_*^2$ (lines 398–402). -/
theorem range_mulGreatCircle :
    Set.range mulGreatCircle = mulPlane 0 (mulStdBasis 3 2) ∩ unitMulSphere2 := by
  ext Q; rw [Set.mem_range, mem_mulPlane_e3_inter_unitMulSphere2_iff]
  constructor
  · rintro ⟨s, rfl⟩
    have hv := val_mulGreatCircle s
    rw [hv.1, hv.2.1, hv.2.2, Real.log_exp, Real.log_exp]
    exact ⟨Real.cos_sq_add_sin_sq (Real.log s.val), rfl⟩
  · rintro ⟨hsum, h2⟩
    let z : ℂ := ⟨Real.log (Q.coord 0).val, Real.log (Q.coord 1).val⟩
    have hnorm : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp only [z, ← sq]; rw [hsum, Real.sqrt_one]
    refine ⟨mulOfReal z.arg, MulEuclideanSpace.ext (funext fun i ↦ ?_)⟩
    fin_cases i <;> dsimp
    · have hcos := Complex.norm_mul_cos_arg z; rw [hnorm, one_mul] at hcos
      rw [← mulLog_inj, mulLog_mulCos, mulLog_mulOfReal, mulLog_eq_log_val]
      exact hcos
    · have hsin := Complex.norm_mul_sin_arg z; rw [hnorm, one_mul] at hsin
      rw [← mulLog_inj, mulLog_mulSin, mulLog_mulOfReal, mulLog_eq_log_val]
      exact hsin
    · rw [← mulLog_inj, mulLog_zero, mulLog_eq_log_val, h2, Real.log_one]

private lemma toEuclideanCurve_mulGreatCircle :
    toEuclideanCurve mulGreatCircle =
      fun u : ℝ ↦ toLp 2 ![Real.cos u, Real.sin u, 0] := by
  ext u i; fin_cases i <;> simp [toEuclideanCurve_def]

private lemma deriv_toEuclideanCurve_mulGreatCircle :
    deriv (toEuclideanCurve mulGreatCircle) =
      fun u : ℝ ↦ toLp 2 ![-Real.sin u, Real.cos u, 0] := by
  funext u
  rw [toEuclideanCurve_mulGreatCircle]
  exact (hasDerivAt_euclidean3 (Real.hasDerivAt_cos u) (Real.hasDerivAt_sin u)
    (hasDerivAt_const u 0)).deriv

private lemma deriv2_toEuclideanCurve_mulGreatCircle :
    deriv (deriv (toEuclideanCurve mulGreatCircle)) =
      fun u : ℝ ↦ toLp 2 ![-Real.cos u, -Real.sin u, 0] := by
  funext u
  rw [deriv_toEuclideanCurve_mulGreatCircle]
  exact (hasDerivAt_euclidean3 (Real.hasDerivAt_sin u).neg (Real.hasDerivAt_cos u)
    (hasDerivAt_const u 0)).deriv

theorem mulVecContDiffOn_mulGreatCircle {k : WithTop ℕ∞} :
    MulVecContDiffOn k mulGreatCircle Set.univ := by
  rw [mulVecContDiffOn_iff_contDiffOn, mulLog_image_univ, contDiffOn_univ,
    toEuclideanCurve_mulGreatCircle]
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_const

theorem isMulSphericalOn_mulGreatCircle : IsMulSphericalOn mulGreatCircle Set.univ 0 1 :=
  fun s _ ↦ (range_mulGreatCircle ▸ Set.mem_range_self s).2

theorem isMulUnitSpeedOn_mulGreatCircle : IsMulUnitSpeedOn mulGreatCircle Set.univ := by
  rw [isMulUnitSpeedOn_iff_euclidean (fun s _ ↦
    (mulVecContDiffOn_mulGreatCircle (k := 1)).mulVecDifferentiableAt isOpen_univ le_rfl trivial)]
  intro s _; rw [deriv_toEuclideanCurve_mulGreatCircle]
  have hsq : ‖(toLp 2 ![-Real.sin (mulLog s), Real.cos (mulLog s), 0] :
      EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.sin_sq_add_cos_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

theorem mulCurvature_mulGreatCircle (s : MulReal) :
    mulCurvature mulGreatCircle s = 1 := by
  rw [mulCurvature_of_unitSpeed isOpen_univ (mulVecContDiffOn_mulGreatCircle (k := 2))
    isMulUnitSpeedOn_mulGreatCircle trivial, ← mulLog_inj, mulLog_one, mulLog_mulNorm,
    (mulVecContDiffOn_mulGreatCircle (k := 2)).toEuclidean_mulVecDeriv2 isOpen_univ
      le_rfl trivial,
    deriv2_toEuclideanCurve_mulGreatCircle]
  have hsq : ‖(toLp 2 ![-Real.cos (mulLog s), -Real.sin (mulLog s), 0] :
      EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.cos_sq_add_sin_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

theorem mulTorsion_mulGreatCircle (s : MulReal) :
    mulTorsion mulGreatCircle s = 0 := by
  have hX : ContDiffOn ℝ 3 (toEuclideanCurve mulGreatCircle)
      (Set.Ioo (mulLog (s - 1)) (mulLog (s + 1))) :=
    (mulVecContDiffOn_Ioo_iff 3 mulGreatCircle (s - 1) (s + 1)).mp
      ((mulVecContDiffOn_mulGreatCircle (k := 3)).mono (Set.subset_univ _))
  have hκ : ∀ u ∈ Set.Ioo (mulLog (s - 1)) (mulLog (s + 1)),
      0 < InnerProductGeometry.frenetCurvature (toEuclideanCurve mulGreatCircle) u :=
    fun u _ ↦ by
      rw [← mulLog_mulOfReal u, ← mulLog_mulCurvature, mulCurvature_mulGreatCircle, mulLog_one]
      exact zero_lt_one
  have hpl : ∀ u ∈ Set.Ioo (mulLog (s - 1)) (mulLog (s + 1)),
      InnerProductGeometry.frenetTorsion (toEuclideanCurve mulGreatCircle) u = 0 :=
    (InnerProductGeometry.frenetTorsion_eq_zero_on_Ioo_iff_planar (mulLog_mem_Ioo
      ⟨by linarith, by linarith⟩) hX hκ).mpr
      ⟨EuclideanSpace.basisFun (Fin 3) ℝ 2,
        (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 2, fun u _ ↦ by
          rw [toEuclideanCurve_mulGreatCircle]
          simp [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.basisFun_apply]⟩
  rw [← mulLog_inj, mulLog_mulTorsion, mulLog_zero]
  exact hpl (mulLog s) (mulLog_mem_Ioo ⟨by linarith, by linarith⟩)

theorem mulPrincipalNormal_mulGreatCircle (s : MulReal) :
    mulPrincipalNormal mulGreatCircle s = ⟨![-mulCos s, -mulSin s, 0]⟩ := by
  rw [mulPrincipalNormal_of_unitSpeed isOpen_univ (mulVecContDiffOn_mulGreatCircle (k := 2))
    isMulUnitSpeedOn_mulGreatCircle trivial, ← mulCurvature_of_unitSpeed isOpen_univ
    (mulVecContDiffOn_mulGreatCircle (k := 2)) isMulUnitSpeedOn_mulGreatCircle trivial,
    mulCurvature_mulGreatCircle, div_one, one_smul, ← toEuclidean_inj,
    (mulVecContDiffOn_mulGreatCircle (k := 2)).toEuclidean_mulVecDeriv2 isOpen_univ
      le_rfl trivial,
    deriv2_toEuclideanCurve_mulGreatCircle]
  ext i; fin_cases i <;> simp

theorem val_mulPrincipalNormal_mulGreatCircle (s : MulReal) :
    ((mulPrincipalNormal mulGreatCircle s).coord 0).val =
        Real.exp (-Real.cos (Real.log s.val)) ∧
      ((mulPrincipalNormal mulGreatCircle s).coord 1).val =
        Real.exp (-Real.sin (Real.log s.val)) ∧
      ((mulPrincipalNormal mulGreatCircle s).coord 2).val = 1 := by
  rw [mulPrincipalNormal_mulGreatCircle]
  refine ⟨?_, ?_, val_zero⟩
  · change (-mulCos s).val = _; rw [val_neg, val_mulCos, ← Real.exp_neg]
  · change (-mulSin s).val = _; rw [val_neg, val_mulSin, ← Real.exp_neg]

theorem mulGreatCircle_eq_neg_one_smul_mulPrincipalNormal (s : MulReal) :
    mulGreatCircle s = (-1 : MulReal) • mulPrincipalNormal mulGreatCircle s := by
  rw [mulPrincipalNormal_mulGreatCircle]
  ext i; fin_cases i <;> simp [mulGreatCircle_def]

end MulGreatCircle

/-! ### 5. Errata Counterexamples (Gudermannian Spherical Curve & Small Circle) -/

section ErrataCounterexamples

/-- Small-circle counterexample from Section 4 (line 665): a $C^\infty_*$ unit-speed curve on
$\mathbb{S}_*^2$ with $\kappa = e^{\sqrt{2}} > 0_*$ and $\tau = 0_*$ everywhere, refuting the
unqualified $\tau = 0_*$ remark at lines 393–396. -/
theorem counterexample_torsion_zero_spherical_small_circle :
    ∃ y : MulReal → MulEuclideanSpace 3,
      MulVecContDiffOn 3 y Set.univ ∧
      IsMulUnitSpeedOn y Set.univ ∧
      IsMulSphericalOn y Set.univ 0 1 ∧
      (∀ s : MulReal, 0 < mulCurvature y s) ∧
      (∀ s : MulReal, mulTorsion y s = 0) ∧
      (∀ s : MulReal, mulBinormComp y s ≠ 0) ∧
      (∀ s : MulReal, y s ≠ ((-1 : MulReal) / mulCurvature y s) • mulPrincipalNormal y s) ∧
      (∀ s : MulReal, (1 : MulReal) ≠ |(-1 : MulReal) / mulCurvature y s|) := by
  let a : ℝ := 1 / Real.sqrt 2
  let X : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦
    toLp 2 ![a, a * Real.cos (Real.sqrt 2 * u), a * Real.sin (Real.sqrt 2 * u)]
  let y : MulReal → MulEuclideanSpace 3 := ofEuclideanCurve X
  have ha_inv_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hy_cd : MulVecContDiffOn 3 y Set.univ := by
    rw [mulVecContDiffOn_ofEuclideanCurve_iff, mulLog_image_univ, contDiffOn_univ]
    refine contDiff_euclidean.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hd1 : deriv X = fun u : ℝ ↦
      toLp 2 ![0, -Real.sin (Real.sqrt 2 * u), Real.cos (Real.sqrt 2 * u)] := by
    funext u
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have h1 : HasDerivAt (fun t : ℝ ↦ a * Real.cos (Real.sqrt 2 * t))
        (-Real.sin (Real.sqrt 2 * u)) u :=
      (((Real.hasDerivAt_cos (Real.sqrt 2 * u)).comp u
        ((hasDerivAt_id u).const_mul (Real.sqrt 2))).const_mul a).congr_deriv
        (by dsimp [a]; field_simp [hsqrt_ne])
    have h2 : HasDerivAt (fun t : ℝ ↦ a * Real.sin (Real.sqrt 2 * t))
        (Real.cos (Real.sqrt 2 * u)) u :=
      (((Real.hasDerivAt_sin (Real.sqrt 2 * u)).comp u
        ((hasDerivAt_id u).const_mul (Real.sqrt 2))).const_mul a).congr_deriv
        (by dsimp [a]; field_simp [hsqrt_ne])
    exact (hasDerivAt_euclidean3 (hasDerivAt_const u a) h1 h2).deriv
  have hd2 : deriv (deriv X) = fun u : ℝ ↦
      toLp 2 ![0, -(Real.sqrt 2 * Real.cos (Real.sqrt 2 * u)),
        -(Real.sqrt 2 * Real.sin (Real.sqrt 2 * u))] := by
    funext u
    rw [hd1]
    have h1 : HasDerivAt (fun t : ℝ ↦ -Real.sin (Real.sqrt 2 * t))
        (-(Real.sqrt 2 * Real.cos (Real.sqrt 2 * u))) u :=
      (((Real.hasDerivAt_sin (Real.sqrt 2 * u)).comp u
        ((hasDerivAt_id u).const_mul (Real.sqrt 2))).neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.sqrt 2 * t))
        (-(Real.sqrt 2 * Real.sin (Real.sqrt 2 * u))) u :=
      ((Real.hasDerivAt_cos (Real.sqrt 2 * u)).comp u
        ((hasDerivAt_id u).const_mul (Real.sqrt 2))).congr_deriv (by ring)
    exact (hasDerivAt_euclidean3 (hasDerivAt_const u 0) h1 h2).deriv
  have hy_unit : IsMulUnitSpeedOn y Set.univ := by
    rw [isMulUnitSpeedOn_iff_euclidean
      (fun s _ ↦ hy_cd.mulVecDifferentiableAt isOpen_univ (by norm_num) trivial)]
    intro s _
    rw [toEuclideanCurve_ofEuclideanCurve, hd1]
    have hsq : ‖(toLp 2 ![0, -Real.sin (Real.sqrt 2 * mulLog s),
        Real.cos (Real.sqrt 2 * mulLog s)] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.sin_sq_add_cos_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hy_sph : IsMulSphericalOn y Set.univ 0 1 := fun s _ ↦ by
    rw [mem_mulSphere_iff, sub_zero, ← mulLog_inj, mulLog_mulNorm, mulLog_one,
      toEuclidean_ofEuclideanCurve]
    have hsq : ‖X (mulLog s)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.norm_eq_abs, sq_abs]
      linear_combination 2 * ha_inv_sq +
        (Real.sqrt 2)⁻¹ ^ 2 * Real.cos_sq_add_sin_sq (Real.sqrt 2 * mulLog s)
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hy_κ : ∀ s : MulReal, mulCurvature y s = mulOfReal (Real.sqrt 2) := fun s ↦ by
    rw [mulCurvature_of_unitSpeed isOpen_univ (hy_cd.of_le (by norm_num)) hy_unit trivial,
      ← mulLog_inj, mulLog_mulNorm, mulLog_mulOfReal,
      (hy_cd.of_le (by norm_num)).toEuclidean_mulVecDeriv2 isOpen_univ le_rfl trivial,
      toEuclideanCurve_ofEuclideanCurve, hd2]
    have hsq : ‖(toLp 2 ![0, -(Real.sqrt 2 * Real.cos (Real.sqrt 2 * mulLog s)),
        -(Real.sqrt 2 * Real.sin (Real.sqrt 2 * mulLog s))] :
        EuclideanSpace ℝ (Fin 3))‖ ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.norm_eq_abs, sq_abs]
      linear_combination (Real.sqrt 2) ^ 2 * Real.cos_sq_add_sin_sq (Real.sqrt 2 * mulLog s)
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp hsq
  have hy_κ_pos : ∀ s : MulReal, 0 < mulCurvature y s := fun s ↦ by
    rw [hy_κ s, ← mulLog_lt_iff, mulLog_zero, mulLog_mulOfReal]; positivity
  have hy_τ : ∀ s : MulReal, mulTorsion y s = 0 := fun s ↦ by
    rw [← mulLog_inj, mulLog_mulTorsion, mulLog_zero, toEuclideanCurve_ofEuclideanCurve]
    have hX_cd : ContDiffOn ℝ 3 X (Set.Ioo (mulLog s - 1) (mulLog s + 1)) := by
      have h' := (mulVecContDiffOn_iff_contDiffOn 3 y Set.univ).mp hy_cd
      rw [mulLog_image_univ, contDiffOn_univ, toEuclideanCurve_ofEuclideanCurve] at h'
      exact h'.contDiffOn
    have hX_κ : ∀ u ∈ Set.Ioo (mulLog s - 1) (mulLog s + 1),
        0 < InnerProductGeometry.frenetCurvature X u := fun u _ ↦ by
      have hp := hy_κ_pos (mulOfReal u)
      rwa [← mulLog_lt_iff, mulLog_zero, mulLog_mulCurvature, toEuclideanCurve_ofEuclideanCurve,
        mulLog_mulOfReal] at hp
    have hpl := (InnerProductGeometry.frenetTorsion_eq_zero_on_Ioo_iff_planar
      (t₀ := mulLog s) ⟨by linarith, by linarith⟩ hX_cd hX_κ).mpr
      ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0,
        (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0, fun u _ ↦ by
          simp [X, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.basisFun_apply]⟩
    exact hpl (mulLog s) ⟨by linarith, by linarith⟩
  have h1_ne : (1 : MulReal) ≠ |(-1 : MulReal) / mulCurvature y 0| := fun h ↦ by
    have hl := congrArg mulLog h
    rw [mulLog_one, mulLog_abs, mulLog_div, mulLog_neg, mulLog_one, hy_κ 0, mulLog_mulOfReal,
      abs_div, abs_neg, abs_one, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))] at hl
    have hsq : (1 : ℝ) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by rw [← hl]
    rw [one_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have hne_rad : ∀ s : MulReal, (1 : MulReal) ≠ |(-1 : MulReal) / mulCurvature y s| :=
    fun s ↦ by rw [hy_κ s, ← hy_κ 0]; exact h1_ne
  refine ⟨y, hy_cd, hy_unit, hy_sph, hy_κ_pos, hy_τ, fun s h0 ↦ ?_, fun s heq ↦ ?_, hne_rad⟩
  · have hrad := radius_sq_eq_of_isMulSphericalOn_torsion_zero (p := s - 1) (q := s + 1)
      (hy_cd.of_le (by norm_num) |>.mono (Set.subset_univ _))
      (hy_unit.mono (Set.subset_univ _)) (hy_sph.mono (Set.subset_univ _))
      ⟨by linarith, by linarith⟩ (hy_κ_pos s)
    rw [h0, zero_pow two_ne_zero, add_zero, one_pow] at hrad
    have h' : |(-1 : MulReal) / mulCurvature y s| = 1 := by
      rw [← mulSqrt_sq ((-1 : MulReal) / mulCurvature y s), ← hrad, mulSqrt_one]
    exact hne_rad s h'.symm
  · have hnorm : mulNorm (y s) = 1 := by
      have h := (isMulSphericalOn_iff_mulNorm y Set.univ 0 1).mp hy_sph s trivial
      rwa [sub_zero] at h
    have hu := (isMulUnitary_def _).mp (isMulRightHandedFrame_frenet (hy_κ_pos s)).isMulUnitary_n
    have h2 : |(-1 : MulReal) / mulCurvature y s| = 1 := by
      calc |(-1 : MulReal) / mulCurvature y s|
          = |(-1 : MulReal) / mulCurvature y s| * mulNorm (mulPrincipalNormal y s) := by
            rw [hu, mul_one]
        _ = mulNorm (((-1 : MulReal) / mulCurvature y s) • mulPrincipalNormal y s) :=
            (mulNorm_smul _ _).symm
        _ = 1 := by rw [← heq, hnorm]
    exact hne_rad s h2.symm

private noncomputable def gudermannianCurve (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![(Real.cosh u)⁻¹ * Real.cos (Real.cosh u),
    (Real.cosh u)⁻¹ * Real.sin (Real.cosh u), Real.tanh u]

private lemma contDiff_gudermannianCurve {n : WithTop ℕ∞} :
    ContDiff ℝ n gudermannianCurve := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  have hcosh_ne : ∀ u : ℝ, Real.cosh u ≠ 0 := fun u ↦ (Real.cosh_pos u).ne'
  fin_cases i
  · exact (Real.contDiff_cosh.inv hcosh_ne).mul (Real.contDiff_cos.comp Real.contDiff_cosh)
  · exact (Real.contDiff_cosh.inv hcosh_ne).mul (Real.contDiff_sin.comp Real.contDiff_cosh)
  · have h2 : (fun u ↦ (gudermannianCurve u).ofLp 2) = fun u ↦ Real.sinh u / Real.cosh u :=
      funext fun u ↦ by simp [gudermannianCurve, Real.tanh_eq_sinh_div_cosh]
    change ContDiff ℝ n (fun u ↦ (gudermannianCurve u).ofLp 2)
    rw [h2]
    exact Real.contDiff_sinh.div Real.contDiff_cosh hcosh_ne

private lemma norm_gudermannianCurve (u : ℝ) : ‖gudermannianCurve u‖ = 1 := by
  have hsq : ‖gudermannianCurve u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [gudermannianCurve, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs, Real.tanh_eq_sinh_div_cosh]
    have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have h1 := Real.cos_sq_add_sin_sq (Real.cosh u)
    have h2 := Real.cosh_sq_sub_sinh_sq u
    field_simp [hch]
    linear_combination h1 - h2
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

private lemma hasDerivAt_gudermannianCurve (u : ℝ) :
    HasDerivAt gudermannianCurve (toLp 2 ![
      -Real.sinh u * (Real.cosh u)⁻¹ * Real.sin (Real.cosh u) -
        Real.sinh u * (Real.cosh u)⁻¹ ^ 2 * Real.cos (Real.cosh u),
      Real.sinh u * (Real.cosh u)⁻¹ * Real.cos (Real.cosh u) -
        Real.sinh u * (Real.cosh u)⁻¹ ^ 2 * Real.sin (Real.cosh u),
      (Real.cosh u)⁻¹ ^ 2]) u := by
  have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hinv : HasDerivAt (fun t : ℝ ↦ (Real.cosh t)⁻¹) (-Real.sinh u / Real.cosh u ^ 2) u :=
    ((Real.hasDerivAt_cosh u).fun_inv hch).congr_deriv (by ring)
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.cosh t))
      (-Real.sin (Real.cosh u) * Real.sinh u) u :=
    (Real.hasDerivAt_cos (Real.cosh u)).comp u (Real.hasDerivAt_cosh u)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.cosh t))
      (Real.cos (Real.cosh u) * Real.sinh u) u :=
    (Real.hasDerivAt_sin (Real.cosh u)).comp u (Real.hasDerivAt_cosh u)
  have h0 : HasDerivAt (fun t : ℝ ↦ (Real.cosh t)⁻¹ * Real.cos (Real.cosh t))
      (-Real.sinh u * (Real.cosh u)⁻¹ * Real.sin (Real.cosh u) -
        Real.sinh u * (Real.cosh u)⁻¹ ^ 2 * Real.cos (Real.cosh u)) u :=
    (hinv.fun_mul hcos).congr_deriv (by ring)
  have h1 : HasDerivAt (fun t : ℝ ↦ (Real.cosh t)⁻¹ * Real.sin (Real.cosh t))
      (Real.sinh u * (Real.cosh u)⁻¹ * Real.cos (Real.cosh u) -
        Real.sinh u * (Real.cosh u)⁻¹ ^ 2 * Real.sin (Real.cosh u)) u :=
    (hinv.fun_mul hsin).congr_deriv (by ring)
  have h2 : HasDerivAt Real.tanh ((Real.cosh u)⁻¹ ^ 2) u := by
    have ht := ((Real.hasDerivAt_sinh u).fun_div
        (Real.hasDerivAt_cosh u) hch).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ Real.tanh_eq_sinh_div_cosh t)
    refine ht.congr_deriv ?_
    have hch2 := Real.cosh_sq_sub_sinh_sq u
    field_simp [hch]; linarith [hch2]
  exact hasDerivAt_euclidean3 h0 h1 h2

private lemma norm_deriv_gudermannianCurve (u : ℝ) : ‖deriv gudermannianCurve u‖ = 1 := by
  have hsq : ‖deriv gudermannianCurve u‖ ^ 2 = 1 := by
    rw [(hasDerivAt_gudermannianCurve u).deriv, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs]
    have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have h1 := Real.sin_sq_add_cos_sq (Real.cosh u)
    have h2 := Real.cosh_sq_sub_sinh_sq u
    field_simp [hch]
    linear_combination (Real.sinh u ^ 2 * Real.cosh u ^ 2 + Real.sinh u ^ 2) * h1 -
      (Real.cosh u ^ 2 + 1) * h2
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

private lemma hasDerivAt_deriv_gudermannianCurve (u : ℝ) :
    HasDerivAt (deriv gudermannianCurve) (toLp 2 ![
      -((1 + Real.sinh u ^ 4) / Real.cosh u ^ 3) * Real.cos (Real.cosh u) -
        ((1 - Real.sinh u ^ 2) / Real.cosh u ^ 2) * Real.sin (Real.cosh u),
      ((1 - Real.sinh u ^ 2) / Real.cosh u ^ 2) * Real.cos (Real.cosh u) -
        ((1 + Real.sinh u ^ 4) / Real.cosh u ^ 3) * Real.sin (Real.cosh u),
      -2 * Real.sinh u / Real.cosh u ^ 3]) u := by
  have hd_eq : deriv gudermannianCurve = fun t : ℝ ↦ toLp 2 ![
      -Real.sinh t * (Real.cosh t)⁻¹ * Real.sin (Real.cosh t) -
        Real.sinh t * (Real.cosh t)⁻¹ ^ 2 * Real.cos (Real.cosh t),
      Real.sinh t * (Real.cosh t)⁻¹ * Real.cos (Real.cosh t) -
        Real.sinh t * (Real.cosh t)⁻¹ ^ 2 * Real.sin (Real.cosh t),
      (Real.cosh t)⁻¹ ^ 2] := funext fun t ↦ (hasDerivAt_gudermannianCurve t).deriv
  have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hsc : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have hinv : HasDerivAt (fun t : ℝ ↦ (Real.cosh t)⁻¹) (-Real.sinh u / Real.cosh u ^ 2) u :=
    ((Real.hasDerivAt_cosh u).fun_inv hch).congr_deriv (by ring)
  have htanh : HasDerivAt (fun t : ℝ ↦ Real.sinh t * (Real.cosh t)⁻¹)
      ((Real.cosh u)⁻¹ ^ 2) u := by
    refine ((Real.hasDerivAt_sinh u).fun_mul hinv).congr_deriv ?_
    field_simp [hch]; linarith [hsc]
  have hd2 : HasDerivAt (fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ 2)
      (-2 * Real.sinh u / Real.cosh u ^ 3) u := by
    refine (hinv.fun_pow 2).congr_deriv ?_
    norm_num; field_simp [hch]
  have hsinc_c2 : HasDerivAt (fun t : ℝ ↦ Real.sinh t * (Real.cosh t)⁻¹ ^ 2)
      ((1 - Real.sinh u ^ 2) / Real.cosh u ^ 3) u := by
    refine ((Real.hasDerivAt_sinh u).fun_mul hd2).congr_deriv ?_
    simp only [inv_eq_one_div]; field_simp [hch]; linarith [hsc]
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.cosh t))
      (-Real.sin (Real.cosh u) * Real.sinh u) u :=
    (Real.hasDerivAt_cos (Real.cosh u)).comp u (Real.hasDerivAt_cosh u)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.cosh t))
      (Real.cos (Real.cosh u) * Real.sinh u) u :=
    (Real.hasDerivAt_sin (Real.cosh u)).comp u (Real.hasDerivAt_cosh u)
  have hd0 : HasDerivAt (fun t : ℝ ↦ -Real.sinh t * (Real.cosh t)⁻¹ * Real.sin (Real.cosh t) -
      Real.sinh t * (Real.cosh t)⁻¹ ^ 2 * Real.cos (Real.cosh t))
      (-((1 + Real.sinh u ^ 4) / Real.cosh u ^ 3) * Real.cos (Real.cosh u) -
        ((1 - Real.sinh u ^ 2) / Real.cosh u ^ 2) * Real.sin (Real.cosh u)) u := by
    have h := (htanh.fun_neg.fun_mul hsin).fun_sub (hsinc_c2.fun_mul hcos)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_
    simp only [inv_eq_one_div]; field_simp [hch]
    linear_combination -(Real.sinh u ^ 2 * Real.cos (Real.cosh u)) * hsc
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.sinh t * (Real.cosh t)⁻¹ * Real.cos (Real.cosh t) -
      Real.sinh t * (Real.cosh t)⁻¹ ^ 2 * Real.sin (Real.cosh t))
      (((1 - Real.sinh u ^ 2) / Real.cosh u ^ 2) * Real.cos (Real.cosh u) -
        ((1 + Real.sinh u ^ 4) / Real.cosh u ^ 3) * Real.sin (Real.cosh u)) u := by
    refine ((htanh.fun_mul hcos).fun_sub (hsinc_c2.fun_mul hsin)).congr_deriv ?_
    simp only [inv_eq_one_div]; field_simp [hch]
    linear_combination -(Real.sinh u ^ 2 * Real.sin (Real.cosh u)) * hsc
  rw [hd_eq]
  exact hasDerivAt_euclidean3 hd0 hd1 hd2

private lemma frenetCurvature_gudermannianCurve (u : ℝ) :
    InnerProductGeometry.frenetCurvature gudermannianCurve u =
      Real.sqrt ((Real.cosh u - 2 / Real.cosh u) ^ 2 + 1) := by
  rw [InnerProductGeometry.frenetCurvature_of_unitSpeed
    (contDiff_gudermannianCurve.contDiffAt) (Eventually.of_forall norm_deriv_gudermannianCurve),
    (hasDerivAt_deriv_gudermannianCurve u).deriv]
  have hsq : ‖(toLp 2 ![
      -((1 + Real.sinh u ^ 4) / Real.cosh u ^ 3) * Real.cos (Real.cosh u) -
        ((1 - Real.sinh u ^ 2) / Real.cosh u ^ 2) * Real.sin (Real.cosh u),
      ((1 - Real.sinh u ^ 2) / Real.cosh u ^ 2) * Real.cos (Real.cosh u) -
        ((1 + Real.sinh u ^ 4) / Real.cosh u ^ 3) * Real.sin (Real.cosh u),
      -2 * Real.sinh u / Real.cosh u ^ 3] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      (Real.cosh u - 2 / Real.cosh u) ^ 2 + 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs]
    have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have h1 := Real.cos_sq_add_sin_sq (Real.cosh u)
    have h2 : Real.cosh u ^ 2 = Real.sinh u ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq u]
    field_simp [hch]
    rw [show Real.cosh u ^ 4 = (Real.cosh u ^ 2) ^ 2 by ring, h2]
    ring_nf
    rw [show Real.sin (Real.cosh u) ^ 2 = 1 - Real.cos (Real.cosh u) ^ 2 by linarith [h1]]
    ring_nf
    rw [h2]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma hasDerivAt_frenetCurvature_gudermannianCurve (u : ℝ) :
    let g := fun t : ℝ ↦ Real.cosh t - 2 / Real.cosh t
    let κ := InnerProductGeometry.frenetCurvature gudermannianCurve
    HasDerivAt κ
      (g u * (Real.sinh u * (1 + 2 / Real.cosh u ^ 2)) / Real.sqrt (g u ^ 2 + 1)) u := by
  intro g κ
  have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hg : HasDerivAt g (Real.sinh u * (1 + 2 / Real.cosh u ^ 2)) u := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ 2 / Real.cosh t)
        (-2 * Real.sinh u / Real.cosh u ^ 2) u :=
      ((hasDerivAt_const u (2 : ℝ)).div (Real.hasDerivAt_cosh u) hch).congr_deriv (by ring)
    refine ((Real.hasDerivAt_cosh u).sub hdiv).congr_deriv ?_; ring
  have hrad : HasDerivAt (fun t : ℝ ↦ g t ^ 2 + 1)
      (2 * g u * (Real.sinh u * (1 + 2 / Real.cosh u ^ 2))) u := by
    simpa using (hg.pow 2).add_const 1
  have hκ_eq : κ = fun t ↦ Real.sqrt (g t ^ 2 + 1) :=
    funext frenetCurvature_gudermannianCurve
  rw [hκ_eq]
  exact (hrad.sqrt (by positivity)).congr_deriv (by ring)

private lemma cosh_one_sq_gt_two : 2 < Real.cosh 1 ^ 2 := by
  have hexp_ge : (8 : ℝ) / 3 ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg zero_le_one 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    exact h
  have hhalf : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_pos_half : Real.exp (1 / 2) ≤ 2 := by
    rw [← neg_neg (1 / 2 : ℝ), Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hhalf)
  have hexp_le : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2)]
  have hneg_ge : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    exact le_inv_of_le_inv₀ (Real.exp_pos 1) (by norm_num; exact hexp_le)
  have hcosh_gt : (35 : ℝ) / 24 ≤ Real.cosh 1 := by
    rw [Real.cosh_eq]; linarith
  nlinarith

private lemma deriv_neg_one_div_frenetCurvature_gudermannianCurve_pos
    {u : ℝ} (hu : u ∈ Set.Ioo 1 3) :
    0 < deriv (fun t ↦ -1 / InnerProductGeometry.frenetCurvature gudermannianCurve t) u := by
  have hκ_pos : 0 < InnerProductGeometry.frenetCurvature gudermannianCurve u := by
    rw [frenetCurvature_gudermannianCurve]; exact Real.sqrt_pos.mpr (by positivity)
  have hκ_deriv := hasDerivAt_frenetCurvature_gudermannianCurve u
  have hd_eq : deriv (fun t ↦ -1 / InnerProductGeometry.frenetCurvature gudermannianCurve t) u =
      ((Real.cosh u - 2 / Real.cosh u) * (Real.sinh u * (1 + 2 / Real.cosh u ^ 2)) /
        Real.sqrt ((Real.cosh u - 2 / Real.cosh u) ^ 2 + 1)) /
        InnerProductGeometry.frenetCurvature gudermannianCurve u ^ 2 := by
    have hd := ((hasDerivAt_const u (-1 : ℝ)).fun_div hκ_deriv hκ_pos.ne').deriv
    dsimp only at hd; rw [hd]; ring
  rw [hd_eq]
  have hsinh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr (by linarith [hu.1])
  have hcosh_gt : Real.cosh 1 < Real.cosh u :=
    Real.cosh_lt_cosh.mpr (by simpa [abs_of_pos (by linarith [hu.1] : 0 < u)] using hu.1)
  have hcosh_sq : 2 < Real.cosh u ^ 2 := by
    have h1 := cosh_one_sq_gt_two
    have h2 : Real.cosh 1 ^ 2 < Real.cosh u ^ 2 :=
      sq_lt_sq' (by linarith [Real.cosh_pos 1, Real.cosh_pos u]) hcosh_gt
    linarith
  have hg_pos : 0 < Real.cosh u - 2 / Real.cosh u := by
    rw [sub_pos, div_lt_iff₀ (Real.cosh_pos u), ← sq]; exact hcosh_sq
  have hnum_pos : 0 < (Real.cosh u - 2 / Real.cosh u) *
      (Real.sinh u * (1 + 2 / Real.cosh u ^ 2)) /
      Real.sqrt ((Real.cosh u - 2 / Real.cosh u) ^ 2 + 1) := by positivity
  exact div_pos hnum_pos (sq_pos_of_pos hκ_pos)

/-- **Counterexample to the classical exponential transcription in `\label{prop1}` and the
spherical radius formula (lines 339 and 389–390)**: the Gudermannian unit-speed curve on
$\mathbb{S}_*^2$ ($r = 1_*$) is $C^\infty_*$ and multiplicatively twisted on
$(e^1, e^3)$, yet at $s = e^2$ both literal classical formulas fail. -/
theorem counterexample_prop1_classical_exp_typo :
    ∃ x : MulReal → MulEuclideanSpace 3,
      MulVecContDiffOn 3 x (Set.Ioo (mulOfReal 1) (mulOfReal 3)) ∧
      IsMulUnitSpeedOn x (Set.Ioo (mulOfReal 1) (mulOfReal 3)) ∧
      IsMulSphericalOn x (Set.Ioo (mulOfReal 1) (mulOfReal 3)) 0 1 ∧
      IsMulTwistedOn x (Set.Ioo (mulOfReal 1) (mulOfReal 3)) ∧
      let s := mulOfReal 2
      let d := s.val * deriv (fun t : ℝ ↦
        if ht : 0 < t then -1 / Real.log (mulCurvature x (ofPosReal t ht)).val else 0) s.val
      (Real.log (1 : MulReal).val) ^ 2 ≠
        (1 / Real.log (mulCurvature x s).val) ^ 2 +
          (Real.exp d / Real.log (mulTorsion x s).val) ^ 2 ∧
      ¬ ∀ i : Fin 3, ((x s).coord i).val =
        Real.exp (-Real.log ((mulPrincipalNormal x s).coord i).val /
            Real.log (mulCurvature x s).val +
          Real.exp d * Real.log ((mulBinormal x s).coord i).val /
            Real.log (mulTorsion x s).val) := by
  let x : MulReal → MulEuclideanSpace 3 := ofEuclideanCurve gudermannianCurve
  have hx_cd : MulVecContDiffOn 3 x (Set.Ioo (mulOfReal 1) (mulOfReal 3)) := by
    rw [mulVecContDiffOn_ofEuclideanCurve_iff, mulLog_image_Ioo, mulLog_mulOfReal,
      mulLog_mulOfReal]
    exact contDiff_gudermannianCurve.contDiffOn
  have hx_unit : IsMulUnitSpeedOn x (Set.Ioo (mulOfReal 1) (mulOfReal 3)) := by
    rw [isMulUnitSpeedOn_iff_euclidean
      (fun s hs ↦ hx_cd.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs)]
    intro s _
    rw [toEuclideanCurve_ofEuclideanCurve]
    exact norm_deriv_gudermannianCurve (mulLog s)
  have hx_sph : IsMulSphericalOn x (Set.Ioo (mulOfReal 1) (mulOfReal 3)) 0 1 := fun s _ ↦ by
    rw [mem_mulSphere_iff, sub_zero, ← mulLog_inj, mulLog_mulNorm, mulLog_one,
      toEuclidean_ofEuclideanCurve]
    exact norm_gudermannianCurve (mulLog s)
  have hx_κ_pos : ∀ s ∈ Set.Ioo (mulOfReal 1) (mulOfReal 3),
      0 < mulCurvature x s := fun s _ ↦ by
    rw [← mulLog_lt_iff, mulLog_zero, mulLog_mulCurvature, toEuclideanCurve_ofEuclideanCurve,
      frenetCurvature_gudermannianCurve]
    exact Real.sqrt_pos.mpr (by positivity)
  have hd_pos : ∀ s ∈ Set.Ioo (mulOfReal 1) (mulOfReal 3),
      0 < mulLog (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s) := fun s hs ↦ by
    rw [mulDeriv_def, mulLog_mulOfReal]
    have hfun : (fun u : ℝ ↦ mulLog ((-1 : MulReal) / mulCurvature x (mulOfReal u))) =
        fun u ↦ -1 / InnerProductGeometry.frenetCurvature gudermannianCurve u := by
      funext u
      rw [mulLog_div, mulLog_neg, mulLog_one, mulLog_mulCurvature,
        toEuclideanCurve_ofEuclideanCurve, mulLog_mulOfReal]
    rw [hfun]
    exact deriv_neg_one_div_frenetCurvature_gudermannianCurve_pos
      ⟨by simpa using mulLog_lt_iff.mpr hs.1, by simpa using mulLog_lt_iff.mpr hs.2⟩
  have hx_tw : IsMulTwistedOn x (Set.Ioo (mulOfReal 1) (mulOfReal 3)) := fun s hs ↦ by
    refine ⟨(hx_κ_pos s hs).ne', ?_⟩
    have hrel := mulDeriv_neg_one_div_mulCurvature_eq_mulTorsion_mul_mulBinormComp
      hx_cd hx_unit hx_sph hx_κ_pos hs
    intro hτ0
    rw [hτ0, zero_mul] at hrel
    have hpos := hd_pos s hs
    rw [hrel, mulLog_zero] at hpos
    exact lt_irrefl 0 hpos
  let s : MulReal := mulOfReal 2
  have hs_mem : s ∈ Set.Ioo (mulOfReal 1) (mulOfReal 3) := by
    refine ⟨mulLog_lt_iff.mp ?_, mulLog_lt_iff.mp ?_⟩ <;>
      · simp only [s, mulLog_mulOfReal]; norm_num
  have hb_pos : 0 < mulLog (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s) :=
    hd_pos s hs_mem
  have hd_eq : mulLog (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s) =
      s.val * deriv (fun t : ℝ ↦
        if ht : 0 < t then -1 / Real.log (mulCurvature x (ofPosReal t ht)).val else 0) s.val :=
    mulLog_mulDeriv_neg_one_div_mulCurvature x s
  have hexp_gt : mulLog (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s) <
      Real.exp (mulLog (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s)) := by
    linarith [Real.add_one_lt_exp (ne_of_gt hb_pos)]
  have hlog_τ_ne : Real.log (mulTorsion x s).val ≠ 0 := by
    rw [← mulLog_eq_log_val, ne_eq, ← mulLog_zero, mulLog_inj]
    exact (hx_tw s hs_mem).2
  refine ⟨x, hx_cd, hx_unit, hx_sph, hx_tw, ?_, ?_⟩
  · intro heq
    have htrue := log_radius_sq_eq_of_isMulSphericalOn_twisted_classical
      hx_cd hx_unit hx_sph hx_tw hs_mem
    rw [← hd_eq] at heq htrue
    have hsq_eq : (mulLog (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s) /
        Real.log (mulTorsion x s).val) ^ 2 =
        (Real.exp (mulLog (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s)) /
          Real.log (mulTorsion x s).val) ^ 2 := by
      linarith
    have hsq_lt : (mulLog (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s)) ^ 2 <
        (Real.exp (mulLog (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s))) ^ 2 :=
      sq_lt_sq' (by linarith) hexp_gt
    rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero 2 hlog_τ_ne) (pow_ne_zero 2 hlog_τ_ne)]
      at hsq_eq
    nlinarith [sq_pos_of_ne_zero hlog_τ_ne]
  · intro hcoord
    have htrue := val_coord_of_isMulSphericalOn_twisted_classical
      hx_cd hx_unit hx_sph hx_tw hs_mem
    have hbin_zero : ∀ i : Fin 3, Real.log ((mulBinormal x s).coord i).val = 0 := fun i ↦ by
      have hi := (htrue i).symm.trans (hcoord i)
      have hexp_inj := Real.exp_injective hi
      rw [← hd_eq] at hexp_inj
      have hdiff : (Real.exp (mulLog (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s)) -
          mulLog (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s)) *
          (Real.log ((mulBinormal x s).coord i).val / Real.log (mulTorsion x s).val) = 0 := by
        linear_combination -hexp_inj
      have hne0 : Real.exp (mulLog (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s)) -
          mulLog (mulDeriv (fun u ↦ (-1 : MulReal) / mulCurvature x u) s) ≠ 0 := by
        linarith
      have hq := (mul_eq_zero.mp hdiff).resolve_left hne0
      exact (div_eq_zero_iff.mp hq).resolve_right hlog_τ_ne
    have hbn0 : mulBinormal x s = 0 := MulEuclideanSpace.ext (funext fun i ↦ by
      rw [zero_coord, ← mulLog_inj, mulLog_zero, mulLog_eq_log_val]; exact hbin_zero i)
    have hunit_b := (isMulUnitary_def _).mp
      (isMulRightHandedFrame_frenet (hx_κ_pos s hs_mem)).isMulUnitary_b
    rw [hbn0, mulNorm_zero] at hunit_b
    exact zero_ne_one hunit_b

end ErrataCounterexamples

end Papers.arxiv_2307_16782
