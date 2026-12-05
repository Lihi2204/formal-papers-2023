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

public import Papers.arxiv_2307_16782.FrenetFrame

import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
import PaperLib.Geometry.DifferentialGeometry.Lancret
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multiplicative Frenet Planes, Line/Plane Characterizations, and Position Decomposition

This module develops the multiplicative osculating, normal, and rectifying planes, line and
planar characterizations via vanishing multiplicative curvature or torsion, multiplicative
spherical curves, Frenet-frame decomposition, and orthogonal projections of the position vector,
and concrete twisted space-curve witnesses from `arXiv:2307.16782v1`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `mulOsculatingPlane`, `mulNormalPlane`, `mulRectifyingPlane`: the multiplicative osculating,
  normal, and rectifying planes along a space curve.
* `mulCurvature_eq_zero_on_Ioo_iff_subset_mulLine_at`,
  `mulCurvature_eq_zero_on_Ioo_iff_exists_mulLine`,
  `mulTorsion_eq_zero_on_Ioo_iff_subset_mulOsculatingPlane`,
  `mulTorsion_eq_zero_on_Ioo_iff_exists_mulPlane`: multiplicative line and osculating-plane
  characterizations.
* `IsMulSphericalOn`, `mulTanComp`, `mulPrinNormComp`, `mulBinormComp`, `mul_decomp_eq`,
  `val_mul_decomp_eq`, `mulTangentProj`, `mulNormalProj`, `mulNorm_mulTangentProj`,
  `mulNorm_mulTangentProj_of_nonneg`, `mulNorm_mulNormalProj_sq_of_biregular`,
  `val_mulNorm_mulNormalProj_of_biregular`, `val_mulNorm_mulNormalProj_coord_of_biregular`:
  multiplicative spherical curves, Frenet position decomposition, and orthogonal projections.
* `exists_mulTwisted_unitSpeed`, `not_isMulRegularOn_const`,
  `counterexample_mulNorm_mulTangentProj_neg`: non-vacuity witness, constant-curve sanity check,
  and tangential-projection norm sign counterexample.

## Source correspondence

* `Manuscript-Aydin,Has,Yilmaz.tex`:
  * `\label{sec3}` (Frenet planes, line/plane characterizations, spherical curves):
    `mulOsculatingPlane`, `mulNormalPlane`, `mulRectifyingPlane`,
    `mulCurvature_eq_zero_on_Ioo_iff_subset_mulLine_at`,
    `mulTorsion_eq_zero_on_Ioo_iff_subset_mulOsculatingPlane`, `IsMulSphericalOn`.
  * `\label{decomp-1}`, `\label{decomp-2}`: `mulTanComp`, `mulPrinNormComp`, `mulBinormComp`,
    `mul_decomp_eq`, `val_mul_decomp_eq`, `mulTangentProj`, `mulNormalProj`,
    `mulNorm_mulTangentProj`, `mulNorm_mulNormalProj_sq_of_biregular`,
    `val_mulNorm_mulNormalProj_of_biregular`.

## Formalization Notes

* Section 3 (line 317): the multiplicative tangential projection norm satisfies
  `\|\mathbf{x}^{\intercal_*}(s)\|_* = |\langle \mathbf{x}(s), \mathbf{t}(s) \rangle_*|_*`,
  so the unguarded equality `\langle \mathbf{x}(s), \mathbf{t}(s) \rangle_*` requires
  `\langle \mathbf{x}(s), \mathbf{t}(s) \rangle_* \ge 0_*`; see
  `counterexample_mulNorm_mulTangentProj_neg` (a global $C^3_*$ unit-speed biregular and
  twisted space curve).
-/

@[expose] public section

namespace Papers.arxiv_2307_16782

open Filter Set WithLp
open scoped EuclideanSpace RealInnerProductSpace Topology

/-! ### 1. Multiplicative Planes, Line/Plane Characterizations, and Position Decomposition -/

section PlanesAndDecomposition

/-- Multiplicative osculating plane of $\gamma$ at $s$. -/
noncomputable def mulOsculatingPlane (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    Set (MulEuclideanSpace 3) := mulPlane (γ s) (mulBinormal γ s)
theorem mulOsculatingPlane_def (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulOsculatingPlane γ s = mulPlane (γ s) (mulBinormal γ s) := rfl
@[simp] theorem mem_mulOsculatingPlane_iff {γ : MulReal → MulEuclideanSpace 3} {s : MulReal}
    {Q : MulEuclideanSpace 3} :
    Q ∈ mulOsculatingPlane γ s ↔ mulInner (Q - γ s) (mulBinormal γ s) = 0 := Iff.rfl

/-- Multiplicative normal plane of $\gamma$ at $s$. -/
noncomputable def mulNormalPlane (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    Set (MulEuclideanSpace 3) := mulPlane (γ s) (mulTangent γ s)
theorem mulNormalPlane_def (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulNormalPlane γ s = mulPlane (γ s) (mulTangent γ s) := rfl
@[simp] theorem mem_mulNormalPlane_iff {γ : MulReal → MulEuclideanSpace 3} {s : MulReal}
    {Q : MulEuclideanSpace 3} :
    Q ∈ mulNormalPlane γ s ↔ mulInner (Q - γ s) (mulTangent γ s) = 0 := Iff.rfl

/-- Multiplicative rectifying plane of $\gamma$ at $s$. -/
noncomputable def mulRectifyingPlane (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    Set (MulEuclideanSpace 3) := mulPlane (γ s) (mulPrincipalNormal γ s)
theorem mulRectifyingPlane_def (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulRectifyingPlane γ s = mulPlane (γ s) (mulPrincipalNormal γ s) := rfl
@[simp] theorem mem_mulRectifyingPlane_iff {γ : MulReal → MulEuclideanSpace 3} {s : MulReal}
    {Q : MulEuclideanSpace 3} :
    Q ∈ mulRectifyingPlane γ s ↔ mulInner (Q - γ s) (mulPrincipalNormal γ s) = 0 := Iff.rfl
theorem mem_mulRectifyingPlane_zero_iff (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    0 ∈ mulRectifyingPlane γ s ↔ mulInner (γ s) (mulPrincipalNormal γ s) = 0 := by
  rw [mem_mulRectifyingPlane_iff, zero_sub, mulInner_neg_left, neg_eq_zero]

private theorem frenetCurvature_eq_zero_of_mem_line {X : ℝ → EuclideanSpace ℝ (Fin 3)}
    {a b : ℝ} (hX : ContDiffOn ℝ 2 X (Set.Ioo a b)) {P v : EuclideanSpace ℝ (Fin 3)}
    (hline : ∀ u ∈ Set.Ioo a b, ∃ t : ℝ, X u = P + t • v) :
    ∀ u ∈ Set.Ioo a b, InnerProductGeometry.frenetCurvature X u = 0 := fun u hu ↦ by
  by_cases hv : v = 0
  · have hd : deriv X u = 0 := ((hasDerivAt_const u P).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun w hw ↦ by
        obtain ⟨t, ht⟩ := hline w hw; simp [ht, hv])).deriv
    simp [InnerProductGeometry.frenetCurvature_def, hd]
  · let r : ℝ → ℝ := fun w ↦ ⟪X w - P, v⟫ / ‖v‖ ^ 2
    have hr_cd : ContDiffOn ℝ 2 r (Set.Ioo a b) :=
      ((hX.sub contDiffOn_const).inner ℝ contDiffOn_const).div_const _
    have hev_X : X =ᶠ[𝓝 u] fun w ↦ P + r w • v :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun w hw ↦ by
        obtain ⟨t, ht⟩ := hline w hw
        have ht_eq : r w = t := by
          dsimp [r]
          rw [ht, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))]
        dsimp only; rw [ht, ht_eq]
    have hr_at := hr_cd.contDiffAt (isOpen_Ioo.mem_nhds hu)
    have hd1 : deriv X =ᶠ[𝓝 u] fun w ↦ deriv r w • v := by
      filter_upwards [hr_at.eventually (by simp), hev_X.eventuallyEq_nhds] with w hw hweq
      have hdw : HasDerivAt r (deriv r w) w := (hw.differentiableAt (by norm_num)).hasDerivAt
      have had : HasDerivAt (fun z ↦ P + r z • v) (deriv r w • v) w := by
        have had0 := (hasDerivAt_const w P).add (hdw.smul_const v)
        rwa [zero_add] at had0
      rw [hweq.deriv_eq, had.deriv]
    have hd2_has : HasDerivAt (fun w ↦ deriv r w • v) (deriv (deriv r) u • v) u :=
      ((hr_at.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
        |>.smul_const v
    rw [InnerProductGeometry.frenetCurvature_eq_norm_crossProduct_div, hd1.self_of_nhds,
      (hd2_has.congr_of_eventuallyEq hd1).deriv, ofLp_smul, ofLp_smul, LinearMap.map_smul₂,
      map_smul, cross_self, smul_zero, smul_zero, toLp_zero, norm_zero, zero_div]

/-- **Line characterization**: a $C^2_*$ unit-speed space curve on $(p, q)$ has vanishing
multiplicative curvature everywhere on $(p, q)$ if and only if it lies on the multiplicative
tangent line through $\gamma(s_0)$ in direction $\gamma^*(s_0)$. -/
theorem mulCurvature_eq_zero_on_Ioo_iff_subset_mulLine_at
    {γ : MulReal → MulEuclideanSpace 3} {p q s₀ : MulReal}
    (hs₀ : s₀ ∈ Set.Ioo p q) (hγ : MulVecContDiffOn 2 γ (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn γ (Set.Ioo p q)) :
    (∀ s ∈ Set.Ioo p q, mulCurvature γ s = 0) ↔
      ∀ s ∈ Set.Ioo p q, γ s ∈ mulLine (γ s₀) (mulVecDeriv γ s₀) := by
  have hX := (mulVecContDiffOn_Ioo_iff 2 γ p q).mp hγ
  have hX_unit : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q), ‖deriv (toEuclideanCurve γ) u‖ = 1 :=
    fun u hu ↦ by
      have hu_eq := (isMulUnitSpeedOn_iff_euclidean
        (fun s hs ↦ hγ.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs)).mp hunit
        (mulOfReal u) (mem_Ioo_of_mulLog hu)
      rwa [mulLog_mulOfReal] at hu_eq
  have hEuc := InnerProductGeometry.frenetCurvature_eq_zero_on_Ioo_iff_eq_line
    (mulLog_mem_Ioo hs₀) hX hX_unit
  refine ⟨fun hκ s hs ↦ ⟨s - s₀, ?_⟩, fun hline s hs ↦ ?_⟩
  · have hline := hEuc.mp (fun u hu ↦ by simpa [← mulLog_inj] using hκ _ (mem_Ioo_of_mulLog hu))
      (mulLog s) (mulLog_mem_Ioo hs)
    rw [← toEuclidean_inj, toEuclidean_add, toEuclidean_smul, mulLog_sub,
      hγ.toEuclidean_mulVecDeriv isOpen_Ioo (by norm_num) hs₀]
    simpa [toEuclideanCurve_def, mulOfReal_mulLog] using hline
  · rw [← mulLog_inj, mulLog_mulCurvature, mulLog_zero]
    refine frenetCurvature_eq_zero_of_mem_line hX (P := toEuclidean (γ s₀))
      (v := toEuclidean (mulVecDeriv γ s₀)) (fun u hu ↦ ?_) (mulLog s) (mulLog_mem_Ioo hs)
    obtain ⟨t, ht⟩ := hline (mulOfReal u) (mem_Ioo_of_mulLog hu)
    have htu := congrArg toEuclidean ht
    exact ⟨mulLog t, by simpa [toEuclideanCurve_def, toEuclidean_add, toEuclidean_smul] using htu⟩

/-- Existential multiplicative line characterization for $C^2_*$ unit-speed space curves. -/
theorem mulCurvature_eq_zero_on_Ioo_iff_exists_mulLine
    {γ : MulReal → MulEuclideanSpace 3} {p q s₀ : MulReal}
    (hs₀ : s₀ ∈ Set.Ioo p q) (hγ : MulVecContDiffOn 2 γ (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn γ (Set.Ioo p q)) :
    (∀ s ∈ Set.Ioo p q, mulCurvature γ s = 0) ↔
      ∃ P v : MulEuclideanSpace 3, v ≠ 0 ∧ ∀ s ∈ Set.Ioo p q, γ s ∈ mulLine P v := by
  refine ⟨fun hκ ↦ ⟨γ s₀, mulVecDeriv γ s₀, hunit.isMulRegularOn s₀ hs₀,
    (mulCurvature_eq_zero_on_Ioo_iff_subset_mulLine_at hs₀ hγ hunit).mp hκ⟩, ?_⟩
  rintro ⟨P, v, _, hline⟩ s hs
  have hX := (mulVecContDiffOn_Ioo_iff 2 γ p q).mp hγ
  rw [← mulLog_inj, mulLog_mulCurvature, mulLog_zero]
  refine frenetCurvature_eq_zero_of_mem_line hX (P := toEuclidean P) (v := toEuclidean v)
    (fun u hu ↦ ?_) (mulLog s) (mulLog_mem_Ioo hs)
  obtain ⟨t, ht⟩ := hline (mulOfReal u) (mem_Ioo_of_mulLog hu)
  have htu := congrArg toEuclidean ht
  exact ⟨mulLog t, by simpa [toEuclideanCurve_def, toEuclidean_add, toEuclidean_smul] using htu⟩

private theorem mulTorsion_eq_zero_of_mem_mulPlane
    {γ : MulReal → MulEuclideanSpace 3} {p q s₀ : MulReal}
    (hs₀ : s₀ ∈ Set.Ioo p q) (hγ : MulVecContDiffOn 3 γ (Set.Ioo p q))
    (hκ : ∀ s ∈ Set.Ioo p q, mulCurvature γ s ≠ 0) {P v : MulEuclideanSpace 3}
    (hv0 : v ≠ 0) (hpl : ∀ s ∈ Set.Ioo p q, γ s ∈ mulPlane P v) :
    ∀ s ∈ Set.Ioo p q, mulTorsion γ s = 0 := fun s hs ↦ by
  have hX := (mulVecContDiffOn_Ioo_iff 3 γ p q).mp hγ
  have hκX : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q),
      0 < InnerProductGeometry.frenetCurvature (toEuclideanCurve γ) u := fun u hu ↦ by
    have hpos := (mulCurvature_pos_iff_ne_zero γ _).mpr (hκ _ (mem_Ioo_of_mulLog hu))
    simpa [← mulLog_lt_iff] using hpos
  let w := toEuclidean v
  have hw0 : w ≠ 0 := by simpa [w, ← toEuclidean_zero, toEuclidean_inj] using hv0
  have hunit_w : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hplaneX : ∀ u ∈ Set.Ioo (mulLog p) (mulLog q),
      ⟪toEuclideanCurve γ u - toEuclideanCurve γ (mulLog s₀), ‖w‖⁻¹ • w⟫ = 0 := fun u hu ↦ by
    have h1 := hpl (mulOfReal u) (mem_Ioo_of_mulLog hu); have h2 := hpl s₀ hs₀
    rw [mem_mulPlane_iff, ← mulLog_inj, mulLog_mulInner, mulLog_zero, toEuclidean_sub] at h1 h2
    have hdiff : toEuclideanCurve γ u - toEuclideanCurve γ (mulLog s₀) =
        (toEuclidean (γ (mulOfReal u)) - toEuclidean P) -
          (toEuclidean (γ s₀) - toEuclidean P) := by
      simp only [toEuclideanCurve_def, mulOfReal_mulLog]; abel
    rw [real_inner_smul_right, hdiff, inner_sub_left, mul_eq_zero]; right; rw [sub_eq_zero]
    simpa [toEuclideanCurve_def, mulOfReal_mulLog, w] using h1.trans h2.symm
  rw [← mulLog_inj, mulLog_mulTorsion, mulLog_zero]
  exact (InnerProductGeometry.frenetTorsion_eq_zero_on_Ioo_iff_planar
    (mulLog_mem_Ioo hs₀) hX hκX).mpr ⟨‖w‖⁻¹ • w, hunit_w, hplaneX⟩ (mulLog s) (mulLog_mem_Ioo hs)

/-- **Osculating-plane / planarity characterization**: a $C^3_*$ space curve with nonvanishing
multiplicative curvature on $(p, q)$ has zero torsion on $(p, q)$ if and only if it lies in its
multiplicative osculating plane at $s_0$. -/
theorem mulTorsion_eq_zero_on_Ioo_iff_subset_mulOsculatingPlane
    {γ : MulReal → MulEuclideanSpace 3} {p q s₀ : MulReal}
    (hs₀ : s₀ ∈ Set.Ioo p q) (hγ : MulVecContDiffOn 3 γ (Set.Ioo p q))
    (hκ : ∀ s ∈ Set.Ioo p q, mulCurvature γ s ≠ 0) :
    (∀ s ∈ Set.Ioo p q, mulTorsion γ s = 0) ↔
      ∀ s ∈ Set.Ioo p q, γ s ∈ mulOsculatingPlane γ s₀ := by
  have hκpos : ∀ s ∈ Set.Ioo p q, 0 < mulCurvature γ s := fun s hs ↦
    (mulCurvature_pos_iff_ne_zero γ s).mpr (hκ s hs)
  constructor
  · intro hτ s hs
    have hB_const : ∀ r ∈ Set.Ioo p q, mulBinormal γ r = mulBinormal γ s₀ := fun r hr ↦
      eq_of_hasMulVecDerivAt_zero_on_Ioo (fun t ht ↦ by
        simpa [hτ t ht] using hasMulVecDerivAt_mulBinormal isOpen_Ioo hγ ht (hκpos t ht)) hr hs₀
    let f : MulReal → MulReal := fun r ↦ mulInner (γ r - γ s₀) (mulBinormal γ s₀)
    have hf_has : ∀ r ∈ Set.Ioo p q, HasMulDerivAt f 0 r := fun r hr ↦ by
      have hdr := (hγ.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hr).hasMulVecDerivAt
      have hin := hasMulDerivAt_mulInner
        (by simpa using hdr.sub (hasMulVecDerivAt_const (γ s₀) r))
        (hasMulVecDerivAt_const (mulBinormal γ s₀) r)
      have htan : mulVecDeriv γ r = mulNorm (mulVecDeriv γ r) • mulTangent γ r := by
        rw [mulTangent_eq_div_mulNorm (hγ.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hr),
          smul_smul, mul_one_div_cancel ?_, one_smul]
        rw [ne_eq, ← mulLog_inj, mulLog_mulNorm, mulLog_zero,
          hγ.toEuclidean_mulVecDeriv isOpen_Ioo (by norm_num) hr]
        have hp := InnerProductGeometry.frenetCurvature_pos_iff.mp
          (by simpa [← mulLog_lt_iff] using hκpos r hr)
        exact norm_ne_zero_iff.mpr hp.1
      have hz : mulInner (mulVecDeriv γ r) (mulBinormal γ s₀) + mulInner (γ r - γ s₀) 0 = 0 := by
        rw [mulInner_zero_right, add_zero, ← hB_const r hr, htan, mulInner_smul_left,
          (isMulRightHandedFrame_frenet (hκpos r hr)).mulInner_t_b, mul_zero]
      rwa [hz] at hin
    rw [mem_mulOsculatingPlane_iff]
    exact (eq_of_hasMulDerivAt_zero_on_Ioo hf_has hs hs₀).trans (by simp [f])
  · intro hosc
    have hb0 : mulBinormal γ s₀ ≠ 0 := fun h0 ↦ by
      have hu := (isMulRightHandedFrame_frenet (hκpos s₀ hs₀)).isMulUnitary_b
      rw [isMulUnitary_def, h0, mulNorm_zero] at hu; exact zero_ne_one hu
    exact mulTorsion_eq_zero_of_mem_mulPlane hs₀ hγ hκ hb0 hosc

/-- Existential multiplicative plane characterization for $C^3_*$ space curves with nonvanishing
curvature. -/
theorem mulTorsion_eq_zero_on_Ioo_iff_exists_mulPlane
    {γ : MulReal → MulEuclideanSpace 3} {p q s₀ : MulReal}
    (hs₀ : s₀ ∈ Set.Ioo p q) (hγ : MulVecContDiffOn 3 γ (Set.Ioo p q))
    (hκ : ∀ s ∈ Set.Ioo p q, mulCurvature γ s ≠ 0) :
    (∀ s ∈ Set.Ioo p q, mulTorsion γ s = 0) ↔
      ∃ P v : MulEuclideanSpace 3, v ≠ 0 ∧ ∀ s ∈ Set.Ioo p q, γ s ∈ mulPlane P v := by
  refine ⟨fun hτ ↦ ?_, fun ⟨P, v, hv0, hpl⟩ ↦
    mulTorsion_eq_zero_of_mem_mulPlane hs₀ hγ hκ hv0 hpl⟩
  have hb0 : mulBinormal γ s₀ ≠ 0 := fun h0 ↦ by
    have hu := (isMulRightHandedFrame_frenet
      ((mulCurvature_pos_iff_ne_zero γ s₀).mpr (hκ s₀ hs₀))).isMulUnitary_b
    rw [isMulUnitary_def, h0, mulNorm_zero] at hu; exact zero_ne_one hu
  exact ⟨γ s₀, mulBinormal γ s₀, hb0,
    (mulTorsion_eq_zero_on_Ioo_iff_subset_mulOsculatingPlane hs₀ hγ hκ).mp hτ⟩

/-- A curve $\gamma : \mathbb{R}_* \to \mathbb{E}_*^3$ is **multiplicatively spherical** on $I$
with center $C$ and radius $r$ if $\gamma(s) \in S^2_*(C, r)$ for all $s \in I$. -/
def IsMulSphericalOn (γ : MulReal → MulEuclideanSpace 3) (I : Set MulReal)
    (C : MulEuclideanSpace 3) (r : MulReal) : Prop := ∀ s ∈ I, γ s ∈ mulSphere 3 C r
theorem isMulSphericalOn_def (γ : MulReal → MulEuclideanSpace 3) (I : Set MulReal)
    (C : MulEuclideanSpace 3) (r : MulReal) :
    IsMulSphericalOn γ I C r ↔ ∀ s ∈ I, γ s ∈ mulSphere 3 C r := Iff.rfl
theorem isMulSphericalOn_iff_mulNorm (γ : MulReal → MulEuclideanSpace 3) (I : Set MulReal)
    (C : MulEuclideanSpace 3) (r : MulReal) :
    IsMulSphericalOn γ I C r ↔ ∀ s ∈ I, mulNorm (γ s - C) = r :=
  forall₂_congr fun _ _ ↦ mem_mulSphere_iff
theorem IsMulSphericalOn.mono {γ : MulReal → MulEuclideanSpace 3} {I₁ I₂ : Set MulReal}
    {C : MulEuclideanSpace 3} {r : MulReal}
    (h : IsMulSphericalOn γ I₂ C r) (hsub : I₁ ⊆ I₂) : IsMulSphericalOn γ I₁ C r :=
  fun s hs ↦ h s (hsub hs)

/-- Multiplicative tangential component $\langle \gamma(s), \mathbf{t}(s) \rangle_*$. -/
noncomputable def mulTanComp (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) : MulReal :=
  mulInner (γ s) (mulTangent γ s)
theorem mulTanComp_def (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulTanComp γ s = mulInner (γ s) (mulTangent γ s) := rfl

/-- Multiplicative principal normal component $\langle \gamma(s), \mathbf{n}(s) \rangle_*$. -/
noncomputable def mulPrinNormComp (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) : MulReal :=
  mulInner (γ s) (mulPrincipalNormal γ s)
theorem mulPrinNormComp_def (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulPrinNormComp γ s = mulInner (γ s) (mulPrincipalNormal γ s) := rfl

/-- Multiplicative binormal component $\langle \gamma(s), \mathbf{b}(s) \rangle_*$. -/
noncomputable def mulBinormComp (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) : MulReal :=
  mulInner (γ s) (mulBinormal γ s)
theorem mulBinormComp_def (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulBinormComp γ s = mulInner (γ s) (mulBinormal γ s) := rfl

/-- Multiplicative position-vector decomposition in the Frenet frame. -/
theorem mul_decomp_eq {γ : MulReal → MulEuclideanSpace 3} {s : MulReal}
    (hκ : 0 < mulCurvature γ s) :
    γ s = mulTanComp γ s • mulTangent γ s + mulPrinNormComp γ s • mulPrincipalNormal γ s +
      mulBinormComp γ s • mulBinormal γ s :=
  (isMulRightHandedFrame_frenet hκ).eq_mulInner_smul_add (γ s)

/-- Classical exponential coordinate form of the multiplicative Frenet decomposition. -/
theorem val_mul_decomp_eq {γ : MulReal → MulEuclideanSpace 3} {s : MulReal}
    (hκ : 0 < mulCurvature γ s) (i : Fin 3) :
    ((γ s).coord i).val =
      Real.exp (Real.log (mulTanComp γ s).val * Real.log ((mulTangent γ s).coord i).val +
        Real.log (mulPrinNormComp γ s).val * Real.log ((mulPrincipalNormal γ s).coord i).val +
        Real.log (mulBinormComp γ s).val * Real.log ((mulBinormal γ s).coord i).val) := by
  have hc := congrArg (fun v : MulEuclideanSpace 3 ↦ (v.coord i).val) (mul_decomp_eq hκ)
  rw [add_coord, add_coord, val_add_eq_exp, val_add_eq_exp, Real.log_exp, smul_coord,
    smul_coord, smul_coord, val_mul_eq_exp, val_mul_eq_exp, val_mul_eq_exp, Real.log_exp,
    Real.log_exp, Real.log_exp] at hc
  exact hc

/-- Multiplicative tangential projection $\gamma^{\intercal_*}(s) =
\langle \gamma(s), \mathbf{t}(s) \rangle_* \cdot_* \mathbf{t}(s)$. -/
noncomputable def mulTangentProj (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    MulEuclideanSpace 3 := mulTanComp γ s • mulTangent γ s
theorem mulTangentProj_def (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulTangentProj γ s = mulTanComp γ s • mulTangent γ s := rfl

/-- Multiplicative normal projection $\gamma^{\perp_*}(s) =
\gamma(s) -_* \gamma^{\intercal_*}(s)$. -/
noncomputable def mulNormalProj (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    MulEuclideanSpace 3 := γ s - mulTangentProj γ s
theorem mulNormalProj_def (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulNormalProj γ s = γ s - mulTangentProj γ s := rfl

theorem mulTangentProj_add_mulNormalProj (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulTangentProj γ s + mulNormalProj γ s = γ s := add_sub_cancel _ _

theorem isMulUnitary_mulTangent {γ : MulReal → MulEuclideanSpace 3} {s : MulReal}
    (hdiff : MulVecDifferentiableAt γ s) (hreg : mulVecDeriv γ s ≠ 0) :
    IsMulUnitary (mulTangent γ s) := by
  rw [isMulUnitary_iff_norm_toEuclidean, toEuclidean_mulTangent]
  refine InnerProductGeometry.norm_curveTangent ?_
  rw [← toEuclidean_mulVecDeriv_of_differentiableAt hdiff]
  simpa [← toEuclidean_zero, toEuclidean_inj] using hreg

theorem isMulOrthogonal_mulTangentProj_mulNormalProj {γ : MulReal → MulEuclideanSpace 3}
    {s : MulReal} (hdiff : MulVecDifferentiableAt γ s) (hreg : mulVecDeriv γ s ≠ 0) :
    IsMulOrthogonal (mulTangentProj γ s) (mulNormalProj γ s) := by
  have hu : mulInner (mulTangent γ s) (mulTangent γ s) = 1 :=
    (isMulUnitary_iff_mulInner_self _).mp (isMulUnitary_mulTangent hdiff hreg)
  rw [isMulOrthogonal_def, mulNormalProj_def, mulTangentProj_def, mulInner_sub_right,
    mulInner_smul_left, mulInner_smul_left, mulInner_smul_right, mulInner_comm (mulTangent γ s),
    hu, mul_one, mulTanComp_def, sub_self]

theorem mulNorm_mulTangentProj {γ : MulReal → MulEuclideanSpace 3} {s : MulReal}
    (hdiff : MulVecDifferentiableAt γ s) (hreg : mulVecDeriv γ s ≠ 0) :
    mulNorm (mulTangentProj γ s) = |mulTanComp γ s| := by
  rw [mulTangentProj_def, mulNorm_smul, isMulUnitary_mulTangent hdiff hreg, mul_one]

theorem mulNorm_mulTangentProj_of_nonneg {γ : MulReal → MulEuclideanSpace 3} {s : MulReal}
    (hdiff : MulVecDifferentiableAt γ s) (hreg : mulVecDeriv γ s ≠ 0)
    (hnn : 0 ≤ mulTanComp γ s) : mulNorm (mulTangentProj γ s) = mulTanComp γ s := by
  rw [mulNorm_mulTangentProj hdiff hreg, abs_of_nonneg hnn]

theorem mulInner_self_eq_mulTanComp_sq_add_mulNorm_mulNormalProj_sq
    {γ : MulReal → MulEuclideanSpace 3} {s : MulReal}
    (hdiff : MulVecDifferentiableAt γ s) (hreg : mulVecDeriv γ s ≠ 0) :
    mulInner (γ s) (γ s) = mulTanComp γ s ^ 2 + mulNorm (mulNormalProj γ s) ^ 2 := by
  have horth := isMulOrthogonal_mulTangentProj_mulNormalProj hdiff hreg
  have hcomm : mulInner (mulNormalProj γ s) (mulTangentProj γ s) = 0 := by
    rw [mulInner_comm, horth]
  calc mulInner (γ s) (γ s)
      = mulInner (mulTangentProj γ s + mulNormalProj γ s)
          (mulTangentProj γ s + mulNormalProj γ s) := by rw [mulTangentProj_add_mulNormalProj]
    _ = mulNorm (mulTangentProj γ s) ^ 2 + mulNorm (mulNormalProj γ s) ^ 2 := by
        rw [mulInner_add_left, mulInner_add_right, mulInner_add_right, horth, hcomm,
          add_zero, zero_add, mulNorm_sq, mulNorm_sq]
    _ = mulTanComp γ s ^ 2 + mulNorm (mulNormalProj γ s) ^ 2 := by
        rw [mulNorm_mulTangentProj hdiff hreg, sq_abs]

theorem mulNormalProj_eq_of_biregular {γ : MulReal → MulEuclideanSpace 3} {s : MulReal}
    (hκ : 0 < mulCurvature γ s) :
    mulNormalProj γ s =
      mulPrinNormComp γ s • mulPrincipalNormal γ s + mulBinormComp γ s • mulBinormal γ s := by
  rw [mulNormalProj_def, mulTangentProj_def]; nth_rw 1 [mul_decomp_eq hκ]; abel

theorem mulNorm_mulNormalProj_sq_of_biregular {γ : MulReal → MulEuclideanSpace 3} {s : MulReal}
    (hκ : 0 < mulCurvature γ s) :
    mulNorm (mulNormalProj γ s) ^ 2 = mulPrinNormComp γ s ^ 2 + mulBinormComp γ s ^ 2 := by
  have hf := isMulRightHandedFrame_frenet hκ
  rw [mulNormalProj_eq_of_biregular hκ, mulNorm_sq, mulInner_add_left, mulInner_add_right,
    mulInner_add_right, mulInner_smul_left, mulInner_smul_right, mulInner_smul_left,
    mulInner_smul_right, mulInner_smul_left, mulInner_smul_right, mulInner_smul_left,
    mulInner_smul_right, hf.mulInner_n_n, hf.mulInner_n_b, hf.mulInner_b_n, hf.mulInner_b_b]
  ring

theorem val_mulNorm_mulNormalProj_of_biregular {γ : MulReal → MulEuclideanSpace 3} {s : MulReal}
    (hκ : 0 < mulCurvature γ s) :
    (mulNorm (mulNormalProj γ s)).val =
      Real.exp (Real.sqrt ((Real.log (mulPrinNormComp γ s).val) ^ 2 +
        (Real.log (mulBinormComp γ s).val) ^ 2)) := by
  rw [← exp_mulLog, ← abs_of_nonneg (mulNorm_nonneg (mulNormalProj γ s)),
    ← mulSqrt_sq (mulNorm (mulNormalProj γ s)), mulNorm_mulNormalProj_sq_of_biregular hκ,
    mulLog_mulSqrt, mulLog_add, mulLog_pow, mulLog_pow, mulLog_eq_log_val, mulLog_eq_log_val]

theorem val_mulNorm_mulNormalProj_coord_of_biregular {γ : MulReal → MulEuclideanSpace 3}
    {s : MulReal} (hκ : 0 < mulCurvature γ s) :
    (mulNorm (mulNormalProj γ s)).val =
      Real.exp (Real.sqrt
        ((Real.log ((γ s).coord 0).val * Real.log ((mulPrincipalNormal γ s).coord 0).val +
          Real.log ((γ s).coord 1).val * Real.log ((mulPrincipalNormal γ s).coord 1).val +
          Real.log ((γ s).coord 2).val * Real.log ((mulPrincipalNormal γ s).coord 2).val) ^ 2 +
        (Real.log ((γ s).coord 0).val * Real.log ((mulBinormal γ s).coord 0).val +
          Real.log ((γ s).coord 1).val * Real.log ((mulBinormal γ s).coord 1).val +
          Real.log ((γ s).coord 2).val * Real.log ((mulBinormal γ s).coord 2).val) ^ 2)) := by
  have h1 : Real.log (mulPrinNormComp γ s).val =
      Real.log ((γ s).coord 0).val * Real.log ((mulPrincipalNormal γ s).coord 0).val +
        Real.log ((γ s).coord 1).val * Real.log ((mulPrincipalNormal γ s).coord 1).val +
        Real.log ((γ s).coord 2).val * Real.log ((mulPrincipalNormal γ s).coord 2).val := by
    rw [mulPrinNormComp_def, val_mulInner_eq_exp, Real.log_exp, Fin.sum_univ_three, add_assoc]
  have h2 : Real.log (mulBinormComp γ s).val =
      Real.log ((γ s).coord 0).val * Real.log ((mulBinormal γ s).coord 0).val +
        Real.log ((γ s).coord 1).val * Real.log ((mulBinormal γ s).coord 1).val +
        Real.log ((γ s).coord 2).val * Real.log ((mulBinormal γ s).coord 2).val := by
    rw [mulBinormComp_def, val_mulInner_eq_exp, Real.log_exp, Fin.sum_univ_three, add_assoc]
  rw [val_mulNorm_mulNormalProj_of_biregular hκ, h1, h2]

end PlanesAndDecomposition

/-! ### 2. Concrete Multiplicative Space-Curve Witnesses -/

section SpaceCurveWitnesses

/-- Non-vacuity witness: there exists a $C^3_*$ unit-speed multiplicative twisted curve on
$\mathbb{R}_*$ with constant unit multiplicative curvature and unit multiplicative torsion. -/
theorem exists_mulTwisted_unitSpeed :
    ∃ γ : MulReal → MulEuclideanSpace 3,
      MulVecContDiffOn 3 γ Set.univ ∧ IsMulUnitSpeedOn γ Set.univ ∧
        IsMulBiregularOn γ Set.univ ∧ IsMulTwistedOn γ Set.univ ∧
        (∀ s : MulReal, mulCurvature γ s = 1) ∧ (∀ s : MulReal, mulTorsion γ s = 1) := by
  let γ := ofEuclideanCurve (InnerProductGeometry.unitSpeedHelix 1 1)
  have hcd : MulVecContDiffOn 3 γ Set.univ := by
    rw [mulVecContDiffOn_ofEuclideanCurve_iff, mulLog_image_univ, contDiffOn_univ]
    exact InnerProductGeometry.contDiff_unitSpeedHelix 1 1
  have hκ : ∀ s : MulReal, mulCurvature γ s = 1 := fun s ↦ by
    rw [← mulLog_inj, mulLog_mulCurvature, mulLog_one, toEuclideanCurve_ofEuclideanCurve]
    exact InnerProductGeometry.frenetCurvature_unitSpeedHelix one_pos 1 (mulLog s)
  have hτ : ∀ s : MulReal, mulTorsion γ s = 1 := fun s ↦ by
    rw [← mulLog_inj, mulLog_mulTorsion, mulLog_one, toEuclideanCurve_ofEuclideanCurve]
    exact InnerProductGeometry.frenetTorsion_unitSpeedHelix one_pos 1 (mulLog s)
  have htw : IsMulTwistedOn γ Set.univ := fun s _ ↦ by
    rw [hκ s, hτ s]; exact ⟨one_ne_zero, one_ne_zero⟩
  refine ⟨γ, hcd, ?_, htw.isMulBiregularOn isOpen_univ (hcd.of_le (by norm_num)), htw, hκ, hτ⟩
  rw [isMulUnitSpeedOn_iff_euclidean (fun s _ ↦
    hcd.mulVecDifferentiableAt isOpen_univ (by norm_num) trivial)]
  intro s _; rw [toEuclideanCurve_ofEuclideanCurve]
  exact InnerProductGeometry.norm_deriv_unitSpeedHelix (by positivity) (mulLog s)

theorem not_isMulRegularOn_const :
    ¬ IsMulRegularOn (fun _ : MulReal ↦ (0 : MulEuclideanSpace 3)) Set.univ := fun h ↦
  h 0 trivial (by ext i; simp [mulVecDeriv_coord])

/-- **Counterexample (Section 3, line 317)**: there exists a global $C^3_*$ unit-speed
biregular (and twisted) space curve satisfying
$\langle \mathbf{x}(0_*), \mathbf{t}(0_*) \rangle_* < 0_*$, for which
$\|\mathbf{x}^{\intercal_*}(0_*)\|_* =
|\langle \mathbf{x}(0_*), \mathbf{t}(0_*) \rangle_*|_* \neq
\langle \mathbf{x}(0_*), \mathbf{t}(0_*) \rangle_*$. -/
theorem counterexample_mulNorm_mulTangentProj_neg :
    ∃ γ : MulReal → MulEuclideanSpace 3,
      MulVecContDiffOn 3 γ Set.univ ∧ IsMulUnitSpeedOn γ Set.univ ∧
        IsMulBiregularOn γ Set.univ ∧ IsMulTwistedOn γ Set.univ ∧
        mulTanComp γ 0 < 0 ∧ mulNorm (mulTangentProj γ 0) ≠ mulTanComp γ 0 := by
  obtain ⟨γ₀, hγ₀_cd, hγ₀_unit, -, -, hγ₀_κ, hγ₀_τ⟩ := exists_mulTwisted_unitSpeed
  let b : MulEuclideanSpace 3 := -(mulTanComp γ₀ 0 + 2) • mulTangent γ₀ 0
  let F : MulEuclideanSpace 3 → MulEuclideanSpace 3 := fun w ↦ w + b
  let γ : MulReal → MulEuclideanSpace 3 := F ∘ γ₀
  have hF : IsProperMulRigidMotion F :=
    ⟨LinearMap.id, b, fun _ ↦ rfl, LinearMap.det_id, fun _ ↦ rfl⟩
  have hγ_cd : MulVecContDiffOn 3 γ Set.univ := by
    rw [mulVecContDiffOn_iff_contDiffOn]
    have hγ₀_euc := (mulVecContDiffOn_iff_contDiffOn 3 γ₀ Set.univ).mp hγ₀_cd
    have hfun : toEuclideanCurve γ = fun u ↦ toEuclideanCurve γ₀ u + toEuclidean b :=
      funext fun u ↦ by simp [γ, F, toEuclideanCurve_def]
    rw [hfun]
    exact hγ₀_euc.add contDiffOn_const
  have hγ_unit : IsMulUnitSpeedOn γ Set.univ := isMulUnitSpeedOn_add_const hγ₀_unit b
  have hγ_κ : ∀ s : MulReal, mulCurvature γ s = 1 := fun s ↦ by
    rw [mulCurvature_rigidMotion hF isOpen_univ (hγ₀_cd.of_le (by norm_num)) trivial, hγ₀_κ s]
  have hγ_τ : ∀ s : MulReal, mulTorsion γ s = 1 := fun s ↦ by
    rw [mulTorsion_rigidMotion hF isOpen_univ hγ₀_cd trivial (by rw [hγ₀_κ s]; exact zero_lt_one),
      hγ₀_τ s]
  have hγ_tw : IsMulTwistedOn γ Set.univ := fun s _ ↦ by
    rw [hγ_κ s, hγ_τ s]; exact ⟨one_ne_zero, one_ne_zero⟩
  have hγ_bi : IsMulBiregularOn γ Set.univ :=
    hγ_tw.isMulBiregularOn isOpen_univ (hγ_cd.of_le (by norm_num))
  have hγ₀_diff : MulVecDifferentiableAt γ₀ 0 :=
    hγ₀_cd.mulVecDifferentiableAt isOpen_univ (by norm_num) trivial
  have hγ_tan : mulTangent γ 0 = mulTangent γ₀ 0 := by
    rw [mulTangent_rigidMotion hF hγ₀_diff]
    simp [F]
  have htt : mulInner (mulTangent γ₀ 0) (mulTangent γ₀ 0) = 1 :=
    (isMulRightHandedFrame_frenet (by rw [hγ₀_κ 0]; exact zero_lt_one)).mulInner_t_t
  have hcomp : mulTanComp γ 0 = -2 := by
    rw [mulTanComp_def, hγ_tan]
    change mulInner (γ₀ 0 + b) (mulTangent γ₀ 0) = -2
    rw [mulInner_add_left, mulInner_smul_left, htt, mul_one, ← mulTanComp_def]
    ring
  have hlt : mulTanComp γ 0 < 0 := by
    rw [hcomp]
    exact neg_lt_zero.mpr two_pos
  have hγ_diff : MulVecDifferentiableAt γ 0 :=
    hγ_cd.mulVecDifferentiableAt isOpen_univ (by norm_num) trivial
  refine ⟨γ, hγ_cd, hγ_unit, hγ_bi, hγ_tw, hlt, ?_⟩
  rw [mulNorm_mulTangentProj hγ_diff (hγ_unit.isMulRegularOn 0 trivial), abs_of_neg hlt]
  intro hne
  linarith

end SpaceCurveWitnesses

end Papers.arxiv_2307_16782
