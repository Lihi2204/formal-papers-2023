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

public import Papers.arxiv_2307_16782.SpaceCurves

import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multiplicative Frenet Frame, Curvature, Torsion, and Frenet–Serret Equations

This module develops the multiplicative Frenet frame $(\mathbf{t}, \mathbf{n}, \mathbf{b})$,
multiplicative curvature $\kappa$, multiplicative torsion $\tau$, the multiplicative Frenet–Serret
equations in both vector and exponential coordinate forms, reparametrization invariance, proper
rigid-motion invariance, and multiplicative twistedness from `arXiv:2307.16782v1`, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `mulTangent`, `mulPrincipalNormal`, `mulBinormal`, `mulCurvature`, `mulTorsion`: the
  multiplicative Frenet frame vectors and scalar invariants.
* `IsMulRightHandedFrame`, `isMulRightHandedFrame_frenet`: multiplicative right-handed orthonormal
  frames and expansion/orthogonality identities.
* `isMulBiregularOn_iff_mulCurvature_pos`, `isMulBiregularOn_iff_mulCurvature_ne_zero`,
  `mulTangent_of_unitSpeed`, `mulCurvature_of_unitSpeed`, `val_mulCurvature_of_unitSpeed`,
  `mulPrincipalNormal_of_unitSpeed`, `val_mulPrincipalNormal_coord_of_unitSpeed`,
  `val_mulBinormal_coord`, `mulTorsion_of_unitSpeed`, `val_mulTorsion_of_unitSpeed`: unit-speed
  formulas and exponential coordinate expressions.
* `hasMulVecDerivAt_mulTangent`, `hasMulVecDerivAt_mulPrincipalNormal`,
  `hasMulVecDerivAt_mulBinormal`, `mul_frenet_equations`, `mul_frenet_equations_of_unitSpeed`,
  `val_mulVecDeriv_mulTangent_coord`, `val_mulVecDeriv_mulPrincipalNormal_coord`,
  `val_mulVecDeriv_mulBinormal_coord`: arbitrary-speed and unit-speed multiplicative Frenet–Serret
  formulas.
* `mulTangent_comp`, `mulCurvature_comp`, `mulPrincipalNormal_comp`, `mulBinormal_comp`,
  `mulTorsion_comp`, `mulTangent_rigidMotion`, `mulPrincipalNormal_rigidMotion`,
  `mulBinormal_rigidMotion`, `mulCurvature_rigidMotion`, `mulTorsion_rigidMotion`,
  `IsMulTwistedOn`: reparametrization invariance, proper rigid-motion invariance, and twisted
  curves.

## Source correspondence

* `Manuscript-Aydin,Has,Yilmaz.tex`:
  * `\label{sec3}` (Frenet frame, curvature, torsion, Frenet formulas, twistedness): `mulTangent`,
    `mulPrincipalNormal`, `mulBinormal`, `mulCurvature`, `mulTorsion`,
    `mulTangent_of_unitSpeed`, `mulPrincipalNormal_of_unitSpeed`, `val_mulBinormal_coord`,
    `mulCurvature_of_unitSpeed`, `mulTorsion_of_unitSpeed`, `IsMulRightHandedFrame`,
    `mul_frenet_equations_of_unitSpeed`, `val_mulVecDeriv_mulTangent_coord`,
    `val_mulVecDeriv_mulPrincipalNormal_coord`, `val_mulVecDeriv_mulBinormal_coord`,
    `IsMulTwistedOn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_16782

open Filter Set WithLp
open scoped EuclideanSpace Matrix RealInnerProductSpace Topology

/-! ### Multiplicative Frenet Frame, Curvature, Torsion, and Frenet Formulas -/

section MultiplicativeFrenetFrame

/-- Multiplicative unit tangent vector $\mathbf{t}(s)$ of $\gamma$. -/
noncomputable def mulTangent (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    MulEuclideanSpace 3 :=
  ofEuclidean (InnerProductGeometry.curveTangent (toEuclideanCurve γ) (mulLog s))
theorem mulTangent_def (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulTangent γ s =
      ofEuclidean (InnerProductGeometry.curveTangent (toEuclideanCurve γ) (mulLog s)) := rfl

/-- Multiplicative principal normal vector $\mathbf{n}(s)$ of $\gamma$. -/
noncomputable def mulPrincipalNormal (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    MulEuclideanSpace 3 :=
  ofEuclidean (InnerProductGeometry.principalNormal (toEuclideanCurve γ) (mulLog s))
theorem mulPrincipalNormal_def (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulPrincipalNormal γ s =
      ofEuclidean (InnerProductGeometry.principalNormal (toEuclideanCurve γ) (mulLog s)) := rfl

/-- Multiplicative binormal vector $\mathbf{b}(s)$ of $\gamma$. -/
noncomputable def mulBinormal (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    MulEuclideanSpace 3 :=
  ofEuclidean (InnerProductGeometry.curveBinormal (toEuclideanCurve γ) (mulLog s))
theorem mulBinormal_def (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulBinormal γ s =
      ofEuclidean (InnerProductGeometry.curveBinormal (toEuclideanCurve γ) (mulLog s)) := rfl

/-- Multiplicative curvature $\kappa(s) \in \mathbb{R}_*$ of $\gamma$. -/
noncomputable def mulCurvature (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) : MulReal :=
  mulOfReal (InnerProductGeometry.frenetCurvature (toEuclideanCurve γ) (mulLog s))
theorem mulCurvature_def (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulCurvature γ s =
      mulOfReal (InnerProductGeometry.frenetCurvature (toEuclideanCurve γ) (mulLog s)) := rfl

/-- Multiplicative torsion $\tau(s) \in \mathbb{R}_*$ of $\gamma$. -/
noncomputable def mulTorsion (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) : MulReal :=
  mulOfReal (InnerProductGeometry.frenetTorsion (toEuclideanCurve γ) (mulLog s))
theorem mulTorsion_def (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulTorsion γ s =
      mulOfReal (InnerProductGeometry.frenetTorsion (toEuclideanCurve γ) (mulLog s)) := rfl

@[simp] theorem toEuclidean_mulTangent (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    toEuclidean (mulTangent γ s) =
      InnerProductGeometry.curveTangent (toEuclideanCurve γ) (mulLog s) :=
  toEuclidean_ofEuclidean _
@[simp] theorem toEuclidean_mulPrincipalNormal (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    toEuclidean (mulPrincipalNormal γ s) =
      InnerProductGeometry.principalNormal (toEuclideanCurve γ) (mulLog s) :=
  toEuclidean_ofEuclidean _
@[simp] theorem toEuclidean_mulBinormal (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    toEuclidean (mulBinormal γ s) =
      InnerProductGeometry.curveBinormal (toEuclideanCurve γ) (mulLog s) :=
  toEuclidean_ofEuclidean _
@[simp] theorem mulLog_mulCurvature (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulLog (mulCurvature γ s) =
      InnerProductGeometry.frenetCurvature (toEuclideanCurve γ) (mulLog s) := mulLog_mulOfReal _
@[simp] theorem mulLog_mulTorsion (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulLog (mulTorsion γ s) =
      InnerProductGeometry.frenetTorsion (toEuclideanCurve γ) (mulLog s) := mulLog_mulOfReal _
@[simp] theorem mulTangent_const (c : MulEuclideanSpace 3) (s : MulReal) :
    mulTangent (fun _ ↦ c) s = 0 := by
  rw [← toEuclidean_inj, toEuclidean_mulTangent, toEuclideanCurve_const,
    InnerProductGeometry.curveTangent_const, toEuclidean_zero]
@[simp] theorem mulPrincipalNormal_const (c : MulEuclideanSpace 3) (s : MulReal) :
    mulPrincipalNormal (fun _ ↦ c) s = 0 := by
  rw [← toEuclidean_inj, toEuclidean_mulPrincipalNormal, toEuclideanCurve_const,
    InnerProductGeometry.principalNormal_const, toEuclidean_zero]
@[simp] theorem mulBinormal_const (c : MulEuclideanSpace 3) (s : MulReal) :
    mulBinormal (fun _ ↦ c) s = 0 := by
  rw [← toEuclidean_inj, toEuclidean_mulBinormal, toEuclideanCurve_const,
    InnerProductGeometry.curveBinormal_const, toEuclidean_zero]
@[simp] theorem mulCurvature_const (c : MulEuclideanSpace 3) (s : MulReal) :
    mulCurvature (fun _ ↦ c) s = 0 := by
  rw [← mulLog_inj, mulLog_mulCurvature, toEuclideanCurve_const,
    InnerProductGeometry.frenetCurvature_const, mulLog_zero]
@[simp] theorem mulTorsion_const (c : MulEuclideanSpace 3) (s : MulReal) :
    mulTorsion (fun _ ↦ c) s = 0 := by
  rw [← mulLog_inj, mulLog_mulTorsion, toEuclideanCurve_const,
    InnerProductGeometry.frenetTorsion_const, mulLog_zero]

theorem mulTangent_eq_div_mulNorm {γ : MulReal → MulEuclideanSpace 3} {s : MulReal}
    (hdiff : MulVecDifferentiableAt γ s) :
    mulTangent γ s = (1 / mulNorm (mulVecDeriv γ s)) • mulVecDeriv γ s := by
  rw [← toEuclidean_inj, toEuclidean_mulTangent, toEuclidean_smul, mulLog_div, mulLog_one,
    mulLog_mulNorm, one_div, InnerProductGeometry.curveTangent_def,
    toEuclidean_mulVecDeriv_of_differentiableAt hdiff]

theorem mulBinormal_eq_mulCross (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulBinormal γ s = mulCross (mulTangent γ s) (mulPrincipalNormal γ s) := by
  rw [← toEuclidean_inj, toEuclidean_mulBinormal, toEuclidean_mulCross, toEuclidean_mulTangent,
    toEuclidean_mulPrincipalNormal, InnerProductGeometry.curveBinormal_eq_cross3]

theorem mulCurvature_nonneg (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    0 ≤ mulCurvature γ s := by
  rw [← mulLog_le_iff, mulLog_zero, mulLog_mulCurvature]
  exact InnerProductGeometry.frenetCurvature_nonneg _ _

theorem mulCurvature_pos_iff_ne_zero (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    0 < mulCurvature γ s ↔ mulCurvature γ s ≠ 0 :=
  ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (mulCurvature_nonneg γ s) h.symm⟩

private theorem mulCurvature_pos_iff_cross_ne_zero {γ : MulReal → MulEuclideanSpace 3}
    {I : Set MulReal} (hI : IsOpen I) (hγ : MulVecContDiffOn 2 γ I) {s : MulReal} (hs : s ∈ I) :
    0 < mulCurvature γ s ↔ mulCross (mulVecDeriv γ s) (mulVecDeriv2 γ s) ≠ 0 := by
  have hcr : toEuclidean (mulCross (mulVecDeriv γ s) (mulVecDeriv2 γ s)) =
      toLp 2 (ofLp (deriv (toEuclideanCurve γ) (mulLog s)) ⨯₃
        ofLp (deriv (deriv (toEuclideanCurve γ)) (mulLog s))) := by
    rw [toEuclidean_mulCross, InnerProductGeometry.cross3_def,
      hγ.toEuclidean_mulVecDeriv hI (by norm_num) hs, hγ.toEuclidean_mulVecDeriv2 hI le_rfl hs]
  rw [← mulLog_lt_iff, mulLog_zero, mulLog_mulCurvature,
    InnerProductGeometry.frenetCurvature_pos_iff,
    ne_eq (mulCross (mulVecDeriv γ s) (mulVecDeriv2 γ s)) 0, ← toEuclidean_inj, toEuclidean_zero,
    hcr]
  refine ⟨fun ⟨hreg, hacc⟩ ↦
    (InnerProductGeometry.curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc,
    fun hne ↦ ?_⟩
  have hreg : deriv (toEuclideanCurve γ) (mulLog s) ≠ 0 := fun h0 ↦ hne (by ext i; simp [h0])
  exact ⟨hreg,
    (InnerProductGeometry.curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mpr hne⟩

theorem isMulBiregularOn_iff_mulCurvature_pos {γ : MulReal → MulEuclideanSpace 3}
    {I : Set MulReal} (hI : IsOpen I) (hγ : MulVecContDiffOn 2 γ I) :
    IsMulBiregularOn γ I ↔ ∀ s ∈ I, 0 < mulCurvature γ s := by
  rw [isMulBiregularOn_iff_mulCross_ne_zero]
  exact forall₂_congr fun s hs ↦ (mulCurvature_pos_iff_cross_ne_zero hI hγ hs).symm

theorem isMulBiregularOn_iff_mulCurvature_ne_zero {γ : MulReal → MulEuclideanSpace 3}
    {I : Set MulReal} (hI : IsOpen I) (hγ : MulVecContDiffOn 2 γ I) :
    IsMulBiregularOn γ I ↔ ∀ s ∈ I, mulCurvature γ s ≠ 0 := by
  rw [isMulBiregularOn_iff_mulCurvature_pos hI hγ]
  exact forall₂_congr fun s _ ↦ mulCurvature_pos_iff_ne_zero γ s

theorem isMulBiregularOn_iff_regular_and_frenetCurvature_pos
    {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 2 γ I) :
    IsMulBiregularOn γ I ↔ IsMulRegularOn γ I ∧
      ∀ s ∈ I, 0 < InnerProductGeometry.frenetCurvature (toEuclideanCurve γ) (mulLog s) := by
  rw [isMulBiregularOn_iff_mulCurvature_pos hI hγ]
  refine ⟨fun hκ ↦ ⟨fun s hs h0 ↦ ?_, fun s hs ↦ by simpa [← mulLog_lt_iff] using hκ s hs⟩,
    fun ⟨_, hκ⟩ s hs ↦ by rw [← mulLog_lt_iff, mulLog_zero, mulLog_mulCurvature]; exact hκ s hs⟩
  have hpos := hκ s hs
  rw [← mulLog_lt_iff, mulLog_zero, mulLog_mulCurvature,
    InnerProductGeometry.frenetCurvature_pos_iff,
    ← hγ.toEuclidean_mulVecDeriv hI (by norm_num) hs] at hpos
  exact hpos.1 (by simp [h0])

private theorem unitSpeed_eventually_norm_deriv {γ : MulReal → MulEuclideanSpace 3}
    {I : Set MulReal} (hI : IsOpen I) (hdiff : ∀ s ∈ I, MulVecDifferentiableAt γ s)
    (hunit : IsMulUnitSpeedOn γ I) {s : MulReal} (hs : s ∈ I) :
    ∀ᶠ r in 𝓝 (mulLog s), ‖deriv (toEuclideanCurve γ) r‖ = 1 := by
  filter_upwards [(isOpen_image_mulLog hI).mem_nhds (Set.mem_image_of_mem mulLog hs)] with r hr
  simpa [mulLog_mulOfReal] using
    (isMulUnitSpeedOn_iff_euclidean hdiff).mp hunit _ (mem_mulLog_image_iff.mp hr)

theorem isMulBiregularOn_of_unitSpeed_iff_mulVecDeriv2_ne_zero
    {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 2 γ I) (hunit : IsMulUnitSpeedOn γ I) :
    IsMulBiregularOn γ I ↔ ∀ s ∈ I, mulVecDeriv2 γ s ≠ 0 := by
  rw [isMulBiregularOn_iff_mulCurvature_pos hI hγ]
  refine forall₂_congr fun s hs ↦ ?_
  have hev := unitSpeed_eventually_norm_deriv hI
    (fun t ht ↦ hγ.mulVecDifferentiableAt hI (by norm_num) ht) hunit hs
  rw [← mulLog_lt_iff, mulLog_zero, mulLog_mulCurvature,
    InnerProductGeometry.frenetCurvature_of_unitSpeed (hγ.contDiffAt hI hs) hev,
    ← hγ.toEuclidean_mulVecDeriv2 hI le_rfl hs, norm_pos_iff, ne_eq, ← toEuclidean_zero,
    toEuclidean_inj]

theorem mulTangent_of_unitSpeed {γ : MulReal → MulEuclideanSpace 3} {s : MulReal}
    (hdiff : MulVecDifferentiableAt γ s) (hunit : mulNorm (mulVecDeriv γ s) = 1) :
    mulTangent γ s = mulVecDeriv γ s := by
  rw [mulTangent_eq_div_mulNorm hdiff, hunit, div_one, one_smul]

theorem mulCurvature_of_unitSpeed {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 2 γ I) (hunit : IsMulUnitSpeedOn γ I)
    {s : MulReal} (hs : s ∈ I) : mulCurvature γ s = mulNorm (mulVecDeriv2 γ s) := by
  have hev := unitSpeed_eventually_norm_deriv hI
    (fun t ht ↦ hγ.mulVecDifferentiableAt hI (by norm_num) ht) hunit hs
  rw [← mulLog_inj, mulLog_mulCurvature, mulLog_mulNorm,
    InnerProductGeometry.frenetCurvature_of_unitSpeed (hγ.contDiffAt hI hs) hev,
    hγ.toEuclidean_mulVecDeriv2 hI le_rfl hs]

theorem val_mulCurvature_of_unitSpeed {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 2 γ I) (hunit : IsMulUnitSpeedOn γ I)
    {s : MulReal} (hs : s ∈ I) :
    (mulCurvature γ s).val =
      Real.exp (Real.sqrt ((Real.log ((mulVecDeriv2 γ s).coord 0).val) ^ 2 +
        (Real.log ((mulVecDeriv2 γ s).coord 1).val) ^ 2 +
        (Real.log ((mulVecDeriv2 γ s).coord 2).val) ^ 2)) := by
  rw [mulCurvature_of_unitSpeed hI hγ hunit hs, val_mulNorm_eq_exp, Fin.sum_univ_three, add_assoc]

theorem mulPrincipalNormal_of_unitSpeed {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 2 γ I) (hunit : IsMulUnitSpeedOn γ I)
    {s : MulReal} (hs : s ∈ I) :
    mulPrincipalNormal γ s = (1 / mulNorm (mulVecDeriv2 γ s)) • mulVecDeriv2 γ s := by
  have hev := unitSpeed_eventually_norm_deriv hI
    (fun t ht ↦ hγ.mulVecDifferentiableAt hI (by norm_num) ht) hunit hs
  rw [← toEuclidean_inj, toEuclidean_mulPrincipalNormal, InnerProductGeometry.principalNormal_def,
    InnerProductGeometry.curveNormalAccel_of_unitSpeed (hγ.contDiffAt hI hs) hev,
    ← hγ.toEuclidean_mulVecDeriv2 hI le_rfl hs, toEuclidean_smul, mulLog_div, mulLog_one,
    mulLog_mulNorm, one_div]

theorem val_mulPrincipalNormal_coord_of_unitSpeed {γ : MulReal → MulEuclideanSpace 3}
    {I : Set MulReal} (hI : IsOpen I) (hγ : MulVecContDiffOn 2 γ I)
    (hunit : IsMulUnitSpeedOn γ I) {s : MulReal} (hs : s ∈ I) (i : Fin 3) :
    ((mulPrincipalNormal γ s).coord i).val =
      Real.exp (Real.log ((mulVecDeriv2 γ s).coord i).val /
        Real.sqrt ((Real.log ((mulVecDeriv2 γ s).coord 0).val) ^ 2 +
          (Real.log ((mulVecDeriv2 γ s).coord 1).val) ^ 2 +
          (Real.log ((mulVecDeriv2 γ s).coord 2).val) ^ 2)) := by
  rw [mulPrincipalNormal_of_unitSpeed hI hγ hunit hs, smul_coord, val_mul_eq_exp, val_div_eq_exp,
    val_one, Real.log_exp, Real.log_exp, val_mulNorm_eq_exp, Fin.sum_univ_three, Real.log_exp,
    add_assoc, one_div, inv_mul_eq_div]

theorem val_mulBinormal_coord (γ : MulReal → MulEuclideanSpace 3) (s : MulReal)
    {i j k : Fin 3} (hij : j ≠ i) (hik : k ≠ i) (hjk : j < k) :
    ((mulBinormal γ s).coord i).val =
      Real.exp ((-1 : ℝ) ^ (j.val + k.val - 1) *
        (Real.log ((mulTangent γ s).coord j).val *
            Real.log ((mulPrincipalNormal γ s).coord k).val -
          Real.log ((mulTangent γ s).coord k).val *
            Real.log ((mulPrincipalNormal γ s).coord j).val)) := by
  rw [mulBinormal_eq_mulCross]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd hjk (by decide)
    | (first | exact (val_mulCross_zero _ _).trans (by dsimp; congr 1; ring)
             | exact (val_mulCross_one _ _).trans (by dsimp; congr 1; ring)
             | exact (val_mulCross_two _ _).trans (by dsimp; congr 1; ring))

/-- A triple $(\mathbf{t}, \mathbf{n}, \mathbf{b})$ in $\mathbb{E}_*^3$ forms a **multiplicative
right-handed orthonormal frame** if $\mathbf{t}, \mathbf{n}$ are multiplicatively unitary and
orthogonal and $\mathbf{b} = \mathbf{t} \times_* \mathbf{n}$. -/
def IsMulRightHandedFrame (t n b : MulEuclideanSpace 3) : Prop :=
  IsMulUnitary t ∧ IsMulUnitary n ∧ IsMulOrthogonal t n ∧ b = mulCross t n
theorem isMulRightHandedFrame_def (t n b : MulEuclideanSpace 3) :
    IsMulRightHandedFrame t n b ↔
      IsMulUnitary t ∧ IsMulUnitary n ∧ IsMulOrthogonal t n ∧ b = mulCross t n := Iff.rfl

theorem isMulRightHandedFrame_iff_euclidean (t n b : MulEuclideanSpace 3) :
    IsMulRightHandedFrame t n b ↔
      InnerProductGeometry.IsRightHandedFrame3 (toEuclidean t) (toEuclidean n)
        (toEuclidean b) := by
  rw [isMulRightHandedFrame_def, InnerProductGeometry.isRightHandedFrame3_iff,
    isMulUnitary_iff_norm_toEuclidean, isMulUnitary_iff_norm_toEuclidean, isMulOrthogonal_def,
    ← mulLog_inj, mulLog_mulInner, mulLog_zero, ← toEuclidean_inj, toEuclidean_mulCross]

theorem isMulRightHandedFrame_stdBasis :
    IsMulRightHandedFrame (mulStdBasis 3 0) (mulStdBasis 3 1) (mulStdBasis 3 2) := by
  rw [isMulRightHandedFrame_iff_euclidean, toEuclidean_mulStdBasis, toEuclidean_mulStdBasis,
    toEuclidean_mulStdBasis]
  exact InnerProductGeometry.isRightHandedFrame3_basisFun

theorem not_isMulRightHandedFrame_zero : ¬ IsMulRightHandedFrame 0 0 0 := by
  rw [isMulRightHandedFrame_iff_euclidean, toEuclidean_zero]
  exact InnerProductGeometry.not_isRightHandedFrame3_zero

theorem isMulRightHandedFrame_frenet {γ : MulReal → MulEuclideanSpace 3}
    {s : MulReal} (hκ : 0 < mulCurvature γ s) :
    IsMulRightHandedFrame (mulTangent γ s) (mulPrincipalNormal γ s) (mulBinormal γ s) := by
  rw [isMulRightHandedFrame_iff_euclidean, toEuclidean_mulTangent, toEuclidean_mulPrincipalNormal,
    toEuclidean_mulBinormal]
  rw [← mulLog_lt_iff, mulLog_zero, mulLog_mulCurvature,
    InnerProductGeometry.frenetCurvature_pos_iff] at hκ
  exact InnerProductGeometry.isRightHandedFrame3_frenetFrame hκ.1 hκ.2

namespace IsMulRightHandedFrame
variable {t n b : MulEuclideanSpace 3}
private theorem to_euc (hf : IsMulRightHandedFrame t n b) :
    InnerProductGeometry.IsRightHandedFrame3 (toEuclidean t) (toEuclidean n) (toEuclidean b) :=
  (isMulRightHandedFrame_iff_euclidean t n b).mp hf
theorem isMulUnitary_t (hf : IsMulRightHandedFrame t n b) : IsMulUnitary t := hf.1
theorem isMulUnitary_n (hf : IsMulRightHandedFrame t n b) : IsMulUnitary n := hf.2.1
theorem isMulUnitary_b (hf : IsMulRightHandedFrame t n b) : IsMulUnitary b :=
  (isMulUnitary_iff_norm_toEuclidean b).mpr hf.to_euc.norm_b
theorem mulInner_t_t (hf : IsMulRightHandedFrame t n b) : mulInner t t = 1 :=
  (isMulUnitary_iff_mulInner_self t).mp hf.isMulUnitary_t
theorem mulInner_n_n (hf : IsMulRightHandedFrame t n b) : mulInner n n = 1 :=
  (isMulUnitary_iff_mulInner_self n).mp hf.isMulUnitary_n
theorem mulInner_b_b (hf : IsMulRightHandedFrame t n b) : mulInner b b = 1 :=
  (isMulUnitary_iff_mulInner_self b).mp hf.isMulUnitary_b
theorem mulInner_t_n (hf : IsMulRightHandedFrame t n b) : mulInner t n = 0 := hf.2.2.1
theorem mulInner_n_t (hf : IsMulRightHandedFrame t n b) : mulInner n t = 0 := by
  rw [mulInner_comm, hf.mulInner_t_n]
theorem mulInner_t_b (hf : IsMulRightHandedFrame t n b) : mulInner t b = 0 := by
  rw [← mulLog_inj, mulLog_mulInner, mulLog_zero]; exact hf.to_euc.inner_t_b
theorem mulInner_b_t (hf : IsMulRightHandedFrame t n b) : mulInner b t = 0 := by
  rw [mulInner_comm, hf.mulInner_t_b]
theorem mulInner_n_b (hf : IsMulRightHandedFrame t n b) : mulInner n b = 0 := by
  rw [← mulLog_inj, mulLog_mulInner, mulLog_zero]; exact hf.to_euc.inner_n_b
theorem mulInner_b_n (hf : IsMulRightHandedFrame t n b) : mulInner b n = 0 := by
  rw [mulInner_comm, hf.mulInner_n_b]
theorem mulCross_t_n (hf : IsMulRightHandedFrame t n b) : mulCross t n = b := hf.2.2.2.symm
theorem mulCross_n_t (hf : IsMulRightHandedFrame t n b) : mulCross n t = -b := by
  rw [mulCross_anticomm, hf.mulCross_t_n]
theorem mulCross_n_b (hf : IsMulRightHandedFrame t n b) : mulCross n b = t := by
  rw [← toEuclidean_inj, toEuclidean_mulCross]; exact hf.to_euc.cross3_n_b
theorem mulCross_b_t (hf : IsMulRightHandedFrame t n b) : mulCross b t = n := by
  rw [← toEuclidean_inj, toEuclidean_mulCross]; exact hf.to_euc.cross3_b_t

theorem eq_mulInner_smul_add (hf : IsMulRightHandedFrame t n b) (x : MulEuclideanSpace 3) :
    x = mulInner x t • t + mulInner x n • n + mulInner x b • b := by
  rw [← toEuclidean_inj, toEuclidean_add, toEuclidean_add, toEuclidean_smul, toEuclidean_smul,
    toEuclidean_smul, mulInner_comm x t, mulInner_comm x n, mulInner_comm x b,
    mulLog_mulInner, mulLog_mulInner, mulLog_mulInner]
  exact hf.to_euc.eq_inner_smul_add (toEuclidean x)

theorem eq_zero_of_linear_comb_eq_zero (hf : IsMulRightHandedFrame t n b)
    {a c d : MulReal} (h : a • t + c • n + d • b = 0) : a = 0 ∧ c = 0 ∧ d = 0 := by
  have ht : mulInner (a • t + c • n + d • b) t = 0 := by rw [h, mulInner_zero_left]
  have hn : mulInner (a • t + c • n + d • b) n = 0 := by rw [h, mulInner_zero_left]
  have hb : mulInner (a • t + c • n + d • b) b = 0 := by rw [h, mulInner_zero_left]
  simp only [mulInner_add_left, mulInner_smul_left, hf.mulInner_t_t, hf.mulInner_n_t,
    hf.mulInner_b_t, hf.mulInner_t_n, hf.mulInner_n_n, hf.mulInner_b_n, hf.mulInner_t_b,
    hf.mulInner_n_b, hf.mulInner_b_b, mul_one, mul_zero, add_zero, zero_add] at ht hn hb
  exact ⟨ht, hn, hb⟩
end IsMulRightHandedFrame

private theorem toEuclideanCurve_mulTangent (γ : MulReal → MulEuclideanSpace 3) :
    toEuclideanCurve (mulTangent γ) = InnerProductGeometry.curveTangent (toEuclideanCurve γ) :=
  funext fun u ↦ by rw [toEuclideanCurve_def, toEuclidean_mulTangent, mulLog_mulOfReal]

private theorem toEuclideanCurve_mulPrincipalNormal (γ : MulReal → MulEuclideanSpace 3) :
    toEuclideanCurve (mulPrincipalNormal γ) =
      InnerProductGeometry.principalNormal (toEuclideanCurve γ) :=
  funext fun u ↦ by rw [toEuclideanCurve_def, toEuclidean_mulPrincipalNormal, mulLog_mulOfReal]

private theorem toEuclideanCurve_mulBinormal (γ : MulReal → MulEuclideanSpace 3) :
    toEuclideanCurve (mulBinormal γ) = InnerProductGeometry.curveBinormal (toEuclideanCurve γ) :=
  funext fun u ↦ by rw [toEuclideanCurve_def, toEuclidean_mulBinormal, mulLog_mulOfReal]

theorem hasMulVecDerivAt_mulTangent {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 2 γ I) {s : MulReal} (hs : s ∈ I)
    (hreg : mulVecDeriv γ s ≠ 0) :
    HasMulVecDerivAt (mulTangent γ)
      ((mulNorm (mulVecDeriv γ s) * mulCurvature γ s) • mulPrincipalNormal γ s) s := by
  have hregX : deriv (toEuclideanCurve γ) (mulLog s) ≠ 0 := by
    rw [← hγ.toEuclidean_mulVecDeriv hI (by norm_num) hs]
    simpa [← toEuclidean_zero, toEuclidean_inj] using hreg
  have hd := InnerProductGeometry.hasDerivAt_curveTangent (hγ.contDiffAt hI hs) hregX
  rw [hasMulVecDerivAt_iff_hasDerivAt, toEuclidean_smul, mulLog_mul, mulLog_mulNorm,
    mulLog_mulCurvature, toEuclidean_mulPrincipalNormal,
    hγ.toEuclidean_mulVecDeriv hI (by norm_num) hs]
  simpa [toEuclideanCurve_def, toEuclideanCurve_mulTangent] using hd

theorem mulVecDeriv_mulTangent {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 2 γ I) {s : MulReal} (hs : s ∈ I)
    (hreg : mulVecDeriv γ s ≠ 0) :
    mulVecDeriv (mulTangent γ) s =
      (mulNorm (mulVecDeriv γ s) * mulCurvature γ s) • mulPrincipalNormal γ s :=
  (hasMulVecDerivAt_mulTangent hI hγ hs hreg).mulVecDeriv

theorem hasMulVecDerivAt_mulPrincipalNormal {γ : MulReal → MulEuclideanSpace 3}
    {I : Set MulReal} (hI : IsOpen I) (hγ : MulVecContDiffOn 3 γ I) {s : MulReal} (hs : s ∈ I)
    (hκ : 0 < mulCurvature γ s) :
    HasMulVecDerivAt (mulPrincipalNormal γ)
      (-(mulNorm (mulVecDeriv γ s) * mulCurvature γ s) • mulTangent γ s +
        (mulNorm (mulVecDeriv γ s) * mulTorsion γ s) • mulBinormal γ s) s := by
  obtain ⟨hregX, haccX⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp
    (by simpa [← mulLog_lt_iff] using hκ)
  have hd := InnerProductGeometry.hasDerivAt_principalNormal (hγ.contDiffAt hI hs) hregX haccX
  rw [hasMulVecDerivAt_iff_hasDerivAt, toEuclidean_add, toEuclidean_smul, toEuclidean_smul,
    mulLog_neg, mulLog_mul, mulLog_mul, mulLog_mulNorm, mulLog_mulCurvature,
    mulLog_mulTorsion, toEuclidean_mulTangent, toEuclidean_mulBinormal,
    hγ.toEuclidean_mulVecDeriv hI (by norm_num) hs]
  simpa [toEuclideanCurve_def, toEuclideanCurve_mulPrincipalNormal, neg_smul] using hd

theorem mulVecDeriv_mulPrincipalNormal {γ : MulReal → MulEuclideanSpace 3}
    {I : Set MulReal} (hI : IsOpen I) (hγ : MulVecContDiffOn 3 γ I) {s : MulReal} (hs : s ∈ I)
    (hκ : 0 < mulCurvature γ s) :
    mulVecDeriv (mulPrincipalNormal γ) s =
      -(mulNorm (mulVecDeriv γ s) * mulCurvature γ s) • mulTangent γ s +
        (mulNorm (mulVecDeriv γ s) * mulTorsion γ s) • mulBinormal γ s :=
  (hasMulVecDerivAt_mulPrincipalNormal hI hγ hs hκ).mulVecDeriv

theorem hasMulVecDerivAt_mulBinormal {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 3 γ I) {s : MulReal} (hs : s ∈ I)
    (hκ : 0 < mulCurvature γ s) :
    HasMulVecDerivAt (mulBinormal γ)
      (-(mulNorm (mulVecDeriv γ s) * mulTorsion γ s) • mulPrincipalNormal γ s) s := by
  obtain ⟨hregX, haccX⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp
    (by simpa [← mulLog_lt_iff] using hκ)
  have hd := InnerProductGeometry.hasDerivAt_curveBinormal (hγ.contDiffAt hI hs) hregX haccX
  rw [hasMulVecDerivAt_iff_hasDerivAt, toEuclidean_smul, mulLog_neg, mulLog_mul,
    mulLog_mulNorm, mulLog_mulTorsion, toEuclidean_mulPrincipalNormal,
    hγ.toEuclidean_mulVecDeriv hI (by norm_num) hs]
  simpa [toEuclideanCurve_def, toEuclideanCurve_mulBinormal, neg_smul] using hd

theorem mulVecDeriv_mulBinormal {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 3 γ I) {s : MulReal} (hs : s ∈ I)
    (hκ : 0 < mulCurvature γ s) :
    mulVecDeriv (mulBinormal γ) s =
      -(mulNorm (mulVecDeriv γ s) * mulTorsion γ s) • mulPrincipalNormal γ s :=
  (hasMulVecDerivAt_mulBinormal hI hγ hs hκ).mulVecDeriv

/-- **Arbitrary-speed multiplicative Frenet–Serret equations**. -/
theorem mul_frenet_equations {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 3 γ I) {s : MulReal} (hs : s ∈ I)
    (hκ : 0 < mulCurvature γ s) :
    mulVecDeriv (mulTangent γ) s =
        (mulNorm (mulVecDeriv γ s) * mulCurvature γ s) • mulPrincipalNormal γ s ∧
      mulVecDeriv (mulPrincipalNormal γ) s =
        -(mulNorm (mulVecDeriv γ s) * mulCurvature γ s) • mulTangent γ s +
          (mulNorm (mulVecDeriv γ s) * mulTorsion γ s) • mulBinormal γ s ∧
      mulVecDeriv (mulBinormal γ) s =
        -(mulNorm (mulVecDeriv γ s) * mulTorsion γ s) • mulPrincipalNormal γ s := by
  have hreg : mulVecDeriv γ s ≠ 0 := fun h0 ↦ by
    have hp := InnerProductGeometry.frenetCurvature_pos_iff.mp
      (by simpa [← mulLog_lt_iff] using hκ)
    rw [← hγ.toEuclidean_mulVecDeriv hI (by norm_num) hs] at hp; exact hp.1 (by simp [h0])
  exact ⟨mulVecDeriv_mulTangent hI (hγ.of_le (by norm_num)) hs hreg,
    mulVecDeriv_mulPrincipalNormal hI hγ hs hκ, mulVecDeriv_mulBinormal hI hγ hs hκ⟩

/-- **Unit-speed multiplicative Frenet–Serret equations**. -/
theorem mul_frenet_equations_of_unitSpeed {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 3 γ I) (hunit : IsMulUnitSpeedOn γ I)
    {s : MulReal} (hs : s ∈ I) (hκ : 0 < mulCurvature γ s) :
    mulVecDeriv (mulTangent γ) s = mulCurvature γ s • mulPrincipalNormal γ s ∧
      mulVecDeriv (mulPrincipalNormal γ) s =
        -(mulCurvature γ s • mulTangent γ s) + mulTorsion γ s • mulBinormal γ s ∧
      mulVecDeriv (mulBinormal γ) s = -(mulTorsion γ s • mulPrincipalNormal γ s) := by
  obtain ⟨hT, hN, hB⟩ := mul_frenet_equations hI hγ hs hκ
  simp only [hunit s hs, one_mul, neg_smul] at hT hN hB
  exact ⟨hT, hN, hB⟩

theorem val_mulVecDeriv_mulTangent_coord {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 2 γ I) (hunit : IsMulUnitSpeedOn γ I)
    {s : MulReal} (hs : s ∈ I) (i : Fin 3) :
    ((mulVecDeriv (mulTangent γ) s).coord i).val =
      Real.exp (Real.log (mulCurvature γ s).val *
        Real.log ((mulPrincipalNormal γ s).coord i).val) := by
  rw [mulVecDeriv_mulTangent hI hγ hs (hunit.isMulRegularOn s hs), hunit s hs, one_mul,
    smul_coord, val_mul_eq_exp]

theorem val_mulVecDeriv_mulPrincipalNormal_coord {γ : MulReal → MulEuclideanSpace 3}
    {I : Set MulReal} (hI : IsOpen I) (hγ : MulVecContDiffOn 3 γ I)
    (hunit : IsMulUnitSpeedOn γ I) {s : MulReal} (hs : s ∈ I)
    (hκ : 0 < mulCurvature γ s) (i : Fin 3) :
    ((mulVecDeriv (mulPrincipalNormal γ) s).coord i).val =
      Real.exp (-Real.log (mulCurvature γ s).val * Real.log ((mulTangent γ s).coord i).val +
        Real.log (mulTorsion γ s).val * Real.log ((mulBinormal γ s).coord i).val) := by
  obtain ⟨_, hN, _⟩ := mul_frenet_equations_of_unitSpeed hI hγ hunit hs hκ
  rw [hN, add_coord, neg_coord, smul_coord, smul_coord, val_add_eq_exp, val_neg, Real.log_inv,
    val_mul_eq_exp, Real.log_exp, val_mul_eq_exp, Real.log_exp]
  congr 1; ring

theorem val_mulVecDeriv_mulBinormal_coord {γ : MulReal → MulEuclideanSpace 3}
    {I : Set MulReal} (hI : IsOpen I) (hγ : MulVecContDiffOn 3 γ I)
    (hunit : IsMulUnitSpeedOn γ I) {s : MulReal} (hs : s ∈ I)
    (hκ : 0 < mulCurvature γ s) (i : Fin 3) :
    ((mulVecDeriv (mulBinormal γ) s).coord i).val =
      Real.exp (-Real.log (mulTorsion γ s).val *
        Real.log ((mulPrincipalNormal γ s).coord i).val) := by
  obtain ⟨_, _, hB⟩ := mul_frenet_equations_of_unitSpeed hI hγ hunit hs hκ
  rw [hB, neg_coord, smul_coord, val_neg, val_mul_eq_exp, ← Real.exp_neg, neg_mul]

theorem mulTorsion_of_unitSpeed {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 3 γ I) (hunit : IsMulUnitSpeedOn γ I)
    {s : MulReal} (hs : s ∈ I) (hκ : 0 < mulCurvature γ s) :
    mulTorsion γ s = mulInner (mulVecDeriv (mulPrincipalNormal γ) s) (mulBinormal γ s) := by
  obtain ⟨_, hN, _⟩ := mul_frenet_equations_of_unitSpeed hI hγ hunit hs hκ
  have hf := isMulRightHandedFrame_frenet hκ
  rw [hN, mulInner_add_left, mulInner_neg_left, mulInner_smul_left, mulInner_smul_left,
    hf.mulInner_t_b, hf.mulInner_b_b, mul_zero, neg_zero, zero_add, mul_one]

theorem val_mulTorsion_of_unitSpeed {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 3 γ I) (hunit : IsMulUnitSpeedOn γ I)
    {s : MulReal} (hs : s ∈ I) (hκ : 0 < mulCurvature γ s) :
    (mulTorsion γ s).val =
      Real.exp (Real.log ((mulVecDeriv (mulPrincipalNormal γ) s).coord 0).val *
          Real.log ((mulBinormal γ s).coord 0).val +
        Real.log ((mulVecDeriv (mulPrincipalNormal γ) s).coord 1).val *
          Real.log ((mulBinormal γ s).coord 1).val +
        Real.log ((mulVecDeriv (mulPrincipalNormal γ) s).coord 2).val *
          Real.log ((mulBinormal γ s).coord 2).val) := by
  rw [mulTorsion_of_unitSpeed hI hγ hunit hs hκ, val_mulInner_eq_exp, Fin.sum_univ_three,
    add_assoc]

/-! #### Reparametrization and proper rigid-motion invariance -/

section Invariance

private theorem curveTangent_comp_pos {X : ℝ → EuclideanSpace ℝ (Fin 3)} {f : ℝ → ℝ} {f' t : ℝ}
    (hX : DifferentiableAt ℝ X (f t)) (hf : HasDerivAt f f' t) (hf' : 0 < f') :
    InnerProductGeometry.curveTangent (X ∘ f) t =
      InnerProductGeometry.curveTangent X (f t) := by
  rw [InnerProductGeometry.curveTangent_def, InnerProductGeometry.curveTangent_def,
    (hX.hasDerivAt.scomp t hf).deriv, norm_smul, Real.norm_of_nonneg hf'.le, _root_.mul_inv_rev,
    smul_smul, mul_comm (‖deriv X (f t)‖⁻¹), mul_comm f'⁻¹]
  rw [mul_assoc, inv_mul_cancel₀ hf'.ne', mul_one]

private theorem deriv_deriv_comp_real {X : ℝ → EuclideanSpace ℝ (Fin 3)} {f : ℝ → ℝ} {t : ℝ}
    (hX : ContDiffAt ℝ 2 X (f t)) (hf : ContDiffAt ℝ 2 f t) :
    deriv (deriv (X ∘ f)) t =
      deriv (deriv f) t • deriv X (f t) + (deriv f t ^ 2) • deriv (deriv X) (f t) := by
  have hev : deriv (X ∘ f) =ᶠ[𝓝 t] deriv f • (deriv X ∘ f) := by
    have hX_ev : ∀ᶠ w in 𝓝 (f t), DifferentiableAt ℝ X w := by
      filter_upwards [hX.eventually (by simp)] with w hw; exact hw.differentiableAt (by norm_num)
    have hf_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s := by
      filter_upwards [hf.eventually (by simp)] with s hs; exact hs.differentiableAt (by norm_num)
    filter_upwards [hf.continuousAt.preimage_mem_nhds hX_ev, hf_ev] with s hXs hfs
    exact (hXs.hasDerivAt.scomp s hfs.hasDerivAt).deriv
  have hf1 := ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hXf := (((hX.derivWithin (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasDerivAt).scomp t (hf.differentiableAt (by norm_num)).hasDerivAt
  rw [hev.deriv_eq, (hf1.smul hXf).deriv]; simp [smul_smul, ← pow_two, add_comm]

private theorem curveNormalAccel_comp_pos {X : ℝ → EuclideanSpace ℝ (Fin 3)} {f : ℝ → ℝ} {t : ℝ}
    (hX : ContDiffAt ℝ 2 X (f t)) (hf : ContDiffAt ℝ 2 f t) (hf' : 0 < deriv f t) :
    InnerProductGeometry.curveNormalAccel (X ∘ f) t =
      (deriv f t ^ 2) • InnerProductGeometry.curveNormalAccel X (f t) := by
  have hd1 : deriv (X ∘ f) t = deriv f t • deriv X (f t) :=
    ((hX.differentiableAt (by norm_num)).hasDerivAt.scomp t
      (hf.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [InnerProductGeometry.curveNormalAccel_def, InnerProductGeometry.curveNormalAccel_def, hd1,
    deriv_deriv_comp_real hX hf]
  by_cases hv : deriv X (f t) = 0
  · simp [hv]
  · have hnv := norm_ne_zero_iff.mpr hv; have hf0 := hf'.ne'
    rw [norm_smul, Real.norm_of_nonneg hf'.le, mul_pow, _root_.mul_inv_rev, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, smul_smul, smul_smul, smul_sub, smul_smul]
    have hcoeff : ((‖deriv X (f t)‖ ^ 2)⁻¹ * (deriv f t ^ 2)⁻¹) *
        (deriv (deriv f) t * (deriv f t * ‖deriv X (f t)‖ ^ 2) +
          deriv f t ^ 2 * (deriv f t * ⟪deriv (deriv X) (f t), deriv X (f t)⟫)) * deriv f t =
        deriv (deriv f) t + deriv f t ^ 2 *
          ((‖deriv X (f t)‖ ^ 2)⁻¹ * ⟪deriv (deriv X) (f t), deriv X (f t)⟫) := by
      field_simp [hnv, hf0]
    rw [hcoeff, add_smul, sub_add_eq_sub_sub, add_sub_cancel_left, smul_smul, mul_assoc]

private theorem frenetCurvature_comp_pos {X : ℝ → EuclideanSpace ℝ (Fin 3)} {f : ℝ → ℝ} {t : ℝ}
    (hX : ContDiffAt ℝ 2 X (f t)) (hf : ContDiffAt ℝ 2 f t) (hf' : 0 < deriv f t) :
    InnerProductGeometry.frenetCurvature (X ∘ f) t =
      InnerProductGeometry.frenetCurvature X (f t) := by
  have hd1 : deriv (X ∘ f) t = deriv f t • deriv X (f t) :=
    ((hX.differentiableAt (by norm_num)).hasDerivAt.scomp t
      (hf.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [InnerProductGeometry.frenetCurvature_def, InnerProductGeometry.frenetCurvature_def, hd1,
    curveNormalAccel_comp_pos hX hf hf', norm_smul, norm_smul, Real.norm_of_nonneg hf'.le,
    Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  field_simp [pow_ne_zero 2 hf'.ne']

private theorem principalNormal_comp_pos {X : ℝ → EuclideanSpace ℝ (Fin 3)} {f : ℝ → ℝ} {t : ℝ}
    (hX : ContDiffAt ℝ 2 X (f t)) (hf : ContDiffAt ℝ 2 f t) (hf' : 0 < deriv f t) :
    InnerProductGeometry.principalNormal (X ∘ f) t =
      InnerProductGeometry.principalNormal X (f t) := by
  rw [InnerProductGeometry.principalNormal_def, InnerProductGeometry.principalNormal_def,
    curveNormalAccel_comp_pos hX hf hf', norm_smul, Real.norm_of_nonneg (sq_nonneg _),
    _root_.mul_inv_rev, smul_smul, mul_comm (‖_‖⁻¹), mul_comm (deriv f t ^ 2)⁻¹]
  rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hf'.ne'), mul_one]

private theorem frenetTorsion_comp_pos {X : ℝ → EuclideanSpace ℝ (Fin 3)} {f : ℝ → ℝ} {t : ℝ}
    (hX : ContDiffAt ℝ 3 X (f t)) (hf : ContDiffAt ℝ 3 f t) (hf' : 0 < deriv f t)
    (hreg : deriv X (f t) ≠ 0) (hacc : InnerProductGeometry.curveNormalAccel X (f t) ≠ 0) :
    InnerProductGeometry.frenetTorsion (X ∘ f) t =
      InnerProductGeometry.frenetTorsion X (f t) := by
  have hev_B : InnerProductGeometry.curveBinormal (X ∘ f) =ᶠ[𝓝 t]
      fun s ↦ InnerProductGeometry.curveBinormal X (f s) := by
    have hX_ev : ∀ᶠ w in 𝓝 (f t), ContDiffAt ℝ 2 X w :=
      (hX.of_le (by norm_num)).eventually (by simp)
    have hf_ev : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 f s := (hf.of_le (by norm_num)).eventually (by simp)
    have hf'_ev : ∀ᶠ s in 𝓝 t, 0 < deriv f s :=
      (hf.derivWithin (m := 2) (by norm_num)).continuousAt.eventually (isOpen_Ioi.mem_nhds hf')
    filter_upwards [hf.continuousAt.preimage_mem_nhds hX_ev, hf_ev, hf'_ev] with s hXs hfs hf's
    change ContDiffAt ℝ 2 X (f s) at hXs
    rw [InnerProductGeometry.curveBinormal_eq_cross3,
      InnerProductGeometry.curveBinormal_eq_cross3,
      curveTangent_comp_pos (hXs.differentiableAt (by norm_num))
        (hfs.differentiableAt (by norm_num)).hasDerivAt hf's,
      principalNormal_comp_pos hXs hfs hf's]
  have hdB : deriv (InnerProductGeometry.curveBinormal (X ∘ f)) t =
      deriv f t • deriv (InnerProductGeometry.curveBinormal X) (f t) := by
    rw [hev_B.deriv_eq]
    have hbin := (InnerProductGeometry.hasDerivAt_curveBinormal hX hreg hacc).differentiableAt
    exact (hbin.hasDerivAt.scomp t (hf.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd1 : deriv (X ∘ f) t = deriv f t • deriv X (f t) :=
    ((hX.differentiableAt (by norm_num)).hasDerivAt.scomp t
      (hf.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [InnerProductGeometry.frenetTorsion_def, InnerProductGeometry.frenetTorsion_def, hd1, hdB,
    principalNormal_comp_pos (hX.of_le (by norm_num)) (hf.of_le (by norm_num)) hf',
    norm_smul, Real.norm_of_nonneg hf'.le, _root_.mul_inv_rev, real_inner_smul_left]
  field_simp [hf'.ne']

theorem mulTangent_comp {γ : MulReal → MulEuclideanSpace 3} {σ : MulReal → MulReal}
    {σ' s : MulReal} (hγ : MulVecDifferentiableAt γ (σ s)) (hσ : HasMulDerivAt σ σ' s)
    (hσ' : 0 < σ') : mulTangent (γ ∘ σ) s = mulTangent γ (σ s) := by
  rw [← toEuclidean_inj, toEuclidean_mulTangent, toEuclidean_mulTangent,
    show toEuclideanCurve (γ ∘ σ) = toEuclideanCurve γ ∘ (fun u ↦ mulLog (σ (mulOfReal u))) from
      funext fun u ↦ by simp [toEuclideanCurve_def]]
  change DifferentiableAt ℝ (toEuclideanCurve γ) _ at hγ
  simpa [mulOfReal_mulLog] using curveTangent_comp_pos (by simpa [mulOfReal_mulLog] using hγ)
    (hasMulDerivAt_iff_hasDerivAt_log.mp hσ) (by simpa [← mulLog_lt_iff] using hσ')

theorem mulCurvature_comp {γ : MulReal → MulEuclideanSpace 3} {σ : MulReal → MulReal}
    {I J : Set MulReal} (hI : IsOpen I) (hJ : IsOpen J)
    (hγ : MulVecContDiffOn 2 γ I) (hσ : MulContDiffOn 2 σ J)
    {s : MulReal} (hs : s ∈ J) (hσs : σ s ∈ I) (hσ_pos : 0 < mulDeriv σ s) :
    mulCurvature (γ ∘ σ) s = mulCurvature γ (σ s) := by
  rw [← mulLog_inj, mulLog_mulCurvature, mulLog_mulCurvature,
    show toEuclideanCurve (γ ∘ σ) = toEuclideanCurve γ ∘ (fun u ↦ mulLog (σ (mulOfReal u))) from
      funext fun u ↦ by simp [toEuclideanCurve_def]]
  simpa [mulOfReal_mulLog] using frenetCurvature_comp_pos
    (by simpa [mulOfReal_mulLog] using hγ.contDiffAt hI hσs) (hσ.contDiffAt hJ hs)
    (by simpa [mulDeriv_def, ← mulLog_lt_iff] using hσ_pos)

theorem mulPrincipalNormal_comp {γ : MulReal → MulEuclideanSpace 3} {σ : MulReal → MulReal}
    {I J : Set MulReal} (hI : IsOpen I) (hJ : IsOpen J)
    (hγ : MulVecContDiffOn 2 γ I) (hσ : MulContDiffOn 2 σ J)
    {s : MulReal} (hs : s ∈ J) (hσs : σ s ∈ I) (hσ_pos : 0 < mulDeriv σ s) :
    mulPrincipalNormal (γ ∘ σ) s = mulPrincipalNormal γ (σ s) := by
  rw [← toEuclidean_inj, toEuclidean_mulPrincipalNormal, toEuclidean_mulPrincipalNormal,
    show toEuclideanCurve (γ ∘ σ) = toEuclideanCurve γ ∘ (fun u ↦ mulLog (σ (mulOfReal u))) from
      funext fun u ↦ by simp [toEuclideanCurve_def]]
  simpa [mulOfReal_mulLog] using principalNormal_comp_pos
    (by simpa [mulOfReal_mulLog] using hγ.contDiffAt hI hσs) (hσ.contDiffAt hJ hs)
    (by simpa [mulDeriv_def, ← mulLog_lt_iff] using hσ_pos)

theorem mulBinormal_comp {γ : MulReal → MulEuclideanSpace 3} {σ : MulReal → MulReal}
    {I J : Set MulReal} (hI : IsOpen I) (hJ : IsOpen J)
    (hγ : MulVecContDiffOn 2 γ I) (hσ : MulContDiffOn 2 σ J)
    {s : MulReal} (hs : s ∈ J) (hσs : σ s ∈ I) (hσ_pos : 0 < mulDeriv σ s) :
    mulBinormal (γ ∘ σ) s = mulBinormal γ (σ s) := by
  rw [mulBinormal_eq_mulCross, mulBinormal_eq_mulCross,
    mulTangent_comp (hγ.mulVecDifferentiableAt hI (by norm_num) hσs)
      (hσ.hasMulDerivAt_open hJ (by norm_num) hs) hσ_pos,
    mulPrincipalNormal_comp hI hJ hγ hσ hs hσs hσ_pos]

theorem mulTorsion_comp {γ : MulReal → MulEuclideanSpace 3} {σ : MulReal → MulReal}
    {I J : Set MulReal} (hI : IsOpen I) (hJ : IsOpen J)
    (hγ : MulVecContDiffOn 3 γ I) (hσ : MulContDiffOn 3 σ J)
    {s : MulReal} (hs : s ∈ J) (hσs : σ s ∈ I) (hσ_pos : 0 < mulDeriv σ s)
    (hκ : 0 < mulCurvature γ (σ s)) : mulTorsion (γ ∘ σ) s = mulTorsion γ (σ s) := by
  rw [← mulLog_inj, mulLog_mulTorsion, mulLog_mulTorsion,
    show toEuclideanCurve (γ ∘ σ) = toEuclideanCurve γ ∘ (fun u ↦ mulLog (σ (mulOfReal u))) from
      funext fun u ↦ by simp [toEuclideanCurve_def]]
  have hκX : 0 < InnerProductGeometry.frenetCurvature (toEuclideanCurve γ) (mulLog (σ s)) := by
    simpa [← mulLog_lt_iff] using hκ
  rw [← mulOfReal_mulLog s] at hκX
  obtain ⟨hregX, haccX⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp hκX
  simpa [mulOfReal_mulLog] using frenetTorsion_comp_pos
    (by simpa [mulOfReal_mulLog] using hγ.contDiffAt hI hσs) (hσ.contDiffAt hJ hs)
    (by simpa [mulDeriv_def, ← mulLog_lt_iff] using hσ_pos) hregX haccX

theorem mulTangent_rigidMotion {F : MulEuclideanSpace 3 → MulEuclideanSpace 3}
    (hF : IsProperMulRigidMotion F) {γ : MulReal → MulEuclideanSpace 3} {s : MulReal}
    (hγ : MulVecDifferentiableAt γ s) :
    mulTangent (F ∘ γ) s = F (mulTangent γ s) - F 0 := by
  obtain ⟨L, b, _, hsub, hfun⟩ := rigidMotion_toEuclideanCurve hF
  rw [hsub, ← toEuclidean_inj, toEuclidean_mulTangent, toEuclidean_ofEuclidean,
    toEuclidean_mulTangent, hfun]
  exact InnerProductGeometry.curveTangent_rigidMotion L.toLinearIsometry (toEuclidean b) hγ

theorem mulPrincipalNormal_rigidMotion {F : MulEuclideanSpace 3 → MulEuclideanSpace 3}
    (hF : IsProperMulRigidMotion F) {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 2 γ I) {s : MulReal} (hs : s ∈ I) :
    mulPrincipalNormal (F ∘ γ) s = F (mulPrincipalNormal γ s) - F 0 := by
  obtain ⟨L, b, _, hsub, hfun⟩ := rigidMotion_toEuclideanCurve hF
  rw [hsub, ← toEuclidean_inj, toEuclidean_mulPrincipalNormal, toEuclidean_ofEuclidean,
    toEuclidean_mulPrincipalNormal, hfun]
  exact InnerProductGeometry.principalNormal_rigidMotion L.toLinearIsometry (toEuclidean b)
    (hγ.contDiffAt hI hs)

theorem mulBinormal_rigidMotion {F : MulEuclideanSpace 3 → MulEuclideanSpace 3}
    (hF : IsProperMulRigidMotion F) {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 2 γ I) {s : MulReal} (hs : s ∈ I) :
    mulBinormal (F ∘ γ) s = F (mulBinormal γ s) - F 0 := by
  obtain ⟨L, b, hdet, hsub, hfun⟩ := rigidMotion_toEuclideanCurve hF
  rw [hsub, ← toEuclidean_inj, toEuclidean_mulBinormal, toEuclidean_ofEuclidean,
    toEuclidean_mulBinormal, hfun]
  exact InnerProductGeometry.curveBinormal_rigidMotion_of_det_one hdet (toEuclidean b)
    (hγ.contDiffAt hI hs)

theorem mulCurvature_rigidMotion {F : MulEuclideanSpace 3 → MulEuclideanSpace 3}
    (hF : IsProperMulRigidMotion F) {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 2 γ I) {s : MulReal} (hs : s ∈ I) :
    mulCurvature (F ∘ γ) s = mulCurvature γ s := by
  obtain ⟨L, b, _, _, hfun⟩ := rigidMotion_toEuclideanCurve hF
  rw [← mulLog_inj, mulLog_mulCurvature, mulLog_mulCurvature, hfun]
  exact InnerProductGeometry.frenetCurvature_rigidMotion L.toLinearIsometry (toEuclidean b)
    (hγ.contDiffAt hI hs)

theorem mulTorsion_rigidMotion {F : MulEuclideanSpace 3 → MulEuclideanSpace 3}
    (hF : IsProperMulRigidMotion F) {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 3 γ I) {s : MulReal} (hs : s ∈ I)
    (hκ : 0 < mulCurvature γ s) : mulTorsion (F ∘ γ) s = mulTorsion γ s := by
  obtain ⟨L, b, hdet, _, hfun⟩ := rigidMotion_toEuclideanCurve hF
  obtain ⟨hregX, haccX⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp
    (by simpa [← mulLog_lt_iff] using hκ)
  rw [← mulLog_inj, mulLog_mulTorsion, mulLog_mulTorsion, hfun]
  exact InnerProductGeometry.frenetTorsion_rigidMotion_of_det_one hdet (toEuclidean b)
    (hγ.contDiffAt hI hs) hregX haccX

end Invariance

/-- A curve $\gamma : \mathbb{R}_* \to \mathbb{E}_*^3$ is **multiplicatively twisted** on $I$ if
neither its multiplicative curvature nor its multiplicative torsion vanishes anywhere on $I$. -/
def IsMulTwistedOn (γ : MulReal → MulEuclideanSpace 3) (I : Set MulReal) : Prop :=
  ∀ s ∈ I, mulCurvature γ s ≠ 0 ∧ mulTorsion γ s ≠ 0
theorem isMulTwistedOn_def (γ : MulReal → MulEuclideanSpace 3) (I : Set MulReal) :
    IsMulTwistedOn γ I ↔ ∀ s ∈ I, mulCurvature γ s ≠ 0 ∧ mulTorsion γ s ≠ 0 := Iff.rfl
theorem IsMulTwistedOn.mono {γ : MulReal → MulEuclideanSpace 3} {I₁ I₂ : Set MulReal}
    (h : IsMulTwistedOn γ I₂) (hsub : I₁ ⊆ I₂) : IsMulTwistedOn γ I₁ := fun s hs ↦ h s (hsub hs)
theorem IsMulTwistedOn.isMulBiregularOn {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hγ : MulVecContDiffOn 2 γ I) (htw : IsMulTwistedOn γ I) :
    IsMulBiregularOn γ I :=
  (isMulBiregularOn_iff_mulCurvature_ne_zero hI hγ).mpr fun s hs ↦ (htw s hs).1

end MultiplicativeFrenetFrame

end Papers.arxiv_2307_16782
