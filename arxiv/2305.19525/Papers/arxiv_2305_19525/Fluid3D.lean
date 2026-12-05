module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziming Liu, Patrick Obin Sturm, Saketh
   Bharadwaj, Sam Silva, Max Tegmark, "Discovering New Interpretable Conservation Laws as Sparse
   Invariants", arXiv:2305.19525, https://arxiv.org/abs/2305.19525. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19525.Fluid3DDefs
public import Papers.arxiv_2305_19525.Basic
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# 3D Ideal Incompressible Fluid Element: Identities, Gradients, and Conservation Laws

Formalizes the geometric identities, gradients, syzygies, and conservation laws for the 3D
tetrahedral fluid-element system from Section 3.2 and Appendix C (`poincare_application.tex`,
lines 416–418, 619–673, 700–718, 787–909) of Liu, Sturm, Bharadwaj, Silva, and Tegmark,
*Discovering New Interpretable Conservation Laws as Sparse Invariants* (`arXiv:2305.19525`),
using standard Lean axioms.

## Main declarations

- `faceAreaVec_zero_eq_cross`..`velCrossVec_three_eq_cross`, `sum_faceAreaVec_eq_zero`,
  `sum_velCrossVec_eq_zero`, `sum_pos_cross_faceAreaVec_eq_zero`, `fluid3DQ_eq_J`,
  `fluid3DP_eq_K`, `fluid3DV_eq_det`, `fluid3DV_eq_matrix_det`, `fluid3DD_eq_sum_dot`,
  `fluid3DC1_eq_dot`..`fluid3DC4_eq_dot`, `fluid3DI_eq_diag`, `fluid3DK_eq_diag`,
  `fluid3D_circulation_sum_zero`, `fluid3D_vel_dot_Lcm_zero`: geometric identities and
  algebraic syzygies linking the 16 conserved quantities.
- `inner_gradient_fluid3DUcm`..`inner_gradient_fluid3DC4`, `inner_gradient_fluid3DD`,
  `gradient_fluid3DC4_eq_neg_sum`, `gradient_fluid3D_lcm_syzygy`: gradient evaluations and
  gradient syzygies on `EuclideanSpace ℝ (Fin 24)`.
- `inner_gradient_fluid3DE_field`, `inner_gradient_fluid3DV_field`,
  `inner_gradient_fluid3DD_field`, `inner_gradient_fluid3DD_field_eq_zero`,
  `isConservedAt_fluid3D*`, `isConservedAlong_fluid3D*`: exact time derivatives and
  conservation of all 16 quantities along `fluid3DField`.

## Source correspondence and errata

- Equations (23)–(25), (28)–(31), and Section 3.2 (`poincare_application.tex`, lines 416–418,
  619–673, 700–718, 787–909).
- Appendix C.3.2 (`poincare_application.tex`, lines 835, 836, 851) prints `A^y_1` in `ω_x`,
  `A^z_1` in `ω_y`, and duplicates `K_{yz}` in `K_{zy}`; `Fluid3DDefs` uses the corrected
  `A^y_2`, `A^z_2`, and `∑ z_i B^y_i`.
-/

public section

namespace Papers.arxiv_2305_19525

open scoped InnerProductSpace Matrix

section AlgebraicAndGeometricIdentities

/-- `A₁` equals the edge cross product `(r₄ - r₂) ⨯₃ (r₃ - r₂)`. -/
theorem faceAreaVec_zero_eq_cross (z : EuclideanSpace ℝ (Fin 24)) :
    faceAreaVec 0 z = (pos3D 3 z - pos3D 1 z) ⨯₃ (pos3D 2 z - pos3D 1 z) := by
  ext c; fin_cases c <;> simp [cross_apply] <;> ring
/-- `A₂` equals the edge cross product `(r₃ - r₁) ⨯₃ (r₄ - r₁)`. -/
theorem faceAreaVec_one_eq_cross (z : EuclideanSpace ℝ (Fin 24)) :
    faceAreaVec 1 z = (pos3D 2 z - pos3D 0 z) ⨯₃ (pos3D 3 z - pos3D 0 z) := by
  ext c; fin_cases c <;> simp [cross_apply] <;> ring
/-- `A₃` equals the edge cross product `(r₄ - r₁) ⨯₃ (r₂ - r₁)`. -/
theorem faceAreaVec_two_eq_cross (z : EuclideanSpace ℝ (Fin 24)) :
    faceAreaVec 2 z = (pos3D 3 z - pos3D 0 z) ⨯₃ (pos3D 1 z - pos3D 0 z) := by
  ext c; fin_cases c <;> simp [cross_apply] <;> ring
/-- `A₄` equals the edge cross product `(r₂ - r₁) ⨯₃ (r₃ - r₁)`. -/
theorem faceAreaVec_three_eq_cross (z : EuclideanSpace ℝ (Fin 24)) :
    faceAreaVec 3 z = (pos3D 1 z - pos3D 0 z) ⨯₃ (pos3D 2 z - pos3D 0 z) := by
  ext c; fin_cases c <;> simp [cross_apply] <;> ring

/-- `B₁` equals the velocity difference cross product `(v₄ - v₂) ⨯₃ (v₃ - v₂)`. -/
theorem velCrossVec_zero_eq_cross (z : EuclideanSpace ℝ (Fin 24)) :
    velCrossVec 0 z = (vel3D 3 z - vel3D 1 z) ⨯₃ (vel3D 2 z - vel3D 1 z) := by
  ext c; fin_cases c <;> simp [cross_apply] <;> ring
/-- `B₂` equals the velocity difference cross product `(v₃ - v₁) ⨯₃ (v₄ - v₁)`. -/
theorem velCrossVec_one_eq_cross (z : EuclideanSpace ℝ (Fin 24)) :
    velCrossVec 1 z = (vel3D 2 z - vel3D 0 z) ⨯₃ (vel3D 3 z - vel3D 0 z) := by
  ext c; fin_cases c <;> simp [cross_apply] <;> ring
/-- `B₃` equals the velocity difference cross product `(v₄ - v₁) ⨯₃ (v₂ - v₁)`. -/
theorem velCrossVec_two_eq_cross (z : EuclideanSpace ℝ (Fin 24)) :
    velCrossVec 2 z = (vel3D 3 z - vel3D 0 z) ⨯₃ (vel3D 1 z - vel3D 0 z) := by
  ext c; fin_cases c <;> simp [cross_apply] <;> ring
/-- `B₄` equals the velocity difference cross product `(v₂ - v₁) ⨯₃ (v₃ - v₁)`. -/
theorem velCrossVec_three_eq_cross (z : EuclideanSpace ℝ (Fin 24)) :
    velCrossVec 3 z = (vel3D 1 z - vel3D 0 z) ⨯₃ (vel3D 2 z - vel3D 0 z) := by
  ext c; fin_cases c <;> simp [cross_apply] <;> ring

/-- Minkowski's face-area vector closure identity: `∑ i, A_i = 0`. -/
theorem sum_faceAreaVec_eq_zero (z : EuclideanSpace ℝ (Fin 24)) :
    ∑ i : Fin 4, faceAreaVec i z = 0 := by
  ext c; rw [Fin.sum_univ_four]; fin_cases c <;> simp <;> ring
/-- Velocity-cross closure identity: `∑ i, B_i = 0`. -/
theorem sum_velCrossVec_eq_zero (z : EuclideanSpace ℝ (Fin 24)) :
    ∑ i : Fin 4, velCrossVec i z = 0 := by
  ext c; rw [Fin.sum_univ_four]; fin_cases c <;> simp <;> ring
/-- Torque balance of face normals: `∑ i, r_i ⨯₃ A_i = 0`. -/
theorem sum_pos_cross_faceAreaVec_eq_zero (z : EuclideanSpace ℝ (Fin 24)) :
    ∑ i : Fin 4, pos3D i z ⨯₃ faceAreaVec i z = 0 := by
  ext c; rw [Fin.sum_univ_four]; fin_cases c <;> simp [cross_apply] <;> ring

/-- Constraint denominator `q` equals `J = ∑ ‖A_i‖²`. -/
theorem fluid3DQ_eq_J (z : EuclideanSpace ℝ (Fin 24)) : fluid3DQ z = fluid3DJ z := by
  simp only [fluid3DQ_apply, fluid3DJ_apply, Fin.sum_univ_four, faceAreaVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Lagrange numerator `p` equals `K = ∑ r_i · B_i`. -/
theorem fluid3DP_eq_K (z : EuclideanSpace ℝ (Fin 24)) : fluid3DP z = fluid3DK z := by
  simp only [fluid3DP_apply, fluid3DK_apply, Fin.sum_univ_four, velCrossVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Signed volume `V` equals the scalar triple product `(r₄ - r₁) · ((r₂ - r₁) ⨯₃ (r₃ - r₁))`. -/
theorem fluid3DV_eq_det (z : EuclideanSpace ℝ (Fin 24)) : fluid3DV z =
    (pos3D 3 z - pos3D 0 z) ⬝ᵥ ((pos3D 1 z - pos3D 0 z) ⨯₃ (pos3D 2 z - pos3D 0 z)) := by
  simp only [fluid3DV_apply, Fin.sum_univ_four, faceAreaVec_apply, dotProduct, Fin.sum_univ_three,
    cross_apply, pos3D_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

/-- Signed volume `V` equals the `3 × 3` determinant of edge vectors from vertex 1. -/
theorem fluid3DV_eq_matrix_det (z : EuclideanSpace ℝ (Fin 24)) : fluid3DV z =
    Matrix.det ![pos3D 1 z - pos3D 0 z, pos3D 2 z - pos3D 0 z, pos3D 3 z - pos3D 0 z] := by
  rw [fluid3DV_eq_det, triple_product_permutation, triple_product_eq_det]

/-- `D = ∑ i, v_i · A_i`. -/
theorem fluid3DD_eq_sum_dot (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DD z = ∑ i : Fin 4, vel3D i z ⬝ᵥ faceAreaVec i z := by
  rw [fluid3DD_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [vel3D_apply, dotProduct, Fin.sum_univ_three]

theorem fluid3DC1_eq_dot (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DC1 z = vel3D 1 z ⬝ᵥ (pos3D 2 z - pos3D 3 z) +
      vel3D 2 z ⬝ᵥ (pos3D 3 z - pos3D 1 z) + vel3D 3 z ⬝ᵥ (pos3D 1 z - pos3D 2 z) := by
  simp [dotProduct, Fin.sum_univ_three]; ring
theorem fluid3DC2_eq_dot (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DC2 z = vel3D 0 z ⬝ᵥ (pos3D 3 z - pos3D 2 z) +
      vel3D 2 z ⬝ᵥ (pos3D 0 z - pos3D 3 z) + vel3D 3 z ⬝ᵥ (pos3D 2 z - pos3D 0 z) := by
  simp [dotProduct, Fin.sum_univ_three]; ring
theorem fluid3DC3_eq_dot (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DC3 z = vel3D 0 z ⬝ᵥ (pos3D 1 z - pos3D 3 z) +
      vel3D 1 z ⬝ᵥ (pos3D 3 z - pos3D 0 z) + vel3D 3 z ⬝ᵥ (pos3D 0 z - pos3D 1 z) := by
  simp [dotProduct, Fin.sum_univ_three]; ring
theorem fluid3DC4_eq_dot (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DC4 z = vel3D 0 z ⬝ᵥ (pos3D 2 z - pos3D 1 z) +
      vel3D 1 z ⬝ᵥ (pos3D 0 z - pos3D 2 z) + vel3D 2 z ⬝ᵥ (pos3D 1 z - pos3D 0 z) := by
  simp [dotProduct, Fin.sum_univ_three]; ring

/-- Trace identity `I = I_{xx} + I_{yy} + I_{zz}`. -/
theorem fluid3DI_eq_diag (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DI z = fluid3DIxx z + fluid3DIyy z + fluid3DIzz z := by simp [Finset.sum_add_distrib]
/-- Trace identity `K = K_{xx} + K_{yy} + K_{zz}`. -/
theorem fluid3DK_eq_diag (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DK z = fluid3DKxx z + fluid3DKyy z + fluid3DKzz z := by simp [Finset.sum_add_distrib]

/-- First algebraic syzygy among the 16 3D invariants: `C₁ + C₂ + C₃ + C₄ = 0`. -/
theorem fluid3D_circulation_sum_zero (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DC1 z + fluid3DC2 z + fluid3DC3 z + fluid3DC4 z = 0 := by
  simp only [fluid3DC1_apply, fluid3DC2_apply, fluid3DC3_apply, fluid3DC4_apply]; ring
/-- Second algebraic syzygy among the 16 3D invariants:
`u_{cm} L^{cm}_x + v_{cm} L^{cm}_y + w_{cm} L^{cm}_z = 0`. -/
theorem fluid3D_vel_dot_Lcm_zero (z : EuclideanSpace ℝ (Fin 24)) : fluid3DUcm z * fluid3DLcmX z +
    fluid3DVcm z * fluid3DLcmY z + fluid3DWcm z * fluid3DLcmZ z = 0 := by
  simp only [fluid3DLcmX_apply, fluid3DLcmY_apply, fluid3DLcmZ_apply]; ring

end AlgebraicAndGeometricIdentities

section Gradients

private noncomputable def eProj24 (k : Fin 24) : StrongDual ℝ (EuclideanSpace ℝ (Fin 24)) :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 24) k
private theorem eProj24_apply (k : Fin 24) (v : EuclideanSpace ℝ (Fin 24)) :
    eProj24 k v = v k := rfl

private noncomputable def mkVec3CLM (f : EuclideanSpace ℝ (Fin 24) → (Fin 3 → ℝ))
    (c₀ c₁ c₂ : Fin 24) (hf : ∀ z, f z = ![z c₀, z c₁, z c₂]) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] (Fin 3 → ℝ) where
  toFun := f
  map_add' x y := by ext c; fin_cases c <;> simp [hf]
  map_smul' r x := by ext c; fin_cases c <;> simp [hf]
  cont := by
    rw [show f = fun z ↦ ![z c₀, z c₁, z c₂] from funext hf]
    exact continuous_pi fun c ↦ by fin_cases c <;> exact (eProj24 _).continuous

private noncomputable def pos3DCLM (i : Fin 4) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] (Fin 3 → ℝ) :=
  mkVec3CLM (pos3D i) ⟨6 * i.1, by omega⟩ ⟨6 * i.1 + 1, by omega⟩ ⟨6 * i.1 + 2, by omega⟩
    fun _ ↦ by simp
private noncomputable def vel3DCLM (i : Fin 4) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] (Fin 3 → ℝ) :=
  mkVec3CLM (vel3D i) ⟨6 * i.1 + 3, by omega⟩ ⟨6 * i.1 + 4, by omega⟩ ⟨6 * i.1 + 5, by omega⟩
    fun _ ↦ by simp
private theorem hasFDerivAt_pos3D (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    HasFDerivAt (pos3D i) (pos3DCLM i) z := (pos3DCLM i).hasFDerivAt
private theorem hasFDerivAt_vel3D (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    HasFDerivAt (vel3D i) (vel3DCLM i) z := (vel3DCLM i).hasFDerivAt

private noncomputable def dotCLM (a : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ where
  toFun b := a ⬝ᵥ b
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _
  cont := by simp only [dotProduct, Fin.sum_univ_three]; fun_prop
private noncomputable def crossLeftCLM (a : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toFun b := a ⨯₃ b
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  cont := continuous_pi fun c ↦ by fin_cases c <;> simp only [cross_apply] <;> fun_prop
private noncomputable def crossRightCLM (b : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toFun a := a ⨯₃ b
  map_add' _ _ := LinearMap.map_add₂ _ _ _ _
  map_smul' _ _ := by simp only [LinearMap.map_smul₂, RingHom.id_apply]
  cont := continuous_pi fun c ↦ by fin_cases c <;> simp only [cross_apply] <;> fun_prop

private theorem hasFDerivAt_dotProduct {f g : EuclideanSpace ℝ (Fin 24) → (Fin 3 → ℝ)}
    {df dg : EuclideanSpace ℝ (Fin 24) →L[ℝ] (Fin 3 → ℝ)} {z : EuclideanSpace ℝ (Fin 24)}
    (hf : HasFDerivAt f df z) (hg : HasFDerivAt g dg z) :
    HasFDerivAt (fun w ↦ f w ⬝ᵥ g w) ((dotCLM (f z)).comp dg + (dotCLM (g z)).comp df) z := by
  have hc (c : Fin 3) := ((ContinuousLinearMap.proj (R := ℝ) c).hasFDerivAt.comp z hf).mul
    ((ContinuousLinearMap.proj (R := ℝ) c).hasFDerivAt.comp z hg)
  convert ((hc 0).add (hc 1)).add (hc 2) using 1
  · ext w; simp [dotProduct, Fin.sum_univ_three]
  · ext v; simp [dotCLM, dotProduct, Fin.sum_univ_three]; ring

private theorem hasFDerivAt_crossProduct {f g : EuclideanSpace ℝ (Fin 24) → (Fin 3 → ℝ)}
    {df dg : EuclideanSpace ℝ (Fin 24) →L[ℝ] (Fin 3 → ℝ)} {z : EuclideanSpace ℝ (Fin 24)}
    (hf : HasFDerivAt f df z) (hg : HasFDerivAt g dg z) :
    HasFDerivAt (fun w ↦ f w ⨯₃ g w)
      ((crossLeftCLM (f z)).comp dg + (crossRightCLM (g z)).comp df) z := by
  have hL : (crossLeftCLM (f z)).comp dg + (crossRightCLM (g z)).comp df =
      ContinuousLinearMap.pi fun c ↦ (ContinuousLinearMap.proj (R := ℝ) c).comp
        ((crossLeftCLM (f z)).comp dg + (crossRightCLM (g z)).comp df) := by ext v c; rfl
  rw [hL, hasFDerivAt_pi]
  intro c
  have hf' (k : Fin 3) := (ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt.comp z hf
  have hg' (k : Fin 3) := (ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt.comp z hg
  fin_cases c <;>
    [convert ((hf' 1).mul (hg' 2)).sub ((hf' 2).mul (hg' 1)) using 1;
     convert ((hf' 2).mul (hg' 0)).sub ((hf' 0).mul (hg' 2)) using 1;
     convert ((hf' 0).mul (hg' 1)).sub ((hf' 1).mul (hg' 0)) using 1] <;>
    first
    | (ext w; simp [cross_apply]; done)
    | (ext v; simp [crossLeftCLM, crossRightCLM, cross_apply]; ring)

private noncomputable def edgeCrossCLM (a b c : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] (Fin 3 → ℝ) :=
  (crossLeftCLM (pos3D a z - pos3D b z)).comp (pos3DCLM c - pos3DCLM b) +
    (crossRightCLM (pos3D c z - pos3D b z)).comp (pos3DCLM a - pos3DCLM b)

private noncomputable def dFaceAreaVec (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] (Fin 3 → ℝ) := match i with
  | 0 => edgeCrossCLM 3 1 2 z | 1 => edgeCrossCLM 2 0 3 z
  | 2 => edgeCrossCLM 3 0 1 z | 3 => edgeCrossCLM 1 0 2 z

private theorem hasFDerivAt_edgeCross (a b c : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    HasFDerivAt (fun w ↦ (pos3D a w - pos3D b w) ⨯₃ (pos3D c w - pos3D b w))
      (edgeCrossCLM a b c z) z :=
  hasFDerivAt_crossProduct ((hasFDerivAt_pos3D a z).sub (hasFDerivAt_pos3D b z))
    ((hasFDerivAt_pos3D c z).sub (hasFDerivAt_pos3D b z))

private theorem hasFDerivAt_faceAreaVec (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    HasFDerivAt (faceAreaVec i) (dFaceAreaVec i z) z := by
  fin_cases i <;> dsimp [dFaceAreaVec]
  · rw [funext faceAreaVec_zero_eq_cross]; exact hasFDerivAt_edgeCross 3 1 2 z
  · rw [funext faceAreaVec_one_eq_cross]; exact hasFDerivAt_edgeCross 2 0 3 z
  · rw [funext faceAreaVec_two_eq_cross]; exact hasFDerivAt_edgeCross 3 0 1 z
  · rw [funext faceAreaVec_three_eq_cross]; exact hasFDerivAt_edgeCross 1 0 2 z

private theorem inner_gradient_eq_of_hasFDerivAt {H : EuclideanSpace ℝ (Fin 24) → ℝ}
    {L : EuclideanSpace ℝ (Fin 24) →L[ℝ] ℝ} {z v : EuclideanSpace ℝ (Fin 24)}
    (hL : HasFDerivAt H L z) : inner ℝ (gradient H z) v = L v := by
  rw [inner_gradient_left, hL.fderiv]

private noncomputable def cmDual (c₀ c₁ c₂ c₃ : Fin 24) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin 24)) :=
  (1 / 4 : ℝ) • (eProj24 c₀ + eProj24 c₁ + eProj24 c₂ + eProj24 c₃)
private theorem cmDual_apply (c₀ c₁ c₂ c₃ : Fin 24) (v : EuclideanSpace ℝ (Fin 24)) :
    cmDual c₀ c₁ c₂ c₃ v = (v c₀ + v c₁ + v c₂ + v c₃) / 4 := by
  simp [cmDual, eProj24_apply]; ring
private theorem hasFDerivAt_dual {f : EuclideanSpace ℝ (Fin 24) → ℝ}
    (df : StrongDual ℝ (EuclideanSpace ℝ (Fin 24))) (hf : ∀ w, f w = df w)
    (z : EuclideanSpace ℝ (Fin 24)) : HasFDerivAt f df z := by
  rw [show f = ⇑df from funext hf]; exact df.hasFDerivAt
private theorem hasFDerivAt_cm {cm : EuclideanSpace ℝ (Fin 24) → ℝ} (c₀ c₁ c₂ c₃ : Fin 24)
    (hcm : ∀ z, cm z = (z c₀ + z c₁ + z c₂ + z c₃) / 4) (z : EuclideanSpace ℝ (Fin 24)) :
    HasFDerivAt cm (cmDual c₀ c₁ c₂ c₃) z :=
  hasFDerivAt_dual _ (fun w ↦ by rw [hcm, cmDual_apply]) z
private theorem inner_gradient_cm {cm : EuclideanSpace ℝ (Fin 24) → ℝ} (c₀ c₁ c₂ c₃ : Fin 24)
    (hcm : ∀ z, cm z = (z c₀ + z c₁ + z c₂ + z c₃) / 4) (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient cm z) v = cm v := by
  rw [inner_gradient_eq_of_hasFDerivAt (hasFDerivAt_cm c₀ c₁ c₂ c₃ hcm z), cmDual_apply, hcm]

theorem inner_gradient_fluid3DUcm (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DUcm z) v = fluid3DUcm v :=
  inner_gradient_cm 3 9 15 21 (fun _ ↦ by simp) z v
theorem inner_gradient_fluid3DVcm (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DVcm z) v = fluid3DVcm v :=
  inner_gradient_cm 4 10 16 22 (fun _ ↦ by simp) z v
theorem inner_gradient_fluid3DWcm (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DWcm z) v = fluid3DWcm v :=
  inner_gradient_cm 5 11 17 23 (fun _ ↦ by simp) z v

private theorem inner_gradient_prod_sub {H a b c d : EuclideanSpace ℝ (Fin 24) → ℝ}
    (hH : H = fun w ↦ a w * b w - c w * d w) (z v : EuclideanSpace ℝ (Fin 24))
    (da db dc dd : StrongDual ℝ (EuclideanSpace ℝ (Fin 24)))
    (ha : ∀ w, a w = da w) (hb : ∀ w, b w = db w)
    (hc : ∀ w, c w = dc w) (hd : ∀ w, d w = dd w) :
    inner ℝ (gradient H z) v = (a z * b v + a v * b z) - (c z * d v + c v * d z) := by
  have hf : HasFDerivAt H ((a z • db + b z • da) - (c z • dd + d z • dc)) z := by
    rw [hH]
    exact ((hasFDerivAt_dual da ha z).mul (hasFDerivAt_dual db hb z)).sub
      ((hasFDerivAt_dual dc hc z).mul (hasFDerivAt_dual dd hd z))
  rw [inner_gradient_eq_of_hasFDerivAt hf]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, ← ha, ← hb, ← hc, ← hd]; ring

theorem inner_gradient_fluid3DLcmX (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DLcmX z) v =
      (fluid3DWcm z * fluid3DYcm v + fluid3DWcm v * fluid3DYcm z) -
        (fluid3DVcm z * fluid3DZcm v + fluid3DVcm v * fluid3DZcm z) := by
  refine inner_gradient_prod_sub fluid3DLcmX_def z v (cmDual 5 11 17 23) (cmDual 1 7 13 19)
    (cmDual 4 10 16 22) (cmDual 2 8 14 20) ?_ ?_ ?_ ?_ <;> intro <;> simp [cmDual_apply]
theorem inner_gradient_fluid3DLcmY (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DLcmY z) v =
      (fluid3DUcm z * fluid3DZcm v + fluid3DUcm v * fluid3DZcm z) -
        (fluid3DWcm z * fluid3DXcm v + fluid3DWcm v * fluid3DXcm z) := by
  refine inner_gradient_prod_sub fluid3DLcmY_def z v (cmDual 3 9 15 21) (cmDual 2 8 14 20)
    (cmDual 5 11 17 23) (cmDual 0 6 12 18) ?_ ?_ ?_ ?_ <;> intro <;> simp [cmDual_apply]
theorem inner_gradient_fluid3DLcmZ (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DLcmZ z) v =
      (fluid3DVcm z * fluid3DXcm v + fluid3DVcm v * fluid3DXcm z) -
        (fluid3DUcm z * fluid3DYcm v + fluid3DUcm v * fluid3DYcm z) := by
  refine inner_gradient_prod_sub fluid3DLcmZ_def z v (cmDual 4 10 16 22) (cmDual 0 6 12 18)
    (cmDual 3 9 15 21) (cmDual 1 7 13 19) ?_ ?_ ?_ ?_ <;> intro <;> simp [cmDual_apply]

private theorem barX_eq_dual (i : Fin 4) (w : EuclideanSpace ℝ (Fin 24)) : fluid3DBarX i w =
    (eProj24 ⟨6 * i.1, by omega⟩ - cmDual 0 6 12 18) w := by simp [eProj24_apply, cmDual_apply]
private theorem barY_eq_dual (i : Fin 4) (w : EuclideanSpace ℝ (Fin 24)) : fluid3DBarY i w =
    (eProj24 ⟨6 * i.1 + 1, by omega⟩ - cmDual 1 7 13 19) w := by simp [eProj24_apply, cmDual_apply]
private theorem barZ_eq_dual (i : Fin 4) (w : EuclideanSpace ℝ (Fin 24)) : fluid3DBarZ i w =
    (eProj24 ⟨6 * i.1 + 2, by omega⟩ - cmDual 2 8 14 20) w := by simp [eProj24_apply, cmDual_apply]
private theorem barU_eq_dual (i : Fin 4) (w : EuclideanSpace ℝ (Fin 24)) : fluid3DBarU i w =
    (eProj24 ⟨6 * i.1 + 3, by omega⟩ - cmDual 3 9 15 21) w := by simp [eProj24_apply, cmDual_apply]
private theorem barV_eq_dual (i : Fin 4) (w : EuclideanSpace ℝ (Fin 24)) : fluid3DBarV i w =
    (eProj24 ⟨6 * i.1 + 4, by omega⟩ - cmDual 4 10 16 22) w := by simp [eProj24_apply, cmDual_apply]
private theorem barW_eq_dual (i : Fin 4) (w : EuclideanSpace ℝ (Fin 24)) : fluid3DBarW i w =
    (eProj24 ⟨6 * i.1 + 5, by omega⟩ - cmDual 5 11 17 23) w := by simp [eProj24_apply, cmDual_apply]

private theorem inner_gradient_sum4_skew {H : EuclideanSpace ℝ (Fin 24) → ℝ}
    {a b c d : Fin 4 → EuclideanSpace ℝ (Fin 24) → ℝ}
    {da db dc dd : Fin 4 → StrongDual ℝ (EuclideanSpace ℝ (Fin 24))}
    (hH : H = fun w ↦ ∑ i : Fin 4, (a i w * b i w - c i w * d i w))
    (z v : EuclideanSpace ℝ (Fin 24))
    (ha : ∀ i w, a i w = da i w) (hb : ∀ i w, b i w = db i w)
    (hc : ∀ i w, c i w = dc i w) (hd : ∀ i w, d i w = dd i w) :
    inner ℝ (gradient H z) v =
      ∑ i : Fin 4, ((a i z * b i v + a i v * b i z) - (c i z * d i v + c i v * d i z)) := by
  have hsum : HasFDerivAt H
      (∑ i : Fin 4, ((a i z • db i + b i z • da i) - (c i z • dd i + d i z • dc i))) z := by
    rw [hH]
    convert HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
      ((hasFDerivAt_dual (da i) (ha i) z).mul (hasFDerivAt_dual (db i) (hb i) z)).sub
        ((hasFDerivAt_dual (dc i) (hc i) z).mul (hasFDerivAt_dual (dd i) (hd i) z)) using 1
    ext w; simp [Finset.sum_apply]
  rw [inner_gradient_eq_of_hasFDerivAt hsum]
  simp only [sum_apply, sub_apply, add_apply, smul_apply, smul_eq_mul, ← ha, ← hb, ← hc, ← hd]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem inner_gradient_fluid3DLx (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DLx z) v =
      ∑ i : Fin 4, ((fluid3DBarW i z * fluid3DBarY i v + fluid3DBarW i v * fluid3DBarY i z) -
        (fluid3DBarV i z * fluid3DBarZ i v + fluid3DBarV i v * fluid3DBarZ i z)) :=
  inner_gradient_sum4_skew fluid3DLx_def z v
    barW_eq_dual barY_eq_dual barV_eq_dual barZ_eq_dual
theorem inner_gradient_fluid3DLy (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DLy z) v =
      ∑ i : Fin 4, ((fluid3DBarU i z * fluid3DBarZ i v + fluid3DBarU i v * fluid3DBarZ i z) -
        (fluid3DBarW i z * fluid3DBarX i v + fluid3DBarW i v * fluid3DBarX i z)) :=
  inner_gradient_sum4_skew fluid3DLy_def z v
    barU_eq_dual barZ_eq_dual barW_eq_dual barX_eq_dual
theorem inner_gradient_fluid3DLz (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DLz z) v =
      ∑ i : Fin 4, ((fluid3DBarV i z * fluid3DBarX i v + fluid3DBarV i v * fluid3DBarX i z) -
        (fluid3DBarU i z * fluid3DBarY i v + fluid3DBarU i v * fluid3DBarY i z)) :=
  inner_gradient_sum4_skew fluid3DLz_def z v
    barV_eq_dual barX_eq_dual barU_eq_dual barY_eq_dual

theorem inner_gradient_fluid3DE (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DE z) v =
      2 * ∑ i : Fin 4, (fluid3DBarU i z * fluid3DBarU i v +
        fluid3DBarV i z * fluid3DBarV i v + fluid3DBarW i z * fluid3DBarW i v) := by
  have hdU (i : Fin 4) := hasFDerivAt_dual _ (barU_eq_dual i) z
  have hdV (i : Fin 4) := hasFDerivAt_dual _ (barV_eq_dual i) z
  have hdW (i : Fin 4) := hasFDerivAt_dual _ (barW_eq_dual i) z
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
    (((hdU i).mul (hdU i)).add ((hdV i).mul (hdV i))).add ((hdW i).mul (hdW i))
  rw [show (∑ i : Fin 4, (fluid3DBarU i * fluid3DBarU i + fluid3DBarV i * fluid3DBarV i +
      fluid3DBarW i * fluid3DBarW i)) = fluid3DE from by
    ext w; simp [Finset.sum_apply, sq]] at hsum
  rw [inner_gradient_eq_of_hasFDerivAt hsum, Finset.mul_sum]
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, ← barU_eq_dual, ← barV_eq_dual,
    ← barW_eq_dual]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem inner_gradient_fluid3DV (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DV z) v = ∑ i : Fin 4, pos3D i v ⬝ᵥ faceAreaVec i z := by
  have hf := hasFDerivAt_dotProduct ((hasFDerivAt_pos3D 3 z).sub (hasFDerivAt_pos3D 0 z))
    (hasFDerivAt_crossProduct ((hasFDerivAt_pos3D 1 z).sub (hasFDerivAt_pos3D 0 z))
      ((hasFDerivAt_pos3D 2 z).sub (hasFDerivAt_pos3D 0 z)))
  rw [show fluid3DV = fun w ↦ (pos3D 3 - pos3D 0) w ⬝ᵥ
      ((pos3D 1 - pos3D 0) w ⨯₃ (pos3D 2 - pos3D 0) w) from funext fluid3DV_eq_det,
    inner_gradient_eq_of_hasFDerivAt hf]
  simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply, dotCLM, crossLeftCLM,
    crossRightCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, pos3DCLM,
    mkVec3CLM, Fin.sum_univ_four, dotProduct, Fin.sum_univ_three, cross_apply, faceAreaVec_apply,
    pos3D_apply, Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

/-- Explicit directional gradient of the volume divergence `D = ∑ v_i · A_i`. -/
theorem inner_gradient_fluid3DD (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DD z) v =
      vel3D 0 z ⬝ᵥ ((pos3D 3 z - pos3D 1 z) ⨯₃ (pos3D 2 v - pos3D 1 v) +
          (pos3D 3 v - pos3D 1 v) ⨯₃ (pos3D 2 z - pos3D 1 z)) +
        vel3D 1 z ⬝ᵥ ((pos3D 2 z - pos3D 0 z) ⨯₃ (pos3D 3 v - pos3D 0 v) +
          (pos3D 2 v - pos3D 0 v) ⨯₃ (pos3D 3 z - pos3D 0 z)) +
        vel3D 2 z ⬝ᵥ ((pos3D 3 z - pos3D 0 z) ⨯₃ (pos3D 1 v - pos3D 0 v) +
          (pos3D 3 v - pos3D 0 v) ⨯₃ (pos3D 1 z - pos3D 0 z)) +
        vel3D 3 z ⬝ᵥ ((pos3D 1 z - pos3D 0 z) ⨯₃ (pos3D 2 v - pos3D 0 v) +
          (pos3D 1 v - pos3D 0 v) ⨯₃ (pos3D 2 z - pos3D 0 z)) +
        ∑ i : Fin 4, vel3D i v ⬝ᵥ faceAreaVec i z := by
  have hsum : HasFDerivAt fluid3DD (∑ i : Fin 4,
      ((dotCLM (vel3D i z)).comp (dFaceAreaVec i z) +
        (dotCLM (faceAreaVec i z)).comp (vel3DCLM i))) z := by
    rw [funext fluid3DD_eq_sum_dot]
    convert HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
      hasFDerivAt_dotProduct (hasFDerivAt_vel3D i z) (hasFDerivAt_faceAreaVec i z) using 1
    ext w; simp [Finset.sum_apply]
  rw [inner_gradient_eq_of_hasFDerivAt hsum]
  simp only [sum_apply, add_apply]
  rw [Finset.sum_add_distrib, Fin.sum_univ_four]
  simp only [ContinuousLinearMap.comp_apply, dFaceAreaVec, edgeCrossCLM, add_apply, sub_apply,
    dotCLM, crossLeftCLM, crossRightCLM, pos3DCLM, vel3DCLM, mkVec3CLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, dotProduct_comm (faceAreaVec _ z)]

private theorem inner_gradient_dot_pair (a b c : Fin 4) {H : EuclideanSpace ℝ (Fin 24) → ℝ}
    (hH : ∀ w, H w = vel3D a w ⬝ᵥ (pos3D b w - pos3D c w) +
      vel3D b w ⬝ᵥ (pos3D c w - pos3D a w) + vel3D c w ⬝ᵥ (pos3D a w - pos3D b w))
    (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient H z) v =
      (vel3D a z ⬝ᵥ (pos3D b v - pos3D c v) + vel3D a v ⬝ᵥ (pos3D b z - pos3D c z)) +
      (vel3D b z ⬝ᵥ (pos3D c v - pos3D a v) + vel3D b v ⬝ᵥ (pos3D c z - pos3D a z)) +
      (vel3D c z ⬝ᵥ (pos3D a v - pos3D b v) + vel3D c v ⬝ᵥ (pos3D a z - pos3D b z)) := by
  have hf := ((hasFDerivAt_dotProduct (hasFDerivAt_vel3D a z)
      ((hasFDerivAt_pos3D b z).sub (hasFDerivAt_pos3D c z))).add
    (hasFDerivAt_dotProduct (hasFDerivAt_vel3D b z)
      ((hasFDerivAt_pos3D c z).sub (hasFDerivAt_pos3D a z)))).add
    (hasFDerivAt_dotProduct (hasFDerivAt_vel3D c z)
      ((hasFDerivAt_pos3D a z).sub (hasFDerivAt_pos3D b z)))
  rw [show H = (fun w ↦ vel3D a w ⬝ᵥ (pos3D b - pos3D c) w) +
      (fun w ↦ vel3D b w ⬝ᵥ (pos3D c - pos3D a) w) +
      (fun w ↦ vel3D c w ⬝ᵥ (pos3D a - pos3D b) w) from funext hH,
    inner_gradient_eq_of_hasFDerivAt hf]
  simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply, dotCLM, pos3DCLM, vel3DCLM,
    mkVec3CLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
  rw [dotProduct_comm (vel3D a v), dotProduct_comm (vel3D b v), dotProduct_comm (vel3D c v)]

theorem inner_gradient_fluid3DC1 (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DC1 z) v =
      (vel3D 1 z ⬝ᵥ (pos3D 2 v - pos3D 3 v) + vel3D 1 v ⬝ᵥ (pos3D 2 z - pos3D 3 z)) +
      (vel3D 2 z ⬝ᵥ (pos3D 3 v - pos3D 1 v) + vel3D 2 v ⬝ᵥ (pos3D 3 z - pos3D 1 z)) +
      (vel3D 3 z ⬝ᵥ (pos3D 1 v - pos3D 2 v) + vel3D 3 v ⬝ᵥ (pos3D 1 z - pos3D 2 z)) :=
  inner_gradient_dot_pair 1 2 3 fluid3DC1_eq_dot z v
theorem inner_gradient_fluid3DC2 (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DC2 z) v =
      (vel3D 0 z ⬝ᵥ (pos3D 3 v - pos3D 2 v) + vel3D 0 v ⬝ᵥ (pos3D 3 z - pos3D 2 z)) +
      (vel3D 2 z ⬝ᵥ (pos3D 0 v - pos3D 3 v) + vel3D 2 v ⬝ᵥ (pos3D 0 z - pos3D 3 z)) +
      (vel3D 3 z ⬝ᵥ (pos3D 2 v - pos3D 0 v) + vel3D 3 v ⬝ᵥ (pos3D 2 z - pos3D 0 z)) := by
  rw [inner_gradient_dot_pair 0 3 2 (fun w ↦ by rw [fluid3DC2_eq_dot]; abel) z v]; abel
theorem inner_gradient_fluid3DC3 (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DC3 z) v =
      (vel3D 0 z ⬝ᵥ (pos3D 1 v - pos3D 3 v) + vel3D 0 v ⬝ᵥ (pos3D 1 z - pos3D 3 z)) +
      (vel3D 1 z ⬝ᵥ (pos3D 3 v - pos3D 0 v) + vel3D 1 v ⬝ᵥ (pos3D 3 z - pos3D 0 z)) +
      (vel3D 3 z ⬝ᵥ (pos3D 0 v - pos3D 1 v) + vel3D 3 v ⬝ᵥ (pos3D 0 z - pos3D 1 z)) :=
  inner_gradient_dot_pair 0 1 3 fluid3DC3_eq_dot z v
theorem inner_gradient_fluid3DC4 (z v : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DC4 z) v =
      (vel3D 0 z ⬝ᵥ (pos3D 2 v - pos3D 1 v) + vel3D 0 v ⬝ᵥ (pos3D 2 z - pos3D 1 z)) +
      (vel3D 1 z ⬝ᵥ (pos3D 0 v - pos3D 2 v) + vel3D 1 v ⬝ᵥ (pos3D 0 z - pos3D 2 z)) +
      (vel3D 2 z ⬝ᵥ (pos3D 1 v - pos3D 0 v) + vel3D 2 v ⬝ᵥ (pos3D 1 z - pos3D 0 z)) := by
  rw [inner_gradient_dot_pair 0 2 1 (fun w ↦ by rw [fluid3DC4_eq_dot]; abel) z v]; abel

/-- Gradient form of the circulation syzygy: `∇C₄ = -(∇C₁ + ∇C₂ + ∇C₃)`. -/
theorem gradient_fluid3DC4_eq_neg_sum (z : EuclideanSpace ℝ (Fin 24)) : gradient fluid3DC4 z =
    -(gradient fluid3DC1 z + gradient fluid3DC2 z + gradient fluid3DC3 z) := by
  apply ext_inner_right ℝ; intro v
  simp only [inner_neg_left, inner_add_left, inner_gradient_fluid3DC1, inner_gradient_fluid3DC2,
    inner_gradient_fluid3DC3, inner_gradient_fluid3DC4, dotProduct_sub]; ring

/-- Gradient form of the COM angular-momentum syzygy `∑ u_{cm} L^{cm}_x = 0`. -/
theorem gradient_fluid3D_lcm_syzygy (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DLcmX z • gradient fluid3DUcm z + fluid3DUcm z • gradient fluid3DLcmX z +
      fluid3DLcmY z • gradient fluid3DVcm z + fluid3DVcm z • gradient fluid3DLcmY z +
      fluid3DLcmZ z • gradient fluid3DWcm z + fluid3DWcm z • gradient fluid3DLcmZ z = 0 := by
  apply ext_inner_right ℝ; intro v
  simp only [inner_zero_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    inner_gradient_fluid3DUcm, inner_gradient_fluid3DVcm, inner_gradient_fluid3DWcm,
    inner_gradient_fluid3DLcmX, inner_gradient_fluid3DLcmY, inner_gradient_fluid3DLcmZ,
    fluid3DLcmX_apply, fluid3DLcmY_apply, fluid3DLcmZ_apply]; ring

end Gradients

section ConservationLaws

private theorem sum_faceAreaVec_coord_zero (z : EuclideanSpace ℝ (Fin 24)) (c : Fin 3) :
    ∑ i : Fin 4, faceAreaVec i z c = 0 := by
  simpa [Finset.sum_apply] using congrFun (sum_faceAreaVec_eq_zero z) c

private theorem fluid3DXcm_field (z : EuclideanSpace ℝ (Fin 24)) : fluid3DXcm (fluid3DField z) =
    fluid3DUcm z := by simp only [fluid3DXcm_apply, fluid3DUcm_apply, p3x_fluid3DField]
private theorem fluid3DYcm_field (z : EuclideanSpace ℝ (Fin 24)) : fluid3DYcm (fluid3DField z) =
    fluid3DVcm z := by simp only [fluid3DYcm_apply, fluid3DVcm_apply, p3y_fluid3DField]
private theorem fluid3DZcm_field (z : EuclideanSpace ℝ (Fin 24)) : fluid3DZcm (fluid3DField z) =
    fluid3DWcm z := by simp only [fluid3DZcm_apply, fluid3DWcm_apply, p3z_fluid3DField]
private theorem fluid3DUcm_field (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DUcm (fluid3DField z) = 0 := by
  have h := sum_faceAreaVec_coord_zero z 0; rw [Fin.sum_univ_four] at h
  simp only [fluid3DUcm_apply, p3u_fluid3DField]; linear_combination (fluid3DLambda z / 4) * h
private theorem fluid3DVcm_field (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DVcm (fluid3DField z) = 0 := by
  have h := sum_faceAreaVec_coord_zero z 1; rw [Fin.sum_univ_four] at h
  simp only [fluid3DVcm_apply, p3v_fluid3DField]; linear_combination (fluid3DLambda z / 4) * h
private theorem fluid3DWcm_field (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DWcm (fluid3DField z) = 0 := by
  have h := sum_faceAreaVec_coord_zero z 2; rw [Fin.sum_univ_four] at h
  simp only [fluid3DWcm_apply, p3w_fluid3DField]; linear_combination (fluid3DLambda z / 4) * h

theorem isConservedAt_fluid3DUcm (z : EuclideanSpace ℝ (Fin 24)) :
    IsConservedAt fluid3DField fluid3DUcm z := by
  rw [isConservedAt_def, inner_gradient_fluid3DUcm, fluid3DUcm_field]
theorem isConservedAlong_fluid3DUcm : IsConservedAlong fluid3DField fluid3DUcm :=
  isConservedAt_fluid3DUcm
theorem isConservedAt_fluid3DVcm (z : EuclideanSpace ℝ (Fin 24)) :
    IsConservedAt fluid3DField fluid3DVcm z := by
  rw [isConservedAt_def, inner_gradient_fluid3DVcm, fluid3DVcm_field]
theorem isConservedAlong_fluid3DVcm : IsConservedAlong fluid3DField fluid3DVcm :=
  isConservedAt_fluid3DVcm
theorem isConservedAt_fluid3DWcm (z : EuclideanSpace ℝ (Fin 24)) :
    IsConservedAt fluid3DField fluid3DWcm z := by
  rw [isConservedAt_def, inner_gradient_fluid3DWcm, fluid3DWcm_field]
theorem isConservedAlong_fluid3DWcm : IsConservedAlong fluid3DField fluid3DWcm :=
  isConservedAt_fluid3DWcm

theorem isConservedAt_fluid3DLcmX (z : EuclideanSpace ℝ (Fin 24)) :
    IsConservedAt fluid3DField fluid3DLcmX z := by
  rw [isConservedAt_def, inner_gradient_fluid3DLcmX, fluid3DWcm_field, fluid3DVcm_field,
    fluid3DYcm_field, fluid3DZcm_field]; ring
theorem isConservedAlong_fluid3DLcmX : IsConservedAlong fluid3DField fluid3DLcmX :=
  isConservedAt_fluid3DLcmX
theorem isConservedAt_fluid3DLcmY (z : EuclideanSpace ℝ (Fin 24)) :
    IsConservedAt fluid3DField fluid3DLcmY z := by
  rw [isConservedAt_def, inner_gradient_fluid3DLcmY, fluid3DUcm_field, fluid3DWcm_field,
    fluid3DXcm_field, fluid3DZcm_field]; ring
theorem isConservedAlong_fluid3DLcmY : IsConservedAlong fluid3DField fluid3DLcmY :=
  isConservedAt_fluid3DLcmY
theorem isConservedAt_fluid3DLcmZ (z : EuclideanSpace ℝ (Fin 24)) :
    IsConservedAt fluid3DField fluid3DLcmZ z := by
  rw [isConservedAt_def, inner_gradient_fluid3DLcmZ, fluid3DVcm_field, fluid3DUcm_field,
    fluid3DXcm_field, fluid3DYcm_field]; ring
theorem isConservedAlong_fluid3DLcmZ : IsConservedAlong fluid3DField fluid3DLcmZ :=
  isConservedAt_fluid3DLcmZ

private theorem barX_field (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DBarX i (fluid3DField z) = fluid3DBarU i z := by
  simp only [fluid3DBarX_apply, fluid3DBarU_apply, p3x_fluid3DField, fluid3DXcm_field]
private theorem barY_field (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DBarY i (fluid3DField z) = fluid3DBarV i z := by
  simp only [fluid3DBarY_apply, fluid3DBarV_apply, p3y_fluid3DField, fluid3DYcm_field]
private theorem barZ_field (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DBarZ i (fluid3DField z) = fluid3DBarW i z := by
  simp only [fluid3DBarZ_apply, fluid3DBarW_apply, p3z_fluid3DField, fluid3DZcm_field]
private theorem barU_field (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DBarU i (fluid3DField z) = fluid3DLambda z * faceAreaVec i z 0 := by
  rw [fluid3DBarU_apply, fluid3DUcm_field, sub_zero, p3u_fluid3DField]
private theorem barV_field (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DBarV i (fluid3DField z) = fluid3DLambda z * faceAreaVec i z 1 := by
  rw [fluid3DBarV_apply, fluid3DVcm_field, sub_zero, p3v_fluid3DField]
private theorem barW_field (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DBarW i (fluid3DField z) = fluid3DLambda z * faceAreaVec i z 2 := by
  rw [fluid3DBarW_apply, fluid3DWcm_field, sub_zero, p3w_fluid3DField]

private theorem pos_cross_coord (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    (pos3D i z ⨯₃ faceAreaVec i z) 0 = p3y i z * faceAreaVec i z 2 - p3z i z * faceAreaVec i z 1 ∧
    (pos3D i z ⨯₃ faceAreaVec i z) 1 = p3z i z * faceAreaVec i z 0 - p3x i z * faceAreaVec i z 2 ∧
    (pos3D i z ⨯₃ faceAreaVec i z) 2 = p3x i z * faceAreaVec i z 1 - p3y i z * faceAreaVec i z 0 :=
  by refine ⟨?_, ?_, ?_⟩ <;> simp only [cross_apply, pos3D_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]

private theorem isConservedAt_comAngMom {H : EuclideanSpace ℝ (Fin 24) → ℝ}
    {r₁ r₂ v₁ v₂ p₁ p₂ : Fin 4 → EuclideanSpace ℝ (Fin 24) → ℝ}
    {cm₁ cm₂ : EuclideanSpace ℝ (Fin 24) → ℝ} {c₁ c₂ : Fin 3} (k : Fin 3)
    (z : EuclideanSpace ℝ (Fin 24))
    (hgrad : inner ℝ (gradient H z) (fluid3DField z) =
      ∑ i : Fin 4, ((v₁ i z * r₂ i (fluid3DField z) + v₁ i (fluid3DField z) * r₂ i z) -
        (v₂ i z * r₁ i (fluid3DField z) + v₂ i (fluid3DField z) * r₁ i z)))
    (hr₁ : ∀ i, r₁ i (fluid3DField z) = v₁ i z) (hr₂ : ∀ i, r₂ i (fluid3DField z) = v₂ i z)
    (hv₁ : ∀ i, v₁ i (fluid3DField z) = fluid3DLambda z * faceAreaVec i z c₁)
    (hv₂ : ∀ i, v₂ i (fluid3DField z) = fluid3DLambda z * faceAreaVec i z c₂)
    (hb₁ : ∀ i, r₁ i z = p₁ i z - cm₁ z) (hb₂ : ∀ i, r₂ i z = p₂ i z - cm₂ z)
    (hcross : ∀ i, (pos3D i z ⨯₃ faceAreaVec i z) k =
      p₂ i z * faceAreaVec i z c₁ - p₁ i z * faceAreaVec i z c₂) :
    IsConservedAt fluid3DField H z := by
  have hz := congrFun (sum_pos_cross_faceAreaVec_eq_zero z) k
  simp only [Finset.sum_apply, Pi.zero_apply, hcross] at hz
  have ht : ∑ i : Fin 4, (r₂ i z * faceAreaVec i z c₁ - r₁ i z * faceAreaVec i z c₂) = 0 := by
    simp_rw [hb₁, hb₂, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_faceAreaVec_coord_zero, mul_zero, sub_zero, ← Finset.sum_sub_distrib, hz]
  rw [isConservedAt_def, hgrad]
  simp_rw [show ∀ i, (v₁ i z * r₂ i (fluid3DField z) + v₁ i (fluid3DField z) * r₂ i z) -
      (v₂ i z * r₁ i (fluid3DField z) + v₂ i (fluid3DField z) * r₁ i z) =
      fluid3DLambda z * (r₂ i z * faceAreaVec i z c₁ - r₁ i z * faceAreaVec i z c₂)
    from fun i ↦ by rw [hr₁, hr₂, hv₁, hv₂]; ring, ← Finset.mul_sum, ht, mul_zero]

theorem isConservedAt_fluid3DLx (z : EuclideanSpace ℝ (Fin 24)) :
    IsConservedAt fluid3DField fluid3DLx z :=
  isConservedAt_comAngMom 0 z (inner_gradient_fluid3DLx z _) (barZ_field · z) (barY_field · z)
    (barW_field · z) (barV_field · z) (fluid3DBarZ_apply · z) (fluid3DBarY_apply · z)
    fun i ↦ (pos_cross_coord i z).1
theorem isConservedAlong_fluid3DLx : IsConservedAlong fluid3DField fluid3DLx :=
  isConservedAt_fluid3DLx
theorem isConservedAt_fluid3DLy (z : EuclideanSpace ℝ (Fin 24)) :
    IsConservedAt fluid3DField fluid3DLy z :=
  isConservedAt_comAngMom 1 z (inner_gradient_fluid3DLy z _) (barX_field · z) (barZ_field · z)
    (barU_field · z) (barW_field · z) (fluid3DBarX_apply · z) (fluid3DBarZ_apply · z)
    fun i ↦ (pos_cross_coord i z).2.1
theorem isConservedAlong_fluid3DLy : IsConservedAlong fluid3DField fluid3DLy :=
  isConservedAt_fluid3DLy
theorem isConservedAt_fluid3DLz (z : EuclideanSpace ℝ (Fin 24)) :
    IsConservedAt fluid3DField fluid3DLz z :=
  isConservedAt_comAngMom 2 z (inner_gradient_fluid3DLz z _) (barY_field · z) (barX_field · z)
    (barV_field · z) (barU_field · z) (fluid3DBarY_apply · z) (fluid3DBarX_apply · z)
    fun i ↦ (pos_cross_coord i z).2.2
theorem isConservedAlong_fluid3DLz : IsConservedAlong fluid3DField fluid3DLz :=
  isConservedAt_fluid3DLz

/-- Exact energy drift along `fluid3DField`: `⟪∇E(z), f(z)⟫ = 2 λ(z) D(z)`. -/
theorem inner_gradient_fluid3DE_field (z : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DE z) (fluid3DField z) = 2 * fluid3DLambda z * fluid3DD z := by
  rw [inner_gradient_fluid3DE, fluid3DD_apply, mul_assoc]; congr 1
  have hsplit : ∑ i : Fin 4, (fluid3DBarU i z * fluid3DBarU i (fluid3DField z) +
        fluid3DBarV i z * fluid3DBarV i (fluid3DField z) +
        fluid3DBarW i z * fluid3DBarW i (fluid3DField z)) =
      ∑ i : Fin 4, fluid3DLambda z * (p3u i z * faceAreaVec i z 0 + p3v i z * faceAreaVec i z 1 +
        p3w i z * faceAreaVec i z 2) -
      (fluid3DLambda z * fluid3DUcm z * ∑ i : Fin 4, faceAreaVec i z 0 +
       fluid3DLambda z * fluid3DVcm z * ∑ i : Fin 4, faceAreaVec i z 1 +
       fluid3DLambda z * fluid3DWcm z * ∑ i : Fin 4, faceAreaVec i z 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [barU_field, barV_field, barW_field, fluid3DBarU_apply, fluid3DBarV_apply,
        fluid3DBarW_apply]; ring
  rw [hsplit, sum_faceAreaVec_coord_zero z 0, sum_faceAreaVec_coord_zero z 1,
    sum_faceAreaVec_coord_zero z 2, ← Finset.mul_sum]; ring

theorem isConservedAt_fluid3DE {z : EuclideanSpace ℝ (Fin 24)} (hD : fluid3DD z = 0) :
    IsConservedAt fluid3DField fluid3DE z := by
  rw [isConservedAt_def, inner_gradient_fluid3DE_field, hD, mul_zero]

/-- Time derivative of the signed volume along `fluid3DField`: `⟪∇V(z), f(z)⟫ = D(z)`. -/
theorem inner_gradient_fluid3DV_field (z : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DV z) (fluid3DField z) = fluid3DD z := by
  rw [inner_gradient_fluid3DV, fluid3DD_eq_sum_dot]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pos3D_fluid3DField]

theorem isConservedAt_fluid3DV {z : EuclideanSpace ℝ (Fin 24)} (hD : fluid3DD z = 0) :
    IsConservedAt fluid3DField fluid3DV z := by
  rw [isConservedAt_def, inner_gradient_fluid3DV_field, hD]

/-- Time derivative of the divergence along `fluid3DField`: `⟪∇D(z), f(z)⟫ = 2 K + λ J`. -/
theorem inner_gradient_fluid3DD_field (z : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (gradient fluid3DD z) (fluid3DField z) =
      2 * fluid3DK z + fluid3DLambda z * fluid3DJ z := by
  rw [inner_gradient_fluid3DD]; simp_rw [pos3D_fluid3DField]
  have h1 : vel3D 0 z ⬝ᵥ ((pos3D 3 z - pos3D 1 z) ⨯₃ (vel3D 2 z - vel3D 1 z) +
          (vel3D 3 z - vel3D 1 z) ⨯₃ (pos3D 2 z - pos3D 1 z)) +
        vel3D 1 z ⬝ᵥ ((pos3D 2 z - pos3D 0 z) ⨯₃ (vel3D 3 z - vel3D 0 z) +
          (vel3D 2 z - vel3D 0 z) ⨯₃ (pos3D 3 z - pos3D 0 z)) +
        vel3D 2 z ⬝ᵥ ((pos3D 3 z - pos3D 0 z) ⨯₃ (vel3D 1 z - vel3D 0 z) +
          (vel3D 3 z - vel3D 0 z) ⨯₃ (pos3D 1 z - pos3D 0 z)) +
        vel3D 3 z ⬝ᵥ ((pos3D 1 z - pos3D 0 z) ⨯₃ (vel3D 2 z - vel3D 0 z) +
          (vel3D 1 z - vel3D 0 z) ⨯₃ (pos3D 2 z - pos3D 0 z)) = 2 * fluid3DK z := by
    simp only [fluid3DK_apply, Fin.sum_univ_four, velCrossVec_apply, vel3D_apply, pos3D_apply,
      dotProduct, Fin.sum_univ_three, cross_apply, Pi.add_apply, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [h1, fluid3DJ_apply, Finset.mul_sum]; refine congrArg (2 * fluid3DK z + ·) ?_
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [vel3D_fluid3DField, smul_dotProduct, dotProduct, Fin.sum_univ_three]; ring

/-- On `{q ≠ 0}`, the Lagrange multiplier `λ = -2p/q` enforces `dD/dt = 0`. -/
theorem inner_gradient_fluid3DD_field_eq_zero {z : EuclideanSpace ℝ (Fin 24)}
    (hq : fluid3DQ z ≠ 0) : IsConservedAt fluid3DField fluid3DD z := by
  rw [isConservedAt_def, inner_gradient_fluid3DD_field, fluid3DLambda_apply,
    fluid3DP_eq_K, ← fluid3DQ_eq_J]; field_simp; ring
theorem isConservedAt_fluid3DD {z : EuclideanSpace ℝ (Fin 24)} (hq : fluid3DQ z ≠ 0) :
    IsConservedAt fluid3DField fluid3DD z :=
  inner_gradient_fluid3DD_field_eq_zero hq

private theorem cross_dot_left (a b : Fin 3 → ℝ) : (a ⨯₃ b) ⬝ᵥ a = 0 := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
private theorem cross_dot_right (a b : Fin 3 → ℝ) : (a ⨯₃ b) ⬝ᵥ b = 0 := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
private theorem cross_dot_sub (a b : Fin 3 → ℝ) : (a ⨯₃ b) ⬝ᵥ (a - b) = 0 := by
  rw [dotProduct_sub, cross_dot_left, cross_dot_right, sub_zero]
private theorem cross_dot_diff (a b c : Fin 3 → ℝ) :
    ((a - c) ⨯₃ (b - c)) ⬝ᵥ (a - b) = 0 := by
  rw [show a - b = (a - c) - (b - c) by abel]; exact cross_dot_sub _ _
private theorem cross_dot_rev (a b c : Fin 3 → ℝ) :
    ((a - c) ⨯₃ (b - c)) ⬝ᵥ (c - a) = 0 := by
  rw [show c - a = -(a - c) by abel, dotProduct_neg, cross_dot_left, neg_zero]
private theorem vel_cycle_dot_zero (u v w : Fin 3 → ℝ) :
    u ⬝ᵥ (v - w) + v ⬝ᵥ (w - u) + w ⬝ᵥ (u - v) = 0 := by
  simp only [dotProduct_sub, dotProduct_comm v u, dotProduct_comm w u, dotProduct_comm w v]; ring

private theorem isConservedAt_circulation_of (a b c : Fin 4)
    {H : EuclideanSpace ℝ (Fin 24) → ℝ} (z : EuclideanSpace ℝ (Fin 24))
    (hgrad : inner ℝ (gradient H z) (fluid3DField z) =
      (vel3D a z ⬝ᵥ (pos3D b (fluid3DField z) - pos3D c (fluid3DField z)) +
        vel3D a (fluid3DField z) ⬝ᵥ (pos3D b z - pos3D c z)) +
      (vel3D b z ⬝ᵥ (pos3D c (fluid3DField z) - pos3D a (fluid3DField z)) +
        vel3D b (fluid3DField z) ⬝ᵥ (pos3D c z - pos3D a z)) +
      (vel3D c z ⬝ᵥ (pos3D a (fluid3DField z) - pos3D b (fluid3DField z)) +
        vel3D c (fluid3DField z) ⬝ᵥ (pos3D a z - pos3D b z)))
    (ha : faceAreaVec a z ⬝ᵥ (pos3D b z - pos3D c z) = 0)
    (hb : faceAreaVec b z ⬝ᵥ (pos3D c z - pos3D a z) = 0)
    (hc : faceAreaVec c z ⬝ᵥ (pos3D a z - pos3D b z) = 0) : IsConservedAt fluid3DField H z := by
  rw [isConservedAt_def, hgrad]
  simp only [pos3D_fluid3DField, vel3D_fluid3DField, smul_dotProduct, smul_eq_mul,
    ha, hb, hc, mul_zero, add_zero]
  exact vel_cycle_dot_zero (vel3D a z) (vel3D b z) (vel3D c z)

theorem isConservedAt_fluid3DC1 (z : EuclideanSpace ℝ (Fin 24)) :
    IsConservedAt fluid3DField fluid3DC1 z :=
  isConservedAt_circulation_of 1 2 3 z (inner_gradient_fluid3DC1 z _)
    (by rw [faceAreaVec_one_eq_cross, cross_dot_diff])
    (by rw [faceAreaVec_two_eq_cross, cross_dot_diff])
    (by rw [faceAreaVec_three_eq_cross, cross_dot_diff])
theorem isConservedAlong_fluid3DC1 : IsConservedAlong fluid3DField fluid3DC1 :=
  isConservedAt_fluid3DC1
theorem isConservedAt_fluid3DC2 (z : EuclideanSpace ℝ (Fin 24)) :
    IsConservedAt fluid3DField fluid3DC2 z :=
  isConservedAt_circulation_of 0 3 2 z (by rw [inner_gradient_fluid3DC2]; abel)
    (by rw [faceAreaVec_zero_eq_cross, cross_dot_diff])
    (by rw [faceAreaVec_three_eq_cross, cross_dot_right])
    (by rw [faceAreaVec_two_eq_cross, cross_dot_rev])
theorem isConservedAlong_fluid3DC2 : IsConservedAlong fluid3DField fluid3DC2 :=
  isConservedAt_fluid3DC2
theorem isConservedAt_fluid3DC3 (z : EuclideanSpace ℝ (Fin 24)) :
    IsConservedAt fluid3DField fluid3DC3 z :=
  isConservedAt_circulation_of 0 1 3 z (inner_gradient_fluid3DC3 z _)
    (by rw [faceAreaVec_zero_eq_cross, cross_dot_rev])
    (by rw [faceAreaVec_one_eq_cross, cross_dot_right])
    (by rw [faceAreaVec_three_eq_cross, cross_dot_rev])
theorem isConservedAlong_fluid3DC3 : IsConservedAlong fluid3DField fluid3DC3 :=
  isConservedAt_fluid3DC3
theorem isConservedAt_fluid3DC4 (z : EuclideanSpace ℝ (Fin 24)) :
    IsConservedAt fluid3DField fluid3DC4 z := by
  rw [isConservedAt_def, gradient_fluid3DC4_eq_neg_sum, inner_neg_left, inner_add_left,
    inner_add_left, (isConservedAt_def fluid3DField fluid3DC1 z).mp (isConservedAt_fluid3DC1 z),
    (isConservedAt_def fluid3DField fluid3DC2 z).mp (isConservedAt_fluid3DC2 z),
    (isConservedAt_def fluid3DField fluid3DC3 z).mp (isConservedAt_fluid3DC3 z)]; ring
theorem isConservedAlong_fluid3DC4 : IsConservedAlong fluid3DField fluid3DC4 :=
  isConservedAt_fluid3DC4

end ConservationLaws

end Papers.arxiv_2305_19525
