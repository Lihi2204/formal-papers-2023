module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuaifeng Li, Yasuhiro Miyazawa, Koshiro Yamaguchi, Panayotis G. Kevrekidis, and Jinkyu Yang,
"Geometry-informed dynamic mode decomposition in origami dynamics", arXiv:2303.04323 (v1),
https://arxiv.org/abs/2303.04323v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2303_04323.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Kresling Origami Truss Mechanics and Stiffness Linearization

This module formalizes the nonlinear elastic truss mechanics, exact variational potential-gradient
restoring forces and torques, coupled separator equations of motion, total mechanical energy
conservation, equilibrium Hessian stiffness matrix, chiral mirror duality, small-amplitude
linearization, and numerical verification for Kresling origami chains from Appendix A of
Li, Miyazawa, Yamaguchi, Kevrekidis, and Yang (`arXiv:2303.04323v1`).

## Main declarations

* `Papers.arxiv_2303_04323.TrussCellParams`,
  `Papers.arxiv_2303_04323.TrussCellParams.Admissible`,
  `Papers.arxiv_2303_04323.TrussCellParams.StrictStiff`,
  `Papers.arxiv_2303_04323.TrussCellParams.mirror`:
  cell parameters `(design, m, j, k_a, k_b, k_\Psi)`, admissibility predicates, and mirror map.
* `Papers.arxiv_2303_04323.TrussCellParams.potentialEnergy`,
  `Papers.arxiv_2303_04323.TrussCellParams.restoringForce`,
  `Papers.arxiv_2303_04323.TrussCellParams.restoringTorque`,
  `Papers.arxiv_2303_04323.TrussCellParams.restoringForceLiteral`,
  `Papers.arxiv_2303_04323.TrussCellParams.restoringTorqueLiteral`,
  `Papers.arxiv_2303_04323.TrussCellParams.potentialEnergy_zero`,
  `Papers.arxiv_2303_04323.TrussCellParams.potentialEnergy_nonneg`,
  `Papers.arxiv_2303_04323.TrussCellParams.potentialEnergy_mirror`,
  `Papers.arxiv_2303_04323.TrussCellParams.restoringForce_mirror`,
  `Papers.arxiv_2303_04323.TrussCellParams.restoringTorque_mirror`,
  `Papers.arxiv_2303_04323.TrussCellParams.hasDerivAt_potentialEnergy_comp`,
  `Papers.arxiv_2303_04323.TrussCellParams.hasDerivAt_potentialEnergy_u`,
  `Papers.arxiv_2303_04323.TrussCellParams.hasDerivAt_potentialEnergy_phi`: elastic potential,
  exact
  `HasDerivAt` gradient `(F, T) = \nabla U`, mirror duality, and literal Eqs. (14)–(15).
* `Papers.arxiv_2303_04323.IsTrussChainMotion`, `Papers.arxiv_2303_04323.totalMechanicalEnergy`,
  `Papers.arxiv_2303_04323.hasDerivAt_totalMechanicalEnergy_eq_zero`,
  `Papers.arxiv_2303_04323.totalMechanicalEnergy_eq_const`: nonlinear Eqs. (12)–(13) and energy
  invariance.
* `Papers.arxiv_2303_04323.KreslingDesign.gradA₀`,
  `Papers.arxiv_2303_04323.KreslingDesign.gradB₀`,
  `Papers.arxiv_2303_04323.KreslingDesign.gradPsi₀`,
  `Papers.arxiv_2303_04323.TrussCellParams.stiffnessCoeff11`,
  `Papers.arxiv_2303_04323.TrussCellParams.stiffnessCoeff12`,
  `Papers.arxiv_2303_04323.TrussCellParams.stiffnessCoeff22`,
  `Papers.arxiv_2303_04323.TrussCellParams.stiffnessMatrix`,
  `Papers.arxiv_2303_04323.TrussCellParams.stiffnessMatrix_isHermitian`,
  `Papers.arxiv_2303_04323.TrussCellParams.stiffnessMatrix_posSemidef`,
  `Papers.arxiv_2303_04323.TrussCellParams.stiffnessMatrix_posDef`,
  `Papers.arxiv_2303_04323.TrussCellParams.hasDerivAt_restoringForce_u_zero`,
  `Papers.arxiv_2303_04323.TrussCellParams.hasDerivAt_restoringForce_phi_zero`,
  `Papers.arxiv_2303_04323.TrussCellParams.hasDerivAt_restoringTorque_u_zero`,
  `Papers.arxiv_2303_04323.TrussCellParams.hasDerivAt_restoringTorque_phi_zero`,
  `Papers.arxiv_2303_04323.TrussCellParams.stiffnessCoeff11_mirror`,
  `Papers.arxiv_2303_04323.TrussCellParams.stiffnessCoeff12_mirror`,
  `Papers.arxiv_2303_04323.TrussCellParams.stiffnessCoeff22_mirror`,
  `Papers.arxiv_2303_04323.TrussCellParams.linearForce`,
  `Papers.arxiv_2303_04323.TrussCellParams.linearTorque`,
  `Papers.arxiv_2303_04323.linearizedCellPairEOM_iff`: equilibrium stiffness matrix, positive
  definiteness, Jacobian at `0`, mirror duality, and linearized Eqs. (16)–(19).
* `Papers.arxiv_2303_04323.paperTrussCell`, `Papers.arxiv_2303_04323.admissible_paperTrussCell`,
  `Papers.arxiv_2303_04323.strictStiff_paperTrussCell`,
  `Papers.arxiv_2303_04323.stiffnessMatrix_posDef_paperTrussCell`,
  `Papers.arxiv_2303_04323.stiffnessCoeff11_paperTrussCell_mem`,
  `Papers.arxiv_2303_04323.stiffnessCoeff12_paperTrussCell_mem`,
  `Papers.arxiv_2303_04323.stiffnessCoeff22_paperTrussCell_mem`,
  `Papers.arxiv_2303_04323.restoringForceLiteral_ne_deriv_potentialEnergy`,
  `Papers.arxiv_2303_04323.restoringTorqueLiteral_ne_deriv_potentialEnergy`,
  `Papers.arxiv_2303_04323.deriv_restoringForceLiteral_u_zero_lt`: Table I–II instance, line 359
  stiffness bounds (`26850`, `-819.8`, `26.07`), and literal Eqs. (14)–(15) disproof.

## Source correspondence

* `arXiv:2303.04323v1`, Appendix A, Tables I–II, Eqs. (12)–(19), and line
  359 linearized stiffness coefficients.

## Formalization Notes

In `arXiv:2303.04323v1`, Appendix A, Eqs. (14)–(15), the `k_\Psi` term in `F_n` and `T_n` carries
an extraneous `h₀` factor. Without `h₀`, `(F, T) = \nabla U` and the equilibrium Jacobian matches
`26850`, `-819.8`, `26.07`; literal Eqs. (14)–(15) disagree with `\nabla U` and give
`\partial F_{\mathrm{lit}}/\partial(\delta u)|_0 < 26835`.
-/

public section

namespace Papers.arxiv_2303_04323

/-! ### Private Calculus and Numerical Interval Helpers -/

private lemma creaseBranch_hasDerivAt (h₀ R γ : ℝ) {u φ : ℝ → ℝ} {u' φ' t : ℝ}
    (hu : HasDerivAt u u' t) (hφ : HasDerivAt φ φ' t)
    (hpos : 0 < Real.sqrt ((h₀ - u t) ^ 2 + 4 * R ^ 2 * Real.sin (φ t / 2 + γ) ^ 2)) :
    HasDerivAt (fun s ↦ Real.sqrt ((h₀ - u s) ^ 2 + 4 * R ^ 2 * Real.sin (φ s / 2 + γ) ^ 2))
      (((u t - h₀) * u' + R ^ 2 * Real.sin (φ t + 2 * γ) * φ') /
        Real.sqrt ((h₀ - u t) ^ 2 + 4 * R ^ 2 * Real.sin (φ t / 2 + γ) ^ 2)) t := by
  have hne : (h₀ - u t) ^ 2 + 4 * R ^ 2 * Real.sin (φ t / 2 + γ) ^ 2 ≠ 0 :=
    (Real.sqrt_pos.mp hpos).ne'
  have hh : HasDerivAt (fun s ↦ (h₀ - u s) ^ 2) (2 * (h₀ - u t) * (-u')) t := by
    simpa using ((hasDerivAt_const t h₀).fun_sub hu).fun_pow 2
  have hsin : HasDerivAt (fun s ↦ 4 * R ^ 2 * Real.sin (φ s / 2 + γ) ^ 2)
      (4 * R ^ 2 * (2 * Real.sin (φ t / 2 + γ) * (Real.cos (φ t / 2 + γ) * (φ' / 2)))) t := by
    simpa using ((((hφ.div_const 2).add_const γ).sin).fun_pow 2).const_mul (4 * R ^ 2)
  refine ((hh.fun_add hsin).sqrt hne).congr_deriv ?_
  have h2 : 2 * Real.sin (φ t / 2 + γ) * Real.cos (φ t / 2 + γ) = Real.sin (φ t + 2 * γ) := by
    rw [show φ t + 2 * γ = 2 * (φ t / 2 + γ) by ring, Real.sin_two_mul]
  have hnum : 2 * (h₀ - u t) * (-u') + 4 * R ^ 2 *
      (2 * Real.sin (φ t / 2 + γ) * (Real.cos (φ t / 2 + γ) * (φ' / 2))) =
      2 * ((u t - h₀) * u' + R ^ 2 * Real.sin (φ t + 2 * γ) * φ') := by rw [← h2]; ring
  rw [hnum]; have hL := hpos.ne'; field_simp [hL]

private lemma creaseBranch_sign_hasDerivAt (d : KreslingDesign) (s : ℝ) {u φ : ℝ → ℝ} {u' φ' t : ℝ}
    (hu : HasDerivAt u u' t) (hφ : HasDerivAt φ φ' t)
    (hp : 0 < Real.sqrt ((d.initialHeight - u t) ^ 2 + 4 * d.radius ^ 2 *
      Real.sin (φ t / 2 + d.initialTwist / 2 + s * (Real.pi / (2 * d.numVertices))) ^ 2)) :
    HasDerivAt (fun x ↦ Real.sqrt ((d.initialHeight - u x) ^ 2 + 4 * d.radius ^ 2 *
        Real.sin (φ x / 2 + d.initialTwist / 2 +
          s * (Real.pi / (2 * d.numVertices))) ^ 2))
      (((u t - d.initialHeight) * u' + d.radius ^ 2 *
        Real.sin (φ t + d.initialTwist + s * (Real.pi / d.numVertices)) * φ') /
        Real.sqrt ((d.initialHeight - u t) ^ 2 + 4 * d.radius ^ 2 *
          Real.sin (φ t / 2 + d.initialTwist / 2 +
            s * (Real.pi / (2 * d.numVertices))) ^ 2)) t := by
  have harg : ∀ x, φ x / 2 + d.initialTwist / 2 + s * (Real.pi / (2 * d.numVertices)) =
      φ x / 2 + (d.initialTwist / 2 + s * (Real.pi / (2 * d.numVertices))) := fun _ ↦ by ring
  simp_rw [harg]
  refine (creaseBranch_hasDerivAt d.initialHeight d.radius
    (d.initialTwist / 2 + s * (Real.pi / (2 * d.numVertices))) hu hφ
    (by simpa [harg] using hp)).congr_deriv ?_
  rw [show φ t + 2 * (d.initialTwist / 2 + s * (Real.pi / (2 * d.numVertices))) =
    φ t + d.initialTwist + s * (Real.pi / d.numVertices) by ring]

private lemma creaseLengthA_hasDerivAt (d : KreslingDesign) {u φ : ℝ → ℝ} {u' φ' t : ℝ}
    (hu : HasDerivAt u u' t) (hφ : HasDerivAt φ φ' t) (ha : 0 < d.creaseLengthA (u t) (φ t)) :
    HasDerivAt (fun s ↦ d.creaseLengthA (u s) (φ s))
      (((u t - d.initialHeight) * u' +
          d.radius ^ 2 * Real.sin (φ t + d.initialTwist - Real.pi / d.numVertices) * φ') /
        d.creaseLengthA (u t) (φ t)) t := by
  have h := creaseBranch_sign_hasDerivAt d (-1) hu hφ (by
    simpa [KreslingDesign.creaseLengthA_def, sub_eq_add_neg, neg_one_mul] using ha)
  simpa [KreslingDesign.creaseLengthA_def, sub_eq_add_neg, neg_one_mul] using h

private lemma creaseLengthB_hasDerivAt (d : KreslingDesign) {u φ : ℝ → ℝ} {u' φ' t : ℝ}
    (hu : HasDerivAt u u' t) (hφ : HasDerivAt φ φ' t) (hb : 0 < d.creaseLengthB (u t) (φ t)) :
    HasDerivAt (fun s ↦ d.creaseLengthB (u s) (φ s))
      (((u t - d.initialHeight) * u' +
          d.radius ^ 2 * Real.sin (φ t + d.initialTwist + Real.pi / d.numVertices) * φ') /
        d.creaseLengthB (u t) (φ t)) t := by
  have h := creaseBranch_sign_hasDerivAt d 1 hu hφ (by
    simpa [KreslingDesign.creaseLengthB_def, one_mul] using hb)
  simpa [KreslingDesign.creaseLengthB_def, one_mul] using h

private lemma foldingAngle_hasDerivAt (d : KreslingDesign) {u φ : ℝ → ℝ} {u' φ' t : ℝ}
    (hu : HasDerivAt u u' t) (hφ : HasDerivAt φ φ' t) (hp : d.inwardProjection (φ t) ≠ 0) :
    HasDerivAt (fun s ↦ d.foldingAngle (u s) (φ s))
      (-(d.inwardProjection (φ t) * u' +
          d.radius * Real.sin (φ t + d.initialTwist) * d.height (u t) * φ') /
        (d.inwardProjection (φ t) ^ 2 + d.height (u t) ^ 2)) t := by
  have hh : HasDerivAt (fun s ↦ d.height (u s)) (-u') t := by
    simp_rw [KreslingDesign.height_def]
    simpa using (hasDerivAt_const t d.initialHeight).fun_sub hu
  have hP : HasDerivAt (fun s ↦ d.inwardProjection (φ s))
      (d.radius * Real.sin (φ t + d.initialTwist) * φ') t := by
    simp_rw [KreslingDesign.inwardProjection_def]
    refine (((hasDerivAt_const t (Real.cos (Real.pi / d.numVertices))).fun_sub
      ((hφ.add_const d.initialTwist).cos)).const_mul d.radius).congr_deriv (by ring)
  simp_rw [KreslingDesign.foldingAngle_def]
  refine (hh.fun_div hP hp).arctan.congr_deriv ?_
  have hden : d.inwardProjection (φ t) ^ 2 + d.height (u t) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)).ne'
  field_simp [hp, hden]; ring

private lemma sq_sub_const_hasDerivAt {L : ℝ → ℝ} {L' t : ℝ} (c L₀ : ℝ) (hL : HasDerivAt L L' t) :
    HasDerivAt (fun s ↦ c * (L s - L₀) ^ 2) (2 * c * (L t - L₀) * L') t := by
  refine (((hL.sub_const L₀).pow 2).const_mul c).congr_deriv ?_; rw [pow_one]; ring

private lemma equilibrium_threeTerm_hasDerivAt {a b P : ℝ → ℝ} {a' b' P' : ℝ}
    (ha : HasDerivAt a a' 0) (ha0 : a 0 ≠ 0) (hb : HasDerivAt b b' 0) (hb0 : b 0 ≠ 0)
    (hP : HasDerivAt P P' 0) (fA fB fP den : ℝ → ℝ)
    (hfA : DifferentiableAt ℝ fA 0) (hfB : DifferentiableAt ℝ fB 0)
    (hfP : DifferentiableAt ℝ fP 0) (hd : DifferentiableAt ℝ den 0) (hd0 : den 0 ≠ 0) :
    HasDerivAt
      (fun t ↦ fA t * (1 - a 0 / a t) + fB t * (1 - b 0 / b t) + fP t * (P 0 - P t) / den t)
      (fA 0 * (a' / a 0) + fB 0 * (b' / b 0) - fP 0 * P' / den 0) 0 := by
  have hrA : HasDerivAt (fun t ↦ 1 - a 0 / a t) (a' / a 0) 0 := by
    refine ((hasDerivAt_const 0 (1 : ℝ)).fun_sub
      ((hasDerivAt_const 0 (a 0)).fun_div ha ha0)).congr_deriv ?_
    field_simp [ha0]; ring
  have hrB : HasDerivAt (fun t ↦ 1 - b 0 / b t) (b' / b 0) 0 := by
    refine ((hasDerivAt_const 0 (1 : ℝ)).fun_sub
      ((hasDerivAt_const 0 (b 0)).fun_div hb hb0)).congr_deriv ?_
    field_simp [hb0]; ring
  have htA : HasDerivAt (fun t ↦ fA t * (1 - a 0 / a t)) (fA 0 * (a' / a 0)) 0 := by
    simpa [div_self ha0] using hfA.hasDerivAt.fun_mul hrA
  have htB : HasDerivAt (fun t ↦ fB t * (1 - b 0 / b t)) (fB 0 * (b' / b 0)) 0 := by
    simpa [div_self hb0] using hfB.hasDerivAt.fun_mul hrB
  have htP_num : HasDerivAt (fun t ↦ fP t * (P 0 - P t)) (fP 0 * (-P')) 0 := by
    simpa using hfP.hasDerivAt.fun_mul ((hasDerivAt_const 0 (P 0)).fun_sub hP)
  have htP : HasDerivAt (fun t ↦ fP t * (P 0 - P t) / den t) (-(fP 0 * P' / den 0)) 0 := by
    refine (htP_num.fun_div hd.hasDerivAt hd0).congr_deriv ?_
    simp only [sub_self, mul_zero]; field_simp [hd0]; ring
  refine ((htA.fun_add htB).fun_add htP).congr_deriv ?_; ring

private lemma denom_eq_inward_sq_add_height_sq (d : KreslingDesign) (δu δφ : ℝ) :
    d.radius ^ 2 * (Real.cos (Real.pi / d.numVertices) - Real.cos (δφ + d.initialTwist)) ^ 2 +
        (d.initialHeight - δu) ^ 2 = d.inwardProjection δφ ^ 2 + d.height δu ^ 2 := by
  rw [KreslingDesign.inwardProjection_def, KreslingDesign.height_def, mul_pow]

private lemma mul_nonneg_mem_Ioo {x y a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo c d) : x * y ∈ Set.Ioo (a * c) (b * d) :=
  ⟨mul_lt_mul'' hx.1 hy.1 ha hc,
    mul_lt_mul'' hx.2 hy.2 (lt_of_le_of_lt ha hx.1).le (lt_of_le_of_lt hc hy.1).le⟩

private lemma div_pos_mem_Ioo {x y a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo c d) : x / y ∈ Set.Ioo (a / d) (b / c) := by
  have hy0 := lt_trans hc hy.1; have hd0 := lt_trans hy0 hy.2
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ hd0 hy0]; exact mul_lt_mul'' hx.1 hy.2 ha hy0.le
  · rw [div_lt_div_iff₀ hy0 hc]; exact mul_lt_mul'' hx.2 hy.1 (lt_of_le_of_lt ha hx.1).le hc.le

private lemma const_div_pos_mem_Ioo {y a c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hy : y ∈ Set.Ioo c d) : a / y ∈ Set.Ioo (a / d) (a / c) :=
  ⟨div_lt_div_of_pos_left ha (lt_trans hc hy.1) hy.2, div_lt_div_of_pos_left ha hc hy.1⟩

private lemma sq_nonneg_mem_Ioo {x a b : ℝ} (ha : 0 ≤ a) (hx : x ∈ Set.Ioo a b) :
    x ^ 2 ∈ Set.Ioo (a ^ 2) (b ^ 2) := by
  simpa [sq] using mul_nonneg_mem_Ioo ha ha hx hx

private lemma scale_Ioo_bounds (c lo hi : ℝ) {x a b : ℝ} (hc : 0 < c) (hx : x ∈ Set.Ioo a b)
    (hlo : lo < c * a) (hhi : c * b < hi) : c * x ∈ Set.Ioo lo hi :=
  ⟨lt_trans hlo (mul_lt_mul_of_pos_left hx.1 hc), lt_trans (mul_lt_mul_of_pos_left hx.2 hc) hhi⟩

/-! ### Mechanical Cell Parameters and Physical Mirror Reflection -/

/-- Mechanical parameters `(design, m, j, k_a, k_b, k_\Psi)` of a Kresling origami truss cell. -/
@[ext]
structure TrussCellParams where
  /-- Underlying Kresling cell geometric design. -/
  design : KreslingDesign
  /-- Lumped translational mass `m` of each separator. -/
  mass : ℝ
  /-- Lumped rotational moment of inertia `j` of each separator. -/
  inertia : ℝ
  /-- Axial spring stiffness `k_a` along crease `a`. -/
  ka : ℝ
  /-- Axial spring stiffness `k_b` along crease `b`. -/
  kb : ℝ
  /-- Torsional spring stiffness `k_\Psi` along the base creases. -/
  kpsi : ℝ

namespace TrussCellParams

section Params

/-- Physical admissibility: admissible geometry, positive `m, j`, and nonnegative stiffnesses. -/
@[expose] def Admissible (p : TrussCellParams) : Prop :=
  p.design.Admissible ∧ 0 < p.mass ∧ 0 < p.inertia ∧ 0 ≤ p.ka ∧ 0 ≤ p.kb ∧ 0 ≤ p.kpsi
theorem Admissible.design_admissible {p : TrussCellParams} (hp : p.Admissible) :
    p.design.Admissible := hp.1
theorem Admissible.mass_pos {p : TrussCellParams} (hp : p.Admissible) : 0 < p.mass := hp.2.1
theorem Admissible.inertia_pos {p : TrussCellParams} (hp : p.Admissible) : 0 < p.inertia := hp.2.2.1
theorem Admissible.ka_nonneg {p : TrussCellParams} (hp : p.Admissible) : 0 ≤ p.ka := hp.2.2.2.1
theorem Admissible.kb_nonneg {p : TrussCellParams} (hp : p.Admissible) : 0 ≤ p.kb := hp.2.2.2.2.1
theorem Admissible.kpsi_nonneg {p : TrussCellParams} (hp : p.Admissible) : 0 ≤ p.kpsi :=
  hp.2.2.2.2.2

/-- Strict stiffness and equilibrium regularity: admissible cell with positive `k_a, k_b, k_\Psi`
and nonzero equilibrium inward projection. -/
@[expose] def StrictStiff (p : TrussCellParams) : Prop :=
  p.Admissible ∧ 0 < p.ka ∧ 0 < p.kb ∧ 0 < p.kpsi ∧ p.design.inwardProjection 0 ≠ 0
theorem StrictStiff.admissible {p : TrussCellParams} (hp : p.StrictStiff) : p.Admissible := hp.1
theorem StrictStiff.ka_pos {p : TrussCellParams} (hp : p.StrictStiff) : 0 < p.ka := hp.2.1
theorem StrictStiff.kb_pos {p : TrussCellParams} (hp : p.StrictStiff) : 0 < p.kb := hp.2.2.1
theorem StrictStiff.kpsi_pos {p : TrussCellParams} (hp : p.StrictStiff) : 0 < p.kpsi := hp.2.2.2.1
theorem StrictStiff.inwardProjection_zero_ne_zero {p : TrussCellParams} (hp : p.StrictStiff) :
    p.design.inwardProjection 0 ≠ 0 := hp.2.2.2.2

/-- Physical opposite-chirality mirror cell reflecting `design` and swapping `(k_a, k_b)`. -/
@[expose] def mirror (p : TrussCellParams) : TrussCellParams :=
  ⟨p.design.mirror, p.mass, p.inertia, p.kb, p.ka, p.kpsi⟩

@[simp] theorem mirror_design (p : TrussCellParams) : p.mirror.design = p.design.mirror := rfl
@[simp] theorem mirror_mass (p : TrussCellParams) : p.mirror.mass = p.mass := rfl
@[simp] theorem mirror_inertia (p : TrussCellParams) : p.mirror.inertia = p.inertia := rfl
@[simp] theorem mirror_ka (p : TrussCellParams) : p.mirror.ka = p.kb := rfl
@[simp] theorem mirror_kb (p : TrussCellParams) : p.mirror.kb = p.ka := rfl
@[simp] theorem mirror_kpsi (p : TrussCellParams) : p.mirror.kpsi = p.kpsi := rfl
@[simp] theorem mirror_mirror (p : TrussCellParams) : p.mirror.mirror = p := by
  have _ := p.ka; ext <;> simp

@[simp] theorem admissible_mirror_iff (p : TrussCellParams) :
    p.mirror.Admissible ↔ p.Admissible := by
  simp only [Admissible, mirror_design, KreslingDesign.admissible_mirror_iff, mirror_mass,
    mirror_inertia, mirror_ka, mirror_kb, mirror_kpsi]; tauto

@[simp] theorem strictStiff_mirror_iff (p : TrussCellParams) :
    p.mirror.StrictStiff ↔ p.StrictStiff := by
  simp only [StrictStiff, admissible_mirror_iff, mirror_ka, mirror_kb, mirror_kpsi, mirror_design]
  rw [show p.design.mirror.inwardProjection 0 = p.design.inwardProjection 0 by
    simpa using p.design.inwardProjection_mirror 0]; tauto
end Params

/-! ### Elastic Potential Energy, Restoring Force/Torque, and Exact Gradient -/

section PotentialAndForce

/-- Elastic potential energy `U(δu, δφ)` summed over `N` `a`-creases, `N` `b`-creases, and `2 N`
folding hinges. -/
@[expose] noncomputable def potentialEnergy (p : TrussCellParams) (δu δφ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * p.design.numVertices * p.ka *
      (p.design.creaseLengthA δu δφ - p.design.creaseLengthA 0 0) ^ 2 +
    (1 / 2 : ℝ) * p.design.numVertices * p.kb *
      (p.design.creaseLengthB δu δφ - p.design.creaseLengthB 0 0) ^ 2 +
    p.design.numVertices * p.kpsi *
      (p.design.foldingAngle δu δφ - p.design.foldingAngle 0 0) ^ 2

@[simp] theorem potentialEnergy_zero (p : TrussCellParams) : p.potentialEnergy 0 0 = 0 := by
  have _ := p.ka; simp [potentialEnergy]
theorem potentialEnergy_nonneg (p : TrussCellParams) (hp : p.Admissible) (δu δφ : ℝ) :
    0 ≤ p.potentialEnergy δu δφ := by
  have hka := hp.ka_nonneg; have hkb := hp.kb_nonneg; have hkpsi := hp.kpsi_nonneg
  rw [potentialEnergy]; positivity

private lemma mirror_zero_eq (d : KreslingDesign) :
    d.mirror.creaseLengthA 0 0 = d.creaseLengthB 0 0 ∧
      d.mirror.creaseLengthB 0 0 = d.creaseLengthA 0 0 ∧
      d.mirror.foldingAngle 0 0 = d.foldingAngle 0 0 :=
  ⟨by simpa using d.creaseLengthA_mirror 0 0,
    by simpa using d.creaseLengthB_mirror 0 0,
    by simpa using d.foldingAngle_mirror 0 0⟩

@[simp] theorem potentialEnergy_mirror (p : TrussCellParams) (δu δφ : ℝ) :
    p.mirror.potentialEnergy δu (-δφ) = p.potentialEnergy δu δφ := by
  obtain ⟨ha0, hb0, hp0⟩ := mirror_zero_eq p.design
  simp only [potentialEnergy, mirror_design, KreslingDesign.mirror_numVertices, mirror_ka,
    mirror_kb, mirror_kpsi, KreslingDesign.creaseLengthA_mirror,
    KreslingDesign.creaseLengthB_mirror, KreslingDesign.foldingAngle_mirror, ha0, hb0, hp0]
  ring

/-- Physically consistent axial restoring force `F(δu, δφ) = ∂U/∂(δu)`. -/
@[expose] noncomputable def restoringForce (p : TrussCellParams) (δu δφ : ℝ) : ℝ :=
  p.ka * p.design.numVertices * (δu - p.design.initialHeight) *
      (1 - p.design.creaseLengthA 0 0 / p.design.creaseLengthA δu δφ) +
    p.kb * p.design.numVertices * (δu - p.design.initialHeight) *
      (1 - p.design.creaseLengthB 0 0 / p.design.creaseLengthB δu δφ) +
    2 * p.kpsi * p.design.numVertices * p.design.radius *
      (p.design.foldingAngle 0 0 - p.design.foldingAngle δu δφ) *
      (Real.cos (Real.pi / p.design.numVertices) - Real.cos (δφ + p.design.initialTwist)) /
      (p.design.radius ^ 2 * (Real.cos (Real.pi / p.design.numVertices) -
        Real.cos (δφ + p.design.initialTwist)) ^ 2 + (p.design.initialHeight - δu) ^ 2)

/-- Physically consistent rotational restoring torque `T(δu, δφ) = ∂U/∂(δφ)`. -/
@[expose] noncomputable def restoringTorque (p : TrussCellParams) (δu δφ : ℝ) : ℝ :=
  p.ka * p.design.numVertices * p.design.radius ^ 2 *
      Real.sin (δφ + p.design.initialTwist - Real.pi / p.design.numVertices) *
      (1 - p.design.creaseLengthA 0 0 / p.design.creaseLengthA δu δφ) +
    p.kb * p.design.numVertices * p.design.radius ^ 2 *
      Real.sin (δφ + p.design.initialTwist + Real.pi / p.design.numVertices) *
      (1 - p.design.creaseLengthB 0 0 / p.design.creaseLengthB δu δφ) +
    2 * p.kpsi * p.design.numVertices * p.design.radius *
      (p.design.foldingAngle 0 0 - p.design.foldingAngle δu δφ) *
      Real.sin (δφ + p.design.initialTwist) * (p.design.initialHeight - δu) /
      (p.design.radius ^ 2 * (Real.cos (Real.pi / p.design.numVertices) -
        Real.cos (δφ + p.design.initialTwist)) ^ 2 + (p.design.initialHeight - δu) ^ 2)

/-- Literal manuscript axial restoring force expression (with extraneous `h₀` factor). -/
@[expose] noncomputable def restoringForceLiteral (p : TrussCellParams) (δu δφ : ℝ) : ℝ :=
  p.ka * p.design.numVertices * (δu - p.design.initialHeight) *
      (1 - p.design.creaseLengthA 0 0 / p.design.creaseLengthA δu δφ) +
    p.kb * p.design.numVertices * (δu - p.design.initialHeight) *
      (1 - p.design.creaseLengthB 0 0 / p.design.creaseLengthB δu δφ) +
    2 * p.kpsi * p.design.numVertices * p.design.radius * p.design.initialHeight *
      (p.design.foldingAngle 0 0 - p.design.foldingAngle δu δφ) *
      (Real.cos (Real.pi / p.design.numVertices) - Real.cos (δφ + p.design.initialTwist)) /
      (p.design.radius ^ 2 * (Real.cos (Real.pi / p.design.numVertices) -
        Real.cos (δφ + p.design.initialTwist)) ^ 2 + (p.design.initialHeight - δu) ^ 2)

/-- Literal manuscript rotational restoring torque expression (with extraneous `h₀` factor). -/
@[expose] noncomputable def restoringTorqueLiteral (p : TrussCellParams) (δu δφ : ℝ) : ℝ :=
  p.ka * p.design.numVertices * p.design.radius ^ 2 *
      Real.sin (δφ + p.design.initialTwist - Real.pi / p.design.numVertices) *
      (1 - p.design.creaseLengthA 0 0 / p.design.creaseLengthA δu δφ) +
    p.kb * p.design.numVertices * p.design.radius ^ 2 *
      Real.sin (δφ + p.design.initialTwist + Real.pi / p.design.numVertices) *
      (1 - p.design.creaseLengthB 0 0 / p.design.creaseLengthB δu δφ) +
    2 * p.kpsi * p.design.numVertices * p.design.radius * p.design.initialHeight *
      (p.design.foldingAngle 0 0 - p.design.foldingAngle δu δφ) *
      Real.sin (δφ + p.design.initialTwist) * (p.design.initialHeight - δu) /
      (p.design.radius ^ 2 * (Real.cos (Real.pi / p.design.numVertices) -
        Real.cos (δφ + p.design.initialTwist)) ^ 2 + (p.design.initialHeight - δu) ^ 2)

@[simp] theorem restoringForce_zero (p : TrussCellParams)
    (ha : 0 < p.design.creaseLengthA 0 0) (hb : 0 < p.design.creaseLengthB 0 0) :
    p.restoringForce 0 0 = 0 := by
  have _ := p.ka; simp [restoringForce, div_self ha.ne', div_self hb.ne']

@[simp] theorem restoringTorque_zero (p : TrussCellParams)
    (ha : 0 < p.design.creaseLengthA 0 0) (hb : 0 < p.design.creaseLengthB 0 0) :
    p.restoringTorque 0 0 = 0 := by
  have _ := p.ka; simp [restoringTorque, div_self ha.ne', div_self hb.ne']

@[simp] theorem restoringForce_mirror (p : TrussCellParams) (δu δφ : ℝ) :
    p.mirror.restoringForce δu (-δφ) = p.restoringForce δu δφ := by
  obtain ⟨ha0, hb0, hp0⟩ := mirror_zero_eq p.design
  have hcos : Real.cos (-δφ + -p.design.initialTwist) = Real.cos (δφ + p.design.initialTwist) := by
    rw [show -δφ + -p.design.initialTwist = -(δφ + p.design.initialTwist) by ring, Real.cos_neg]
  simp only [restoringForce, mirror_design, KreslingDesign.mirror_numVertices,
    KreslingDesign.mirror_initialHeight, KreslingDesign.mirror_radius,
    KreslingDesign.mirror_initialTwist, mirror_ka, mirror_kb, mirror_kpsi,
    KreslingDesign.creaseLengthA_mirror, KreslingDesign.creaseLengthB_mirror,
    KreslingDesign.foldingAngle_mirror, ha0, hb0, hp0, hcos]; ring

@[simp] theorem restoringTorque_mirror (p : TrussCellParams) (δu δφ : ℝ) :
    p.mirror.restoringTorque δu (-δφ) = -p.restoringTorque δu δφ := by
  obtain ⟨ha0, hb0, hp0⟩ := mirror_zero_eq p.design
  have hcos : Real.cos (-δφ + -p.design.initialTwist) = Real.cos (δφ + p.design.initialTwist) := by
    rw [show -δφ + -p.design.initialTwist = -(δφ + p.design.initialTwist) by ring, Real.cos_neg]
  have hsin : Real.sin (-δφ + -p.design.initialTwist) = -Real.sin (δφ + p.design.initialTwist) := by
    rw [show -δφ + -p.design.initialTwist = -(δφ + p.design.initialTwist) by ring, Real.sin_neg]
  have hsinA : Real.sin (-δφ + -p.design.initialTwist - Real.pi / p.design.numVertices) =
      -Real.sin (δφ + p.design.initialTwist + Real.pi / p.design.numVertices) := by
    rw [show -δφ + -p.design.initialTwist - Real.pi / p.design.numVertices =
      -(δφ + p.design.initialTwist + Real.pi / p.design.numVertices) by ring, Real.sin_neg]
  have hsinB : Real.sin (-δφ + -p.design.initialTwist + Real.pi / p.design.numVertices) =
      -Real.sin (δφ + p.design.initialTwist - Real.pi / p.design.numVertices) := by
    rw [show -δφ + -p.design.initialTwist + Real.pi / p.design.numVertices =
      -(δφ + p.design.initialTwist - Real.pi / p.design.numVertices) by ring, Real.sin_neg]
  simp only [restoringTorque, mirror_design, KreslingDesign.mirror_numVertices,
    KreslingDesign.mirror_initialHeight, KreslingDesign.mirror_radius,
    KreslingDesign.mirror_initialTwist, mirror_ka, mirror_kb, mirror_kpsi,
    KreslingDesign.creaseLengthA_mirror, KreslingDesign.creaseLengthB_mirror,
    KreslingDesign.foldingAngle_mirror, ha0, hb0, hp0, hcos, hsin, hsinA, hsinB]; ring

/-- Exact 1D chain rule for `t ↦ p.potentialEnergy (u t) (φ t)` where `0 < a, b` and `P ≠ 0`. -/
theorem hasDerivAt_potentialEnergy_comp (p : TrussCellParams)
    {u φ : ℝ → ℝ} {u' φ' t : ℝ} (hu : HasDerivAt u u' t) (hφ : HasDerivAt φ φ' t)
    (ha : 0 < p.design.creaseLengthA (u t) (φ t)) (hb : 0 < p.design.creaseLengthB (u t) (φ t))
    (hp : p.design.inwardProjection (φ t) ≠ 0) :
    HasDerivAt (fun s ↦ p.potentialEnergy (u s) (φ s))
      (p.restoringForce (u t) (φ t) * u' + p.restoringTorque (u t) (φ t) * φ') t := by
  have heA := sq_sub_const_hasDerivAt ((1 / 2 : ℝ) * p.design.numVertices * p.ka)
    (p.design.creaseLengthA 0 0) (creaseLengthA_hasDerivAt p.design hu hφ ha)
  have heB := sq_sub_const_hasDerivAt ((1 / 2 : ℝ) * p.design.numVertices * p.kb)
    (p.design.creaseLengthB 0 0) (creaseLengthB_hasDerivAt p.design hu hφ hb)
  have heP := sq_sub_const_hasDerivAt ((p.design.numVertices : ℝ) * p.kpsi)
    (p.design.foldingAngle 0 0) (foldingAngle_hasDerivAt p.design hu hφ hp)
  refine ((heA.fun_add heB).fun_add heP).congr_deriv ?_
  have ha0 := ha.ne'; have hb0 := hb.ne'
  have hden' : p.design.radius ^ 2 * (Real.cos (Real.pi / p.design.numVertices) -
      Real.cos (φ t + p.design.initialTwist)) ^ 2 + (p.design.initialHeight - u t) ^ 2 ≠ 0 := by
    rw [denom_eq_inward_sq_add_height_sq]
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)).ne'
  rw [restoringForce, restoringTorque, KreslingDesign.inwardProjection_def,
    KreslingDesign.height_def]
  have hden'' : (p.design.radius * (Real.cos (Real.pi / p.design.numVertices) -
      Real.cos (φ t + p.design.initialTwist))) ^ 2 + (p.design.initialHeight - u t) ^ 2 ≠ 0 := by
    simpa [mul_pow] using hden'
  field_simp [ha0, hb0, hden', hden'']; ring

/-- Exact axial partial derivative theorem: `∂U/∂(δu) = F`. -/
theorem hasDerivAt_potentialEnergy_u (p : TrussCellParams) (δu δφ : ℝ)
    (ha : 0 < p.design.creaseLengthA δu δφ) (hb : 0 < p.design.creaseLengthB δu δφ)
    (hp : p.design.inwardProjection δφ ≠ 0) :
    HasDerivAt (fun u ↦ p.potentialEnergy u δφ) (p.restoringForce δu δφ) δu := by
  simpa using p.hasDerivAt_potentialEnergy_comp (hasDerivAt_id δu) (hasDerivAt_const δu δφ)
    ha hb hp

/-- Exact rotational partial derivative theorem: `∂U/∂(δφ) = T`. -/
theorem hasDerivAt_potentialEnergy_phi (p : TrussCellParams) (δu δφ : ℝ)
    (ha : 0 < p.design.creaseLengthA δu δφ) (hb : 0 < p.design.creaseLengthB δu δφ)
    (hp : p.design.inwardProjection δφ ≠ 0) :
    HasDerivAt (fun φ ↦ p.potentialEnergy δu φ) (p.restoringTorque δu δφ) δφ := by
  simpa using p.hasDerivAt_potentialEnergy_comp (hasDerivAt_const δφ δu) (hasDerivAt_id δφ)
    ha hb hp
end PotentialAndForce
end TrussCellParams

/-! ### Coupled Nonlinear Equations of Motion (Eqs. 12–13) and Energy Conservation -/

section ChainDynamics

/-- Coupled nonlinear equations of motion (Eqs. 12–13) for a fixed-end chain of `M` Kresling cells
connecting `M + 1` separators. -/
@[expose] def IsTrussChainMotion {M : ℕ} (cell : Fin M → TrussCellParams)
    (mass inertia : Fin (M + 1) → ℝ) (u φ uDot φDot uDDot φDDot : Fin (M + 1) → ℝ → ℝ) : Prop :=
  (∀ k t, HasDerivAt (u k) (uDot k t) t) ∧ (∀ k t, HasDerivAt (φ k) (φDot k t) t) ∧
    (∀ k t, HasDerivAt (uDot k) (uDDot k t) t) ∧ (∀ k t, HasDerivAt (φDot k) (φDDot k t) t) ∧
    (∀ t, u 0 t = 0) ∧ (∀ t, φ 0 t = 0) ∧
    (∀ t, u (Fin.last M) t = 0) ∧ (∀ t, φ (Fin.last M) t = 0) ∧
    ∀ (k : Fin M) (hk : 0 < (k : ℕ)) (t : ℝ),
      let kPrev : Fin M := ⟨(k : ℕ) - 1, Nat.lt_trans (Nat.sub_lt hk Nat.zero_lt_one) k.isLt⟩
      mass k.castSucc * uDDot k.castSucc t +
          (cell k).restoringForce (u k.castSucc t - u k.succ t)
            (φ k.castSucc t - φ k.succ t) -
          (cell kPrev).restoringForce (u kPrev.castSucc t - u kPrev.succ t)
            (φ kPrev.castSucc t - φ kPrev.succ t) = 0 ∧
        inertia k.castSucc * φDDot k.castSucc t +
          (cell k).restoringTorque (u k.castSucc t - u k.succ t)
            (φ k.castSucc t - φ k.succ t) -
          (cell kPrev).restoringTorque (u kPrev.castSucc t - u kPrev.succ t)
            (φ kPrev.castSucc t - φ kPrev.succ t) = 0

/-- Total mechanical energy of an `M`-cell Kresling origami chain at time `t`. -/
@[expose] noncomputable def totalMechanicalEnergy {M : ℕ} (cell : Fin M → TrussCellParams)
    (mass inertia : Fin (M + 1) → ℝ) (u φ uDot φDot : Fin (M + 1) → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin (M + 1), (mass k * uDot k t ^ 2 + inertia k * φDot k t ^ 2) +
    ∑ i : Fin M, (cell i).potentialEnergy
      (u i.castSucc t - u i.succ t) (φ i.castSucc t - φ i.succ t)

private lemma fixed_end_vel_zero {f fDot : ℝ → ℝ} (hfix : ∀ t, f t = 0)
    (hd : ∀ t, HasDerivAt f (fDot t) t) (t : ℝ) : fDot t = 0 :=
  (hd t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hfix))

private lemma telescoping_power_sum : ∀ {M : ℕ} (f : Fin M → ℝ) (v : Fin (M + 1) → ℝ),
    v 0 = 0 → v (Fin.last M) = 0 →
      ∑ i : Fin M, f i * (v i.castSucc - v i.succ) =
        ∑ j : Fin (M - 1),
          (f ⟨j.val + 1, by omega⟩ - f ⟨j.val, by omega⟩) * v ⟨j.val + 1, by omega⟩
  | 0, _, _, _, _ => by simp
  | m + 1, f, v, hv0, hvlast => by
    have h1 : ∑ i : Fin (m + 1), f i * v i.castSucc =
        ∑ j : Fin m, f j.succ * v j.succ.castSucc := by
      rw [Fin.sum_univ_succ]; simp [Fin.castSucc_zero, hv0]
    have h2 : ∑ i : Fin (m + 1), f i * v i.succ =
        ∑ j : Fin m, f j.castSucc * v j.castSucc.succ := by
      rw [Fin.sum_univ_castSucc]; simp [Fin.succ_last, hvlast]
    rw [Finset.sum_congr rfl (fun i _ ↦ mul_sub (f i) (v i.castSucc) (v i.succ)),
      Finset.sum_sub_distrib, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hidx : (j.succ.castSucc : Fin (m + 2)) = ⟨j.val + 1, by omega⟩ := by ext; simp
    have hidx' : (j.castSucc.succ : Fin (m + 2)) = ⟨j.val + 1, by omega⟩ := by ext; simp
    have hjs : j.succ = ⟨j.val + 1, by omega⟩ := by ext; simp
    have hjc : j.castSucc = ⟨j.val, by omega⟩ := by ext; simp
    rw [hidx, hidx', hjs, hjc]; ring

private lemma interior_kinetic_sum : ∀ {M : ℕ} (a v : Fin (M + 1) → ℝ),
    v 0 = 0 → v (Fin.last M) = 0 →
      ∑ k : Fin (M + 1), a k * v k =
        ∑ j : Fin (M - 1), a ⟨j.val + 1, by omega⟩ * v ⟨j.val + 1, by omega⟩
  | 0, _, v, hv0, _ => by simp [hv0]
  | m + 1, a, v, hv0, hvlast => by
    rw [Fin.sum_univ_succ, hv0, mul_zero, zero_add, Fin.sum_univ_castSucc, Fin.succ_last,
      hvlast, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hidx : (j.castSucc.succ : Fin (m + 2)) = ⟨j.val + 1, by omega⟩ := by ext; simp
    rw [hidx]

/-- Along any smooth solution of Eqs. (12)–(13), `dE/dt = 0`. -/
theorem hasDerivAt_totalMechanicalEnergy_eq_zero {M : ℕ} (cell : Fin M → TrussCellParams)
    (mass inertia : Fin (M + 1) → ℝ) {u φ uDot φDot uDDot φDDot : Fin (M + 1) → ℝ → ℝ}
    (hmot : IsTrussChainMotion cell mass inertia u φ uDot φDot uDDot φDDot) (t : ℝ)
    (ha : ∀ i : Fin M, 0 < (cell i).design.creaseLengthA
      (u i.castSucc t - u i.succ t) (φ i.castSucc t - φ i.succ t))
    (hb : ∀ i : Fin M, 0 < (cell i).design.creaseLengthB
      (u i.castSucc t - u i.succ t) (φ i.castSucc t - φ i.succ t))
    (hp : ∀ i : Fin M, (cell i).design.inwardProjection (φ i.castSucc t - φ i.succ t) ≠ 0) :
    HasDerivAt (totalMechanicalEnergy cell mass inertia u φ uDot φDot) 0 t := by
  rcases hmot with ⟨hu, hφ, huDot, hφDot, hu0, hφ0, hulast, hφlast, heom⟩
  have hkin_term : ∀ k : Fin (M + 1),
      HasDerivAt (fun s ↦ mass k * uDot k s ^ 2 + inertia k * φDot k s ^ 2)
        (2 * (mass k * uDDot k t * uDot k t + inertia k * φDDot k t * φDot k t)) t := fun k ↦
    ((((huDot k t).pow 2).const_mul (mass k)).fun_add
      (((hφDot k t).pow 2).const_mul (inertia k))).congr_deriv (by rw [pow_one, pow_one]; ring)
  have hkin : HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * ∑ k : Fin (M + 1), (mass k * uDot k s ^ 2 + inertia k * φDot k s ^ 2))
      (∑ k : Fin (M + 1), (mass k * uDDot k t * uDot k t + inertia k * φDDot k t * φDot k t))
      t := by
    have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hkin_term k).const_mul (1 / 2 : ℝ)
    refine hs.congr_deriv ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hpot : HasDerivAt
      (fun s ↦ ∑ i : Fin M, (cell i).potentialEnergy
        (u i.castSucc s - u i.succ s) (φ i.castSucc s - φ i.succ s))
      (∑ i : Fin M,
        ((cell i).restoringForce (u i.castSucc t - u i.succ t) (φ i.castSucc t - φ i.succ t) *
            (uDot i.castSucc t - uDot i.succ t) +
          (cell i).restoringTorque (u i.castSucc t - u i.succ t) (φ i.castSucc t - φ i.succ t) *
            (φDot i.castSucc t - φDot i.succ t))) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (cell i).hasDerivAt_potentialEnergy_comp
      ((hu i.castSucc t).fun_sub (hu i.succ t))
      ((hφ i.castSucc t).fun_sub (hφ i.succ t)) (ha i) (hb i) (hp i)
  have htot : HasDerivAt (totalMechanicalEnergy cell mass inertia u φ uDot φDot)
      ((∑ k : Fin (M + 1), (mass k * uDDot k t * uDot k t + inertia k * φDDot k t * φDot k t)) +
        ∑ i : Fin M, ((cell i).restoringForce (u i.castSucc t - u i.succ t)
              (φ i.castSucc t - φ i.succ t) * (uDot i.castSucc t - uDot i.succ t) +
            (cell i).restoringTorque (u i.castSucc t - u i.succ t)
              (φ i.castSucc t - φ i.succ t) * (φDot i.castSucc t - φDot i.succ t))) t :=
    hkin.fun_add hpot
  refine htot.congr_deriv ?_
  have huDot0 := fixed_end_vel_zero hu0 (hu 0) t
  have hφDot0 := fixed_end_vel_zero hφ0 (hφ 0) t
  have huDotLast := fixed_end_vel_zero hulast (hu (Fin.last M)) t
  have hφDotLast := fixed_end_vel_zero hφlast (hφ (Fin.last M)) t
  simp only [Finset.sum_add_distrib]
  rw [interior_kinetic_sum (fun k ↦ mass k * uDDot k t) (fun k ↦ uDot k t) huDot0 huDotLast,
    interior_kinetic_sum (fun k ↦ inertia k * φDDot k t) (fun k ↦ φDot k t) hφDot0 hφDotLast,
    telescoping_power_sum (fun i ↦ (cell i).restoringForce
      (u i.castSucc t - u i.succ t) (φ i.castSucc t - φ i.succ t))
      (fun k ↦ uDot k t) huDot0 huDotLast,
    telescoping_power_sum (fun i ↦ (cell i).restoringTorque
      (u i.castSucc t - u i.succ t) (φ i.castSucc t - φ i.succ t))
      (fun k ↦ φDot k t) hφDot0 hφDotLast,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hk : 0 < ((⟨j.val + 1, by omega⟩ : Fin M) : ℕ) := by simp
  obtain ⟨heqF, heqT⟩ := heom ⟨j.val + 1, by omega⟩ hk t
  have hcast : (⟨j.val + 1, by omega⟩ : Fin M).castSucc = ⟨j.val + 1, by omega⟩ := rfl
  have hprev : (⟨(⟨j.val + 1, by omega⟩ : Fin M).val - 1,
      Nat.lt_trans (Nat.sub_lt hk Nat.zero_lt_one) (by omega)⟩ : Fin M) =
      ⟨j.val, by omega⟩ := by ext; simp
  rw [hcast, hprev] at heqF heqT
  rw [hcast]
  linear_combination (uDot ⟨j.val + 1, by omega⟩ t) * heqF +
    (φDot ⟨j.val + 1, by omega⟩ t) * heqT

/-- Global conservation of total mechanical energy along any globally smooth solution of
Eqs. (12)–(13). -/
theorem totalMechanicalEnergy_eq_const {M : ℕ} (cell : Fin M → TrussCellParams)
    (mass inertia : Fin (M + 1) → ℝ) {u φ uDot φDot uDDot φDDot : Fin (M + 1) → ℝ → ℝ}
    (hmot : IsTrussChainMotion cell mass inertia u φ uDot φDot uDDot φDDot)
    (ha : ∀ t (i : Fin M), 0 < (cell i).design.creaseLengthA
      (u i.castSucc t - u i.succ t) (φ i.castSucc t - φ i.succ t))
    (hb : ∀ t (i : Fin M), 0 < (cell i).design.creaseLengthB
      (u i.castSucc t - u i.succ t) (φ i.castSucc t - φ i.succ t))
    (hp : ∀ t (i : Fin M), (cell i).design.inwardProjection (φ i.castSucc t - φ i.succ t) ≠ 0)
    (t : ℝ) :
    totalMechanicalEnergy cell mass inertia u φ uDot φDot t =
      totalMechanicalEnergy cell mass inertia u φ uDot φDot 0 :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_totalMechanicalEnergy_eq_zero cell mass inertia hmot s
      (ha s) (hb s) (hp s)).differentiableAt)
    (fun s ↦ (hasDerivAt_totalMechanicalEnergy_eq_zero cell mass inertia hmot s
      (ha s) (hb s) (hp s)).deriv) t 0
end ChainDynamics

/-! ### Equilibrium Sensitivity Vectors, Hessian Stiffness Matrix, and Linearization -/

namespace KreslingDesign

section Sensitivities

/-- Equilibrium gradient `(\partial a/\partial(\delta u), \partial a/\partial(\delta\phi))` at
`(0, 0)`. -/
@[expose] noncomputable def gradA₀ (d : KreslingDesign) : Fin 2 → ℝ :=
  ![-d.initialHeight / d.creaseLengthA 0 0,
    d.radius ^ 2 * Real.sin (d.initialTwist - Real.pi / d.numVertices) / d.creaseLengthA 0 0]

/-- Equilibrium gradient `(\partial b/\partial(\delta u), \partial b/\partial(\delta\phi))` at
`(0, 0)`. -/
@[expose] noncomputable def gradB₀ (d : KreslingDesign) : Fin 2 → ℝ :=
  ![-d.initialHeight / d.creaseLengthB 0 0,
    d.radius ^ 2 * Real.sin (d.initialTwist + Real.pi / d.numVertices) / d.creaseLengthB 0 0]

/-- Equilibrium gradient `(\partial \Psi/\partial(\delta u), \partial \Psi/\partial(\delta\phi))`
at `(0, 0)`. -/
@[expose] noncomputable def gradPsi₀ (d : KreslingDesign) : Fin 2 → ℝ :=
  ![-d.inwardProjection 0 / (d.inwardProjection 0 ^ 2 + d.initialHeight ^ 2),
    -d.radius * Real.sin d.initialTwist * d.initialHeight /
      (d.inwardProjection 0 ^ 2 + d.initialHeight ^ 2)]

@[simp] theorem gradA₀_zero (d : KreslingDesign) :
    d.gradA₀ 0 = -d.initialHeight / d.creaseLengthA 0 0 := rfl
@[simp] theorem gradA₀_one (d : KreslingDesign) : d.gradA₀ 1 =
    d.radius ^ 2 * Real.sin (d.initialTwist - Real.pi / d.numVertices) / d.creaseLengthA 0 0 := rfl
@[simp] theorem gradB₀_zero (d : KreslingDesign) :
    d.gradB₀ 0 = -d.initialHeight / d.creaseLengthB 0 0 := rfl
@[simp] theorem gradB₀_one (d : KreslingDesign) : d.gradB₀ 1 =
    d.radius ^ 2 * Real.sin (d.initialTwist + Real.pi / d.numVertices) / d.creaseLengthB 0 0 := rfl
@[simp] theorem gradPsi₀_zero (d : KreslingDesign) :
    d.gradPsi₀ 0 = -d.inwardProjection 0 / (d.inwardProjection 0 ^ 2 + d.initialHeight ^ 2) := rfl
@[simp] theorem gradPsi₀_one (d : KreslingDesign) : d.gradPsi₀ 1 =
    -d.radius * Real.sin d.initialTwist * d.initialHeight /
      (d.inwardProjection 0 ^ 2 + d.initialHeight ^ 2) := rfl

/-- Mirroring swaps `gradA₀ 0` with `gradB₀ 0`. -/
theorem gradA₀_mirror_zero (d : KreslingDesign) : d.mirror.gradA₀ 0 = d.gradB₀ 0 := by
  simp [show d.mirror.creaseLengthA 0 0 = d.creaseLengthB 0 0 by
    simpa using d.creaseLengthA_mirror 0 0]

/-- Mirroring swaps and negates `gradA₀ 1`. -/
theorem gradA₀_mirror_one (d : KreslingDesign) : d.mirror.gradA₀ 1 = -d.gradB₀ 1 := by
  have hs : Real.sin (-d.initialTwist - Real.pi / d.numVertices) =
      -Real.sin (d.initialTwist + Real.pi / d.numVertices) := by
    rw [show -d.initialTwist - Real.pi / d.numVertices =
      -(d.initialTwist + Real.pi / d.numVertices) by ring, Real.sin_neg]
  simp [show d.mirror.creaseLengthA 0 0 = d.creaseLengthB 0 0 by
    simpa using d.creaseLengthA_mirror 0 0, hs, mul_neg, neg_div]

/-- Mirroring swaps `gradB₀ 0` with `gradA₀ 0`. -/
theorem gradB₀_mirror_zero (d : KreslingDesign) : d.mirror.gradB₀ 0 = d.gradA₀ 0 := by
  simp [show d.mirror.creaseLengthB 0 0 = d.creaseLengthA 0 0 by
    simpa using d.creaseLengthB_mirror 0 0]

/-- Mirroring swaps and negates `gradB₀ 1`. -/
theorem gradB₀_mirror_one (d : KreslingDesign) : d.mirror.gradB₀ 1 = -d.gradA₀ 1 := by
  have hs : Real.sin (-d.initialTwist + Real.pi / d.numVertices) =
      -Real.sin (d.initialTwist - Real.pi / d.numVertices) := by
    rw [show -d.initialTwist + Real.pi / d.numVertices =
      -(d.initialTwist - Real.pi / d.numVertices) by ring, Real.sin_neg]
  simp [show d.mirror.creaseLengthB 0 0 = d.creaseLengthA 0 0 by
    simpa using d.creaseLengthB_mirror 0 0, hs, mul_neg, neg_div]

/-- Mirroring leaves `gradPsi₀ 0` invariant. -/
theorem gradPsi₀_mirror_zero (d : KreslingDesign) : d.mirror.gradPsi₀ 0 = d.gradPsi₀ 0 := by
  simp [show d.mirror.inwardProjection 0 = d.inwardProjection 0 by
    simpa using d.inwardProjection_mirror 0]

/-- Mirroring negates `gradPsi₀ 1`. -/
theorem gradPsi₀_mirror_one (d : KreslingDesign) : d.mirror.gradPsi₀ 1 = -d.gradPsi₀ 1 := by
  simp [show d.mirror.inwardProjection 0 = d.inwardProjection 0 by
    simpa using d.inwardProjection_mirror 0, neg_div]

/-- When `d.Admissible` and `cos θ₀ ≠ 0`, `gradA₀` and `gradB₀` are linearly independent. -/
theorem det_gradA₀_gradB₀_ne_zero (d : KreslingDesign) (hd : d.Admissible)
    (hcos : Real.cos d.initialTwist ≠ 0) :
    d.gradA₀ 0 * d.gradB₀ 1 - d.gradA₀ 1 * d.gradB₀ 0 ≠ 0 := by
  have ha := (hd.creaseLengthA_zero_pos 0).ne'; have hb := (hd.creaseLengthB_zero_pos 0).ne'
  have hpiN_pos : 0 < Real.pi / d.numVertices :=
    div_pos Real.pi_pos (Nat.cast_pos.mpr hd.numVertices_pos)
  have hpiN_lt : Real.pi / d.numVertices < Real.pi := by
    have h3 : (3 : ℝ) ≤ d.numVertices := by exact_mod_cast hd.three_le_numVertices
    have := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h3
    linarith [Real.pi_pos]
  have hsin_ne := (Real.sin_pos_of_pos_of_lt_pi hpiN_pos hpiN_lt).ne'
  have hsin_diff :
      Real.sin (d.initialTwist - Real.pi / d.numVertices) -
        Real.sin (d.initialTwist + Real.pi / d.numVertices) =
      -(2 * Real.cos d.initialTwist * Real.sin (Real.pi / d.numVertices)) := by
    rw [Real.sin_sub, Real.sin_add]; ring
  have hdet : d.gradA₀ 0 * d.gradB₀ 1 - d.gradA₀ 1 * d.gradB₀ 0 =
      -(2 * d.initialHeight * d.radius ^ 2 * Real.cos d.initialTwist *
        Real.sin (Real.pi / d.numVertices) / (d.creaseLengthA 0 0 * d.creaseLengthB 0 0)) := by
    simp only [gradA₀_zero, gradA₀_one, gradB₀_zero, gradB₀_one]
    calc _ = d.initialHeight * d.radius ^ 2 *
          (Real.sin (d.initialTwist - Real.pi / d.numVertices) -
            Real.sin (d.initialTwist + Real.pi / d.numVertices)) /
          (d.creaseLengthA 0 0 * d.creaseLengthB 0 0) := by field_simp [ha, hb]; ring
      _ = _ := by rw [hsin_diff]; ring
  rw [hdet]
  exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by norm_num) hd.initialHeight_pos.ne') (pow_ne_zero 2 hd.radius_ne_zero)) hcos) hsin_ne)
    (mul_ne_zero ha hb))
end Sensitivities
end KreslingDesign

namespace TrussCellParams

section Stiffness

/-- Linearized axial-axial stiffness entry `\alpha_{11}` of the equilibrium Hessian. -/
@[expose] noncomputable def stiffnessCoeff11 (p : TrussCellParams) : ℝ :=
  p.design.numVertices * p.ka * p.design.gradA₀ 0 ^ 2 +
    p.design.numVertices * p.kb * p.design.gradB₀ 0 ^ 2 +
    2 * p.design.numVertices * p.kpsi * p.design.gradPsi₀ 0 ^ 2

/-- Linearized axial-rotational coupling stiffness entry `\alpha_{12} = \alpha_{21}`. -/
@[expose] noncomputable def stiffnessCoeff12 (p : TrussCellParams) : ℝ :=
  p.design.numVertices * p.ka * p.design.gradA₀ 0 * p.design.gradA₀ 1 +
    p.design.numVertices * p.kb * p.design.gradB₀ 0 * p.design.gradB₀ 1 +
    2 * p.design.numVertices * p.kpsi * p.design.gradPsi₀ 0 * p.design.gradPsi₀ 1

/-- Linearized rotational-rotational stiffness entry `\alpha_{22}` of the equilibrium Hessian. -/
@[expose] noncomputable def stiffnessCoeff22 (p : TrussCellParams) : ℝ :=
  p.design.numVertices * p.ka * p.design.gradA₀ 1 ^ 2 +
    p.design.numVertices * p.kb * p.design.gradB₀ 1 ^ 2 +
    2 * p.design.numVertices * p.kpsi * p.design.gradPsi₀ 1 ^ 2

/-- The `2 x 2` equilibrium Hessian stiffness matrix `K = \nabla^2 U(0, 0)`. -/
@[expose] noncomputable def stiffnessMatrix (p : TrussCellParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then p.stiffnessCoeff11 else p.stiffnessCoeff12)
    else (if j = 0 then p.stiffnessCoeff12 else p.stiffnessCoeff22)

@[simp] theorem stiffnessMatrix_zero_zero (p : TrussCellParams) :
    p.stiffnessMatrix 0 0 = p.stiffnessCoeff11 := rfl
@[simp] theorem stiffnessMatrix_zero_one (p : TrussCellParams) :
    p.stiffnessMatrix 0 1 = p.stiffnessCoeff12 := rfl
@[simp] theorem stiffnessMatrix_one_zero (p : TrussCellParams) :
    p.stiffnessMatrix 1 0 = p.stiffnessCoeff12 := rfl
@[simp] theorem stiffnessMatrix_one_one (p : TrussCellParams) :
    p.stiffnessMatrix 1 1 = p.stiffnessCoeff22 := rfl

/-- Outer-product sum decomposition of the `2 x 2` stiffness matrix. -/
theorem stiffnessMatrix_eq_vecMulVec (p : TrussCellParams) :
    p.stiffnessMatrix =
      ((p.design.numVertices : ℝ) * p.ka) • Matrix.vecMulVec p.design.gradA₀ p.design.gradA₀ +
        ((p.design.numVertices : ℝ) * p.kb) • Matrix.vecMulVec p.design.gradB₀ p.design.gradB₀ +
        (2 * (p.design.numVertices : ℝ) * p.kpsi) •
          Matrix.vecMulVec p.design.gradPsi₀ p.design.gradPsi₀ := by
  have _ := p.ka; ext i j; fin_cases i <;> fin_cases j <;>
    simp [stiffnessMatrix, stiffnessCoeff11, stiffnessCoeff12, stiffnessCoeff22,
      Matrix.vecMulVec, sq] <;> ring

/-- Symmetry of the `2 x 2` stiffness matrix (`\alpha_{12} = \alpha_{21}`). -/
theorem stiffnessMatrix_isHermitian (p : TrussCellParams) : p.stiffnessMatrix.IsHermitian := by
  have _ := p.ka; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma smul_vecMulVec_posSemidef {c : ℝ} (hc : 0 ≤ c) (v : Fin 2 → ℝ) :
    (c • Matrix.vecMulVec v v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; simp [Matrix.vecMulVec, mul_comm]
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, star_trivial]
    have hsq : x 0 * (c * (v 0 * v 0) * x 0 + c * (v 0 * v 1) * x 1) +
        x 1 * (c * (v 1 * v 0) * x 0 + c * (v 1 * v 1) * x 1) =
        c * (v 0 * x 0 + v 1 * x 1) ^ 2 := by ring
    rw [hsq]; exact mul_nonneg hc (sq_nonneg _)

/-- Under admissibility (`0 ≤ k_a, k_b, k_\Psi`), `stiffnessMatrix` is positive semidefinite. -/
theorem stiffnessMatrix_posSemidef (p : TrussCellParams) (hp : p.Admissible) :
    p.stiffnessMatrix.PosSemidef := by
  rw [stiffnessMatrix_eq_vecMulVec]
  have hka := mul_nonneg (Nat.cast_nonneg p.design.numVertices) hp.ka_nonneg
  have hkb := mul_nonneg (Nat.cast_nonneg p.design.numVertices) hp.kb_nonneg
  have hkpsi : 0 ≤ 2 * (p.design.numVertices : ℝ) * p.kpsi := by
    have := hp.kpsi_nonneg; positivity
  exact ((smul_vecMulVec_posSemidef hka p.design.gradA₀).add
    (smul_vecMulVec_posSemidef hkb p.design.gradB₀)).add
    (smul_vecMulVec_posSemidef hkpsi p.design.gradPsi₀)

/-- Under `StrictStiff` and `cos θ₀ ≠ 0`, `stiffnessMatrix` is strictly positive definite. -/
theorem stiffnessMatrix_posDef (p : TrussCellParams) (hp : p.StrictStiff)
    (hcos : Real.cos p.design.initialTwist ≠ 0) : p.stiffnessMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos p.stiffnessMatrix_isHermitian fun x hx ↦ ?_
  have hd := hp.admissible.design_admissible
  have hN : 0 < (p.design.numVertices : ℝ) := Nat.cast_pos.mpr hd.numVertices_pos
  have hka := mul_pos hN hp.ka_pos; have hkb := mul_pos hN hp.kb_pos
  have hkpsi : 0 ≤ 2 * (p.design.numVertices : ℝ) * p.kpsi := by
    have := hp.kpsi_pos.le; positivity
  have hq : star x ⬝ᵥ p.stiffnessMatrix.mulVec x =
      (p.design.numVertices : ℝ) * p.ka * (p.design.gradA₀ 0 * x 0 + p.design.gradA₀ 1 * x 1) ^ 2 +
        (p.design.numVertices : ℝ) * p.kb *
          (p.design.gradB₀ 0 * x 0 + p.design.gradB₀ 1 * x 1) ^ 2 +
        2 * (p.design.numVertices : ℝ) * p.kpsi *
          (p.design.gradPsi₀ 0 * x 0 + p.design.gradPsi₀ 1 * x 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, stiffnessCoeff11, stiffnessCoeff12,
      stiffnessCoeff22]; ring
  rw [hq]
  have hdet := p.design.det_gradA₀_gradB₀_ne_zero hd hcos
  have hne : p.design.gradA₀ 0 * x 0 + p.design.gradA₀ 1 * x 1 ≠ 0 ∨
      p.design.gradB₀ 0 * x 0 + p.design.gradB₀ 1 * x 1 ≠ 0 := by
    by_contra hcon; rw [not_or, not_ne_iff, not_ne_iff] at hcon
    have hx0 : (p.design.gradA₀ 0 * p.design.gradB₀ 1 -
        p.design.gradA₀ 1 * p.design.gradB₀ 0) * x 0 = 0 := by
      linear_combination p.design.gradB₀ 1 * hcon.1 - p.design.gradA₀ 1 * hcon.2
    have hx1 : (p.design.gradA₀ 0 * p.design.gradB₀ 1 -
        p.design.gradA₀ 1 * p.design.gradB₀ 0) * x 1 = 0 := by
      linear_combination p.design.gradA₀ 0 * hcon.2 - p.design.gradB₀ 0 * hcon.1
    apply hx; ext i; fin_cases i
    · exact (mul_eq_zero.mp hx0).resolve_left hdet
    · exact (mul_eq_zero.mp hx1).resolve_left hdet
  have h3 := mul_nonneg hkpsi (sq_nonneg (p.design.gradPsi₀ 0 * x 0 + p.design.gradPsi₀ 1 * x 1))
  rcases hne with ha | hb
  · linarith [mul_pos hka (sq_pos_of_ne_zero ha),
      mul_nonneg hkb.le (sq_nonneg (p.design.gradB₀ 0 * x 0 + p.design.gradB₀ 1 * x 1))]
  · linarith [mul_nonneg hka.le (sq_nonneg (p.design.gradA₀ 0 * x 0 + p.design.gradA₀ 1 * x 1)),
      mul_pos hkb (sq_pos_of_ne_zero hb)]

private lemma denom_zero_ne (d : KreslingDesign) (hp : d.inwardProjection 0 ≠ 0) :
    d.radius ^ 2 * (Real.cos (Real.pi / d.numVertices) - Real.cos (0 + d.initialTwist)) ^ 2 +
      (d.initialHeight - 0) ^ 2 ≠ 0 := by
  rw [denom_eq_inward_sq_add_height_sq]
  exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)).ne'

private lemma inward_sq_add_height_sq_zero_ne (d : KreslingDesign) (hp : d.inwardProjection 0 ≠ 0) :
    d.inwardProjection 0 ^ 2 + d.height 0 ^ 2 ≠ 0 :=
  (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)).ne'

private lemma force_u_scaled_hasDerivAt (p : TrussCellParams) (c : ℝ)
    (ha : 0 < p.design.creaseLengthA 0 0) (hb : 0 < p.design.creaseLengthB 0 0)
    (hp : p.design.inwardProjection 0 ≠ 0) :
    HasDerivAt (fun u ↦ p.ka * p.design.numVertices * (u - p.design.initialHeight) *
        (1 - p.design.creaseLengthA 0 0 / p.design.creaseLengthA u 0) +
      p.kb * p.design.numVertices * (u - p.design.initialHeight) *
        (1 - p.design.creaseLengthB 0 0 / p.design.creaseLengthB u 0) +
      2 * p.kpsi * p.design.numVertices * p.design.radius * c *
        (p.design.foldingAngle 0 0 - p.design.foldingAngle u 0) *
        (Real.cos (Real.pi / p.design.numVertices) - Real.cos (0 + p.design.initialTwist)) /
        (p.design.radius ^ 2 * (Real.cos (Real.pi / p.design.numVertices) -
          Real.cos (0 + p.design.initialTwist)) ^ 2 + (p.design.initialHeight - u) ^ 2))
      (p.design.numVertices * p.ka * p.design.gradA₀ 0 ^ 2 +
        p.design.numVertices * p.kb * p.design.gradB₀ 0 ^ 2 +
        2 * p.design.numVertices * p.kpsi * c * p.design.gradPsi₀ 0 ^ 2) 0 := by
  have hA := creaseLengthA_hasDerivAt p.design (hasDerivAt_id' 0) (hasDerivAt_const 0 0) ha
  have hB := creaseLengthB_hasDerivAt p.design (hasDerivAt_id' 0) (hasDerivAt_const 0 0) hb
  have hP := foldingAngle_hasDerivAt p.design (hasDerivAt_id' 0) (hasDerivAt_const 0 0) hp
  have h3 := equilibrium_threeTerm_hasDerivAt hA ha.ne' hB hb.ne' hP
    (fun u ↦ p.ka * p.design.numVertices * (u - p.design.initialHeight))
    (fun u ↦ p.kb * p.design.numVertices * (u - p.design.initialHeight))
    (fun _ ↦ 2 * p.kpsi * p.design.numVertices * p.design.radius * c *
      (Real.cos (Real.pi / p.design.numVertices) - Real.cos (0 + p.design.initialTwist)))
    (fun u ↦ p.design.radius ^ 2 * (Real.cos (Real.pi / p.design.numVertices) -
      Real.cos (0 + p.design.initialTwist)) ^ 2 + (p.design.initialHeight - u) ^ 2)
    (by fun_prop) (by fun_prop) (differentiableAt_const _) (by fun_prop)
    (denom_zero_ne p.design hp)
  refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by ring)).congr_deriv ?_
  have ha0 := ha.ne'; have hb0 := hb.ne'
  have hP0 : p.design.inwardProjection 0 = p.design.radius *
      (Real.cos (Real.pi / p.design.numVertices) - Real.cos p.design.initialTwist) := by
    rw [KreslingDesign.inwardProjection_def, zero_add]
  have hden0 : (p.design.radius * (Real.cos (Real.pi / p.design.numVertices) -
      Real.cos p.design.initialTwist)) ^ 2 + p.design.initialHeight ^ 2 ≠ 0 := by
    simpa [← hP0] using inward_sq_add_height_sq_zero_ne p.design hp
  rw [denom_eq_inward_sq_add_height_sq, KreslingDesign.height_zero]
  simp only [KreslingDesign.gradA₀_zero, KreslingDesign.gradB₀_zero, KreslingDesign.gradPsi₀_zero,
    zero_add, mul_one, mul_zero, add_zero, hP0]
  field_simp [ha0, hb0, hden0]; ring

/-- Exact axial-axial derivative of `restoringForce` at equilibrium equals `stiffnessCoeff11`. -/
theorem hasDerivAt_restoringForce_u_zero (p : TrussCellParams)
    (ha : 0 < p.design.creaseLengthA 0 0) (hb : 0 < p.design.creaseLengthB 0 0)
    (hp : p.design.inwardProjection 0 ≠ 0) :
    HasDerivAt (fun u ↦ p.restoringForce u 0) p.stiffnessCoeff11 0 := by
  simpa [restoringForce, stiffnessCoeff11] using force_u_scaled_hasDerivAt p 1 ha hb hp

/-- Exact axial-rotational derivative of `restoringForce` at equilibrium equals
`stiffnessCoeff12`. -/
theorem hasDerivAt_restoringForce_phi_zero (p : TrussCellParams)
    (ha : 0 < p.design.creaseLengthA 0 0) (hb : 0 < p.design.creaseLengthB 0 0)
    (hp : p.design.inwardProjection 0 ≠ 0) :
    HasDerivAt (fun φ ↦ p.restoringForce 0 φ) p.stiffnessCoeff12 0 := by
  have hA := creaseLengthA_hasDerivAt p.design (hasDerivAt_const 0 0) (hasDerivAt_id' 0) ha
  have hB := creaseLengthB_hasDerivAt p.design (hasDerivAt_const 0 0) (hasDerivAt_id' 0) hb
  have hP := foldingAngle_hasDerivAt p.design (hasDerivAt_const 0 0) (hasDerivAt_id' 0) hp
  have h3 := equilibrium_threeTerm_hasDerivAt hA ha.ne' hB hb.ne' hP
    (fun _ ↦ p.ka * p.design.numVertices * (0 - p.design.initialHeight))
    (fun _ ↦ p.kb * p.design.numVertices * (0 - p.design.initialHeight))
    (fun φ ↦ 2 * p.kpsi * p.design.numVertices * p.design.radius *
      (Real.cos (Real.pi / p.design.numVertices) - Real.cos (φ + p.design.initialTwist)))
    (fun φ ↦ p.design.radius ^ 2 * (Real.cos (Real.pi / p.design.numVertices) -
      Real.cos (φ + p.design.initialTwist)) ^ 2 + (p.design.initialHeight - 0) ^ 2)
    (differentiableAt_const _) (differentiableAt_const _) (by fun_prop) (by fun_prop)
    (denom_zero_ne p.design hp)
  refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun φ ↦
    by simp [restoringForce]; ring)).congr_deriv ?_
  have ha0 := ha.ne'; have hb0 := hb.ne'
  have hP0 : p.design.inwardProjection 0 = p.design.radius *
      (Real.cos (Real.pi / p.design.numVertices) - Real.cos p.design.initialTwist) := by
    rw [KreslingDesign.inwardProjection_def, zero_add]
  have hden0 : (p.design.radius * (Real.cos (Real.pi / p.design.numVertices) -
      Real.cos p.design.initialTwist)) ^ 2 + p.design.initialHeight ^ 2 ≠ 0 := by
    simpa [← hP0] using inward_sq_add_height_sq_zero_ne p.design hp
  rw [denom_eq_inward_sq_add_height_sq, KreslingDesign.height_zero]
  simp only [stiffnessCoeff12, KreslingDesign.gradA₀_zero, KreslingDesign.gradA₀_one,
    KreslingDesign.gradB₀_zero, KreslingDesign.gradB₀_one, KreslingDesign.gradPsi₀_zero,
    KreslingDesign.gradPsi₀_one, zero_add, mul_one, mul_zero, hP0]
  field_simp [ha0, hb0, hden0]; ring

/-- Exact rotational-axial derivative of `restoringTorque` at equilibrium equals
`stiffnessCoeff12`. -/
theorem hasDerivAt_restoringTorque_u_zero (p : TrussCellParams)
    (ha : 0 < p.design.creaseLengthA 0 0) (hb : 0 < p.design.creaseLengthB 0 0)
    (hp : p.design.inwardProjection 0 ≠ 0) :
    HasDerivAt (fun u ↦ p.restoringTorque u 0) p.stiffnessCoeff12 0 := by
  have hA := creaseLengthA_hasDerivAt p.design (hasDerivAt_id' 0) (hasDerivAt_const 0 0) ha
  have hB := creaseLengthB_hasDerivAt p.design (hasDerivAt_id' 0) (hasDerivAt_const 0 0) hb
  have hP := foldingAngle_hasDerivAt p.design (hasDerivAt_id' 0) (hasDerivAt_const 0 0) hp
  have h3 := equilibrium_threeTerm_hasDerivAt hA ha.ne' hB hb.ne' hP
    (fun _ ↦ p.ka * p.design.numVertices * p.design.radius ^ 2 *
      Real.sin (0 + p.design.initialTwist - Real.pi / p.design.numVertices))
    (fun _ ↦ p.kb * p.design.numVertices * p.design.radius ^ 2 *
      Real.sin (0 + p.design.initialTwist + Real.pi / p.design.numVertices))
    (fun u ↦ 2 * p.kpsi * p.design.numVertices * p.design.radius *
      Real.sin (0 + p.design.initialTwist) * (p.design.initialHeight - u))
    (fun u ↦ p.design.radius ^ 2 * (Real.cos (Real.pi / p.design.numVertices) -
      Real.cos (0 + p.design.initialTwist)) ^ 2 + (p.design.initialHeight - u) ^ 2)
    (differentiableAt_const _) (differentiableAt_const _) (by fun_prop) (by fun_prop)
    (denom_zero_ne p.design hp)
  refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
    by simp [restoringTorque]; ring)).congr_deriv ?_
  have ha0 := ha.ne'; have hb0 := hb.ne'; have hden0 := inward_sq_add_height_sq_zero_ne p.design hp
  rw [denom_eq_inward_sq_add_height_sq, KreslingDesign.height_zero]
  simp only [stiffnessCoeff12, KreslingDesign.gradA₀_zero, KreslingDesign.gradA₀_one,
    KreslingDesign.gradB₀_zero, KreslingDesign.gradB₀_one, KreslingDesign.gradPsi₀_zero,
    KreslingDesign.gradPsi₀_one, zero_add, sub_zero, mul_one, mul_zero, add_zero]
  field_simp [ha0, hb0, hden0]; ring

/-- Exact rotational-rotational derivative of `restoringTorque` at equilibrium equals
`stiffnessCoeff22`. -/
theorem hasDerivAt_restoringTorque_phi_zero (p : TrussCellParams)
    (ha : 0 < p.design.creaseLengthA 0 0) (hb : 0 < p.design.creaseLengthB 0 0)
    (hp : p.design.inwardProjection 0 ≠ 0) :
    HasDerivAt (fun φ ↦ p.restoringTorque 0 φ) p.stiffnessCoeff22 0 := by
  have hA := creaseLengthA_hasDerivAt p.design (hasDerivAt_const 0 0) (hasDerivAt_id' 0) ha
  have hB := creaseLengthB_hasDerivAt p.design (hasDerivAt_const 0 0) (hasDerivAt_id' 0) hb
  have hP := foldingAngle_hasDerivAt p.design (hasDerivAt_const 0 0) (hasDerivAt_id' 0) hp
  have h3 := equilibrium_threeTerm_hasDerivAt hA ha.ne' hB hb.ne' hP
    (fun φ ↦ p.ka * p.design.numVertices * p.design.radius ^ 2 *
      Real.sin (φ + p.design.initialTwist - Real.pi / p.design.numVertices))
    (fun φ ↦ p.kb * p.design.numVertices * p.design.radius ^ 2 *
      Real.sin (φ + p.design.initialTwist + Real.pi / p.design.numVertices))
    (fun φ ↦ 2 * p.kpsi * p.design.numVertices * p.design.radius *
      Real.sin (φ + p.design.initialTwist) * (p.design.initialHeight - 0))
    (fun φ ↦ p.design.radius ^ 2 * (Real.cos (Real.pi / p.design.numVertices) -
      Real.cos (φ + p.design.initialTwist)) ^ 2 + (p.design.initialHeight - 0) ^ 2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (denom_zero_ne p.design hp)
  refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun φ ↦
    by simp [restoringTorque]; ring)).congr_deriv ?_
  have ha0 := ha.ne'; have hb0 := hb.ne'; have hden0 := inward_sq_add_height_sq_zero_ne p.design hp
  rw [denom_eq_inward_sq_add_height_sq, KreslingDesign.height_zero]
  simp only [stiffnessCoeff22, KreslingDesign.gradA₀_one, KreslingDesign.gradB₀_one,
    KreslingDesign.gradPsi₀_one, zero_add, sub_zero, mul_one, mul_zero]
  field_simp [ha0, hb0, hden0]; ring

@[simp] theorem stiffnessCoeff11_mirror (p : TrussCellParams) :
    p.mirror.stiffnessCoeff11 = p.stiffnessCoeff11 := by
  simp only [stiffnessCoeff11, mirror_design, KreslingDesign.mirror_numVertices, mirror_ka,
    mirror_kb, mirror_kpsi, KreslingDesign.gradA₀_mirror_zero, KreslingDesign.gradB₀_mirror_zero,
    KreslingDesign.gradPsi₀_mirror_zero]; ring

@[simp] theorem stiffnessCoeff12_mirror (p : TrussCellParams) :
    p.mirror.stiffnessCoeff12 = -p.stiffnessCoeff12 := by
  simp only [stiffnessCoeff12, mirror_design, KreslingDesign.mirror_numVertices, mirror_ka,
    mirror_kb, mirror_kpsi, KreslingDesign.gradA₀_mirror_zero, KreslingDesign.gradA₀_mirror_one,
    KreslingDesign.gradB₀_mirror_zero, KreslingDesign.gradB₀_mirror_one,
    KreslingDesign.gradPsi₀_mirror_zero, KreslingDesign.gradPsi₀_mirror_one]; ring

@[simp] theorem stiffnessCoeff22_mirror (p : TrussCellParams) :
    p.mirror.stiffnessCoeff22 = p.stiffnessCoeff22 := by
  simp only [stiffnessCoeff22, mirror_design, KreslingDesign.mirror_numVertices, mirror_ka,
    mirror_kb, mirror_kpsi, KreslingDesign.gradA₀_mirror_one, KreslingDesign.gradB₀_mirror_one,
    KreslingDesign.gradPsi₀_mirror_one]; ring
end Stiffness

section LinearizedForces

/-- Linearized axial force `L_F(δu, δφ) = \alpha_{11} δu + \alpha_{12} δφ`. -/
@[expose] noncomputable def linearForce (p : TrussCellParams) (δu δφ : ℝ) : ℝ :=
  p.stiffnessCoeff11 * δu + p.stiffnessCoeff12 * δφ

/-- Linearized rotational torque `L_T(δu, δφ) = \alpha_{12} δu + \alpha_{22} δφ`. -/
@[expose] noncomputable def linearTorque (p : TrussCellParams) (δu δφ : ℝ) : ℝ :=
  p.stiffnessCoeff12 * δu + p.stiffnessCoeff22 * δφ

@[simp] theorem linearForce_mirror (p : TrussCellParams) (δu δφ : ℝ) :
    p.mirror.linearForce δu δφ = p.stiffnessCoeff11 * δu - p.stiffnessCoeff12 * δφ := by
  simp [linearForce, stiffnessCoeff11_mirror p, stiffnessCoeff12_mirror p, sub_eq_add_neg]

@[simp] theorem linearTorque_mirror (p : TrussCellParams) (δu δφ : ℝ) :
    p.mirror.linearTorque δu δφ = -p.stiffnessCoeff12 * δu + p.stiffnessCoeff22 * δφ := by
  simp [linearTorque, stiffnessCoeff12_mirror p, stiffnessCoeff22_mirror p]
end LinearizedForces
end TrussCellParams

/-! ### Linearized Unit-Cell Equations of Motion (Eqs. 16–19) -/

section LinearizedUnitCell

/-- Equivalence between alternating-chirality `(p, p.mirror)` linearized force/torque balance
and Eqs. (16)–(19) with `\beta_{11} = \alpha_{11}`, `\beta_{12} = -\alpha_{12}`,
`\beta_{21} = -\alpha_{21}`, and `\beta_{22} = \alpha_{22}`. -/
theorem linearizedCellPairEOM_iff (p : TrussCellParams) (m j : ℝ)
    (u1 u2 φ1 φ2 uDDot1 uDDot2 φDDot1 φDDot2 : ℤ → ℝ → ℝ) (n : ℤ) (t : ℝ) :
    (m * uDDot1 n t + p.linearForce (u1 n t - u2 n t) (φ1 n t - φ2 n t) -
        p.mirror.linearForce (u2 (n - 1) t - u1 n t) (φ2 (n - 1) t - φ1 n t) = 0 ∧
      m * uDDot2 n t + p.mirror.linearForce (u2 n t - u1 (n + 1) t) (φ2 n t - φ1 (n + 1) t) -
        p.linearForce (u1 n t - u2 n t) (φ1 n t - φ2 n t) = 0 ∧
      j * φDDot1 n t + p.linearTorque (u1 n t - u2 n t) (φ1 n t - φ2 n t) -
        p.mirror.linearTorque (u2 (n - 1) t - u1 n t) (φ2 (n - 1) t - φ1 n t) = 0 ∧
      j * φDDot2 n t + p.mirror.linearTorque (u2 n t - u1 (n + 1) t) (φ2 n t - φ1 (n + 1) t) -
        p.linearTorque (u1 n t - u2 n t) (φ1 n t - φ2 n t) = 0) ↔
      (m * uDDot1 n t - p.stiffnessCoeff11 * (u2 n t - u1 n t) -
        p.mirror.stiffnessCoeff11 * (u2 (n - 1) t - u1 n t) - p.stiffnessCoeff12 *
        (φ2 n t - φ1 n t) - p.mirror.stiffnessCoeff12 * (φ2 (n - 1) t - φ1 n t) = 0 ∧
      m * uDDot2 n t - p.stiffnessCoeff11 * (u1 n t - u2 n t) - p.mirror.stiffnessCoeff11 *
        (u1 (n + 1) t - u2 n t) - p.stiffnessCoeff12 * (φ1 n t - φ2 n t) -
        p.mirror.stiffnessCoeff12 * (φ1 (n + 1) t - φ2 n t) = 0 ∧
      j * φDDot1 n t - p.stiffnessCoeff12 * (u2 n t - u1 n t) - p.mirror.stiffnessCoeff12 *
        (u2 (n - 1) t - u1 n t) - p.stiffnessCoeff22 * (φ2 n t - φ1 n t) -
        p.mirror.stiffnessCoeff22 * (φ2 (n - 1) t - φ1 n t) = 0 ∧
      j * φDDot2 n t - p.stiffnessCoeff12 * (u1 n t - u2 n t) - p.mirror.stiffnessCoeff12 *
        (u1 (n + 1) t - u2 n t) - p.stiffnessCoeff22 * (φ1 n t - φ2 n t) -
        p.mirror.stiffnessCoeff22 * (φ1 (n + 1) t - φ2 n t) = 0) := by
  simp only [TrussCellParams.linearForce, TrussCellParams.linearTorque,
    TrussCellParams.stiffnessCoeff11_mirror, TrussCellParams.stiffnessCoeff12_mirror,
    TrussCellParams.stiffnessCoeff22_mirror]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
end LinearizedUnitCell

/-! ### Concrete Table I & II Instance, Line 359 Verification, and Literal Eqs. (14)–(15) Erratum -/

section PaperTrussInstance

/-- Concrete truss cell parameters from Appendix A, Tables I and II. -/
@[expose] noncomputable def paperTrussCell : TrussCellParams :=
  ⟨chainCellDesign, 588 / 10000, 677 / 10000000, 6055, 3743, 7277 / 1000000⟩
theorem admissible_paperTrussCell : paperTrussCell.Admissible :=
  ⟨admissible_chainCellDesign, by norm_num [paperTrussCell], by norm_num [paperTrussCell],
    by norm_num [paperTrussCell], by norm_num [paperTrussCell], by norm_num [paperTrussCell]⟩
theorem strictStiff_paperTrussCell : paperTrussCell.StrictStiff :=
  ⟨admissible_paperTrussCell, by norm_num [paperTrussCell], by norm_num [paperTrussCell],
    by norm_num [paperTrussCell], inwardProjection_pos_chainCellDesign.ne'⟩
theorem stiffnessMatrix_posDef_paperTrussCell : paperTrussCell.stiffnessMatrix.PosDef := by
  refine paperTrussCell.stiffnessMatrix_posDef strictStiff_paperTrussCell ?_
  have htw : paperTrussCell.design.initialTwist = 70 * Real.pi / 180 := rfl
  rw [htw]; have hpi := Real.pi_pos
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'

private lemma sqrt3_mem_Ioo : Real.sqrt 3 ∈ Set.Ioo (173205 / 100000) (173206 / 100000) := by
  refine ⟨Real.lt_sqrt_of_sq_lt (by norm_num), ?_⟩
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma cubic_strictMonoOn {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h2 : t₂ ≤ 1 / 2) (hlt : t₁ < t₂) :
    3 * t₁ - 4 * t₁ ^ 3 < 3 * t₂ - 4 * t₂ ^ 3 := by
  have hdiff : (3 * t₂ - 4 * t₂ ^ 3) - (3 * t₁ - 4 * t₁ ^ 3) =
      (t₂ - t₁) * (3 - 4 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2)) := by ring
  have hsq : t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 < 3 / 4 := by nlinarith
  linarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < 3 - 4 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2))]

private lemma sin_pi_div_nine_mem_Ioo :
    Real.sin (Real.pi / 9) ∈ Set.Ioo (34202 / 100000) (34203 / 100000) := by
  have hpi := Real.pi_pos
  have hs0 : 0 ≤ Real.sin (Real.pi / 9) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hs1 : Real.sin (Real.pi / 9) ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact (Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith : Real.pi / 9 < Real.pi / 6)).le
  have htr : 3 * Real.sin (Real.pi / 9) - 4 * Real.sin (Real.pi / 9) ^ 3 = Real.sqrt 3 / 2 := by
    rw [← Real.sin_three_mul, show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hcub : Real.sqrt 3 / 2 ≤ 3 * (34202 / 100000 : ℝ) - 4 * (34202 / 100000) ^ 3 := by
      rw [← htr]
      exact hle.eq_or_lt.elim (fun h ↦ by rw [h])
        (fun h ↦ (cubic_strictMonoOn hs0 (by norm_num) h).le)
    have hpos : 0 ≤ Real.sqrt 3 / 2 := by positivity
    have : 3 ≤ 4 * (3 * (34202 / 100000 : ℝ) - 4 * (34202 / 100000) ^ 3) ^ 2 := by nlinarith
    norm_num at this
  · by_contra hle; push Not at hle
    have hcub : 3 * (34203 / 100000 : ℝ) - 4 * (34203 / 100000) ^ 3 ≤ Real.sqrt 3 / 2 := by
      rw [← htr]
      exact hle.eq_or_lt.elim (fun h ↦ by rw [h])
        (fun h ↦ (cubic_strictMonoOn (by norm_num) hs1 h).le)
    have : 4 * (3 * (34203 / 100000 : ℝ) - 4 * (34203 / 100000) ^ 3) ^ 2 ≤ 3 := by nlinarith
    norm_num at this

private lemma cos_pi_div_nine_mem_Ioo :
    Real.cos (Real.pi / 9) ∈ Set.Ioo (9396 / 10000) (9397 / 10000) := by
  have hs := sin_pi_div_nine_mem_Ioo; have hpi := Real.pi_pos
  have hc0 : 0 < Real.cos (Real.pi / 9) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcs : Real.cos (Real.pi / 9) ^ 2 = 1 - Real.sin (Real.pi / 9) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 9)]
  have hs2 := sq_nonneg_mem_Ioo (by norm_num) hs
  have hlo : (9396 / 10000 : ℝ) ^ 2 < Real.cos (Real.pi / 9) ^ 2 := by linarith [hs2.2]
  have hhi : Real.cos (Real.pi / 9) ^ 2 < (9397 / 10000 : ℝ) ^ 2 := by linarith [hs2.1]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma paper_cell_geom_identities :
    Real.cos (70 * Real.pi / 180) = Real.sin (Real.pi / 9) ∧
      Real.sin (70 * Real.pi / 180) = Real.cos (Real.pi / 9) ∧
      Real.sin (70 * Real.pi / 180 / 2 - Real.pi / (2 * 6)) = Real.sin (Real.pi / 9) ∧
      Real.sin (70 * Real.pi / 180 - Real.pi / 6) =
        2 * Real.sin (Real.pi / 9) * Real.cos (Real.pi / 9) ∧
      Real.sin (70 * Real.pi / 180 + Real.pi / 6) =
        Real.cos (Real.pi / 9) * (Real.sqrt 3 / 2) + Real.sin (Real.pi / 9) * (1 / 2) ∧
      Real.sin (70 * Real.pi / 180 / 2 + Real.pi / (2 * 6)) ^ 2 =
        (1 - (Real.sin (Real.pi / 9) * (Real.sqrt 3 / 2) -
          Real.cos (Real.pi / 9) * (1 / 2))) / 2 := by
  have h1 : 70 * Real.pi / 180 = Real.pi / 2 - Real.pi / 9 := by ring
  have hc : Real.cos (70 * Real.pi / 180) = Real.sin (Real.pi / 9) := by
    rw [h1, Real.cos_pi_div_two_sub]
  have hs : Real.sin (70 * Real.pi / 180) = Real.cos (Real.pi / 9) := by
    rw [h1, Real.sin_pi_div_two_sub]
  refine ⟨hc, hs, by rw [show 70 * Real.pi / 180 / 2 - Real.pi / (2 * 6) = Real.pi / 9 by ring],
    by rw [show 70 * Real.pi / 180 - Real.pi / 6 = 2 * (Real.pi / 9) by ring, Real.sin_two_mul],
    by rw [Real.sin_add, hs, hc, Real.cos_pi_div_six, Real.sin_pi_div_six], ?_⟩
  have hcos100 : Real.cos (70 * Real.pi / 180 + Real.pi / 6) =
      Real.sin (Real.pi / 9) * (Real.sqrt 3 / 2) - Real.cos (Real.pi / 9) * (1 / 2) := by
    rw [Real.cos_add, hc, hs, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hhalf : 2 * Real.sin (70 * Real.pi / 180 / 2 + Real.pi / (2 * 6)) ^ 2 =
      1 - Real.cos (70 * Real.pi / 180 + Real.pi / 6) := by
    have h := Real.cos_two_mul (70 * Real.pi / 180 / 2 + Real.pi / (2 * 6))
    rw [show 2 * (70 * Real.pi / 180 / 2 + Real.pi / (2 * 6)) =
        70 * Real.pi / 180 + Real.pi / 6 by ring] at h
    linarith [Real.sin_sq_add_cos_sq (70 * Real.pi / 180 / 2 + Real.pi / (2 * 6))]
  linarith

private lemma paper_cell_vals :
    paperTrussCell.design.numVertices = 6 ∧ paperTrussCell.design.radius = 36 / 1000 ∧
      paperTrussCell.design.initialHeight = 30 / 1000 ∧
      paperTrussCell.design.initialTwist = 70 * Real.pi / 180 ∧
      paperTrussCell.ka = 6055 ∧ paperTrussCell.kb = 3743 ∧ paperTrussCell.kpsi = 7277 / 1000000 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma paper_cell_basic_intervals :
    paperTrussCell.design.creaseLengthA 0 0 ^ 2 ∈
        Set.Ioo (150641 / 100000000) (150645 / 100000000) ∧
      paperTrussCell.design.creaseLengthB 0 0 ^ 2 ∈
        Set.Ioo (394194 / 100000000) (394211 / 100000000) ∧
      paperTrussCell.design.inwardProjection 0 ∈
        Set.Ioo (188638 / 10000000) (188644 / 10000000) ∧
      paperTrussCell.design.inwardProjection 0 ^ 2 + paperTrussCell.design.initialHeight ^ 2 ∈
        Set.Ioo (125584 / 100000000) (125587 / 100000000) := by
  have hs := sin_pi_div_nine_mem_Ioo; have hc := cos_pi_div_nine_mem_Ioo; have hq := sqrt3_mem_Ioo
  obtain ⟨hN, hR, hh0, htw, _, _, _⟩ := paper_cell_vals
  obtain ⟨hc70, _, hs20, _, _, hs50⟩ := paper_cell_geom_identities
  have ha0 : paperTrussCell.design.creaseLengthA 0 0 ^ 2 =
      (30 / 1000 : ℝ) ^ 2 + 4 * (36 / 1000) ^ 2 * Real.sin (Real.pi / 9) ^ 2 := by
    rw [KreslingDesign.creaseLengthA_sq, KreslingDesign.height_zero]
    simp only [hN, hR, hh0, htw, Nat.cast_ofNat, zero_div, zero_add, hs20]
  have hb0 : paperTrussCell.design.creaseLengthB 0 0 ^ 2 =
      (30 / 1000 : ℝ) ^ 2 + 4 * (36 / 1000) ^ 2 *
        ((1 - (Real.sin (Real.pi / 9) * (Real.sqrt 3 / 2) -
          Real.cos (Real.pi / 9) * (1 / 2))) / 2) := by
    rw [KreslingDesign.creaseLengthB_sq, KreslingDesign.height_zero]
    simp only [hN, hR, hh0, htw, Nat.cast_ofNat, zero_div, zero_add, hs50]
  have hP_iv : paperTrussCell.design.inwardProjection 0 ∈
      Set.Ioo (188638 / 10000000) (188644 / 10000000) := by
    rw [KreslingDesign.inwardProjection_def]
    simp only [hN, hR, htw, Nat.cast_ofNat, zero_add, Real.cos_pi_div_six, hc70]
    exact ⟨by linarith [hq.1, hs.2], by linarith [hq.2, hs.1]⟩
  have hP2 := sq_nonneg_mem_Ioo (by norm_num) hP_iv; have hs2 := sq_nonneg_mem_Ioo (by norm_num) hs
  have hmul := mul_nonneg_mem_Ioo (by norm_num) (by norm_num) hs
    (⟨by linarith [hq.1], by linarith [hq.2]⟩ :
      Real.sqrt 3 / 2 ∈ Set.Ioo (173205 / 200000 : ℝ) (173206 / 200000))
  refine ⟨?_, ?_, hP_iv, ?_⟩
  · rw [ha0]; exact ⟨by linarith [hs2.1], by linarith [hs2.2]⟩
  · rw [hb0]; exact ⟨by linarith [hmul.2, hc.1], by linarith [hmul.1, hc.2]⟩
  · rw [hh0]; exact ⟨by linarith [hP2.1], by linarith [hP2.2]⟩

private lemma paper_sin40_sin100_intervals :
    Real.sin (paperTrussCell.design.initialTwist - Real.pi / 6) ∈
        Set.Ioo (2 * (34202 / 100000) * (9396 / 10000))
          (2 * (34203 / 100000) * (9397 / 10000)) ∧
      Real.sin (paperTrussCell.design.initialTwist + Real.pi / 6) ∈
        Set.Ioo ((9396 / 10000) * (173205 / 200000) + 34202 / 200000)
          ((9397 / 10000) * (173206 / 200000) + 34203 / 200000) := by
  have hs := sin_pi_div_nine_mem_Ioo; have hc := cos_pi_div_nine_mem_Ioo; have hq := sqrt3_mem_Ioo
  obtain ⟨_, _, _, htw, _, _, _⟩ := paper_cell_vals
  obtain ⟨_, _, _, hsin40, hsin100, _⟩ := paper_cell_geom_identities
  have hm1 := mul_nonneg_mem_Ioo (by norm_num) (by norm_num) hs hc
  have hm2 := mul_nonneg_mem_Ioo (by norm_num) (by norm_num) hc
    (⟨by linarith [hq.1], by linarith [hq.2]⟩ :
      Real.sqrt 3 / 2 ∈ Set.Ioo (173205 / 200000 : ℝ) (173206 / 200000))
  rw [htw, hsin40, hsin100]
  exact ⟨⟨by linarith [hm1.1], by linarith [hm1.2]⟩, ⟨by linarith [hm2.1, hs.1],
    by linarith [hm2.2, hs.2]⟩⟩

private lemma paper_stiffnessCoeff11_scaled_bounds (c : ℝ) :
    let val := (paperTrussCell.design.numVertices : ℝ) * paperTrussCell.ka *
        paperTrussCell.design.gradA₀ 0 ^ 2 +
      (paperTrussCell.design.numVertices : ℝ) * paperTrussCell.kb *
        paperTrussCell.design.gradB₀ 0 ^ 2 +
      2 * (paperTrussCell.design.numVertices : ℝ) * paperTrussCell.kpsi * c *
        paperTrussCell.design.gradPsi₀ 0 ^ 2
    (c = 1 → val ∈ Set.Ioo 26851 26854) ∧
      (c = paperTrussCell.design.initialHeight → val < 26835) := by
  obtain ⟨ha2, hb2, hP, hden⟩ := paper_cell_basic_intervals
  obtain ⟨hN, _, hh0, _, hka, hkb, hkpsi⟩ := paper_cell_vals
  have h1 := const_div_pos_mem_Ioo (by norm_num : (0 : ℝ) < (30 / 1000) ^ 2) (by norm_num) ha2
  have h2 := const_div_pos_mem_Ioo (by norm_num : (0 : ℝ) < (30 / 1000) ^ 2) (by norm_num) hb2
  have h3 := div_pos_mem_Ioo (by norm_num) (by norm_num)
    (sq_nonneg_mem_Ioo (by norm_num) hP) (sq_nonneg_mem_Ioo (by norm_num) hden)
  rw [← show paperTrussCell.design.gradA₀ 0 ^ 2 = (30 / 1000 : ℝ) ^ 2 /
      paperTrussCell.design.creaseLengthA 0 0 ^ 2 by rw [KreslingDesign.gradA₀_zero, hh0, div_pow,
        neg_sq]] at h1
  rw [← show paperTrussCell.design.gradB₀ 0 ^ 2 = (30 / 1000 : ℝ) ^ 2 /
      paperTrussCell.design.creaseLengthB 0 0 ^ 2 by rw [KreslingDesign.gradB₀_zero, hh0, div_pow,
        neg_sq]] at h2
  rw [← show paperTrussCell.design.gradPsi₀ 0 ^ 2 = paperTrussCell.design.inwardProjection 0 ^ 2 /
      (paperTrussCell.design.inwardProjection 0 ^ 2 + paperTrussCell.design.initialHeight ^ 2) ^ 2
      by rw [KreslingDesign.gradPsi₀_zero, div_pow, neg_sq]] at h3
  have ht1 := scale_Ioo_bounds (6 * 6055) (217046 / 10) (217054 / 10) (by norm_num) h1
    (by norm_num) (by norm_num)
  have ht2 := scale_Ioo_bounds (6 * 3743) (51272 / 10) (51276 / 10) (by norm_num) h2
    (by norm_num) (by norm_num)
  have ht3 := scale_Ioo_bounds (2 * 6 * (7277 / 1000000)) (197 / 10) (198 / 10) (by norm_num) h3
    (by norm_num) (by norm_num)
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · subst hc; simp only [hN, hka, hkb, hkpsi, Nat.cast_ofNat, mul_one]
    exact ⟨by linarith [ht1.1, ht2.1, ht3.1], by linarith [ht1.2, ht2.2, ht3.2]⟩
  · rw [hc, hh0]; simp only [hN, hka, hkb, hkpsi, Nat.cast_ofNat]
    have ht3_lit : 2 * 6 * (7277 / 1000000) * (30 / 1000) *
        paperTrussCell.design.gradPsi₀ 0 ^ 2 < 1 := by linarith [ht3.2]
    linarith [ht1.2, ht2.2, ht3_lit]

/-- Numerical verification matching line 359 (`\alpha_{11} = 26850` N/m). -/
theorem stiffnessCoeff11_paperTrussCell_mem :
    paperTrussCell.stiffnessCoeff11 ∈ Set.Ioo 26851 26854 := by
  simpa [TrussCellParams.stiffnessCoeff11] using (paper_stiffnessCoeff11_scaled_bounds 1).1 rfl

/-- Numerical verification matching line 359 (`\alpha_{12} = -819.8` N/rad). -/
theorem stiffnessCoeff12_paperTrussCell_mem :
    paperTrussCell.stiffnessCoeff12 ∈ Set.Ioo (-821) (-819) := by
  have hc := cos_pi_div_nine_mem_Ioo; obtain ⟨ha2, hb2, hP, hden⟩ := paper_cell_basic_intervals
  obtain ⟨hs40, hs100⟩ := paper_sin40_sin100_intervals
  obtain ⟨_, hs70, _, _, _, _⟩ := paper_cell_geom_identities
  obtain ⟨hN, hR, hh0, htw, hka, hkb, hkpsi⟩ := paper_cell_vals
  have hqA := div_pos_mem_Ioo (by norm_num) (by norm_num) hs40 ha2
  have hqB := div_pos_mem_Ioo (by norm_num) (by norm_num) hs100 hb2
  have hPsin : paperTrussCell.design.inwardProjection 0 *
        Real.sin paperTrussCell.design.initialTwist ∈
      Set.Ioo ((188638 / 10000000) * (9396 / 10000)) ((188644 / 10000000) * (9397 / 10000)) := by
    rw [htw, hs70]; exact mul_nonneg_mem_Ioo (by norm_num) (by norm_num) hP hc
  have hqP := div_pos_mem_Ioo (by norm_num) (by norm_num) hPsin
    (sq_nonneg_mem_Ioo (by norm_num) hden)
  have hden' : paperTrussCell.design.inwardProjection 0 ^ 2 + (30 / 1000 : ℝ) ^ 2 ≠ 0 := by
    positivity
  have hexpr : paperTrussCell.stiffnessCoeff12 =
      -6 * 6055 * (30 / 1000) * (36 / 1000) ^ 2 * (Real.sin (paperTrussCell.design.initialTwist -
          Real.pi / 6) / paperTrussCell.design.creaseLengthA 0 0 ^ 2) -
        6 * 3743 * (30 / 1000) * (36 / 1000) ^ 2 * (Real.sin (paperTrussCell.design.initialTwist +
          Real.pi / 6) / paperTrussCell.design.creaseLengthB 0 0 ^ 2) +
        2 * 6 * (7277 / 1000000) * (36 / 1000) * (30 / 1000) *
          (paperTrussCell.design.inwardProjection 0 * Real.sin paperTrussCell.design.initialTwist /
            (paperTrussCell.design.inwardProjection 0 ^ 2 +
              paperTrussCell.design.initialHeight ^ 2) ^ 2) := by
    have ha0 := (admissible_chainCellDesign.creaseLengthA_zero_pos 0).ne'
    have hb0 := (admissible_chainCellDesign.creaseLengthB_zero_pos 0).ne'
    rw [TrussCellParams.stiffnessCoeff12, KreslingDesign.gradA₀_zero, KreslingDesign.gradA₀_one,
      KreslingDesign.gradB₀_zero, KreslingDesign.gradB₀_one,
      KreslingDesign.gradPsi₀_zero, KreslingDesign.gradPsi₀_one, hN, hR, hh0, hka, hkb, hkpsi]
    simp only [Nat.cast_ofNat]; field_simp [ha0, hb0, hden']; ring
  rw [hexpr]
  have t1 := scale_Ioo_bounds (6 * 6055 * (30 / 1000) * (36 / 1000) ^ 2) (6026 / 10) (6028 / 10)
    (by norm_num) hqA (by norm_num) (by norm_num)
  have t2 := scale_Ioo_bounds (6 * 3743 * (30 / 1000) * (36 / 1000) ^ 2) (2181 / 10) (2182 / 10)
    (by norm_num) hqB (by norm_num) (by norm_num)
  have t3 := scale_Ioo_bounds (2 * 6 * (7277 / 1000000) * (36 / 1000) * (30 / 1000))
    (105 / 100) (107 / 100) (by norm_num) hqP (by norm_num) (by norm_num)
  exact ⟨by linarith [t1.2, t2.2, t3.1], by linarith [t1.1, t2.1, t3.2]⟩

/-- Numerical verification matching line 359 (`\alpha_{22} = 26.07` N·m/rad). -/
theorem stiffnessCoeff22_paperTrussCell_mem :
    paperTrussCell.stiffnessCoeff22 ∈ Set.Ioo (2605 / 100) (2610 / 100) := by
  have hc := cos_pi_div_nine_mem_Ioo; obtain ⟨ha2, hb2, _, hden⟩ := paper_cell_basic_intervals
  obtain ⟨hs40, hs100⟩ := paper_sin40_sin100_intervals
  obtain ⟨_, hs70, _, _, _, _⟩ := paper_cell_geom_identities
  obtain ⟨hN, hR, hh0, htw, hka, hkb, hkpsi⟩ := paper_cell_vals
  have hqA := div_pos_mem_Ioo (by norm_num) (by norm_num) (sq_nonneg_mem_Ioo (by norm_num) hs40) ha2
  have hqB := div_pos_mem_Ioo (by norm_num) (by norm_num)
    (sq_nonneg_mem_Ioo (by norm_num) hs100) hb2
  have hc2 : Real.sin paperTrussCell.design.initialTwist ^ 2 ∈
      Set.Ioo ((9396 / 10000) ^ 2) ((9397 / 10000) ^ 2) := by
    rw [htw, hs70]; exact sq_nonneg_mem_Ioo (by norm_num) hc
  have hqP := div_pos_mem_Ioo (by norm_num) (by norm_num) hc2 (sq_nonneg_mem_Ioo (by norm_num) hden)
  have hden' : paperTrussCell.design.inwardProjection 0 ^ 2 + (30 / 1000 : ℝ) ^ 2 ≠ 0 := by
    positivity
  have hexpr : paperTrussCell.stiffnessCoeff22 =
      6 * 6055 * (36 / 1000) ^ 4 * (Real.sin (paperTrussCell.design.initialTwist -
          Real.pi / 6) ^ 2 / paperTrussCell.design.creaseLengthA 0 0 ^ 2) +
        6 * 3743 * (36 / 1000) ^ 4 * (Real.sin (paperTrussCell.design.initialTwist +
          Real.pi / 6) ^ 2 / paperTrussCell.design.creaseLengthB 0 0 ^ 2) +
        2 * 6 * (7277 / 1000000) * (36 / 1000) ^ 2 * (30 / 1000) ^ 2 *
          (Real.sin paperTrussCell.design.initialTwist ^ 2 /
            (paperTrussCell.design.inwardProjection 0 ^ 2 +
              paperTrussCell.design.initialHeight ^ 2) ^ 2) := by
    have ha0 := (admissible_chainCellDesign.creaseLengthA_zero_pos 0).ne'
    have hb0 := (admissible_chainCellDesign.creaseLengthB_zero_pos 0).ne'
    rw [TrussCellParams.stiffnessCoeff22, KreslingDesign.gradA₀_one, KreslingDesign.gradB₀_one,
      KreslingDesign.gradPsi₀_one, hN, hR, hh0, hka, hkb, hkpsi]
    simp only [Nat.cast_ofNat]; field_simp [ha0, hb0, hden']
  rw [hexpr]
  have t1 := scale_Ioo_bounds (6 * 6055 * (36 / 1000) ^ 4) (1673 / 100) (1674 / 100)
    (by norm_num) hqA (by norm_num) (by norm_num)
  have t2 := scale_Ioo_bounds (6 * 3743 * (36 / 1000) ^ 4) (927 / 100) (929 / 100)
    (by norm_num) hqB (by norm_num) (by norm_num)
  have t3 := scale_Ioo_bounds (2 * 6 * (7277 / 1000000) * (36 / 1000) ^ 2 * (30 / 1000) ^ 2)
    (56 / 1000) (58 / 1000) (by norm_num) hqP (by norm_num) (by norm_num)
  exact ⟨by linarith [t1.1, t2.1, t3.1], by linarith [t1.2, t2.2, t3.2]⟩

/-- Disproof of the literal Eq. (14) linear stiffness on `paperTrussCell`. -/
theorem deriv_restoringForceLiteral_u_zero_lt :
    deriv (fun u ↦ paperTrussCell.restoringForceLiteral u 0) 0 < 26835 ∧
      (26835 : ℝ) < 26850 ∧ (26850 : ℝ) < paperTrussCell.stiffnessCoeff11 := by
  have hd := admissible_chainCellDesign
  have hderiv :
      HasDerivAt (fun u ↦ paperTrussCell.restoringForceLiteral u 0)
        ((paperTrussCell.design.numVertices : ℝ) * paperTrussCell.ka *
            paperTrussCell.design.gradA₀ 0 ^ 2 +
          (paperTrussCell.design.numVertices : ℝ) * paperTrussCell.kb *
            paperTrussCell.design.gradB₀ 0 ^ 2 +
          2 * (paperTrussCell.design.numVertices : ℝ) * paperTrussCell.kpsi *
            paperTrussCell.design.initialHeight * paperTrussCell.design.gradPsi₀ 0 ^ 2) 0 := by
    simpa [TrussCellParams.restoringForceLiteral] using
      TrussCellParams.force_u_scaled_hasDerivAt paperTrussCell paperTrussCell.design.initialHeight
        (hd.creaseLengthA_zero_pos 0) (hd.creaseLengthB_zero_pos 0)
        inwardProjection_pos_chainCellDesign.ne'
  have hlt := (paper_stiffnessCoeff11_scaled_bounds paperTrussCell.design.initialHeight).2 rfl
  refine ⟨?_, by norm_num, by linarith [stiffnessCoeff11_paperTrussCell_mem.1]⟩
  rw [hderiv.deriv]; simpa [mul_assoc] using hlt

/-- Disproof of literal Eq. (14) on `paperTrussCell`: `restoringForceLiteral paperTrussCell` is
not the axial derivative of `paperTrussCell.potentialEnergy`. -/
theorem restoringForceLiteral_ne_deriv_potentialEnergy :
    paperTrussCell.restoringForceLiteral ≠
      fun δu δφ ↦ deriv (fun u ↦ paperTrussCell.potentialEnergy u δφ) δu := by
  intro heq
  have hfn : (fun u ↦ paperTrussCell.restoringForceLiteral u 0) =
      fun u ↦ paperTrussCell.restoringForce u 0 := by
    ext u; obtain ⟨hN, hR', _, htw, _, _, _⟩ := paper_cell_vals; have hpi := Real.pi_pos
    have hR : paperTrussCell.design.radius ≠ 0 := by rw [hR']; norm_num
    have hsinA : 0 < Real.sin (0 / 2 + paperTrussCell.design.initialTwist / 2 -
        Real.pi / (2 * paperTrussCell.design.numVertices)) := by
      rw [hN, htw]; norm_num; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsinB : 0 < Real.sin (0 / 2 + paperTrussCell.design.initialTwist / 2 +
        Real.pi / (2 * paperTrussCell.design.numVertices)) := by
      rw [hN, htw]; norm_num; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [congrFun (congrFun heq u) 0, (paperTrussCell.hasDerivAt_potentialEnergy_u u 0
      ((paperTrussCell.design.creaseLengthA_pos_iff u 0).mpr (Or.inr (mul_ne_zero hR hsinA.ne')))
      ((paperTrussCell.design.creaseLengthB_pos_iff u 0).mpr (Or.inr (mul_ne_zero hR hsinB.ne')))
      inwardProjection_pos_chainCellDesign.ne').deriv]
  have hd := admissible_chainCellDesign
  have heq_deriv : deriv (fun u ↦ paperTrussCell.restoringForceLiteral u 0) 0 =
      paperTrussCell.stiffnessCoeff11 := by
    rw [hfn, (paperTrussCell.hasDerivAt_restoringForce_u_zero (hd.creaseLengthA_zero_pos 0)
      (hd.creaseLengthB_zero_pos 0) inwardProjection_pos_chainCellDesign.ne').deriv]
  obtain ⟨h1, h2, h3⟩ := deriv_restoringForceLiteral_u_zero_lt
  linarith

/-- Disproof of literal Eq. (15) on `paperTrussCell`: `restoringTorqueLiteral paperTrussCell` is
not the rotational derivative of `paperTrussCell.potentialEnergy`. -/
theorem restoringTorqueLiteral_ne_deriv_potentialEnergy :
    paperTrussCell.restoringTorqueLiteral ≠
      fun δu δφ ↦ deriv (fun φ ↦ paperTrussCell.potentialEnergy δu φ) δφ := by
  intro heq
  obtain ⟨hN, _, hh0, htw, _, _, hkpsi⟩ := paper_cell_vals
  have hpi := Real.pi_pos; have hd := admissible_chainCellDesign
  have hR_pos : 0 < paperTrussCell.design.radius := hd.radius_pos
  have hP20_pos : 0 < paperTrussCell.design.inwardProjection (20 * Real.pi / 180) := by
    rw [KreslingDesign.inwardProjection_pos_iff hR_pos, htw, hN]; simp only [Nat.cast_ofNat]
    rw [show 20 * Real.pi / 180 + 70 * Real.pi / 180 = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.cos_pi_div_six]; positivity
  have hval : paperTrussCell.restoringTorqueLiteral 0 (20 * Real.pi / 180) =
      paperTrussCell.restoringTorque 0 (20 * Real.pi / 180) := by
    rw [congrFun (congrFun heq 0) (20 * Real.pi / 180),
      (paperTrussCell.hasDerivAt_potentialEnergy_phi 0 (20 * Real.pi / 180)
        (hd.creaseLengthA_zero_pos _) (hd.creaseLengthB_zero_pos _) hP20_pos.ne').deriv]
  have hk_term : 2 * paperTrussCell.kpsi * paperTrussCell.design.numVertices *
      paperTrussCell.design.radius * (paperTrussCell.design.initialHeight - 1) *
      (paperTrussCell.design.foldingAngle 0 0 -
        paperTrussCell.design.foldingAngle 0 (20 * Real.pi / 180)) *
      Real.sin (20 * Real.pi / 180 + paperTrussCell.design.initialTwist) *
      (paperTrussCell.design.initialHeight - 0) /
      (paperTrussCell.design.radius ^ 2 * (Real.cos (Real.pi / paperTrussCell.design.numVertices) -
          Real.cos (20 * Real.pi / 180 + paperTrussCell.design.initialTwist)) ^ 2 +
        (paperTrussCell.design.initialHeight - 0) ^ 2) = 0 := by
    calc _ = paperTrussCell.restoringTorqueLiteral 0 (20 * Real.pi / 180) -
          paperTrussCell.restoringTorque 0 (20 * Real.pi / 180) := by
          rw [TrussCellParams.restoringTorqueLiteral, TrussCellParams.restoringTorque]; ring
      _ = 0 := sub_eq_zero.mpr hval
  have hsin90 : Real.sin (20 * Real.pi / 180 + paperTrussCell.design.initialTwist) = 1 := by
    rw [htw, show 20 * Real.pi / 180 + 70 * Real.pi / 180 = Real.pi / 2 by ring,
      Real.sin_pi_div_two]
  have hpsi_gt : paperTrussCell.design.foldingAngle 0 (20 * Real.pi / 180) <
      paperTrussCell.design.foldingAngle 0 0 := by
    rw [KreslingDesign.foldingAngle_def, KreslingDesign.foldingAngle_def, Real.arctan_lt_arctan_iff]
    refine div_lt_div_of_pos_left hd.height_zero_pos inwardProjection_pos_chainCellDesign ?_
    rw [KreslingDesign.inwardProjection_def, KreslingDesign.inwardProjection_def, htw]
    refine mul_lt_mul_of_pos_left (sub_lt_sub_left ?_ _) hR_pos
    rw [show 20 * Real.pi / 180 + 70 * Real.pi / 180 = Real.pi / 2 by ring, Real.cos_pi_div_two]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rcases div_eq_zero_iff.mp hk_term with hnum | hden
  · rw [hsin90] at hnum
    refine absurd hnum (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) hR_pos.ne') ?_)
      (sub_pos.mpr hpsi_gt).ne') one_ne_zero) ?_)
    · rw [hkpsi]; norm_num
    · rw [hN]; norm_num
    · rw [hh0]; norm_num
    · rw [hh0]; norm_num
  · exact absurd hden (by rw [hh0]; positivity)
end PaperTrussInstance
end Papers.arxiv_2303_04323
