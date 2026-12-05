module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Periodic discrete Darboux transforms", arXiv:2307.02649 (arXiv:2307.02649v1),
   https://arxiv.org/abs/2307.02649v1, DOI: https://doi.org/10.1016/j.difgeo.2023.102065.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02649.QuaternionsAndProjectiveLine

/-!
# Conformal Spheres, Indefinite Hermitian Forms, and Quaternionic Cross-Ratio

Conformal $3$-spheres, conformal $2$-spheres, elliptic sphere pencils, conformal circles, and the
quaternionic cross-ratio in $\mathbb{HP}^1 = \mathbb{P}(\mathbb{H}^2)$ under standard Lean axioms,
supporting the formalization of Cho, Leschke, and Ogata, *Periodic discrete Darboux transforms*
(`arXiv:2307.02649v1`).

## Main declarations

- **Indefinite Hermitian form and conformal $3$-spheres and $2$-spheres**:
  `Papers.arxiv_2307_02649.quatHermForm`, `Papers.arxiv_2307_02649.transformedHermForm`,
  `Papers.arxiv_2307_02649.stdThreeSphere`, `Papers.arxiv_2307_02649.diagI`,
  `Papers.arxiv_2307_02649.stdTwoSphere`,
  `Papers.arxiv_2307_02649.IsConformalThreeSphere`,
  `Papers.arxiv_2307_02649.IsConformalTwoSphere`,
  `Papers.arxiv_2307_02649.exists_inter_conformalThreeSpheres_of_isConformalTwoSphere`,
  `Papers.arxiv_2307_02649.affineHyperplaneThreeSphere`,
  `Papers.arxiv_2307_02649.euclideanThreeSphere`,
  `Papers.arxiv_2307_02649.complexPlaneTwoSphere`,
  `Papers.arxiv_2307_02649.exists_conformalTwoSphere_supset_jkUnitCircle_and_mem`.
- **Quaternionic cross-ratio, discrete Riccati equivalence, and concircularity**:
  `Papers.arxiv_2307_02649.quatCrossRatio`,
  `Papers.arxiv_2307_02649.norm_quatCrossRatio`,
  `Papers.arxiv_2307_02649.quatCrossRatio_eq_real_iff`,
  `Papers.arxiv_2307_02649.IsConformalCircle`,
  `Papers.arxiv_2307_02649.exists_conformalCircle_of_quatCrossRatio_real`.

## Source correspondence

Corresponds to `discreteDarboux.tex` (`arXiv:2307.02649v1`):
- §2: indefinite Hermitian form on $\mathbb{H}^2$, conformal $3$-spheres and
  $2$-spheres in $\mathbb{HP}^1$, elliptic sphere pencil decomposition, and $2$-sphere containment
  of the unit circle plus an arbitrary initial point.
- §3: quaternionic cross-ratio, equivalence with the
  discrete Riccati equation, and concircularity of real cross-ratio quadruples.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_02649

open Metric MulOpposite Set Topology
open Quaternion (quatI quatJ quatK quatI_mul_quatI quatJ_mul_quatI quatK_mul_quatJ)
open scoped LinearAlgebra.Projectivization OnePoint Quaternion RealInnerProductSpace RightActions

/-! ### 1. Indefinite Hermitian form and conformal $3$-spheres and $2$-spheres in $\mathbb{HP}^1$ -/

/-- The indefinite quaternionic Hermitian form $(u, v) = \overline{u_0} v_1 + \overline{u_1} v_0$
on $\mathbb{H}^2$. -/
def quatHermForm (u v : Fin 2 → ℍ[ℝ]) : ℍ[ℝ] := star (u 0) * v 1 + star (u 1) * v 0
theorem quatHermForm_def (u v : Fin 2 → ℍ[ℝ]) :
    quatHermForm u v = star (u 0) * v 1 + star (u 1) * v 0 := by rfl
@[simp, grind =] theorem quatHermForm_pair (a b c d : ℍ[ℝ]) :
    quatHermForm ![a, b] ![c, d] = star a * d + star b * c := by rfl
@[simp] theorem quatHermForm_zero_left (v : Fin 2 → ℍ[ℝ]) : quatHermForm 0 v = 0 := by
  simp [quatHermForm]
@[simp] theorem quatHermForm_zero_right (u : Fin 2 → ℍ[ℝ]) : quatHermForm u 0 = 0 := by
  simp [quatHermForm]
/-- `quatHermForm` is additive in its first argument. -/
theorem quatHermForm_add_left (u₁ u₂ v : Fin 2 → ℍ[ℝ]) :
    quatHermForm (u₁ + u₂) v = quatHermForm u₁ v + quatHermForm u₂ v := by
  simp only [quatHermForm, Pi.add_apply, star_add, add_mul]; abel
/-- `quatHermForm` is additive in its second argument. -/
theorem quatHermForm_add_right (u v₁ v₂ : Fin 2 → ℍ[ℝ]) :
    quatHermForm u (v₁ + v₂) = quatHermForm u v₁ + quatHermForm u v₂ := by
  simp only [quatHermForm, Pi.add_apply, mul_add]; abel
@[simp] theorem quatHermForm_neg_left (u v : Fin 2 → ℍ[ℝ]) :
    quatHermForm (-u) v = -quatHermForm u v := by
  simp only [quatHermForm, Pi.neg_apply, star_neg, neg_mul]; abel
@[simp] theorem quatHermForm_neg_right (u v : Fin 2 → ℍ[ℝ]) :
    quatHermForm u (-v) = -quatHermForm u v := by
  simp only [quatHermForm, Pi.neg_apply, mul_neg]; abel
/-- `quatHermForm` preserves subtraction in its first argument. -/
theorem quatHermForm_sub_left (u₁ u₂ v : Fin 2 → ℍ[ℝ]) :
    quatHermForm (u₁ - u₂) v = quatHermForm u₁ v - quatHermForm u₂ v := by
  rw [sub_eq_add_neg, quatHermForm_add_left, quatHermForm_neg_left, sub_eq_add_neg]
/-- `quatHermForm` preserves subtraction in its second argument. -/
theorem quatHermForm_sub_right (u v₁ v₂ : Fin 2 → ℍ[ℝ]) :
    quatHermForm u (v₁ - v₂) = quatHermForm u v₁ - quatHermForm u v₂ := by
  rw [sub_eq_add_neg, quatHermForm_add_right, quatHermForm_neg_right, sub_eq_add_neg]
/-- Conjugate symmetry of `quatHermForm`: $(v, u) = \overline{(u, v)}$. -/
theorem quatHermForm_comm_star (u v : Fin 2 → ℍ[ℝ]) :
    quatHermForm v u = star (quatHermForm u v) := by
  simp only [quatHermForm, star_add, star_mul, star_star]; exact add_comm _ _
@[simp, grind =] theorem star_quatHermForm (u v : Fin 2 → ℍ[ℝ]) :
    star (quatHermForm u v) = quatHermForm v u := (quatHermForm_comm_star u v).symm
@[simp, grind =] theorem quatHermForm_op_smul (u v : Fin 2 → ℍ[ℝ]) (p q : ℍ[ℝ]) :
    quatHermForm (u <• p) (v <• q) = star p * quatHermForm u v * q := by
  simp only [quatHermForm, Pi.smul_apply, op_smul_eq_mul, star_mul, mul_add, add_mul, mul_assoc]
/-- Left-argument right-scalar law $(u p, v) = \bar{p} (u, v)$. -/
theorem quatHermForm_op_smul_left (u v : Fin 2 → ℍ[ℝ]) (p : ℍ[ℝ]) :
    quatHermForm (u <• p) v = star p * quatHermForm u v := by
  simpa using quatHermForm_op_smul u v p 1
/-- Right-argument right-scalar law $(u, v q) = (u, v) q$. -/
theorem quatHermForm_op_smul_right (u v : Fin 2 → ℍ[ℝ]) (q : ℍ[ℝ]) :
    quatHermForm u (v <• q) = quatHermForm u v * q := by simpa using quatHermForm_op_smul u v 1 q
/-- Diagonal formula $(u, u) = 2\,\mathrm{Re}(\overline{u_0} u_1)$. -/
theorem quatHermForm_self_eq_two_re (u : Fin 2 → ℍ[ℝ]) :
    quatHermForm u u = ((2 * (star (u 0) * u 1).re : ℝ) : ℍ[ℝ]) := by
  have h : star (u 1) * u 0 = star (star (u 0) * u 1) := by simp
  rw [quatHermForm_def, h, add_star_self_eq_two_re]
/-- Every diagonal value $(u, u)$ of `quatHermForm` is real. -/
theorem quatHermForm_self_eq_re (u : Fin 2 → ℍ[ℝ]) :
    quatHermForm u u = (((quatHermForm u u).re : ℝ) : ℍ[ℝ]) := by
  rw [quatHermForm_self_eq_two_re, Quaternion.re_coe]
@[simp, grind =] theorem quatHermForm_eVec_self : quatHermForm eVec eVec = 0 := by
  simp [quatHermForm]
@[simp, grind =] theorem quatHermForm_eVec_affineLift (x : ℍ[ℝ]) :
    quatHermForm eVec (affineLift x) = 1 := by simp [quatHermForm]
@[simp, grind =] theorem quatHermForm_affineLift_eVec (x : ℍ[ℝ]) :
    quatHermForm (affineLift x) eVec = 1 := by simp [quatHermForm]
/-- Off-diagonal pairing $(\psi(x), \psi(y)) = \bar{x} + y$. -/
theorem quatHermForm_affineLift_other (x y : ℍ[ℝ]) :
    quatHermForm (affineLift x) (affineLift y) = star x + y := by simp [quatHermForm]
@[simp, grind =] theorem quatHermForm_affineLift_self (x : ℍ[ℝ]) :
    quatHermForm (affineLift x) (affineLift x) = ((2 * x.re : ℝ) : ℍ[ℝ]) := by
  simpa [quatHermForm] using star_add_self_eq_two_re x
/-- A lift $\psi(x)$ is isotropic for `quatHermForm` iff $x \in \mathrm{Im}\,\mathbb{H}$. -/
@[grind =] theorem quatHermForm_affineLift_self_eq_zero_iff (x : ℍ[ℝ]) :
    quatHermForm (affineLift x) (affineLift x) = 0 ↔ x ∈ pureQuat := by
  rw [quatHermForm_affineLift_self, ← Quaternion.coe_zero, Quaternion.coe_inj, mul_eq_zero,
    mem_pureQuat_iff]; simp
/-- Nonzero right scalar multiples preserve isotropy for `quatHermForm`. -/
@[grind =] theorem quatHermForm_op_smul_self_eq_zero_iff (u : Fin 2 → ℍ[ℝ])
    {q : ℍ[ℝ]} (hq : q ≠ 0) :
    quatHermForm (u <• q) (u <• q) = 0 ↔ quatHermForm u u = 0 := by
  rw [quatHermForm_op_smul, mul_eq_zero, mul_eq_zero]; simp [hq, star_eq_zero.not.2 hq]
/-- For $x \in \mathrm{Im}\,\mathbb{H}$, $(\mathcal{G}(x)(\alpha, \beta)^T,
\mathcal{G}(x)(\alpha, \beta)^T) = \bar{\alpha}\beta + \bar{\beta}\alpha$. -/
theorem quatHermForm_curveGauge_self_of_mem_pureQuat {x : ℍ[ℝ]} (hx : x ∈ pureQuat)
    (α β : ℍ[ℝ]) :
    quatHermForm (curveGauge x ![α, β]) (curveGauge x ![α, β]) = star α * β + star β * α := by
  rw [curveGauge_pair_eq_linearComb, quatHermForm_add_left, quatHermForm_add_right,
    quatHermForm_add_right, quatHermForm_op_smul, quatHermForm_op_smul, quatHermForm_op_smul,
    quatHermForm_op_smul, quatHermForm_eVec_self, quatHermForm_eVec_affineLift,
    quatHermForm_affineLift_eVec, (quatHermForm_affineLift_self_eq_zero_iff x).2 hx]; simp
/-- For $y \in \mathrm{Im}\,\mathbb{H}$, $(\psi(y), \mathcal{G}(x)(\alpha, \beta)^T) =
\alpha + (x - y)\beta$. -/
theorem quatHermForm_affineLift_curveGauge_of_mem_pureQuat {y : ℍ[ℝ]}
    (x : ℍ[ℝ]) (hy : y ∈ pureQuat) (α β : ℍ[ℝ]) :
    quatHermForm (affineLift y) (curveGauge x ![α, β]) = α + (x - y) * β := by
  rw [curveGauge_pair_eq_linearComb, quatHermForm_add_right, quatHermForm_op_smul_right,
    quatHermForm_op_smul_right, quatHermForm_affineLift_eVec, quatHermForm_affineLift_other,
    star_eq_neg_of_mem_pureQuat hy, one_mul, sub_eq_add_neg, add_comm x (-y)]

section TransformedHermForm
variable (M : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]))

/-- Pullback $(u, v)_M := (M u, M v)$ of `quatHermForm` along $M$. -/
def transformedHermForm (u v : Fin 2 → ℍ[ℝ]) : ℍ[ℝ] := quatHermForm (M u) (M v)
theorem transformedHermForm_def (u v : Fin 2 → ℍ[ℝ]) :
    transformedHermForm M u v = quatHermForm (M u) (M v) := by rfl
@[simp] theorem transformedHermForm_zero_left (v : Fin 2 → ℍ[ℝ]) :
    transformedHermForm M 0 v = 0 := by simp [transformedHermForm]
@[simp] theorem transformedHermForm_zero_right (u : Fin 2 → ℍ[ℝ]) :
    transformedHermForm M u 0 = 0 := by simp [transformedHermForm]
/-- `transformedHermForm M` is additive in its first argument. -/
theorem transformedHermForm_add_left (u₁ u₂ v : Fin 2 → ℍ[ℝ]) :
    transformedHermForm M (u₁ + u₂) v =
      transformedHermForm M u₁ v + transformedHermForm M u₂ v := by
  rw [transformedHermForm_def, map_add, quatHermForm_add_left]; rfl
/-- `transformedHermForm M` is additive in its second argument. -/
theorem transformedHermForm_add_right (u v₁ v₂ : Fin 2 → ℍ[ℝ]) :
    transformedHermForm M u (v₁ + v₂) =
      transformedHermForm M u v₁ + transformedHermForm M u v₂ := by
  rw [transformedHermForm_def, map_add, quatHermForm_add_right]; rfl
/-- Conjugate symmetry of `transformedHermForm M`. -/
theorem transformedHermForm_comm_star (u v : Fin 2 → ℍ[ℝ]) :
    transformedHermForm M v u = star (transformedHermForm M u v) :=
  quatHermForm_comm_star (M u) (M v)
@[simp, grind =] theorem star_transformedHermForm (u v : Fin 2 → ℍ[ℝ]) :
    star (transformedHermForm M u v) = transformedHermForm M v u :=
  (transformedHermForm_comm_star M u v).symm
@[simp, grind =] theorem transformedHermForm_op_smul (u v : Fin 2 → ℍ[ℝ]) (p q : ℍ[ℝ]) :
    transformedHermForm M (u <• p) (v <• q) = star p * transformedHermForm M u v * q := by
  rw [transformedHermForm_def, M.map_smul (op p) u, M.map_smul (op q) v, quatHermForm_op_smul]; rfl
/-- Left-argument right-scalar law $(u p, v)_M = \bar{p} (u, v)_M$. -/
theorem transformedHermForm_op_smul_left (u v : Fin 2 → ℍ[ℝ]) (p : ℍ[ℝ]) :
    transformedHermForm M (u <• p) v = star p * transformedHermForm M u v := by
  simpa using transformedHermForm_op_smul M u v p 1
/-- Right-argument right-scalar law $(u, v q)_M = (u, v)_M q$. -/
theorem transformedHermForm_op_smul_right (u v : Fin 2 → ℍ[ℝ]) (q : ℍ[ℝ]) :
    transformedHermForm M u (v <• q) = transformedHermForm M u v * q := by
  simpa using transformedHermForm_op_smul M u v 1 q
/-- Diagonal values of `transformedHermForm M` are real. -/
theorem transformedHermForm_self_eq_re (u : Fin 2 → ℍ[ℝ]) :
    transformedHermForm M u u = (((transformedHermForm M u u).re : ℝ) : ℍ[ℝ]) :=
  quatHermForm_self_eq_re (M u)
/-- Adding an off-diagonal pairing to its swapped partner extracts twice its real part. -/
theorem transformedHermForm_add_swap (u v : Fin 2 → ℍ[ℝ]) :
    transformedHermForm M u v + transformedHermForm M v u =
      ((2 * (transformedHermForm M u v).re : ℝ) : ℍ[ℝ]) := by
  rw [transformedHermForm_comm_star M u v, add_star_self_eq_two_re]
/-- Nonzero right scalar multiples preserve isotropy for `transformedHermForm M`. -/
@[grind =] theorem transformedHermForm_op_smul_self_eq_zero_iff
    (u : Fin 2 → ℍ[ℝ]) {q : ℍ[ℝ]} (hq : q ≠ 0) :
    transformedHermForm M (u <• q) (u <• q) = 0 ↔ transformedHermForm M u u = 0 := by
  rw [transformedHermForm_op_smul, mul_eq_zero, mul_eq_zero]; simp [hq, star_eq_zero.not.2 hq]
@[simp, grind =] theorem transformedHermForm_rep_mk_eq_zero_iff {v : Fin 2 → ℍ[ℝ]} (hv : v ≠ 0) :
    transformedHermForm M (Projectivization.mk ℍ[ℝ]ᵐᵒᵖ v hv).rep
        (Projectivization.mk ℍ[ℝ]ᵐᵒᵖ v hv).rep = 0 ↔ transformedHermForm M v v = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℍ[ℝ]ᵐᵒᵖ v hv
  have hq : (a : ℍ[ℝ]ᵐᵒᵖ).unop ≠ 0 := (MulOpposite.unop_ne_zero_iff (a : ℍ[ℝ]ᵐᵒᵖ)).2 a.ne_zero
  rw [Units.smul_def, ← op_unop (a : ℍ[ℝ]ᵐᵒᵖ)] at ha
  rw [← ha, transformedHermForm_op_smul_self_eq_zero_iff M v hq]
/-- Projective membership in the isotropic locus of `transformedHermForm M` is independent of the
chosen homogeneous representative. -/
theorem mk_mem_zeroLocus_transformedHermForm_iff {v : Fin 2 → ℍ[ℝ]} (hv : v ≠ 0) :
    Projectivization.mk ℍ[ℝ]ᵐᵒᵖ v hv ∈
        {p : QuatProjLine | transformedHermForm M p.rep p.rep = 0} ↔
      transformedHermForm M v v = 0 := transformedHermForm_rep_mk_eq_zero_iff M hv
end TransformedHermForm

/-- The standard conformal $3$-sphere $\mathrm{Im}\,\mathbb{H} \cup \{\infty\} \subseteq
\mathbb{HP}^1$, defined as the isotropic locus of `quatHermForm`. -/
def stdThreeSphere : Set QuatProjLine := {p | quatHermForm p.rep p.rep = 0}
theorem stdThreeSphere_def : stdThreeSphere = {p | quatHermForm p.rep p.rep = 0} := by rfl
@[simp, grind =] theorem mk_mem_stdThreeSphere_iff {v : Fin 2 → ℍ[ℝ]} (hv : v ≠ 0) :
    Projectivization.mk ℍ[ℝ]ᵐᵒᵖ v hv ∈ stdThreeSphere ↔ quatHermForm v v = 0 :=
  transformedHermForm_rep_mk_eq_zero_iff (LinearEquiv.refl ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) hv
@[simp, grind =] theorem affineChartPt_mem_stdThreeSphere_iff (x : ℍ[ℝ]) :
    affineChartPt x ∈ stdThreeSphere ↔ x ∈ pureQuat := by
  rw [affineChartPt_def, mk_mem_stdThreeSphere_iff, quatHermForm_affineLift_self_eq_zero_iff]
@[simp] theorem inftyPt_mem_stdThreeSphere : inftyPt ∈ stdThreeSphere := by
  rw [inftyPt_def, mk_mem_stdThreeSphere_iff, quatHermForm_eVec_self]
/-- Set decomposition $\mathrm{stdThreeSphere} = \mathrm{Im}\,\mathbb{H} \cup \{\infty\}$. -/
theorem stdThreeSphere_eq_union :
    stdThreeSphere = (affineChartPt '' (pureQuat : Set ℍ[ℝ])) ∪ {inftyPt} := by
  ext p; rcases eq_inftyPt_or_exists_affineChartPt p with rfl | ⟨x, rfl⟩ <;> simp

/-- The diagonal right-$\mathbb{H}$-linear automorphism $(v_0, v_1)^T \mapsto
(\mathbf{i} v_0, v_1)^T$ rotating $\mathrm{Im}\,\mathbb{H}$ to cut out `jkPlane`. -/
def diagI : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) :=
  quatDiagEquiv quatI_ne_zero one_ne_zero
theorem diagI_def (v : Fin 2 → ℍ[ℝ]) : diagI v = ![quatI * v 0, v 1] := by simp [diagI]
@[simp, grind =] theorem diagI_smul_affineChartPt (x : ℍ[ℝ]) :
    diagI • affineChartPt x = affineChartPt (quatI * x) := by
  simpa [diagI] using quatDiagEquiv_smul_affineChartPt quatI_ne_zero one_ne_zero x
@[simp, grind =] theorem diagI_smul_inftyPt : diagI • inftyPt = inftyPt :=
  quatDiagEquiv_smul_inftyPt quatI_ne_zero one_ne_zero

/-- The standard conformal $2$-sphere $(\mathrm{Span}_{\mathbb{R}}\{\mathbf{j}, \mathbf{k}\}) \cup
\{\infty\} \subseteq \mathbb{HP}^1$. -/
def stdTwoSphere : Set QuatProjLine := {p | p ∈ stdThreeSphere ∧ diagI • p ∈ stdThreeSphere}
theorem stdTwoSphere_def :
    stdTwoSphere = {p | p ∈ stdThreeSphere ∧ diagI • p ∈ stdThreeSphere} := by rfl
/-- Membership in `stdTwoSphere` holds iff both $p$ and $\mathrm{diagI} \cdot p$ lie in
`stdThreeSphere`. -/
@[grind =] theorem mem_stdTwoSphere_iff (p : QuatProjLine) :
    p ∈ stdTwoSphere ↔ p ∈ stdThreeSphere ∧ diagI • p ∈ stdThreeSphere := by rfl
@[simp, grind =] theorem affineChartPt_mem_stdTwoSphere_iff (x : ℍ[ℝ]) :
    affineChartPt x ∈ stdTwoSphere ↔ x ∈ jkPlane := by simp [mem_stdTwoSphere_iff]
@[simp] theorem inftyPt_mem_stdTwoSphere : inftyPt ∈ stdTwoSphere := by simp [mem_stdTwoSphere_iff]
/-- Set decomposition $\mathrm{stdTwoSphere} = \mathrm{jkPlane} \cup \{\infty\}$. -/
theorem stdTwoSphere_eq_union :
    stdTwoSphere = (affineChartPt '' (jkPlane : Set ℍ[ℝ])) ∪ {inftyPt} := by
  ext p; rcases eq_inftyPt_or_exists_affineChartPt p with rfl | ⟨x, rfl⟩ <;> simp

/-- A subset $S \subseteq \mathbb{HP}^1$ is a conformal $3$-sphere if it is the isotropic zero
locus of `transformedHermForm M` for a right-$\mathbb{H}$-linear automorphism $M$. -/
def IsConformalThreeSphere (S : Set QuatProjLine) : Prop :=
  ∃ M : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]),
    S = {p | transformedHermForm M p.rep p.rep = 0}
theorem isConformalThreeSphere_iff (S : Set QuatProjLine) :
    IsConformalThreeSphere S ↔
      ∃ M : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]),
        S = {p | transformedHermForm M p.rep p.rep = 0} := by rfl

private lemma zeroLocus_transformedHermForm_eq_image_stdThreeSphere
    (M : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ])) :
    {p : QuatProjLine | transformedHermForm M p.rep p.rep = 0} =
      (M⁻¹ • ·) '' stdThreeSphere := by
  ext p; constructor
  · intro hp; refine ⟨M • p, ?_, inv_smul_smul M p⟩
    rw [← Projectivization.mk_rep p, Projectivization.smul_mk, mk_mem_stdThreeSphere_iff]; exact hp
  · rintro ⟨q, hq, rfl⟩
    rw [← Projectivization.mk_rep q, mk_mem_stdThreeSphere_iff] at hq
    have hmk : M⁻¹ • q = Projectivization.mk ℍ[ℝ]ᵐᵒᵖ (M⁻¹ • q.rep)
        ((smul_ne_zero_iff_ne M⁻¹).2 q.rep_ne_zero) := by
      conv_lhs => rw [← Projectivization.mk_rep q]
      rfl
    change transformedHermForm M (M⁻¹ • q).rep (M⁻¹ • q).rep = 0
    rw [hmk, transformedHermForm_rep_mk_eq_zero_iff]
    simpa [transformedHermForm, LinearEquiv.smul_def] using hq

/-- A subset of $\mathbb{HP}^1$ is a conformal $3$-sphere iff it is a Möbius image of
`stdThreeSphere`. -/
theorem isConformalThreeSphere_iff_exists_image (S : Set QuatProjLine) :
    IsConformalThreeSphere S ↔
      ∃ g : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]), S = (g • ·) '' stdThreeSphere := by
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M⁻¹, hM.trans (zeroLocus_transformedHermForm_eq_image_stdThreeSphere M)⟩,
    fun ⟨g, hg⟩ ↦ ⟨g⁻¹, ?_⟩⟩
  rw [hg, zeroLocus_transformedHermForm_eq_image_stdThreeSphere, inv_inv]
/-- `stdThreeSphere` is a conformal $3$-sphere. -/
theorem isConformalThreeSphere_stdThreeSphere : IsConformalThreeSphere stdThreeSphere :=
  ⟨LinearEquiv.refl ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]), rfl⟩
/-- Quaternionic Möbius transformations preserve conformal $3$-spheres. -/
theorem IsConformalThreeSphere.smul_image {S : Set QuatProjLine} (hS : IsConformalThreeSphere S)
    (g : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ])) :
    IsConformalThreeSphere ((g • ·) '' S) := by
  rw [isConformalThreeSphere_iff_exists_image] at hS ⊢
  rcases hS with ⟨h, rfl⟩; exact ⟨g * h, by rw [← image_comp]; simp [mul_smul]⟩

/-- A subset $S \subseteq \mathbb{HP}^1$ is a conformal $2$-sphere if it is a quaternionic Möbius
image of `stdTwoSphere`. -/
def IsConformalTwoSphere (S : Set QuatProjLine) : Prop :=
  ∃ g : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]), S = (g • ·) '' stdTwoSphere
theorem isConformalTwoSphere_iff (S : Set QuatProjLine) :
    IsConformalTwoSphere S ↔
      ∃ g : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]), S = (g • ·) '' stdTwoSphere := by rfl
/-- `stdTwoSphere` is a conformal $2$-sphere. -/
theorem isConformalTwoSphere_stdTwoSphere : IsConformalTwoSphere stdTwoSphere := ⟨1, by simp⟩
/-- Quaternionic Möbius transformations preserve conformal $2$-spheres. -/
theorem IsConformalTwoSphere.smul_image {S : Set QuatProjLine} (hS : IsConformalTwoSphere S)
    (g : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ])) :
    IsConformalTwoSphere ((g • ·) '' S) := by
  rcases hS with ⟨h, rfl⟩; exact ⟨g * h, by rw [← image_comp]; simp [mul_smul]⟩

/-- Every conformal $2$-sphere in $\mathbb{HP}^1$ is the intersection of two conformal $3$-spheres
from its elliptic pencil. -/
theorem exists_inter_conformalThreeSpheres_of_isConformalTwoSphere {S : Set QuatProjLine}
    (hS : IsConformalTwoSphere S) :
    ∃ S₁ S₂ : Set QuatProjLine, IsConformalThreeSphere S₁ ∧ IsConformalThreeSphere S₂ ∧
      S = S₁ ∩ S₂ := by
  rcases hS with ⟨g, rfl⟩
  have hstd : stdTwoSphere = stdThreeSphere ∩ ((diagI⁻¹ • ·) '' stdThreeSphere) := by
    ext p; simp only [mem_stdTwoSphere_iff, mem_inter_iff, mem_image]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, diagI • p, h2, inv_smul_smul diagI p⟩, ?_⟩
    rintro ⟨h1, q, hq, rfl⟩; exact ⟨h1, by simpa using hq⟩
  refine ⟨(g • ·) '' stdThreeSphere, ((g * diagI⁻¹) • ·) '' stdThreeSphere,
    isConformalThreeSphere_stdThreeSphere.smul_image g,
    isConformalThreeSphere_stdThreeSphere.smul_image (g * diagI⁻¹), ?_⟩
  rw [hstd, image_inter (MulAction.injective g), ← image_comp]; simp [mul_smul]

/-- The compactified affine Euclidean hyperplane $\{x \in \mathbb{H} \mid \langle x, n \rangle = h\}
\cup \{\infty\}$ in $\mathbb{HP}^1$. -/
def affineHyperplaneThreeSphere (n : ℍ[ℝ]) (h : ℝ) : Set QuatProjLine :=
  (affineChartPt '' {x : ℍ[ℝ] | ⟪x, n⟫ = h}) ∪ {inftyPt}
theorem affineHyperplaneThreeSphere_def (n : ℍ[ℝ]) (h : ℝ) :
    affineHyperplaneThreeSphere n h =
      (affineChartPt '' {x : ℍ[ℝ] | ⟪x, n⟫ = h}) ∪ {inftyPt} := by rfl
@[simp, grind =] theorem affineChartPt_mem_affineHyperplaneThreeSphere_iff
    (n : ℍ[ℝ]) (h : ℝ) (x : ℍ[ℝ]) :
    affineChartPt x ∈ affineHyperplaneThreeSphere n h ↔ ⟪x, n⟫ = h := by
  simp [affineHyperplaneThreeSphere]
@[simp] theorem inftyPt_mem_affineHyperplaneThreeSphere (n : ℍ[ℝ]) (h : ℝ) :
    inftyPt ∈ affineHyperplaneThreeSphere n h := by simp [affineHyperplaneThreeSphere]

/-- For $n \neq 0$, `affineHyperplaneThreeSphere n h` is a conformal $3$-sphere in
$\mathbb{HP}^1$. -/
theorem isConformalThreeSphere_affineHyperplaneThreeSphere {n : ℍ[ℝ]} (hn : n ≠ 0) (h : ℝ) :
    IsConformalThreeSphere (affineHyperplaneThreeSphere n h) := by
  have hsn : star n ≠ 0 := star_ne_zero.2 hn
  let M := quatMatEquiv (star n) (-(h : ℍ[ℝ])) 0 1 (star n)⁻¹ ((star n)⁻¹ * (h : ℍ[ℝ])) 0 1
    (by simp [inv_mul_cancel₀ hsn]) (by simp) (by simp) (by simp)
    (by simp [mul_inv_cancel₀ hsn]) (by simp [mul_inv_cancel_left₀ hsn]) (by simp) (by simp)
  refine ⟨M, ?_⟩
  ext p; rcases eq_inftyPt_or_exists_affineChartPt p with rfl | ⟨x, rfl⟩
  · simp only [inftyPt_mem_affineHyperplaneThreeSphere, true_iff, Set.mem_ofPred_eq]
    rw [inftyPt_def, transformedHermForm_rep_mk_eq_zero_iff]
    simp [transformedHermForm, M, quatHermForm]
  · simp only [affineChartPt_mem_affineHyperplaneThreeSphere_iff, Set.mem_ofPred_eq]
    rw [affineChartPt_def, transformedHermForm_rep_mk_eq_zero_iff]
    have hMx : M (affineLift x) = affineLift (star n * x - (h : ℍ[ℝ])) :=
      funext <| Fin.forall_fin_two.2 ⟨by simp [M, sub_eq_add_neg], by simp [M]⟩
    rw [transformedHermForm_def, hMx, quatHermForm_affineLift_self_eq_zero_iff, mem_pureQuat_iff,
      Quaternion.re_sub, Quaternion.re_coe, sub_eq_zero, re_star_mul_eq_inner, real_inner_comm]

/-- The Euclidean $3$-sphere $\{x \in \mathbb{H} \mid \|x - c\| = R\}$ embedded in
$\mathbb{HP}^1$ via `affineChartPt`. -/
def euclideanThreeSphere (c : ℍ[ℝ]) (R : ℝ) : Set QuatProjLine :=
  affineChartPt '' {x : ℍ[ℝ] | ‖x - c‖ = R}
theorem euclideanThreeSphere_def (c : ℍ[ℝ]) (R : ℝ) :
    euclideanThreeSphere c R = affineChartPt '' {x : ℍ[ℝ] | ‖x - c‖ = R} := by rfl
@[simp, grind =] theorem affineChartPt_mem_euclideanThreeSphere_iff
    (c : ℍ[ℝ]) (R : ℝ) (x : ℍ[ℝ]) :
    affineChartPt x ∈ euclideanThreeSphere c R ↔ ‖x - c‖ = R := by simp [euclideanThreeSphere]
@[simp] theorem inftyPt_notMem_euclideanThreeSphere (c : ℍ[ℝ]) (R : ℝ) :
    inftyPt ∉ euclideanThreeSphere c R := fun ⟨x, _, hx⟩ ↦ affineChartPt_ne_inftyPt x hx

/-- Every Euclidean $3$-sphere of radius $R > 0$ around $c \in \mathbb{H}$ is a conformal
$3$-sphere in $\mathbb{HP}^1$. -/
theorem isConformalThreeSphere_euclideanThreeSphere (c : ℍ[ℝ]) {R : ℝ} (hR : 0 < R) :
    IsConformalThreeSphere (euclideanThreeSphere c R) := by
  have hR_ne : R ≠ 0 := hR.ne'
  let cayley := quatMatEquiv ((1 : ℝ) : ℍ[ℝ]) ((-R : ℝ) : ℍ[ℝ]) ((1 : ℝ) : ℍ[ℝ]) (R : ℍ[ℝ])
    ((2⁻¹ : ℝ) • (1 : ℍ[ℝ])) ((2⁻¹ : ℝ) • (1 : ℍ[ℝ]))
    (-(((2 * R)⁻¹ : ℝ) • (1 : ℍ[ℝ]))) (((2 * R)⁻¹ : ℝ) • (1 : ℍ[ℝ]))
    (by ext <;> simp; norm_num) (by ext <;> simp) (by ext <;> simp)
    (by ext <;> simp; field_simp [hR_ne]; ring)
    (by ext <;> simp; field_simp [hR_ne]; ring) (by ext <;> simp; field_simp [hR_ne]; ring)
    (by ext <;> simp; field_simp [hR_ne]; ring) (by ext <;> simp; field_simp [hR_ne]; ring)
  let M := (curveGauge (-c)).trans cayley
  refine ⟨M, ?_⟩
  ext p; rcases eq_inftyPt_or_exists_affineChartPt p with rfl | ⟨x, rfl⟩
  · simp only [inftyPt_notMem_euclideanThreeSphere, false_iff, Set.mem_ofPred_eq]
    rw [inftyPt_def, transformedHermForm_rep_mk_eq_zero_iff]
    have hMe : M eVec = ![1, 1] :=
      funext <| Fin.forall_fin_two.2 ⟨by simp [M, cayley], by simp [M, cayley]⟩
    rw [transformedHermForm_def, hMe]; intro h0
    have hre := congrArg QuaternionAlgebra.re h0
    simp only [quatHermForm_pair, star_one, one_mul, Quaternion.re_add, Quaternion.re_one,
      Quaternion.re_zero] at hre
    linarith
  · simp only [affineChartPt_mem_euclideanThreeSphere_iff, Set.mem_ofPred_eq]
    rw [affineChartPt_def, transformedHermForm_rep_mk_eq_zero_iff]
    set y : ℍ[ℝ] := x - c
    have hMx : M (affineLift x) = ![y - (R : ℍ[ℝ]), y + (R : ℍ[ℝ])] :=
      funext <| Fin.forall_fin_two.2
        ⟨by simp [M, cayley, y, sub_eq_add_neg], by simp [M, cayley, y, sub_eq_add_neg]⟩
    rw [transformedHermForm_def, hMx, quatHermForm_pair]
    have hcalc : star (y - (R : ℍ[ℝ])) * (y + (R : ℍ[ℝ])) +
        star (y + (R : ℍ[ℝ])) * (y - (R : ℍ[ℝ])) = ((2 * (‖y‖ ^ 2 - R ^ 2) : ℝ) : ℍ[ℝ]) := by
      have hyy : star y * y = ((‖y‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
        rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
      simp only [star_sub, star_add, Quaternion.star_coe, sub_mul, add_mul, mul_add, mul_sub,
        Quaternion.coe_commutes R y, hyy]
      ext <;> simp [sq]; ring
    rw [hcalc, ← Quaternion.coe_zero, Quaternion.coe_inj, mul_eq_zero]
    simp only [OfNat.ofNat_ne_zero, false_or, sub_eq_zero]
    exact (sq_eq_sq₀ (norm_nonneg y) hR.le).symm

/-- The compactified complex plane $\mathbb{C} \cup \{\infty\} \subseteq \mathbb{HP}^1$. -/
def complexPlaneTwoSphere : Set QuatProjLine :=
  (affineChartPt '' Set.range complexToQuat) ∪ {inftyPt}
theorem complexPlaneTwoSphere_def :
    complexPlaneTwoSphere = (affineChartPt '' Set.range complexToQuat) ∪ {inftyPt} := by rfl
@[simp, grind =] theorem affineChartPt_mem_complexPlaneTwoSphere_iff (x : ℍ[ℝ]) :
    affineChartPt x ∈ complexPlaneTwoSphere ↔ x ∈ Set.range complexToQuat := by
  simp [complexPlaneTwoSphere]
@[simp] theorem inftyPt_mem_complexPlaneTwoSphere : inftyPt ∈ complexPlaneTwoSphere := by
  simp [complexPlaneTwoSphere]

/-- The compactified complex plane $\mathbb{C} \cup \{\infty\}$ is a conformal $2$-sphere in
$\mathbb{HP}^1$. -/
theorem isConformalTwoSphere_complexPlaneTwoSphere :
    IsConformalTwoSphere complexPlaneTwoSphere := by
  have hnj : -quatJ ≠ 0 := neg_ne_zero.2 quatJ_ne_zero
  let rotJ := quatDiagEquiv hnj one_ne_zero
  refine ⟨rotJ, ?_⟩
  ext p; rcases eq_inftyPt_or_exists_affineChartPt p with rfl | ⟨x, rfl⟩
  · simp only [inftyPt_mem_complexPlaneTwoSphere, true_iff, mem_image]
    exact ⟨inftyPt, inftyPt_mem_stdTwoSphere, quatDiagEquiv_smul_inftyPt hnj one_ne_zero⟩
  · simp only [affineChartPt_mem_complexPlaneTwoSphere_iff, mem_image]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨affineChartPt (quatJ * complexToQuat z), ?_, ?_⟩
      · rw [affineChartPt_mem_stdTwoSphere_iff]; simp
      · dsimp only [rotJ]; rw [quatDiagEquiv_smul_affineChartPt]; simp [← mul_assoc]
    · rintro ⟨q, hq, hrot⟩
      rcases eq_inftyPt_or_exists_affineChartPt q with rfl | ⟨y, rfl⟩
      · dsimp only [rotJ] at hrot; rw [quatDiagEquiv_smul_inftyPt] at hrot
        exact absurd hrot.symm (affineChartPt_ne_inftyPt x)
      · rw [affineChartPt_mem_stdTwoSphere_iff, mem_jkPlane_iff] at hq
        dsimp only [rotJ] at hrot
        rw [quatDiagEquiv_smul_affineChartPt, inv_one, mul_one, affineChartPt_inj] at hrot
        refine ⟨⟨y.imJ, -y.imK⟩, ?_⟩; rw [← hrot]; ext <;> simp [hq.1, hq.2]

private lemma exists_conj_complexPlaneTwoSphere_mem (w₀ : QuatProjLine) :
    ∃ (s : ℍ[ℝ]) (hs : s ≠ 0), w₀ ∈ (quatDiagEquiv hs hs • ·) '' complexPlaneTwoSphere := by
  rcases eq_inftyPt_or_exists_affineChartPt w₀ with rfl | ⟨w, rfl⟩
  · exact ⟨1, one_ne_zero, inftyPt, inftyPt_mem_complexPlaneTwoSphere,
      quatDiagEquiv_smul_inftyPt one_ne_zero one_ne_zero⟩
  · by_cases hwim : w.im = 0
    · refine ⟨1, one_ne_zero, affineChartPt (complexToQuat (w.re : ℂ)),
        (affineChartPt_mem_complexPlaneTwoSphere_iff _).2 ⟨w.re, rfl⟩, ?_⟩
      dsimp only; rw [quatDiagEquiv_smul_affineChartPt, complexToQuat_ofReal, one_mul, inv_one,
        mul_one]
      congr 1; conv_rhs => rw [← Quaternion.re_add_im w, hwim, add_zero]
    · set r : ℝ := ‖w.im‖
      have hr : r ≠ 0 := norm_ne_zero_iff.2 hwim
      set u : ℍ[ℝ] := r⁻¹ • w.im
      have hu_pure : u ∈ pureQuat := Submodule.smul_mem pureQuat r⁻¹ (im_mem_pureQuat w)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg w.im), inv_mul_cancel₀ hr]
      have hu_sq : u * u = -1 := by
        rw [← sq, (Quaternion.sq_eq_neg_normSq (a := u)).2 ((mem_pureQuat_iff u).1 hu_pure),
          Quaternion.normSq_eq_norm_mul_self, hu_norm, mul_one, Quaternion.coe_one]
      have hw_decomp : (w.re : ℍ[ℝ]) + r • u = w := by
        simp only [u, smul_smul, mul_inv_cancel₀ hr, one_smul, Quaternion.re_add_im]
      have hex_s : ∃ s : ℍ[ℝ], s ≠ 0 ∧ s * quatI * s⁻¹ = u := by
        by_cases hui : u = -quatI
        · exact ⟨quatJ, quatJ_ne_zero,
            by rw [hui, quatJ_mul_quatI, inv_quatJ, neg_mul_neg, quatK_mul_quatJ]⟩
        · have hs_ne : u + quatI ≠ 0 := fun h0 ↦ hui (eq_neg_of_add_eq_zero_left h0)
          have hcomm : (u + quatI) * quatI = u * (u + quatI) := by
            rw [add_mul, mul_add, quatI_mul_quatI, hu_sq, add_comm]
          exact ⟨u + quatI, hs_ne, by rw [hcomm, mul_assoc, mul_inv_cancel₀ hs_ne, mul_one]⟩
      rcases hex_s with ⟨s, hs, hsu⟩
      set z : ℂ := (w.re : ℂ) + (r : ℂ) * Complex.I
      have hz_quat : complexToQuat z = (w.re : ℍ[ℝ]) + r • quatI := by
        rw [map_add, map_mul, complexToQuat_ofReal, complexToQuat_ofReal, complexToQuat_I,
          Quaternion.coe_mul_eq_smul]
      refine ⟨s, hs, affineChartPt (complexToQuat z),
        (affineChartPt_mem_complexPlaneTwoSphere_iff _).2 ⟨z, rfl⟩, ?_⟩
      dsimp only; rw [quatDiagEquiv_smul_affineChartPt, hz_quat, mul_add, add_mul,
        ← Quaternion.coe_commutes w.re s, mul_assoc (w.re : ℍ[ℝ]), mul_inv_cancel₀ hs, mul_one,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hsu, hw_decomp]

private def jkCircleCayleyEquiv : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) :=
  quatMatEquiv quatJ quatK 1 quatI
    (-((2⁻¹ : ℝ) • quatJ)) ((2⁻¹ : ℝ) • (1 : ℍ[ℝ])) (-((2⁻¹ : ℝ) • quatK)) (-((2⁻¹ : ℝ) • quatI))
    (by ext <;> simp; norm_num) (by ext <;> simp) (by ext <;> simp) (by ext <;> simp; norm_num)
    (by ext <;> simp; norm_num) (by ext <;> simp) (by ext <;> simp) (by ext <;> simp; norm_num)

/-- Given the unit circle $C_{jk} = \{q \in \mathrm{jkPlane} \mid \|q\| = 1\}$ in `jkPlane` and any
$p_0 \in \mathbb{H}$, there exists a conformal $2$-sphere $S \subseteq \mathbb{HP}^1$ containing
both $C_{jk}$ and `affineChartPt p₀`. -/
theorem exists_conformalTwoSphere_supset_jkUnitCircle_and_mem (p₀ : ℍ[ℝ]) :
    ∃ S : Set QuatProjLine, IsConformalTwoSphere S ∧
      (∀ q ∈ jkPlane, ‖q‖ = 1 → affineChartPt q ∈ S) ∧ affineChartPt p₀ ∈ S := by
  obtain ⟨s, hs, hw₀⟩ :=
    exists_conj_complexPlaneTwoSphere_mem (jkCircleCayleyEquiv⁻¹ • affineChartPt p₀)
  refine ⟨(jkCircleCayleyEquiv • ·) '' ((quatDiagEquiv hs hs • ·) '' complexPlaneTwoSphere),
    (isConformalTwoSphere_complexPlaneTwoSphere.smul_image (quatDiagEquiv hs hs)).smul_image
      jkCircleCayleyEquiv, ?_, ⟨jkCircleCayleyEquiv⁻¹ • affineChartPt p₀, hw₀,
      smul_inv_smul jkCircleCayleyEquiv (affineChartPt p₀)⟩⟩
  intro q hq hnorm
  set c : ℂ := ⟨q.imJ, -q.imK⟩
  have hq_eq : q = quatJ * complexToQuat c := by
    rw [mem_jkPlane_iff] at hq; ext <;> simp [c, hq.1, hq.2]
  have hc_norm : ‖c‖ = 1 := by
    simpa [norm_mul] using (hq_eq ▸ hnorm : ‖quatJ * complexToQuat c‖ = 1)
  by_cases hc1 : c = 1
  · refine ⟨inftyPt, ⟨inftyPt, inftyPt_mem_complexPlaneTwoSphere,
      quatDiagEquiv_smul_inftyPt hs hs⟩, ?_⟩
    dsimp only; rw [smul_inftyPt_of_ne_zero _ (by simp [jkCircleCayleyEquiv]), hq_eq, hc1]
    simp [jkCircleCayleyEquiv]
  · have h1mc : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
    set w : ℂ := Complex.I * (1 + c) / (1 - c)
    have hw_conj : starRingEnd ℂ w = w := by
      have hc_ne : c ≠ 0 := fun hz ↦ by simp [hz] at hc_norm
      have hc_conj : starRingEnd ℂ c = c⁻¹ :=
        eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj', hc_norm]; simp)
      simp only [w, map_div₀, map_mul, map_add, map_sub, map_one, Complex.conj_I, hc_conj]
      field_simp [hc_ne, h1mc, sub_ne_zero.2 hc1]; ring
    have hw_coe : ((w.re : ℝ) : ℂ) = w := Complex.ext rfl (Complex.conj_eq_iff_im.1 hw_conj).symm
    set t : ℝ := w.re
    have htI_ne : (t : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0; simp at him
    have hfrac : ((t : ℂ) - Complex.I) * ((t : ℂ) + Complex.I)⁻¹ = c := by
      have hnum : w - Complex.I = Complex.I * (2 * c) / (1 - c) := by
        simp only [w]; field_simp [h1mc]; ring
      have hden : w + Complex.I = Complex.I * 2 / (1 - c) := by
        simp only [w]; field_simp [h1mc]; ring
      rw [show (t : ℂ) = w from hw_coe, ← div_eq_mul_inv, hnum, hden]
      field_simp [h1mc, mul_ne_zero Complex.I_ne_zero two_ne_zero]
    refine ⟨affineChartPt (t : ℍ[ℝ]), ⟨affineChartPt (complexToQuat (t : ℂ)),
      (affineChartPt_mem_complexPlaneTwoSphere_iff _).2 ⟨t, rfl⟩, ?_⟩, ?_⟩
    · dsimp only; rw [quatDiagEquiv_smul_affineChartPt, complexToQuat_ofReal,
        ← Quaternion.coe_commutes t s, mul_assoc, mul_inv_cancel₀ hs, mul_one]
    · dsimp only
      have hbot : (t : ℍ[ℝ]) + quatI = complexToQuat ((t : ℂ) + Complex.I) := by simp
      have htop : quatJ * (t : ℍ[ℝ]) + quatK = quatJ * complexToQuat ((t : ℂ) - Complex.I) := by
        rw [map_sub, complexToQuat_ofReal, complexToQuat_I, mul_sub,
          ← Quaternion.coe_commutes t quatJ, quatJ_mul_quatI, sub_neg_eq_add]
      have hbot_ne : jkCircleCayleyEquiv (affineLift (t : ℍ[ℝ])) 1 ≠ 0 := by
        simp only [jkCircleCayleyEquiv, quatMatEquiv_apply, affineLift_zero, affineLift_one,
          Matrix.cons_val_one, one_mul, mul_one, hbot]
        exact fun h0 ↦ htI_ne (complexToQuat_injective (h0.trans (map_zero _).symm))
      rw [smul_affineChartPt_of_ne_zero _ _ hbot_ne]; congr 1
      simp only [jkCircleCayleyEquiv, quatMatEquiv_apply, affineLift_zero, affineLift_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one, htop, hbot,
        ← complexToQuat_inv, mul_assoc, ← map_mul, hfrac, hq_eq]

/-! ### 2. Quaternionic cross-ratio, discrete Riccati equivalence, and concircularity -/

/-- The quaternionic cross-ratio $\mathrm{cr}(a, b, c, d) =
(a - b)(b - c)^{-1}(c - d)(d - a)^{-1}$. -/
def quatCrossRatio (a b c d : ℍ[ℝ]) : ℍ[ℝ] := (a - b) * (b - c)⁻¹ * (c - d) * (d - a)⁻¹
theorem quatCrossRatio_def (a b c d : ℍ[ℝ]) :
    quatCrossRatio a b c d = (a - b) * (b - c)⁻¹ * (c - d) * (d - a)⁻¹ := by rfl
/-- Euclidean norm of the quaternionic cross-ratio. -/
theorem norm_quatCrossRatio (a b c d : ℍ[ℝ]) :
    ‖quatCrossRatio a b c d‖ = ‖a - b‖ * (‖b - c‖)⁻¹ * ‖c - d‖ * (‖d - a‖)⁻¹ := by
  simp only [quatCrossRatio, norm_mul, norm_inv]

/-- Equivalence between the real quaternionic cross-ratio equation
$\mathrm{cr}(x_i, x_j, \hat{x}_j, \hat{x}_i) = r$ and the discrete Riccati difference equation
$\hat{x}_i - \hat{x}_j = r\,(\hat{x}_j - x_j)(x_i - x_j)^{-1}(\hat{x}_i - x_i)$. -/
theorem quatCrossRatio_eq_real_iff {x_i x_j xHat_j xHat_i : ℍ[ℝ]}
    (hab : x_i ≠ x_j) (hbc : xHat_j ≠ x_j) (hda : xHat_i ≠ x_i) (r : ℝ) :
    quatCrossRatio x_i x_j xHat_j xHat_i = (r : ℍ[ℝ]) ↔
      xHat_i - xHat_j = r • ((xHat_j - x_j) * (x_i - x_j)⁻¹ * (xHat_i - x_i)) := by
  set A : ℍ[ℝ] := x_i - x_j
  set B : ℍ[ℝ] := xHat_j - x_j
  set X : ℍ[ℝ] := xHat_i - xHat_j
  set D : ℍ[ℝ] := xHat_i - x_i
  have hA : A ≠ 0 := sub_ne_zero.2 hab
  have hB : B ≠ 0 := sub_ne_zero.2 hbc
  have hD : D ≠ 0 := sub_ne_zero.2 hda
  have hcr_rw : quatCrossRatio x_i x_j xHat_j xHat_i = A * B⁻¹ * X * D⁻¹ := by
    have h1 : x_j - xHat_j = -B := (neg_sub xHat_j x_j).symm
    have h2 : xHat_j - xHat_i = -X := (neg_sub xHat_i xHat_j).symm
    simp only [quatCrossRatio_def, h1, h2, inv_neg, mul_neg, neg_mul, neg_neg]; rfl
  rw [hcr_rw]; constructor
  · intro h
    have h1 : A * B⁻¹ * X = (r : ℍ[ℝ]) * D := by
      calc A * B⁻¹ * X = (A * B⁻¹ * X * D⁻¹) * D := by
            rw [mul_assoc (A * B⁻¹ * X), inv_mul_cancel₀ hD, mul_one]
        _ = (r : ℍ[ℝ]) * D := by rw [h]
    calc X = B * (A⁻¹ * (A * B⁻¹ * X)) := by
          rw [mul_assoc A, ← mul_assoc A⁻¹, inv_mul_cancel₀ hA, one_mul,
            ← mul_assoc B, mul_inv_cancel₀ hB, one_mul]
      _ = B * A⁻¹ * ((r : ℍ[ℝ]) * D) := by rw [h1, mul_assoc]
      _ = r • (B * A⁻¹ * D) := by
          rw [← mul_assoc, ← Quaternion.coe_commutes r (B * A⁻¹), mul_assoc,
            Quaternion.coe_mul_eq_smul]
  · intro h
    rw [h, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hunit : A * B⁻¹ * (B * A⁻¹ * D) * D⁻¹ = 1 := by
      calc A * B⁻¹ * (B * A⁻¹ * D) * D⁻¹
          = A * (B⁻¹ * B) * A⁻¹ * (D * D⁻¹) := by simp only [mul_assoc]
        _ = 1 := by rw [inv_mul_cancel₀ hB, mul_one, mul_inv_cancel₀ hA,
            mul_inv_cancel₀ hD, one_mul]
    rw [hunit, ← Quaternion.coe_mul_eq_smul, mul_one]

/-- A subset $C \subseteq \mathbb{HP}^1$ is a conformal circle if it is the quaternionic Möbius
image of the compactified real axis $\mathbb{R} \cdot 1 \cup \{\infty\}$. -/
def IsConformalCircle (C : Set QuatProjLine) : Prop :=
  ∃ g : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]),
    C = (g • ·) '' ((affineChartPt '' (Submodule.span ℝ {(1 : ℍ[ℝ])} : Set ℍ[ℝ])) ∪ {inftyPt})
theorem isConformalCircle_iff (C : Set QuatProjLine) :
    IsConformalCircle C ↔
      ∃ g : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]),
        C = (g • ·) ''
          ((affineChartPt '' (Submodule.span ℝ {(1 : ℍ[ℝ])} : Set ℍ[ℝ])) ∪ {inftyPt}) := by rfl

private abbrev stdRealCircle : Set QuatProjLine :=
  (affineChartPt '' (Submodule.span ℝ {(1 : ℍ[ℝ])} : Set ℍ[ℝ])) ∪ {inftyPt}
private lemma coe_real_mem_stdRealCircle (t : ℝ) : affineChartPt (t : ℍ[ℝ]) ∈ stdRealCircle :=
  Or.inl ⟨(t : ℍ[ℝ]), Submodule.mem_span_singleton.2 ⟨t, by rw [Algebra.smul_def, mul_one]; rfl⟩,
    rfl⟩

private lemma exists_conformalCircle_pair (u v : ℍ[ℝ]) :
    ∃ C : Set QuatProjLine, IsConformalCircle C ∧
      affineChartPt u ∈ C ∧ affineChartPt v ∈ C := by
  obtain rfl | huv := eq_or_ne v u
  · refine ⟨(curveGauge v • ·) '' stdRealCircle, ⟨curveGauge v, rfl⟩, ?_, ?_⟩
    all_goals exact ⟨affineChartPt ((0 : ℝ) : ℍ[ℝ]), coe_real_mem_stdRealCircle 0,
      by dsimp only; rw [curveGauge_smul_affineChartPt, Quaternion.coe_zero, zero_add]⟩
  · have hd : v - u ≠ 0 := sub_ne_zero.2 huv
    let g := quatMatEquiv (v - u) u 0 1 (v - u)⁻¹ (-(v - u)⁻¹ * u) 0 1
      (by simp [inv_mul_cancel₀ hd]) (by simp) (by simp) (by simp)
      (by simp [mul_inv_cancel₀ hd]) (by simp [mul_inv_cancel_left₀ hd]) (by simp) (by simp)
    refine ⟨(g • ·) '' stdRealCircle, ⟨g, rfl⟩,
      ⟨affineChartPt ((0 : ℝ) : ℍ[ℝ]), coe_real_mem_stdRealCircle 0, ?_⟩,
      ⟨affineChartPt ((1 : ℝ) : ℍ[ℝ]), coe_real_mem_stdRealCircle 1, ?_⟩⟩
    · dsimp only; rw [smul_affineChartPt_of_ne_zero g _ (by simp [g])]; simp [g]
    · dsimp only; rw [smul_affineChartPt_of_ne_zero g _ (by simp [g])]; simp [g]

private def mobiusThreePtEquiv {a b c : ℍ[ℝ]} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) :=
  let α : ℍ[ℝ] := (a - b) * (b - c)⁻¹
  have hα : α ≠ 0 := mul_ne_zero (sub_ne_zero.2 hab) (inv_ne_zero (sub_ne_zero.2 hbc))
  have hca' : c - a ≠ 0 := sub_ne_zero.2 hca
  quatMatEquiv (-α) (α * c) 1 (-a)
    (a * (c - a)⁻¹ * α⁻¹) (1 + a * (c - a)⁻¹) ((c - a)⁻¹ * α⁻¹) (c - a)⁻¹
    (by simp [mul_assoc, inv_mul_cancel₀ hα])
    (by
      calc a * (c - a)⁻¹ * α⁻¹ * (α * c) + (1 + a * (c - a)⁻¹) * -a
          = a * ((c - a)⁻¹ * (c - a)) - a := by
            rw [mul_assoc (a * (c - a)⁻¹), inv_mul_cancel_left₀ hα]
            simp only [add_mul, mul_add, one_mul, mul_neg, sub_eq_add_neg, mul_assoc]; abel
        _ = 0 := by rw [inv_mul_cancel₀ hca', mul_one, sub_self])
    (by simp [mul_assoc, inv_mul_cancel₀ hα])
    (by rw [mul_assoc (c - a)⁻¹, inv_mul_cancel_left₀ hα, mul_neg, ← sub_eq_add_neg, ← mul_sub,
          inv_mul_cancel₀ hca'])
    (by
      calc -α * (a * (c - a)⁻¹ * α⁻¹) + α * c * ((c - a)⁻¹ * α⁻¹)
          = α * ((c - a) * (c - a)⁻¹) * α⁻¹ := by
            simp only [neg_mul, sub_mul, mul_sub, mul_assoc]; abel
        _ = 1 := by rw [mul_inv_cancel₀ hca', mul_one, mul_inv_cancel₀ hα])
    (by
      calc -α * (1 + a * (c - a)⁻¹) + α * c * (c - a)⁻¹
          = -α + α * ((c - a) * (c - a)⁻¹) := by
            simp only [neg_mul, mul_add, mul_one, sub_mul, mul_sub, mul_assoc]; abel
        _ = 0 := by rw [mul_inv_cancel₀ hca', mul_one, neg_add_cancel])
    (by simp [mul_assoc])
    (by simp)

@[simp] private lemma mobiusThreePtEquiv_apply {a b c : ℍ[ℝ]}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (v : Fin 2 → ℍ[ℝ]) :
    mobiusThreePtEquiv hab hbc hca v =
      ![-((a - b) * (b - c)⁻¹) * v 0 + (a - b) * (b - c)⁻¹ * c * v 1, v 0 + -a * v 1] :=
  funext <| Fin.forall_fin_two.2 ⟨by simp [mobiusThreePtEquiv], by simp [mobiusThreePtEquiv]⟩

private lemma mobiusThreePtEquiv_mem {a b c : ℍ[ℝ]} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    let M := mobiusThreePtEquiv hab hbc hca
    affineChartPt a ∈ (M⁻¹ • ·) '' stdRealCircle ∧
      affineChartPt b ∈ (M⁻¹ • ·) '' stdRealCircle ∧
      affineChartPt c ∈ (M⁻¹ • ·) '' stdRealCircle := by
  intro M
  refine ⟨⟨inftyPt, Or.inr rfl, ?_⟩,
    ⟨affineChartPt ((1 : ℝ) : ℍ[ℝ]), coe_real_mem_stdRealCircle 1, ?_⟩,
    ⟨affineChartPt ((0 : ℝ) : ℍ[ℝ]), coe_real_mem_stdRealCircle 0, ?_⟩⟩
  · dsimp only
    have hMa : M • affineChartPt a = inftyPt :=
      smul_affineChartPt_of_eq_zero M a (by simp [M])
    rw [← hMa, inv_smul_smul]
  · dsimp only
    have hba : M (affineLift b) 1 ≠ 0 := by
      simpa [M, sub_eq_add_neg] using sub_ne_zero.2 (Ne.symm hab)
    have hMb : M • affineChartPt b = affineChartPt ((1 : ℝ) : ℍ[ℝ]) := by
      rw [smul_affineChartPt_of_ne_zero M b hba]; congr 1
      simp only [M, mobiusThreePtEquiv_apply, affineLift_zero, affineLift_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, neg_mul, Quaternion.coe_one]
      have hnum : -((a - b) * (b - c)⁻¹ * b) + (a - b) * (b - c)⁻¹ * c =
          (a - b) * (b - c)⁻¹ * -(b - c) := by rw [mul_neg, mul_sub]; abel
      rw [hnum, mul_neg, mul_assoc (a - b), inv_mul_cancel₀ (sub_ne_zero.2 hbc), mul_one,
        neg_sub, ← sub_eq_add_neg, mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm hab))]
    rw [← hMb, inv_smul_smul]
  · dsimp only
    have hca' : M (affineLift c) 1 ≠ 0 := by
      simpa [M, sub_eq_add_neg] using sub_ne_zero.2 hca
    have hMc : M • affineChartPt c = affineChartPt ((0 : ℝ) : ℍ[ℝ]) := by
      rw [smul_affineChartPt_of_ne_zero M c hca']; simp [M]
    rw [← hMc, inv_smul_smul]

/-- Any three points $a, b, c \in \mathbb{H}$ lie on a common conformal circle in
$\mathbb{HP}^1$. -/
theorem exists_conformalCircle_triple (a b c : ℍ[ℝ]) :
    ∃ C : Set QuatProjLine, IsConformalCircle C ∧
      affineChartPt a ∈ C ∧ affineChartPt b ∈ C ∧ affineChartPt c ∈ C := by
  obtain rfl | hab := eq_or_ne a b
  · rcases exists_conformalCircle_pair a c with ⟨C, hC, ha, hc⟩; exact ⟨C, hC, ha, ha, hc⟩
  · obtain rfl | hbc := eq_or_ne b c
    · rcases exists_conformalCircle_pair a b with ⟨C, hC, ha, hb⟩; exact ⟨C, hC, ha, hb, hb⟩
    · obtain rfl | hca := eq_or_ne c a
      · rcases exists_conformalCircle_pair c b with ⟨C, hC, hc, hb⟩; exact ⟨C, hC, hc, hb, hc⟩
      · obtain ⟨ha, hb, hc⟩ := mobiusThreePtEquiv_mem hab hbc hca
        exact ⟨_, ⟨(mobiusThreePtEquiv hab hbc hca)⁻¹, rfl⟩, ha, hb, hc⟩

/-- Concircularity criterion: if four points $a, b, c, d \in \mathbb{H}$ have real quaternionic
cross-ratio $\mathrm{cr}(a, b, c, d) = r \in \mathbb{R}$, then their affine images lie on a common
conformal circle in $\mathbb{HP}^1$. -/
theorem exists_conformalCircle_of_quatCrossRatio_real {a b c d : ℍ[ℝ]} {r : ℝ}
    (hcr : quatCrossRatio a b c d = (r : ℍ[ℝ])) :
    ∃ C : Set QuatProjLine, IsConformalCircle C ∧
      affineChartPt a ∈ C ∧ affineChartPt b ∈ C ∧
      affineChartPt c ∈ C ∧ affineChartPt d ∈ C := by
  obtain rfl | hab := eq_or_ne a b
  · rcases exists_conformalCircle_triple a c d with ⟨C, hC, ha, hc, hd⟩
    exact ⟨C, hC, ha, ha, hc, hd⟩
  · obtain rfl | hbc := eq_or_ne b c
    · rcases exists_conformalCircle_triple a b d with ⟨C, hC, ha, hb, hd⟩
      exact ⟨C, hC, ha, hb, hb, hd⟩
    · obtain rfl | hca := eq_or_ne c a
      · rcases exists_conformalCircle_triple c b d with ⟨C, hC, hc, hb, hd⟩
        exact ⟨C, hC, hc, hb, hc, hd⟩
      · obtain rfl | hda := eq_or_ne d a
        · rcases exists_conformalCircle_triple d b c with ⟨C, hC, hd, hb, hc⟩
          exact ⟨C, hC, hd, hb, hc, hd⟩
        · let M := mobiusThreePtEquiv hab hbc hca
          obtain ⟨ha, hb, hc⟩ := mobiusThreePtEquiv_mem hab hbc hca
          refine ⟨(M⁻¹ • ·) '' stdRealCircle, ⟨M⁻¹, rfl⟩, ha, hb, hc,
            ⟨affineChartPt (r : ℍ[ℝ]), coe_real_mem_stdRealCircle r, ?_⟩⟩
          dsimp only
          have hda' : M (affineLift d) 1 ≠ 0 := by
            simpa [M, sub_eq_add_neg] using sub_ne_zero.2 hda
          have hMd : M • affineChartPt d = affineChartPt (r : ℍ[ℝ]) := by
            rw [smul_affineChartPt_of_ne_zero M d hda']; congr 1
            simp only [M, mobiusThreePtEquiv_apply, affineLift_zero, affineLift_one,
              Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, neg_mul]
            have hnum : -((a - b) * (b - c)⁻¹ * d) + (a - b) * (b - c)⁻¹ * c =
                (a - b) * (b - c)⁻¹ * (c - d) := by rw [mul_sub]; abel
            rw [hnum, ← sub_eq_add_neg, ← quatCrossRatio_def, hcr]
          rw [← hMd, inv_smul_smul]

end Papers.arxiv_2307_02649
