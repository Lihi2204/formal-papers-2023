module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Homero G. Díaz-Marín, Elifalet
   López-González, Osvaldo Osuna, "Potentials for solenoidal fields using the three-dimensional
   ${\varphi}$-harmonic cyclic algebra", arXiv:2312.05093, https://arxiv.org/abs/2312.05093.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Homero G. Díaz-Marín, Elifalet López-González, Osvaldo Osuna.
Title: "Potentials for solenoidal fields using the three-dimensional φ-harmonic cyclic algebra",
arXiv:2312.05093 (v1), https://arxiv.org/abs/2312.05093.
Copyright © 2023 Homero G. Díaz-Marín, Elifalet López-González, Osvaldo Osuna.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties of any kind (see Section 5, Disclaimer of Warranties, of CC BY 4.0).
Adaptation notice: This Lean 4 formalization is an AI-generated mathematical adaptation of the
source preprint; changes were made to express definitions, statements, and proofs in Lean 4.
Non-endorsement notice: Nothing in this adaptation constitutes or implies endorsement by the
original authors or licensors.
-/

public import Papers.arxiv_2312_05093.SolenoidalCurlDiv

/-!
# Nodal-Plane Coordinate Change, Induced Cauchy–Riemann System, and $V(\Pi)$-Parallel Fields

Formalization of the linear coordinate transformation `\eqref{eq:change}`–`\eqref{eq:change2}`,
the partial derivative identities `\eqref{eq:Fia}`, the induced Cauchy–Riemann system
`\eqref{eq:CR-uv}`, Corollary 3.1, the $V(\Pi)$-parallel field representation, the system
`\eqref{eq:desglose}`, and the two-dimensional Cauchy–Riemann equations `\eqref{eq:2D-CR}` along
$\{w_2, w_3\}$ from Section 3 (`\label{s4}`, lines 1292–1470 and 1585–1624) of *Potentials for
solenoidal fields using the three-dimensional $\varphi$-harmonic cyclic algebra*
(`arXiv:2312.05093v1`) by Homero G. Díaz-Marín, Elifalet López-González, and Osvaldo Osuna.

## Main declarations

- `Papers.arxiv_2312_05093.cyclicCoordToEuclid`,
  `Papers.arxiv_2312_05093.cyclicCoordCLE`,
  `Papers.arxiv_2312_05093.nodalFieldOfUV`: coordinate transformation
  $(x,y,z) = \zeta v_1 + \xi v_2 + \eta v_3$ (`\eqref{eq:change}`, `\eqref{eq:change2}`) and
  $\Pi$-parallel field $\mathbf{F} = \mathrm{u} v_2 + \mathrm{v} v_3$ (`\eqref{eq:ej1}`).
- `Papers.arxiv_2312_05093.vecPartialDeriv_nodalFieldOfUV_coords`: Cartesian partial derivatives
  $F^i_a$ in terms of $(\mathrm{u}_\zeta, \mathrm{u}_\xi, \mathrm{u}_\eta, \mathrm{v}_\zeta,
  \mathrm{v}_\xi, \mathrm{v}_\eta)$ (`\eqref{eq:Fia}`).
- `Papers.arxiv_2312_05093.SatisfiesNodalUVCR`,
  `Papers.arxiv_2312_05093.satisfiesCyclicCR4_nodalFieldOfUV_iff`: induced 4-equation CR system
  `\eqref{eq:CR-uv}`.
- `Papers.arxiv_2312_05093.harmonic_uv_of_satisfiesNodalUVCR`: Corollary 3.1 ($\Delta \mathrm{u} =
  \Delta \mathrm{v} = 0$ and vanishing gradient of the Laplacian).
- `Papers.arxiv_2312_05093.lamellarPlaneFieldOfUV`,
  `Papers.arxiv_2312_05093.SatisfiesDesgloseSystem`,
  `Papers.arxiv_2312_05093.isSolenoidalLamellarAt_lamellarPlaneFieldOfUV_iff`,
 - `Papers.arxiv_2312_05093.directionalDeriv_w2_w3_cr_of_satisfiesDesgloseSystem`:
  $V(\Pi)$-parallel representation, system `\eqref{eq:desglose}`, and 2D CR equations
  `\eqref{eq:2D-CR}`.

## Source correspondence & errata

- `main.tex` (`arXiv:2312.05093v1`): `\eqref{eq:ej1}`,
  `\eqref{eq:change}`, `\eqref{eq:change2}`, `\eqref{eq:Fia}`, `\eqref{eq:CR-uv}`, Corollary 3.1
  (lines 1292–1470); $V(\Pi)$-parallel expansion, `\eqref{eq:desglose}`, and `\eqref{eq:2D-CR}`
  (lines 1585–1624).
- **Erratum in `\eqref{eq:Fia}` (`main.tex`, lines 1417 and 1426)**: prints $+3\mathrm{v}_\eta$
  instead of $-3\mathrm{v}_\eta$ in $F^2_z$ (`erratum_F2z_sign_counterexample`) and
  $-3\mathrm{v}_\eta$ instead of $+3\mathrm{v}_\eta$ in $F^3_z$ (`erratum_F3z_sign_counterexample`).
- **Erratum in `\eqref{eq:CR-uv}` (`main.tex`, lines 1434–1453)**: sign and coefficient slips
  when substituting `\eqref{eq:Fia}` into `\eqref{eq:system2}` (`erratum_CR_uv_counterexample`).
- **Erratum in `\eqref{eq:desglose}` (`main.tex`, lines 1592–1611)**: propagates the omitted
  minus sign in $w_2 = V(v_2) = -(e_2 + e_3)$, flipping the sign of $\mathrm{u}$ in
  `\eqref{eq:desglose}`.
- **Erratum in `\eqref{eq:2D-CR}` (`main.tex`, line 1621)**: prints $D_{w_3}\mathrm{u} =
  \frac{1}{3}\,D_{w_2}\mathrm{v}$ instead of $D_{w_3}\mathrm{u} = D_{w_2}\mathrm{v}$
  (`erratum_2D_CR_factor_third_counterexample`).
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Module PaperLib Submodule Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2312_05093

private lemma toEuclid_apply_eq_coord (u : CyclicAlg3D) (i : Fin 3) : u.toEuclid i = coord i u :=
  rfl

/-! ### 1. Linear Change of Coordinates `\eqref{eq:change}`–`\eqref{eq:change2}` and
$\Pi$-Parallel Fields `\eqref{eq:ej1}` -/

/-- Linear coordinate equivalence $(\zeta, \xi, \eta) \mapsto \zeta v_1 + \xi v_2 + \eta v_3$
from adapted basis coordinates to Cartesian Euclidean coordinates (`\eqref{eq:change}`). -/
def cyclicCoordToEuclid : Euclid3 ≃ₗ[ℝ] Euclid3 where
  toFun w :=
    w 0 • cyclicBasisV1.toEuclid + w 1 • cyclicBasisV2.toEuclid + w 2 • cyclicBasisV3.toEuclid
  invFun q :=
    WithLp.toLp 2
      ![q 0 + q 1 + q 2,
        q 0 - (1 / 2 : ℝ) * q 1 - (1 / 2 : ℝ) * q 2,
        (Real.sqrt 3 / 2) * q 1 - (Real.sqrt 3 / 2) * q 2]
  map_add' w₁ w₂ := by
    ext i
    fin_cases i <;> simp [add_smul] <;> ring
  map_smul' c w := by
    ext i
    fin_cases i <;> simp [smul_smul]
  left_inv w := by
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        toEuclid_apply_eq_coord, Matrix.cons_val_zero, coord_cyclicBasisV1, coord_cyclicBasisV2,
        coord_cyclicBasisV3, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        toEuclid_apply_eq_coord, Matrix.cons_val_zero, Matrix.cons_val_one, coord_cyclicBasisV1,
        coord_cyclicBasisV2, coord_cyclicBasisV3, Fin.isValue, ↓reduceIte, one_ne_zero,
        Fin.reduceEq]
      field_simp [hne]
      ring_nf
    · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        toEuclid_apply_eq_coord, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        coord_cyclicBasisV1, coord_cyclicBasisV2, coord_cyclicBasisV3, Fin.isValue, ↓reduceIte,
        one_ne_zero, Fin.reduceEq]
      field_simp [hne]
      ring_nf
  right_inv q := by
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        toEuclid_apply_eq_coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, coord_cyclicBasisV1, coord_cyclicBasisV2,
        coord_cyclicBasisV3, Fin.isValue, ↓reduceIte]
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        toEuclid_apply_eq_coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, coord_cyclicBasisV1, coord_cyclicBasisV2,
        coord_cyclicBasisV3, Fin.isValue, ↓reduceIte, one_ne_zero]
      field_simp [hne]
      ring_nf
    · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        toEuclid_apply_eq_coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, coord_cyclicBasisV1, coord_cyclicBasisV2,
        coord_cyclicBasisV3, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      field_simp [hne]
      ring_nf

/-- Continuous linear equivalence corresponding to `cyclicCoordToEuclid`. -/
def cyclicCoordCLE : Euclid3 ≃L[ℝ] Euclid3 :=
  cyclicCoordToEuclid.toContinuousLinearEquiv

@[simp, grind =]
theorem cyclicCoordCLE_apply_zero (w : Euclid3) :
    cyclicCoordCLE w 0 = (w 0 + 2 * w 1) / 3 := by
  change (w 0 • cyclicBasisV1.toEuclid + w 1 • cyclicBasisV2.toEuclid +
    w 2 • cyclicBasisV3.toEuclid) 0 = _
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuclid_apply_eq_coord,
    coord_cyclicBasisV1, coord_cyclicBasisV2, coord_cyclicBasisV3, Fin.isValue, ↓reduceIte]
  ring

@[simp, grind =]
theorem cyclicCoordCLE_apply_one (w : Euclid3) :
    cyclicCoordCLE w 1 = (w 0 - w 1 + Real.sqrt 3 * w 2) / 3 := by
  change (w 0 • cyclicBasisV1.toEuclid + w 1 • cyclicBasisV2.toEuclid +
    w 2 • cyclicBasisV3.toEuclid) 1 = _
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuclid_apply_eq_coord,
    coord_cyclicBasisV1, coord_cyclicBasisV2, coord_cyclicBasisV3,
    Fin.isValue, one_ne_zero, ↓reduceIte]
  field_simp [hne]
  ring_nf
  simp only [hs]
  ring

@[simp, grind =]
theorem cyclicCoordCLE_apply_two (w : Euclid3) :
    cyclicCoordCLE w 2 = (w 0 - w 1 - Real.sqrt 3 * w 2) / 3 := by
  change (w 0 • cyclicBasisV1.toEuclid + w 1 • cyclicBasisV2.toEuclid +
    w 2 • cyclicBasisV3.toEuclid) 2 = _
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuclid_apply_eq_coord,
    coord_cyclicBasisV1, coord_cyclicBasisV2, coord_cyclicBasisV3,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  field_simp [hne]
  ring_nf
  simp only [hs]
  ring

@[simp, grind =]
theorem cyclicCoordCLE_symm_apply_zero (q : Euclid3) :
    cyclicCoordCLE.symm q 0 = q 0 + q 1 + q 2 := by
  rw [cyclicCoordCLE, LinearEquiv.coe_toContinuousLinearEquiv_symm', cyclicCoordToEuclid]
  rfl

@[simp, grind =]
theorem cyclicCoordCLE_symm_apply_one (q : Euclid3) :
    cyclicCoordCLE.symm q 1 = q 0 - (1 / 2 : ℝ) * q 1 - (1 / 2 : ℝ) * q 2 := by
  rw [cyclicCoordCLE, LinearEquiv.coe_toContinuousLinearEquiv_symm', cyclicCoordToEuclid]
  rfl

@[simp, grind =]
theorem cyclicCoordCLE_symm_apply_two (q : Euclid3) :
    cyclicCoordCLE.symm q 2 = (Real.sqrt 3 / 2) * q 1 - (Real.sqrt 3 / 2) * q 2 := by
  rw [cyclicCoordCLE, LinearEquiv.coe_toContinuousLinearEquiv_symm', cyclicCoordToEuclid]
  rfl

/-- Vector field $\mathbf{F}(x,y,z) = \mathrm{u}(\zeta,\xi,\eta) v_2 + \mathrm{v}(\zeta,\xi,\eta)
v_3$ parallel to the nodal plane $\Pi$ (`\eqref{eq:ej1}`). -/
def nodalFieldOfUV (u v : Euclid3 → ℝ) (q : Euclid3) : CyclicAlg3D :=
  u (cyclicCoordCLE.symm q) • cyclicBasisV2 + v (cyclicCoordCLE.symm q) • cyclicBasisV3

theorem nodalFieldOfUV_def (u v : Euclid3 → ℝ) (q : Euclid3) :
    nodalFieldOfUV u v q =
      u (cyclicCoordCLE.symm q) • cyclicBasisV2 + v (cyclicCoordCLE.symm q) • cyclicBasisV3 := by
  rw [nodalFieldOfUV]

theorem nodalFieldOfUV_mem_nodalPlane (u v : Euclid3 → ℝ) (q : Euclid3) :
    nodalFieldOfUV u v q ∈ nodalPlane :=
  nodalPlane.add_mem (nodalPlane.smul_mem _ cyclicBasisV2_mem_nodalPlane)
    (nodalPlane.smul_mem _ cyclicBasisV3_mem_nodalPlane)

/-- Coordinate formulas `\eqref{eq:change}` for $(F^1, F^2, F^3)^T$ in terms of $\mathrm{u}$ and
$\mathrm{v}$. -/
@[simp, grind =]
theorem coord_zero_nodalFieldOfUV (u v : Euclid3 → ℝ) (q : Euclid3) :
    coord 0 (nodalFieldOfUV u v q) = (2 / 3 : ℝ) * u (cyclicCoordCLE.symm q) := by
  simp only [nodalFieldOfUV, coord_add, coord_smul, coord_cyclicBasisV2, coord_cyclicBasisV3,
    Fin.isValue, ↓reduceIte, mul_zero, add_zero]
  ring

@[simp, grind =]
theorem coord_one_nodalFieldOfUV (u v : Euclid3 → ℝ) (q : Euclid3) :
    coord 1 (nodalFieldOfUV u v q) =
      (-u (cyclicCoordCLE.symm q) + Real.sqrt 3 * v (cyclicCoordCLE.symm q)) / 3 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  simp only [nodalFieldOfUV, coord_add, coord_smul, coord_cyclicBasisV2, coord_cyclicBasisV3,
    Fin.isValue, one_ne_zero, ↓reduceIte]
  field_simp [hne]
  ring_nf
  simp only [hs]
  ring

@[simp, grind =]
theorem coord_two_nodalFieldOfUV (u v : Euclid3 → ℝ) (q : Euclid3) :
    coord 2 (nodalFieldOfUV u v q) =
      (-u (cyclicCoordCLE.symm q) - Real.sqrt 3 * v (cyclicCoordCLE.symm q)) / 3 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  simp only [nodalFieldOfUV, coord_add, coord_smul, coord_cyclicBasisV2, coord_cyclicBasisV3,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  field_simp [hne]
  ring_nf
  simp only [hs]
  ring

theorem u_comp_eq_three_halves_coord_zero (u v : Euclid3 → ℝ) (q : Euclid3) :
    u (cyclicCoordCLE.symm q) = (3 / 2 : ℝ) * coord 0 (nodalFieldOfUV u v q) := by
  rw [coord_zero_nodalFieldOfUV]
  ring

theorem v_comp_eq_sqrt_three_halves_sub (u v : Euclid3 → ℝ) (q : Euclid3) :
    v (cyclicCoordCLE.symm q) =
      (Real.sqrt 3 / 2) * (coord 1 (nodalFieldOfUV u v q) - coord 2 (nodalFieldOfUV u v q)) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  rw [coord_one_nodalFieldOfUV, coord_two_nodalFieldOfUV]
  field_simp [hne]
  ring_nf
  simp only [hs]
  ring

private lemma vecPartialDeriv_comp_cyclicCoordCLE_symm {g : Euclid3 → ℝ} {q : Euclid3}
    (hg : DifferentiableAt ℝ g (cyclicCoordCLE.symm q)) (j : Fin 3) :
    vecPartialDeriv j (fun p ↦ g (cyclicCoordCLE.symm p)) q =
      ∑ l : Fin 3, (cyclicCoordCLE.symm (EuclideanSpace.single j 1) l) *
        vecPartialDeriv l g (cyclicCoordCLE.symm q) := by
  have hcomp := hg.hasFDerivAt.comp q cyclicCoordCLE.symm.hasFDerivAt
  rw [vecPartialDeriv_eq_fderiv, show (fun p ↦ g (cyclicCoordCLE.symm p)) = g ∘ ⇑cyclicCoordCLE.symm
      from rfl, hcomp.fderiv, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_vecPartialDeriv]
  simp only [smul_eq_mul, ContinuousLinearEquiv.coe_coe]

private lemma vecPartialDeriv_u_comp_coords {u : Euclid3 → ℝ} {q : Euclid3}
    (hu : DifferentiableAt ℝ u (cyclicCoordCLE.symm q)) :
    vecPartialDeriv 0 (fun p ↦ u (cyclicCoordCLE.symm p)) q =
      vecPartialDeriv 0 u (cyclicCoordCLE.symm q) +
        vecPartialDeriv 1 u (cyclicCoordCLE.symm q) ∧
    vecPartialDeriv 1 (fun p ↦ u (cyclicCoordCLE.symm p)) q =
      vecPartialDeriv 0 u (cyclicCoordCLE.symm q) -
        (1 / 2 : ℝ) * vecPartialDeriv 1 u (cyclicCoordCLE.symm q) +
        (Real.sqrt 3 / 2) * vecPartialDeriv 2 u (cyclicCoordCLE.symm q) ∧
    vecPartialDeriv 2 (fun p ↦ u (cyclicCoordCLE.symm p)) q =
      vecPartialDeriv 0 u (cyclicCoordCLE.symm q) -
        (1 / 2 : ℝ) * vecPartialDeriv 1 u (cyclicCoordCLE.symm q) -
        (Real.sqrt 3 / 2) * vecPartialDeriv 2 u (cyclicCoordCLE.symm q) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [vecPartialDeriv_comp_cyclicCoordCLE_symm hu, Fin.sum_univ_three] <;>
    simp <;> ring

private lemma differentiableAt_nodalFieldOfUV {u v : Euclid3 → ℝ} {q : Euclid3}
    (hu : DifferentiableAt ℝ u (cyclicCoordCLE.symm q))
    (hv : DifferentiableAt ℝ v (cyclicCoordCLE.symm q)) :
    DifferentiableAt ℝ (nodalFieldOfUV u v) q := by
  have hu' : DifferentiableAt ℝ (fun p ↦ u (cyclicCoordCLE.symm p)) q :=
    (hu.hasFDerivAt.comp q cyclicCoordCLE.symm.hasFDerivAt).differentiableAt
  have hv' : DifferentiableAt ℝ (fun p ↦ v (cyclicCoordCLE.symm p)) q :=
    (hv.hasFDerivAt.comp q cyclicCoordCLE.symm.hasFDerivAt).differentiableAt
  have hfun : nodalFieldOfUV u v =
      fun p ↦ u (cyclicCoordCLE.symm p) • cyclicBasisV2 +
        v (cyclicCoordCLE.symm p) • cyclicBasisV3 :=
    funext (nodalFieldOfUV_def u v)
  rw [hfun]
  exact (hu'.smul_const cyclicBasisV2).add (hv'.smul_const cyclicBasisV3)

/-- **Cartesian partial derivatives `\eqref{eq:Fia}` (lines 1398–1427)** of
$\mathbf{F} = \mathrm{u} v_2 + \mathrm{v} v_3$ in terms of $(\mathrm{u}_\zeta, \mathrm{u}_\xi,
\mathrm{u}_\eta, \mathrm{v}_\zeta, \mathrm{v}_\xi, \mathrm{v}_\eta)$, with the repaired
$-3\mathrm{v}_\eta$ coefficient in $F^2_z$. -/
theorem vecPartialDeriv_nodalFieldOfUV_coords {u v : Euclid3 → ℝ} {q : Euclid3}
    (hu : DifferentiableAt ℝ u (cyclicCoordCLE.symm q))
    (hv : DifferentiableAt ℝ v (cyclicCoordCLE.symm q)) :
    let w := cyclicCoordCLE.symm q
    let uz := vecPartialDeriv 0 u w
    let uxi := vecPartialDeriv 1 u w
    let uet := vecPartialDeriv 2 u w
    let vz := vecPartialDeriv 0 v w
    let vxi := vecPartialDeriv 1 v w
    let vet := vecPartialDeriv 2 v w
    (coord 0 (vecPartialDeriv 0 (nodalFieldOfUV u v) q) = 2 * (uz + uxi) / 3 ∧
     coord 0 (vecPartialDeriv 1 (nodalFieldOfUV u v) q) =
       2 * uz / 3 - uxi / 3 + uet / Real.sqrt 3 ∧
     coord 0 (vecPartialDeriv 2 (nodalFieldOfUV u v) q) =
       2 * uz / 3 - uxi / 3 - uet / Real.sqrt 3) ∧
    (coord 1 (vecPartialDeriv 0 (nodalFieldOfUV u v) q) =
       (-uz + Real.sqrt 3 * vz - uxi + Real.sqrt 3 * vxi) / 3 ∧
     coord 1 (vecPartialDeriv 1 (nodalFieldOfUV u v) q) =
       (-2 * uz + 2 * Real.sqrt 3 * vz + uxi - Real.sqrt 3 * vxi -
         Real.sqrt 3 * uet + 3 * vet) / 6 ∧
     coord 1 (vecPartialDeriv 2 (nodalFieldOfUV u v) q) =
       (-2 * uz + 2 * Real.sqrt 3 * vz + uxi - Real.sqrt 3 * vxi +
         Real.sqrt 3 * uet - 3 * vet) / 6) ∧
    (coord 2 (vecPartialDeriv 0 (nodalFieldOfUV u v) q) =
       (-uz - Real.sqrt 3 * vz - uxi - Real.sqrt 3 * vxi) / 3 ∧
     coord 2 (vecPartialDeriv 1 (nodalFieldOfUV u v) q) =
       (-2 * uz - 2 * Real.sqrt 3 * vz + uxi + Real.sqrt 3 * vxi -
         Real.sqrt 3 * uet - 3 * vet) / 6 ∧
     coord 2 (vecPartialDeriv 2 (nodalFieldOfUV u v) q) =
       (-2 * uz - 2 * Real.sqrt 3 * vz + uxi + Real.sqrt 3 * vxi +
         Real.sqrt 3 * uet + 3 * vet) / 6) := by
  intro w uz uxi uet vz vxi vet
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  have hF := differentiableAt_nodalFieldOfUV hu hv
  have hcoord_deriv : ∀ (i j : Fin 3),
      coord i (vecPartialDeriv j (nodalFieldOfUV u v) q) =
        vecPartialDeriv j (fun p ↦ coord i (nodalFieldOfUV u v p)) q := by
    intro i j
    let cCLM : CyclicAlg3D →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun a ↦ coord i a
          map_add' := fun a b ↦ coord_add i a b
          map_smul' := fun r a ↦ coord_smul i r a }
    exact (vecPartialDeriv_clm_comp cCLM hF j).symm
  have hu_comp : DifferentiableAt ℝ (fun p ↦ u (cyclicCoordCLE.symm p)) q :=
    (hu.hasFDerivAt.comp q cyclicCoordCLE.symm.hasFDerivAt).differentiableAt
  have hv_comp : DifferentiableAt ℝ (fun p ↦ v (cyclicCoordCLE.symm p)) q :=
    (hv.hasFDerivAt.comp q cyclicCoordCLE.symm.hasFDerivAt).differentiableAt
  obtain ⟨hux, huy, huz⟩ := vecPartialDeriv_u_comp_coords hu
  obtain ⟨hvx, hvy, hvz⟩ := vecPartialDeriv_u_comp_coords hv
  have hf0 : ∀ j : Fin 3, vecPartialDeriv j (fun p ↦ coord 0 (nodalFieldOfUV u v p)) q =
      (2 / 3 : ℝ) * vecPartialDeriv j (fun p ↦ u (cyclicCoordCLE.symm p)) q := fun j ↦ by
    have hfun : (fun p ↦ coord 0 (nodalFieldOfUV u v p)) =
        fun p ↦ (2 / 3 : ℝ) • u (cyclicCoordCLE.symm p) :=
      funext fun p ↦ coord_zero_nodalFieldOfUV u v p
    rw [hfun, vecPartialDeriv_const_smul, smul_eq_mul]
  have hf1 : ∀ j : Fin 3, vecPartialDeriv j (fun p ↦ coord 1 (nodalFieldOfUV u v p)) q =
      (-1 / 3 : ℝ) * vecPartialDeriv j (fun p ↦ u (cyclicCoordCLE.symm p)) q +
      (Real.sqrt 3 / 3) * vecPartialDeriv j (fun p ↦ v (cyclicCoordCLE.symm p)) q := fun j ↦ by
    have h1d : DifferentiableAt ℝ (fun p ↦ (-1 / 3 : ℝ) • u (cyclicCoordCLE.symm p)) q :=
      hu_comp.const_smul (-1 / 3 : ℝ)
    have h2d : DifferentiableAt ℝ (fun p ↦ (Real.sqrt 3 / 3) • v (cyclicCoordCLE.symm p)) q :=
      hv_comp.const_smul (Real.sqrt 3 / 3)
    have hfun : (fun p ↦ coord 1 (nodalFieldOfUV u v p)) =
        fun p ↦ (-1 / 3 : ℝ) • u (cyclicCoordCLE.symm p) +
          (Real.sqrt 3 / 3) • v (cyclicCoordCLE.symm p) :=
      funext fun p ↦ by rw [coord_one_nodalFieldOfUV]; simp [smul_eq_mul]; ring
    rw [hfun, vecPartialDeriv_add h1d h2d, vecPartialDeriv_const_smul, vecPartialDeriv_const_smul,
      smul_eq_mul, smul_eq_mul]
  have hf2 : ∀ j : Fin 3, vecPartialDeriv j (fun p ↦ coord 2 (nodalFieldOfUV u v p)) q =
      (-1 / 3 : ℝ) * vecPartialDeriv j (fun p ↦ u (cyclicCoordCLE.symm p)) q +
      (-Real.sqrt 3 / 3) * vecPartialDeriv j (fun p ↦ v (cyclicCoordCLE.symm p)) q := fun j ↦ by
    have h1d : DifferentiableAt ℝ (fun p ↦ (-1 / 3 : ℝ) • u (cyclicCoordCLE.symm p)) q :=
      hu_comp.const_smul (-1 / 3 : ℝ)
    have h2d : DifferentiableAt ℝ (fun p ↦ (-Real.sqrt 3 / 3) • v (cyclicCoordCLE.symm p)) q :=
      hv_comp.const_smul (-Real.sqrt 3 / 3)
    have hfun : (fun p ↦ coord 2 (nodalFieldOfUV u v p)) =
        fun p ↦ (-1 / 3 : ℝ) • u (cyclicCoordCLE.symm p) +
          (-Real.sqrt 3 / 3) • v (cyclicCoordCLE.symm p) :=
      funext fun p ↦ by rw [coord_two_nodalFieldOfUV]; simp [smul_eq_mul]; ring
    rw [hfun, vecPartialDeriv_add h1d h2d, vecPartialDeriv_const_smul, vecPartialDeriv_const_smul,
      smul_eq_mul, smul_eq_mul]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    rw [hcoord_deriv] <;>
    simp only [hf0, hf1, hf2, hux, huy, huz, hvx, hvy, hvz, uz, uxi, uet, vz, vxi, vet, w] <;>
    field_simp [hne] <;> ring_nf <;> simp only [hs] <;> ring

/-- **Erratum 7a counterexample (`\eqref{eq:Fia}`, line 1417)**: for $u = 0$ and
$v(\zeta,\xi,\eta) = \eta$, the true derivative is $F^2_z = -1/2$, whereas the literal formula in
line 1417 with $+3\mathrm{v}_\eta$ evaluates to $+1/2$. -/
theorem erratum_F2z_sign_counterexample :
    let u : Euclid3 → ℝ := fun _ ↦ 0
    let v : Euclid3 → ℝ := fun w ↦ w 2
    coord 1 (vecPartialDeriv 2 (nodalFieldOfUV u v) 0) = -(1 / 2 : ℝ) ∧
      (-2 * (0 : ℝ) + 2 * Real.sqrt 3 * 0 + 0 - Real.sqrt 3 * 0 +
        Real.sqrt 3 * 0 + 3 * 1) / 6 = 1 / 2 := by
  intro u v
  have hvd : HasFDerivAt v (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ) (cyclicCoordCLE.symm 0) :=
    (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  have hv : DifferentiableAt ℝ v (cyclicCoordCLE.symm 0) := hvd.differentiableAt
  have hv0 : vecPartialDeriv 0 v (cyclicCoordCLE.symm 0) = 0 := by
    rw [vecPartialDeriv_eq_fderiv, hvd.fderiv]; simp
  have hv1 : vecPartialDeriv 1 v (cyclicCoordCLE.symm 0) = 0 := by
    rw [vecPartialDeriv_eq_fderiv, hvd.fderiv]; simp
  have hv2 : vecPartialDeriv 2 v (cyclicCoordCLE.symm 0) = 1 := by
    rw [vecPartialDeriv_eq_fderiv, hvd.fderiv]; simp
  have h := (vecPartialDeriv_nodalFieldOfUV_coords (differentiableAt_const (0 : ℝ)) hv).2.1.2.2
  refine ⟨?_, by norm_num⟩
  rw [h, hv0, hv1, hv2,
    vecPartialDeriv_const (c := (0 : ℝ)) (i := 0),
    vecPartialDeriv_const (c := (0 : ℝ)) (i := 1),
    vecPartialDeriv_const (c := (0 : ℝ)) (i := 2)]
  norm_num

/-- **Erratum 7b counterexample (`\eqref{eq:Fia}`, line 1426)**: for $u = 0$ and
$v(\zeta,\xi,\eta) = \eta$, the true derivative is $F^3_z = +1/2$, whereas the literal formula in
line 1426 with $-3\mathrm{v}_\eta$ evaluates to $-1/2$. -/
theorem erratum_F3z_sign_counterexample :
    let u : Euclid3 → ℝ := fun _ ↦ 0
    let v : Euclid3 → ℝ := fun w ↦ w 2
    coord 2 (vecPartialDeriv 2 (nodalFieldOfUV u v) 0) = 1 / 2 ∧
      (-2 * (0 : ℝ) - 2 * Real.sqrt 3 * 0 + 0 + Real.sqrt 3 * 0 +
        Real.sqrt 3 * 0 - 3 * 1) / 6 = -(1 / 2 : ℝ) := by
  intro u v
  have hvd : HasFDerivAt v (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ) (cyclicCoordCLE.symm 0) :=
    (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  have hv : DifferentiableAt ℝ v (cyclicCoordCLE.symm 0) := hvd.differentiableAt
  have hv0 : vecPartialDeriv 0 v (cyclicCoordCLE.symm 0) = 0 := by
    rw [vecPartialDeriv_eq_fderiv, hvd.fderiv]; simp
  have hv1 : vecPartialDeriv 1 v (cyclicCoordCLE.symm 0) = 0 := by
    rw [vecPartialDeriv_eq_fderiv, hvd.fderiv]; simp
  have hv2 : vecPartialDeriv 2 v (cyclicCoordCLE.symm 0) = 1 := by
    rw [vecPartialDeriv_eq_fderiv, hvd.fderiv]; simp
  have h := (vecPartialDeriv_nodalFieldOfUV_coords (differentiableAt_const (0 : ℝ)) hv).2.2.2.2
  refine ⟨?_, by norm_num⟩
  rw [h, hv0, hv1, hv2,
    vecPartialDeriv_const (c := (0 : ℝ)) (i := 0),
    vecPartialDeriv_const (c := (0 : ℝ)) (i := 1),
    vecPartialDeriv_const (c := (0 : ℝ)) (i := 2)]
  norm_num

/-! ### 2. Induced Cauchy–Riemann System `\eqref{eq:CR-uv}` and Corollary 3.1
(`main.tex`, lines 1430–1470) -/

/-- Induced four-equation Cauchy–Riemann system `\eqref{eq:CR-uv}` in adapted coordinates
$(\zeta, \xi, \eta)$ for $\mathbf{F} = \mathrm{u} v_2 + \mathrm{v} v_3$. -/
def SatisfiesNodalUVCR (u v : Euclid3 → ℝ) (w : Euclid3) : Prop :=
  ((3 / 2 : ℝ) * vecPartialDeriv 1 u w - (Real.sqrt 3 / 2) * vecPartialDeriv 2 u w -
      (2 / Real.sqrt 3) * vecPartialDeriv 0 v w -
      (1 / (2 * Real.sqrt 3)) * vecPartialDeriv 1 v w -
      (1 / 2 : ℝ) * vecPartialDeriv 2 v w = 0) ∧
  (-vecPartialDeriv 0 u w - vecPartialDeriv 1 u w +
      (1 / Real.sqrt 3) * vecPartialDeriv 0 v w -
      (2 / Real.sqrt 3) * vecPartialDeriv 1 v w + vecPartialDeriv 2 v w = 0) ∧
  (-vecPartialDeriv 0 u w + (1 / 2 : ℝ) * vecPartialDeriv 1 u w +
      (Real.sqrt 3 / 2) * vecPartialDeriv 2 u w -
      Real.sqrt 3 * vecPartialDeriv 0 v w -
      (Real.sqrt 3 / 2) * vecPartialDeriv 1 v w +
      (1 / 2 : ℝ) * vecPartialDeriv 2 v w = 0) ∧
  (2 * vecPartialDeriv 0 u w + (1 / 2 : ℝ) * vecPartialDeriv 1 u w -
      (Real.sqrt 3 / 2) * vecPartialDeriv 2 u w +
      (Real.sqrt 3 / 2) * vecPartialDeriv 1 v w +
      (1 / 2 : ℝ) * vecPartialDeriv 2 v w = 0)

theorem satisfiesNodalUVCR_iff (u v : Euclid3 → ℝ) (w : Euclid3) :
    SatisfiesNodalUVCR u v w ↔
      (((3 / 2 : ℝ) * vecPartialDeriv 1 u w - (Real.sqrt 3 / 2) * vecPartialDeriv 2 u w -
          (2 / Real.sqrt 3) * vecPartialDeriv 0 v w -
          (1 / (2 * Real.sqrt 3)) * vecPartialDeriv 1 v w -
          (1 / 2 : ℝ) * vecPartialDeriv 2 v w = 0) ∧
      (-vecPartialDeriv 0 u w - vecPartialDeriv 1 u w +
          (1 / Real.sqrt 3) * vecPartialDeriv 0 v w -
          (2 / Real.sqrt 3) * vecPartialDeriv 1 v w + vecPartialDeriv 2 v w = 0) ∧
      (-vecPartialDeriv 0 u w + (1 / 2 : ℝ) * vecPartialDeriv 1 u w +
          (Real.sqrt 3 / 2) * vecPartialDeriv 2 u w -
          Real.sqrt 3 * vecPartialDeriv 0 v w -
          (Real.sqrt 3 / 2) * vecPartialDeriv 1 v w +
          (1 / 2 : ℝ) * vecPartialDeriv 2 v w = 0) ∧
      (2 * vecPartialDeriv 0 u w + (1 / 2 : ℝ) * vecPartialDeriv 1 u w -
          (Real.sqrt 3 / 2) * vecPartialDeriv 2 u w +
          (Real.sqrt 3 / 2) * vecPartialDeriv 1 v w +
          (1 / 2 : ℝ) * vecPartialDeriv 2 v w = 0)) :=
  Iff.rfl

/-- Equivalence between `SatisfiesCyclicCR4 (nodalFieldOfUV u v) q` and `SatisfiesNodalUVCR u v`
at $w = T^{-1}(q)$ (lines 1430–1453). -/
theorem satisfiesCyclicCR4_nodalFieldOfUV_iff {u v : Euclid3 → ℝ} {q : Euclid3}
    (hu : DifferentiableAt ℝ u (cyclicCoordCLE.symm q))
    (hv : DifferentiableAt ℝ v (cyclicCoordCLE.symm q)) :
    SatisfiesCyclicCR4 (nodalFieldOfUV u v) q ↔
      SatisfiesNodalUVCR u v (cyclicCoordCLE.symm q) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  obtain ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩ :=
    vecPartialDeriv_nodalFieldOfUV_coords hu hv
  simp only [satisfiesCyclicCR4_iff, satisfiesNodalUVCR_iff]
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  set uz := vecPartialDeriv 0 u (cyclicCoordCLE.symm q)
  set uxi := vecPartialDeriv 1 u (cyclicCoordCLE.symm q)
  set uet := vecPartialDeriv 2 u (cyclicCoordCLE.symm q)
  set vz := vecPartialDeriv 0 v (cyclicCoordCLE.symm q)
  set vxi := vecPartialDeriv 1 v (cyclicCoordCLE.symm q)
  set vet := vecPartialDeriv 2 v (cyclicCoordCLE.symm q)
  set s := Real.sqrt 3
  have eq1_id :
      2 * (uz + uxi) / 3 - (2 * uz / 3 - uxi / 3 + uet / s) -
        (-uz + s * vz - uxi + s * vxi) / 3 +
        (-2 * uz - 2 * s * vz + uxi + s * vxi - s * uet - 3 * vet) / 6 =
      (3 / 2) * uxi - (s / 2) * uet - (2 / s) * vz - (1 / (2 * s)) * vxi - (1 / 2) * vet := by
    field_simp [hne]; ring_nf; simp only [hs]; ring
  have eq2_id :
      -(2 * (uz + uxi) / 3) +
        (-2 * uz + 2 * s * vz + uxi - s * vxi - s * uet + 3 * vet) / 6 +
        (-uz - s * vz - uxi - s * vxi) / 3 -
        (-2 * uz - 2 * s * vz + uxi + s * vxi - s * uet - 3 * vet) / 6 =
      -uz - uxi + (1 / s) * vz - (2 / s) * vxi + vet := by
    field_simp [hne]; ring_nf; simp only [hs]; ring
  have eq3_id :
      -(2 * uz / 3 - uxi / 3 - uet / s) -
        (-uz + s * vz - uxi + s * vxi) / 3 +
        (-uz - s * vz - uxi - s * vxi) / 3 +
        (-2 * uz - 2 * s * vz + uxi + s * vxi + s * uet + 3 * vet) / 6 =
      -uz + (1 / 2) * uxi + (s / 2) * uet - s * vz - (s / 2) * vxi + (1 / 2) * vet := by
    field_simp [hne]; ring_nf; simp only [hs]; ring
  have eq4_id :
      2 * (uz + uxi) / 3 + (2 * uz / 3 - uxi / 3 - uet / s) -
        (-2 * uz + 2 * s * vz + uxi - s * vxi + s * uet - 3 * vet) / 6 -
        (-uz - s * vz - uxi - s * vxi) / 3 =
      2 * uz + (1 / 2) * uxi - (s / 2) * uet + (s / 2) * vxi + (1 / 2) * vet := by
    field_simp [hne]; ring_nf; simp only [hs]; ring
  rw [eq1_id, eq2_id, eq3_id, eq4_id]

/-- **Erratum 8 counterexample (`\eqref{eq:CR-uv}`, lines 1434–1453)**: the linear functions
$u(\zeta,\xi,\eta) = \zeta + 4\xi$, $v(\zeta,\xi,\eta) = 0$ satisfy the literal first equation of
`\eqref{eq:CR-uv}` ($2\mathrm{u}_\zeta - \frac{1}{2}\mathrm{u}_\xi - \dots = 2(1) -
\frac{1}{2}(4) = 0$), whereas `SatisfiesCyclicCR4 (nodalFieldOfUV u v) 0` fails. -/
theorem erratum_CR_uv_counterexample :
    let u : Euclid3 → ℝ := fun w ↦ w 0 + 4 * w 1
    let v : Euclid3 → ℝ := fun _ ↦ 0
    2 * vecPartialDeriv 0 u 0 - (1 / 2 : ℝ) * vecPartialDeriv 1 u 0 -
        (Real.sqrt 3 / 2) * vecPartialDeriv 2 u 0 +
        (Real.sqrt 3 / 2) * vecPartialDeriv 1 v 0 -
        (1 / 2 : ℝ) * vecPartialDeriv 2 v 0 = 0 ∧
      ¬SatisfiesCyclicCR4 (nodalFieldOfUV u v) 0 := by
  intro u v
  have hp : ∀ j : Fin 3, HasFDerivAt (fun w : Euclid3 ↦ w j)
      (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ) 0 :=
    fun j ↦ (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  have hud : HasFDerivAt u _ 0 := (hp 0).add ((hp 1).const_mul 4)
  have hu0 : vecPartialDeriv 0 u 0 = 1 := by
    rw [vecPartialDeriv_eq_fderiv, hud.fderiv]; simp
  have hu1 : vecPartialDeriv 1 u 0 = 4 := by
    rw [vecPartialDeriv_eq_fderiv, hud.fderiv]; simp
  have hu2 : vecPartialDeriv 2 u 0 = 0 := by
    rw [vecPartialDeriv_eq_fderiv, hud.fderiv]; simp
  have hsymm0 : cyclicCoordCLE.symm (0 : Euclid3) = 0 := map_zero _
  refine ⟨?_, ?_⟩
  · rw [hu0, hu1, hu2,
      vecPartialDeriv_const (c := (0 : ℝ)) (i := 1),
      vecPartialDeriv_const (c := (0 : ℝ)) (i := 2)]
    ring
  · have hud' : DifferentiableAt ℝ u (cyclicCoordCLE.symm 0) := by
      rw [hsymm0]; exact hud.differentiableAt
    rw [satisfiesCyclicCR4_nodalFieldOfUV_iff hud' (differentiableAt_const 0)]
    simp only [satisfiesNodalUVCR_iff, hsymm0]
    rw [hu0, hu1, hu2,
      vecPartialDeriv_const (c := (0 : ℝ)) (i := 1),
      vecPartialDeriv_const (c := (0 : ℝ)) (i := 2)]
    rintro ⟨_, _, _, h4⟩
    norm_num at h4

private def nodalMulLeftAInv : CyclicAlg3D →L[ℝ] CyclicAlg3D :=
  LinearMap.toContinuousLinearMap
    { toFun := fun μ ↦
        ((-coord 0 μ + coord 1 μ) / 3) • e1 +
        ((-coord 0 μ - 2 * coord 1 μ) / 3) • e2 +
        ((2 * coord 0 μ + coord 1 μ) / 3) • e3
      map_add' := fun μ₁ μ₂ ↦ ext_coord fun i ↦ by fin_cases i <;> simp <;> ring
      map_smul' := fun r μ ↦ ext_coord fun i ↦ by fin_cases i <;> simp <;> ring }

private lemma nodalMulLeftAInv_spec {μ : CyclicAlg3D} (hμ : μ ∈ nodalPlane) :
    nodalMulLeftAInv μ * (-e1 + e2) = μ := by
  rw [mem_nodalPlane_iff] at hμ
  refine ext_coord fun i ↦ ?_
  fin_cases i
  · change coord 0 (nodalMulLeftAInv μ * (-e1 + e2)) = coord 0 μ
    rw [coord_zero_mul_cyclic]
    simp only [nodalMulLeftAInv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, coord_add, coord_smul, coord_neg, coord_e1, coord_e2, coord_e3,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
    linarith
  · change coord 1 (nodalMulLeftAInv μ * (-e1 + e2)) = coord 1 μ
    rw [coord_one_mul_cyclic]
    simp only [nodalMulLeftAInv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, coord_add, coord_smul, coord_neg, coord_e1, coord_e2, coord_e3,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
    linarith
  · change coord 2 (nodalMulLeftAInv μ * (-e1 + e2)) = coord 2 μ
    rw [coord_two_mul_cyclic]
    simp only [nodalMulLeftAInv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, coord_add, coord_smul, coord_neg, coord_e1, coord_e2, coord_e3,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
    linarith

/-- **Corollary 3.1 (lines 1455–1469)**: if $\mathbf{F} = \mathrm{u} v_2 + \mathrm{v} v_3$
satisfies the induced Cauchy–Riemann equations `SatisfiesNodalUVCR u v` on an open set, then
$\tilde{\mathrm{u}}(q) = \mathrm{u}(\zeta(q),\xi(q),\eta(q))$ and
$\tilde{\mathrm{v}}(q) = \mathrm{v}(\zeta(q),\xi(q),\eta(q))$ are harmonic
($\Delta\tilde{\mathrm{u}} = 0$, $\Delta\tilde{\mathrm{v}} = 0$), and for $C^3$ data all first
partial derivatives of $\Delta\tilde{\mathrm{u}}$ and $\Delta\tilde{\mathrm{v}}$ vanish as well. -/
theorem harmonic_uv_of_satisfiesNodalUVCR {u v : Euclid3 → ℝ} {U : Set Euclid3}
    (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u (cyclicCoordCLE.symm '' U))
    (hv : ContDiffOn ℝ 2 v (cyclicCoordCLE.symm '' U))
    (hcr : ∀ q ∈ U, SatisfiesNodalUVCR u v (cyclicCoordCLE.symm q)) :
    (∀ q ∈ U,
      Laplacian.laplacian (fun p ↦ u (cyclicCoordCLE.symm p)) q = 0 ∧
      Laplacian.laplacian (fun p ↦ v (cyclicCoordCLE.symm p)) q = 0) ∧
    (ContDiffOn ℝ 3 u (cyclicCoordCLE.symm '' U) →
      ContDiffOn ℝ 3 v (cyclicCoordCLE.symm '' U) →
      ∀ q ∈ U, ∀ i : Fin 3,
        vecPartialDeriv i (Laplacian.laplacian (fun p ↦ u (cyclicCoordCLE.symm p))) q = 0 ∧
        vecPartialDeriv i (Laplacian.laplacian (fun p ↦ v (cyclicCoordCLE.symm p))) q = 0) := by
  have hmaps : Set.MapsTo cyclicCoordCLE.symm U (cyclicCoordCLE.symm '' U) :=
    Set.mapsTo_image _ U
  have hu_comp2 : ContDiffOn ℝ 2 (fun p ↦ u (cyclicCoordCLE.symm p)) U :=
    hu.comp cyclicCoordCLE.symm.contDiff.contDiffOn hmaps
  have hv_comp2 : ContDiffOn ℝ 2 (fun p ↦ v (cyclicCoordCLE.symm p)) U :=
    hv.comp cyclicCoordCLE.symm.contDiff.contDiffOn hmaps
  let F : Euclid3 → CyclicAlg3D := nodalFieldOfUV u v
  have hF2 : ContDiffOn ℝ 2 F U := by
    have hfun : F = fun p ↦
        u (cyclicCoordCLE.symm p) • cyclicBasisV2 +
          v (cyclicCoordCLE.symm p) • cyclicBasisV3 :=
      funext (nodalFieldOfUV_def u v)
    rw [hfun]
    exact (hu_comp2.smul contDiffOn_const).add (hv_comp2.smul contDiffOn_const)
  let F' : Euclid3 → CyclicAlg3D := fun p ↦ nodalMulLeftAInv (vecPartialDeriv 0 F p)
  have hd0_F : ContDiffOn ℝ 1 (vecPartialDeriv 0 F) U := by
    have heq : vecPartialDeriv 0 F =
        fun p ↦ ContinuousLinearMap.apply ℝ CyclicAlg3D (EuclideanSpace.single 0 1)
          (fderiv ℝ F p) :=
      funext fun p ↦ vecPartialDeriv_eq_fderiv 0 F p
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ CyclicAlg3D (EuclideanSpace.single 0 1)).contDiff
      |>.comp_contDiffOn (hF2.fderiv_of_isOpen hU (m := 1) (by norm_num))
  have hF'_c1 : ContDiffOn ℝ 1 F' U := nodalMulLeftAInv.contDiff.comp_contDiffOn hd0_F
  have ha0 : vecPartialDeriv 0 (cyclicHarmonicMap 0) 0 = -e1 + e2 := by
    refine ext_coord fun i ↦ ?_
    rw [coord_vecPartialDeriv_cyclicHarmonicMap, cyclicHarmonicMat_def]
    fin_cases i <;> simp
  have hF'_deriv : HasPreTwistedDerivOn (cyclicHarmonicMap 0) F F' U := by
    rw [hasPreTwistedDerivOn_iff]
    intro p hp
    have hu1 : DifferentiableAt ℝ u (cyclicCoordCLE.symm p) :=
      (hu.differentiableOn (by norm_num) _ (Set.mem_image_of_mem _ hp)).differentiableAt
        ((cyclicCoordCLE.symm.isOpenMap U hU).mem_nhds (Set.mem_image_of_mem _ hp))
    have hv1 : DifferentiableAt ℝ v (cyclicCoordCLE.symm p) :=
      (hv.differentiableOn (by norm_num) _ (Set.mem_image_of_mem _ hp)).differentiableAt
        ((cyclicCoordCLE.symm.isOpenMap U hU).mem_nhds (Set.mem_image_of_mem _ hp))
    have hF_diff : DifferentiableAt ℝ F p := differentiableAt_nodalFieldOfUV hu1 hv1
    have hcrF : SatisfiesCyclicCR4 F p :=
      (satisfiesCyclicCR4_nodalFieldOfUV_iff hu1 hv1).mpr (hcr p hp)
    obtain ⟨G, hG⟩ := (exists_hasPreTwistedDerivAt_cyclicHarmonic_of_mem_nodalPlane_iff 0
      (nodalFieldOfUV_mem_nodalPlane u v) hF_diff).mpr hcrF
    have hG0 : vecPartialDeriv 0 F p = G * (-e1 + e2) := by
      have ha_p : vecPartialDeriv 0 (cyclicHarmonicMap 0) p = -e1 + e2 := by
        refine ext_coord fun i ↦ ?_
        rw [coord_vecPartialDeriv_cyclicHarmonicMap, cyclicHarmonicMat_def]
        fin_cases i <;> simp
      rw [hG.vecPartialDeriv_eq 0, ha_p]
    have hd0_mem : vecPartialDeriv 0 F p ∈ nodalPlane := by
      rw [hG0]
      refine nodalPlane_mul_mem_right ?_ G
      rw [mem_nodalPlane_iff]
      simp
    have hdiff_mul : (F' p - G) * (-e1 + e2) = 0 := by
      rw [sub_mul, nodalMulLeftAInv_spec hd0_mem, hG0, sub_self]
    have hne12 : (-e1 + e2 : CyclicAlg3D) ≠ 0 := fun h ↦ by
      have hc := congrArg (coord 0) h
      simp at hc
    have hmem12 : (-e1 + e2 : CyclicAlg3D) ∈ nodalPlane := by rw [mem_nodalPlane_iff]; simp
    have ht : F' p - G ∈ trisectorLine := mem_trisectorLine_of_mul_eq_zero hne12 hmem12 hdiff_mul
    have ha_col : ∀ j : Fin 3, vecPartialDeriv j (cyclicHarmonicMap 0) p ∈ nodalPlane := fun j ↦ by
      rw [mem_nodalPlane_iff, coord_vecPartialDeriv_cyclicHarmonicMap,
        coord_vecPartialDeriv_cyclicHarmonicMap, coord_vecPartialDeriv_cyclicHarmonicMap,
        cyclicHarmonicMat_def]
      fin_cases j <;> simp
    have hmap0 : cyclicHarmonicMap 0 = affineVecField cyclicHarmonicMat 0 :=
      funext (cyclicHarmonicMap_def 0)
    refine (hasPreTwistedDerivAt_iff _ _ _ _).mpr ⟨?_, hF_diff, fun w ↦ ?_⟩
    · rw [hmap0]
      exact differentiableAt_affineVecField cyclicHarmonicMat 0 p
    · rw [((hasPreTwistedDerivAt_iff _ _ _ _).mp hG).2.2 w,
        fderiv_apply_eq_sum_vecPartialDeriv (cyclicHarmonicMap 0) p w, Fin.sum_univ_three]
      have hcol_eq : ∀ j : Fin 3,
          G * vecPartialDeriv j (cyclicHarmonicMap 0) p =
            F' p * vecPartialDeriv j (cyclicHarmonicMap 0) p := fun j ↦
        sub_eq_zero.mp (by
          rw [← sub_mul, mul_comm]
          have htg : G - F' p ∈ trisectorLine := by
            simpa [neg_sub] using trisectorLine.neg_mem ht
          exact mul_eq_zero_of_mem_nodalPlane_of_mem_trisectorLine (ha_col j) htg)
      simp only [mul_add, mul_smul_comm, hcol_eq 0, hcol_eq 1, hcol_eq 2]
  have hF'2 : ∀ p ∈ U,
      ∃ F'' : CyclicAlg3D, HasPreTwistedDerivAt (cyclicHarmonicMap 0) F' F'' p := by
    intro p hp
    have hF'_diff : DifferentiableAt ℝ F' p :=
      (hF'_c1.differentiableOn one_ne_zero p hp).differentiableAt (hU.mem_nhds hp)
    have hF'_plane : ∀ r : Euclid3, F' r ∈ nodalPlane := fun r ↦ by
      rw [mem_nodalPlane_iff]
      simp only [F', nodalMulLeftAInv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, coord_add, coord_smul, coord_e1, coord_e2, coord_e3,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
      ring
    rw [exists_hasPreTwistedDerivAt_cyclicHarmonic_of_mem_nodalPlane_iff 0 hF'_plane hF'_diff,
      ← satisfiesCyclicCR9_iff_satisfiesCyclicCR4,
      ← satisfiesPreTwistedCR_cyclicHarmonic_iff_satisfiesCyclicCR9 0,
      satisfiesPreTwistedCR_iff]
    have ha_const : ∀ (j : Fin 3) (r : Euclid3),
        vecPartialDeriv j (cyclicHarmonicMap 0) r = vecPartialDeriv j (cyclicHarmonicMap 0) p := by
      intro j r
      refine ext_coord fun i ↦ ?_
      simp [coord_vecPartialDeriv_cyclicHarmonicMap]
    let mulA : Fin 3 → CyclicAlg3D →L[ℝ] CyclicAlg3D := fun j ↦
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ vecPartialDeriv j (cyclicHarmonicMap 0) p * x
          map_add' := fun x y ↦ mul_add _ x y
          map_smul' := fun c x ↦ mul_smul_comm c _ x }
    have hcomm_deriv : ∀ i j : Fin 3,
        vecPartialDeriv i (vecPartialDeriv j F) p =
          vecPartialDeriv j (cyclicHarmonicMap 0) p * vecPartialDeriv i F' p := by
      intro i j
      have heq : vecPartialDeriv j F =ᶠ[𝓝 p] fun r ↦ mulA j (F' r) := by
        filter_upwards [hU.mem_nhds hp] with r hr
        change vecPartialDeriv j F r = vecPartialDeriv j (cyclicHarmonicMap 0) p * F' r
        rw [((hasPreTwistedDerivOn_iff _ _ _ _).mp hF'_deriv r hr).vecPartialDeriv_eq j,
          ha_const j r, mul_comm]
      rw [vecPartialDeriv_congr_eventuallyEq heq i, vecPartialDeriv_clm_comp (mulA j) hF'_diff i]
      rfl
    have hmixed : ∀ i j : Fin 3,
        vecPartialDeriv i (vecPartialDeriv j F) p = vecPartialDeriv j (vecPartialDeriv i F) p := by
      intro i j
      refine ext_coord fun k ↦ ?_
      let cCLM : CyclicAlg3D →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun x ↦ coord k x
            map_add' := fun x y ↦ coord_add k x y
            map_smul' := fun c x ↦ coord_smul k c x }
      have hFp2 : ContDiffAt ℝ 2 F p := (hF2 p hp).contDiffAt (hU.mem_nhds hp)
      have hFk2 : ContDiffAt ℝ 2 (fun r ↦ cCLM (F r)) p := cCLM.contDiff.contDiffAt.comp p hFp2
      have h1 : ∀ a b : Fin 3, coord k (vecPartialDeriv a (vecPartialDeriv b F) p) =
          Curvilinear.partialDeriv a (Curvilinear.partialDeriv b (fun r ↦ cCLM (F r))) p := by
        intro a b
        have hdb_diff : DifferentiableAt ℝ (vecPartialDeriv b F) p := by
          have hdb_c1 : ContDiffOn ℝ 1 (vecPartialDeriv b F) U := by
            have heq : vecPartialDeriv b F =
                fun r ↦ ContinuousLinearMap.apply ℝ CyclicAlg3D (EuclideanSpace.single b 1)
                  (fderiv ℝ F r) :=
              funext fun r ↦ vecPartialDeriv_eq_fderiv b F r
            rw [heq]
            exact (ContinuousLinearMap.apply ℝ CyclicAlg3D (EuclideanSpace.single b 1)).contDiff
              |>.comp_contDiffOn (hF2.fderiv_of_isOpen hU (m := 1) (by norm_num))
          exact (hdb_c1.differentiableOn one_ne_zero p hp).differentiableAt (hU.mem_nhds hp)
        have hstep1 : cCLM (vecPartialDeriv a (vecPartialDeriv b F) p) =
            vecPartialDeriv a (fun r ↦ cCLM (vecPartialDeriv b F r)) p :=
          (vecPartialDeriv_clm_comp cCLM hdb_diff a).symm
        have hev : (fun r ↦ cCLM (vecPartialDeriv b F r)) =ᶠ[𝓝 p]
            Curvilinear.partialDeriv b (fun r ↦ cCLM (F r)) := by
          filter_upwards [hU.mem_nhds hp] with r hr
          have hFr : DifferentiableAt ℝ F r :=
            (hF2.differentiableOn (by norm_num) r hr).differentiableAt (hU.mem_nhds hr)
          rw [← vecPartialDeriv_real_eq_partialDeriv, vecPartialDeriv_clm_comp cCLM hFr b]
        change cCLM (vecPartialDeriv a (vecPartialDeriv b F) p) = _
        rw [hstep1, vecPartialDeriv_congr_eventuallyEq hev a, vecPartialDeriv_real_eq_partialDeriv]
      rw [h1 i j, h1 j i, Curvilinear.partialDeriv_comm hFk2 i j]
    refine ⟨?_, ?_, ?_⟩
    · rw [← ha_const 1 p, ← ha_const 0 p, ← hcomm_deriv 0 1, ← hcomm_deriv 1 0, hmixed 0 1]
    · rw [← ha_const 2 p, ← ha_const 0 p, ← hcomm_deriv 0 2, ← hcomm_deriv 2 0, hmixed 0 2]
    · rw [← ha_const 2 p, ← ha_const 1 p, ← hcomm_deriv 1 2, ← hcomm_deriv 2 1, hmixed 1 2]
  have hlap_uv : ∀ q ∈ U,
      Laplacian.laplacian (fun p ↦ u (cyclicCoordCLE.symm p)) q = 0 ∧
      Laplacian.laplacian (fun p ↦ v (cyclicCoordCLE.symm p)) q = 0 := by
    intro q hq
    obtain ⟨F'', hF''⟩ := hF'2 q hq
    have hFq2 : ContDiffAt ℝ 2 F q := (hF2 q hq).contDiffAt (hU.mem_nhds hq)
    have h0 := (laplacian_eq_zero_of_cyclicHarmonic 0 hU hq hFq2 hF'_deriv hF'').1
    let c0CLM : CyclicAlg3D →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ (3 / 2 : ℝ) * coord 0 x
          map_add' := fun x y ↦ by rw [coord_add]; ring
          map_smul' := fun c x ↦ by rw [coord_smul]; simp; ring }
    let c12CLM : CyclicAlg3D →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ (Real.sqrt 3 / 2) * (coord 1 x - coord 2 x)
          map_add' := fun x y ↦ by rw [coord_add, coord_add]; ring
          map_smul' := fun c x ↦ by rw [coord_smul, coord_smul]; simp; ring }
    refine ⟨?_, ?_⟩
    · have hu_eq : (fun p ↦ u (cyclicCoordCLE.symm p)) = fun p ↦ c0CLM (F p) :=
        funext fun p ↦ u_comp_eq_three_halves_coord_zero u v p
      rw [hu_eq]
      exact (hFq2.laplacian_CLM_comp_left (l := c0CLM)).trans
        ((congrArg c0CLM h0).trans (map_zero c0CLM))
    · have hv_eq : (fun p ↦ v (cyclicCoordCLE.symm p)) = fun p ↦ c12CLM (F p) :=
        funext fun p ↦ v_comp_eq_sqrt_three_halves_sub u v p
      rw [hv_eq]
      exact (hFq2.laplacian_CLM_comp_left (l := c12CLM)).trans
        ((congrArg c12CLM h0).trans (map_zero c12CLM))
  refine ⟨hlap_uv, fun _ _ q hq i ↦ ?_⟩
  have hu_ev : Laplacian.laplacian (fun p ↦ u (cyclicCoordCLE.symm p)) =ᶠ[𝓝 q]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hq] with p hp
    exact (hlap_uv p hp).1
  have hv_ev : Laplacian.laplacian (fun p ↦ v (cyclicCoordCLE.symm p)) =ᶠ[𝓝 q]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hq] with p hp
    exact (hlap_uv p hp).2
  exact ⟨by rw [vecPartialDeriv_congr_eventuallyEq hu_ev i, vecPartialDeriv_const],
    by rw [vecPartialDeriv_congr_eventuallyEq hv_ev i, vecPartialDeriv_const]⟩

/-! ### 3. $V(\Pi)$-Parallel Fields, System `\eqref{eq:desglose}`, and 2D CR Equations
`\eqref{eq:2D-CR}` (`main.tex`, lines 1585–1624) -/

/-- The $V(\Pi)$-parallel Euclidean vector field $\mathbf{V} = V(\mathbf{F}) = \mathrm{u} w_2 +
\mathrm{v} w_3$ associated with $\mathbf{F} = \mathrm{u} v_2 + \mathrm{v} v_3$ (lines 1585–1595). -/
def lamellarPlaneFieldOfUV (u v : Euclid3 → ℝ) (q : Euclid3) : Euclid3 :=
  lamellarFieldOfCyclic (nodalFieldOfUV u v) q

theorem lamellarPlaneFieldOfUV_def (u v : Euclid3 → ℝ) (q : Euclid3) :
    lamellarPlaneFieldOfUV u v q = lamellarFieldOfCyclic (nodalFieldOfUV u v) q := by
  rw [lamellarPlaneFieldOfUV]

theorem lamellarPlaneFieldOfUV_eq_linear_comb (u v : Euclid3 → ℝ) (q : Euclid3) :
    lamellarPlaneFieldOfUV u v q =
      u (cyclicCoordCLE.symm q) • (lamellarMap cyclicBasisV2).toEuclid +
        v (cyclicCoordCLE.symm q) • (lamellarMap cyclicBasisV3).toEuclid := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  ext i
  fin_cases i
  · change lamellarFieldOfCyclic (nodalFieldOfUV u v) q 0 =
      u (cyclicCoordCLE.symm q) * coord 0 (lamellarMap cyclicBasisV2) +
        v (cyclicCoordCLE.symm q) * coord 0 (lamellarMap cyclicBasisV3)
    rw [lamellarFieldOfCyclic_apply_zero, coord_one_nodalFieldOfUV, coord_two_nodalFieldOfUV,
      lamellarMap_cyclicBasisV2, lamellarMap_cyclicBasisV3_eq_basis]
    simp only [coord_neg, coord_add, coord_sub, coord_smul, coord_e1, coord_e2, coord_e3,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp [hne]
    ring_nf
    simp only [hs]
    ring
  · change lamellarFieldOfCyclic (nodalFieldOfUV u v) q 1 =
      u (cyclicCoordCLE.symm q) * coord 1 (lamellarMap cyclicBasisV2) +
        v (cyclicCoordCLE.symm q) * coord 1 (lamellarMap cyclicBasisV3)
    rw [lamellarFieldOfCyclic_apply_one, coord_zero_nodalFieldOfUV, coord_two_nodalFieldOfUV,
      lamellarMap_cyclicBasisV2, lamellarMap_cyclicBasisV3_eq_basis]
    simp only [coord_neg, coord_add, coord_sub, coord_smul, coord_e1, coord_e2, coord_e3,
      Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
    field_simp [hne]
    ring_nf
    simp only [hs]
    ring
  · change lamellarFieldOfCyclic (nodalFieldOfUV u v) q 2 =
      u (cyclicCoordCLE.symm q) * coord 2 (lamellarMap cyclicBasisV2) +
        v (cyclicCoordCLE.symm q) * coord 2 (lamellarMap cyclicBasisV3)
    rw [lamellarFieldOfCyclic_apply_two, coord_zero_nodalFieldOfUV, coord_one_nodalFieldOfUV,
      lamellarMap_cyclicBasisV2, lamellarMap_cyclicBasisV3_eq_basis]
    simp only [coord_neg, coord_add, coord_sub, coord_smul, coord_e1, coord_e2, coord_e3,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp [hne]
    ring_nf
    simp only [hs]
    ring

@[simp, grind =]
theorem lamellarPlaneFieldOfUV_apply_zero (u v : Euclid3 → ℝ) (q : Euclid3) :
    lamellarPlaneFieldOfUV u v q 0 = -(2 / Real.sqrt 3) * v (cyclicCoordCLE.symm q) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  simp only [lamellarPlaneFieldOfUV_def, lamellarFieldOfCyclic_apply_zero,
    coord_one_nodalFieldOfUV, coord_two_nodalFieldOfUV]
  field_simp [hne]
  ring_nf
  simp only [hs]
  ring

@[simp, grind =]
theorem lamellarPlaneFieldOfUV_apply_one (u v : Euclid3 → ℝ) (q : Euclid3) :
    lamellarPlaneFieldOfUV u v q 1 =
      -u (cyclicCoordCLE.symm q) - (1 / Real.sqrt 3) * v (cyclicCoordCLE.symm q) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  simp only [lamellarPlaneFieldOfUV_def, lamellarFieldOfCyclic_apply_one,
    coord_zero_nodalFieldOfUV, coord_two_nodalFieldOfUV]
  field_simp [hne]
  ring_nf
  simp only [hs]
  ring

@[simp, grind =]
theorem lamellarPlaneFieldOfUV_apply_two (u v : Euclid3 → ℝ) (q : Euclid3) :
    lamellarPlaneFieldOfUV u v q 2 =
      -u (cyclicCoordCLE.symm q) + (1 / Real.sqrt 3) * v (cyclicCoordCLE.symm q) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  simp only [lamellarPlaneFieldOfUV_def, lamellarFieldOfCyclic_apply_two,
    coord_zero_nodalFieldOfUV, coord_one_nodalFieldOfUV]
  field_simp [hne]
  ring_nf
  simp only [hs]
  ring

/-- Four-equation first-order linear system `\eqref{eq:desglose}` (lines 1597–1611, with the
repaired sign on $w_2 = V(v_2) = -(e_2 + e_3)$) expressing $\mathrm{div}\,\mathbf{V} = 0$ and
$\mathrm{curl}\,\mathbf{V} = \mathbf{0}$ for $\mathbf{V} = \tilde{\mathrm{u}} w_2 +
\tilde{\mathrm{v}} w_3$, where $\tilde{\mathrm{u}}(q) = \mathrm{u}(\zeta(q),\xi(q),\eta(q))$ and
$\tilde{\mathrm{v}}(q) = \mathrm{v}(\zeta(q),\xi(q),\eta(q))$. -/
def SatisfiesDesgloseSystem (u v : Euclid3 → ℝ) (q : Euclid3) : Prop :=
  let uTil : Euclid3 → ℝ := fun p ↦ u (cyclicCoordCLE.symm p)
  let vTil : Euclid3 → ℝ := fun p ↦ v (cyclicCoordCLE.symm p)
  (-vecPartialDeriv 1 uTil q - vecPartialDeriv 2 uTil q -
      (2 / Real.sqrt 3) * vecPartialDeriv 0 vTil q -
      (1 / Real.sqrt 3) * vecPartialDeriv 1 vTil q +
      (1 / Real.sqrt 3) * vecPartialDeriv 2 vTil q = 0) ∧
  (-vecPartialDeriv 1 uTil q + vecPartialDeriv 2 uTil q +
      (1 / Real.sqrt 3) * vecPartialDeriv 1 vTil q +
      (1 / Real.sqrt 3) * vecPartialDeriv 2 vTil q = 0) ∧
  (vecPartialDeriv 0 uTil q - (1 / Real.sqrt 3) * vecPartialDeriv 0 vTil q -
      (2 / Real.sqrt 3) * vecPartialDeriv 2 vTil q = 0) ∧
  (-vecPartialDeriv 0 uTil q - (1 / Real.sqrt 3) * vecPartialDeriv 0 vTil q +
      (2 / Real.sqrt 3) * vecPartialDeriv 1 vTil q = 0)

theorem satisfiesDesgloseSystem_iff (u v : Euclid3 → ℝ) (q : Euclid3) :
    SatisfiesDesgloseSystem u v q ↔
      (let uTil : Euclid3 → ℝ := fun p ↦ u (cyclicCoordCLE.symm p)
      let vTil : Euclid3 → ℝ := fun p ↦ v (cyclicCoordCLE.symm p)
      (-vecPartialDeriv 1 uTil q - vecPartialDeriv 2 uTil q -
          (2 / Real.sqrt 3) * vecPartialDeriv 0 vTil q -
          (1 / Real.sqrt 3) * vecPartialDeriv 1 vTil q +
          (1 / Real.sqrt 3) * vecPartialDeriv 2 vTil q = 0) ∧
      (-vecPartialDeriv 1 uTil q + vecPartialDeriv 2 uTil q +
          (1 / Real.sqrt 3) * vecPartialDeriv 1 vTil q +
          (1 / Real.sqrt 3) * vecPartialDeriv 2 vTil q = 0) ∧
      (vecPartialDeriv 0 uTil q - (1 / Real.sqrt 3) * vecPartialDeriv 0 vTil q -
          (2 / Real.sqrt 3) * vecPartialDeriv 2 vTil q = 0) ∧
      (-vecPartialDeriv 0 uTil q - (1 / Real.sqrt 3) * vecPartialDeriv 0 vTil q +
          (2 / Real.sqrt 3) * vecPartialDeriv 1 vTil q = 0)) :=
  Iff.rfl

/-- Equivalence between solenoidal/lamellar conditions $\mathrm{div}\,\mathbf{V}(q) = 0 \wedge
\mathrm{curl}\,\mathbf{V}(q) = \mathbf{0}$ for $\mathbf{V} = \tilde{\mathrm{u}} w_2 +
\tilde{\mathrm{v}} w_3$ and the 4-equation system `SatisfiesDesgloseSystem u v q`
(`\eqref{eq:desglose}`, lines 1596–1611). -/
theorem isSolenoidalLamellarAt_lamellarPlaneFieldOfUV_iff {u v : Euclid3 → ℝ} {q : Euclid3}
    (hu : DifferentiableAt ℝ u (cyclicCoordCLE.symm q))
    (hv : DifferentiableAt ℝ v (cyclicCoordCLE.symm q)) :
    (Curvilinear.divergence (fun i p ↦ lamellarPlaneFieldOfUV u v p i) q = 0 ∧
      curl3D (lamellarPlaneFieldOfUV u v) q = 0) ↔
    SatisfiesDesgloseSystem u v q := by
  let uTil : Euclid3 → ℝ := fun p ↦ u (cyclicCoordCLE.symm p)
  let vTil : Euclid3 → ℝ := fun p ↦ v (cyclicCoordCLE.symm p)
  have huTil : DifferentiableAt ℝ uTil q :=
    (hu.hasFDerivAt.comp q cyclicCoordCLE.symm.hasFDerivAt).differentiableAt
  have hvTil : DifferentiableAt ℝ vTil q :=
    (hv.hasFDerivAt.comp q cyclicCoordCLE.symm.hasFDerivAt).differentiableAt
  have hv0 : ∀ j : Fin 3,
      Curvilinear.partialDeriv j (fun p ↦ lamellarPlaneFieldOfUV u v p 0) q =
        -(2 / Real.sqrt 3) * vecPartialDeriv j vTil q := fun j ↦ by
    have hfun : (fun p ↦ lamellarPlaneFieldOfUV u v p 0) =
        fun p ↦ (-(2 / Real.sqrt 3) : ℝ) • vTil p :=
      funext fun p ↦ lamellarPlaneFieldOfUV_apply_zero u v p
    rw [hfun, ← vecPartialDeriv_real_eq_partialDeriv, vecPartialDeriv_const_smul, smul_eq_mul]
  have hv1 : ∀ j : Fin 3,
      Curvilinear.partialDeriv j (fun p ↦ lamellarPlaneFieldOfUV u v p 1) q =
        -vecPartialDeriv j uTil q - (1 / Real.sqrt 3) * vecPartialDeriv j vTil q := fun j ↦ by
    have hn : DifferentiableAt ℝ (fun p ↦ -uTil p) q := huTil.neg
    have hs1 : DifferentiableAt ℝ (fun p ↦ (1 / Real.sqrt 3 : ℝ) • vTil p) q :=
      hvTil.const_smul (1 / Real.sqrt 3 : ℝ)
    have hfun : (fun p ↦ lamellarPlaneFieldOfUV u v p 1) =
        fun p ↦ -uTil p - (1 / Real.sqrt 3 : ℝ) • vTil p :=
      funext fun p ↦ by rw [lamellarPlaneFieldOfUV_apply_one]; simp [smul_eq_mul]; ring
    rw [hfun, ← vecPartialDeriv_real_eq_partialDeriv, vecPartialDeriv_sub hn hs1,
      vecPartialDeriv_neg, vecPartialDeriv_const_smul, smul_eq_mul]
  have hv2 : ∀ j : Fin 3,
      Curvilinear.partialDeriv j (fun p ↦ lamellarPlaneFieldOfUV u v p 2) q =
        -vecPartialDeriv j uTil q + (1 / Real.sqrt 3) * vecPartialDeriv j vTil q := fun j ↦ by
    have hn : DifferentiableAt ℝ (fun p ↦ -uTil p) q := huTil.neg
    have hs1 : DifferentiableAt ℝ (fun p ↦ (1 / Real.sqrt 3 : ℝ) • vTil p) q :=
      hvTil.const_smul (1 / Real.sqrt 3 : ℝ)
    have hfun : (fun p ↦ lamellarPlaneFieldOfUV u v p 2) =
        fun p ↦ -uTil p + (1 / Real.sqrt 3 : ℝ) • vTil p :=
      funext fun p ↦ by rw [lamellarPlaneFieldOfUV_apply_two]; simp [smul_eq_mul]; ring
    rw [hfun, ← vecPartialDeriv_real_eq_partialDeriv, vecPartialDeriv_add hn hs1,
      vecPartialDeriv_neg, vecPartialDeriv_const_smul, smul_eq_mul]
  rw [Curvilinear.divergence_def, Fin.sum_univ_three]
  dsimp only
  rw [hv0 0, hv1 1, hv2 2]
  have hcurl_iff : curl3D (lamellarPlaneFieldOfUV u v) q = 0 ↔
      curl3D (lamellarPlaneFieldOfUV u v) q 0 = 0 ∧
      curl3D (lamellarPlaneFieldOfUV u v) q 1 = 0 ∧
      curl3D (lamellarPlaneFieldOfUV u v) q 2 = 0 :=
    ⟨fun h ↦ ⟨by rw [h]; rfl, by rw [h]; rfl, by rw [h]; rfl⟩,
     fun ⟨h0, h1, h2⟩ ↦ by ext i; fin_cases i <;> assumption⟩
  rw [hcurl_iff, curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two,
    hv2 1, hv1 2, hv0 2, hv2 0, hv1 0, hv0 1]
  simp only [satisfiesDesgloseSystem_iff, uTil, vTil]
  constructor
  · rintro ⟨hdiv, hc0, hc1, hc2⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨e1, e2, e3, e4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Two-dimensional Cauchy–Riemann equations along $\{w_2, w_3\}$** (repaired `\eqref{eq:2D-CR}`,
lines 1618–1624): every solution of `SatisfiesDesgloseSystem u v q` satisfies
$D_{w_2}\tilde{\mathrm{u}}(q) = -D_{w_3}\tilde{\mathrm{v}}(q)$ and
$D_{w_3}\tilde{\mathrm{u}}(q) = D_{w_2}\tilde{\mathrm{v}}(q)$, where $w_2 = V(v_2)$ and
$w_3 = V(v_3)$. -/
theorem directionalDeriv_w2_w3_cr_of_satisfiesDesgloseSystem {u v : Euclid3 → ℝ} {q : Euclid3}
    (h : SatisfiesDesgloseSystem u v q) :
    let uTil : Euclid3 → ℝ := fun p ↦ u (cyclicCoordCLE.symm p)
    let vTil : Euclid3 → ℝ := fun p ↦ v (cyclicCoordCLE.symm p)
    let w2 : Euclid3 := (lamellarMap cyclicBasisV2).toEuclid
    let w3 : Euclid3 := (lamellarMap cyclicBasisV3).toEuclid
    directionalDeriv w2 uTil q = -directionalDeriv w3 vTil q ∧
      directionalDeriv w3 uTil q = directionalDeriv w2 vTil q := by
  intro uTil vTil w2 w3
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  have hw2_coords : w2 0 = 0 ∧ w2 1 = -1 ∧ w2 2 = -1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      change coord _ (lamellarMap cyclicBasisV2) = _ <;>
      simp [lamellarMap_cyclicBasisV2]
  have hw3_coords :
      w3 0 = -(2 / Real.sqrt 3) ∧ w3 1 = -(1 / Real.sqrt 3) ∧ w3 2 = 1 / Real.sqrt 3 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      change coord _ (lamellarMap cyclicBasisV3) = _ <;>
      rw [lamellarMap_cyclicBasisV3_eq_basis] <;>
      simp <;> ring
  have hdw2 : ∀ g : Euclid3 → ℝ,
      directionalDeriv w2 g q = -vecPartialDeriv 1 g q - vecPartialDeriv 2 g q := fun g ↦ by
    rw [directionalDeriv_def, fderiv_apply_eq_sum_vecPartialDeriv, Fin.sum_univ_three,
      hw2_coords.1, hw2_coords.2.1, hw2_coords.2.2]
    simp only [smul_eq_mul]
    ring
  have hdw3 : ∀ g : Euclid3 → ℝ,
      directionalDeriv w3 g q =
        -(2 / Real.sqrt 3) * vecPartialDeriv 0 g q -
          (1 / Real.sqrt 3) * vecPartialDeriv 1 g q +
          (1 / Real.sqrt 3) * vecPartialDeriv 2 g q := fun g ↦ by
    rw [directionalDeriv_def, fderiv_apply_eq_sum_vecPartialDeriv, Fin.sum_univ_three,
      hw3_coords.1, hw3_coords.2.1, hw3_coords.2.2]
    simp only [smul_eq_mul]
    ring
  rw [satisfiesDesgloseSystem_iff] at h
  rcases h with ⟨e1, e2, e3, e4⟩
  dsimp only [uTil, vTil] at e1 e2 e3 e4 ⊢
  rw [hdw2 uTil, hdw3 vTil, hdw3 uTil, hdw2 vTil]
  dsimp only [uTil, vTil]
  refine ⟨by linarith, ?_⟩
  have he2 : (-vecPartialDeriv 1 (fun p ↦ u (cyclicCoordCLE.symm p)) q +
      vecPartialDeriv 2 (fun p ↦ u (cyclicCoordCLE.symm p)) q) * Real.sqrt 3 +
      vecPartialDeriv 1 (fun p ↦ v (cyclicCoordCLE.symm p)) q +
      vecPartialDeriv 2 (fun p ↦ v (cyclicCoordCLE.symm p)) q = 0 := by
    have := congrArg (· * Real.sqrt 3) e2
    field_simp [hne] at this
    linarith
  have he3 : Real.sqrt 3 * vecPartialDeriv 0 (fun p ↦ u (cyclicCoordCLE.symm p)) q -
      vecPartialDeriv 0 (fun p ↦ v (cyclicCoordCLE.symm p)) q -
      2 * vecPartialDeriv 2 (fun p ↦ v (cyclicCoordCLE.symm p)) q = 0 := by
    have := congrArg (· * Real.sqrt 3) e3
    field_simp [hne] at this
    linarith
  have he4 : -Real.sqrt 3 * vecPartialDeriv 0 (fun p ↦ u (cyclicCoordCLE.symm p)) q -
      vecPartialDeriv 0 (fun p ↦ v (cyclicCoordCLE.symm p)) q +
      2 * vecPartialDeriv 1 (fun p ↦ v (cyclicCoordCLE.symm p)) q = 0 := by
    have := congrArg (· * Real.sqrt 3) e4
    field_simp [hne] at this
    linarith
  have hsqrt_lin :
      -2 * vecPartialDeriv 0 (fun p ↦ u (cyclicCoordCLE.symm p)) q -
        vecPartialDeriv 1 (fun p ↦ u (cyclicCoordCLE.symm p)) q +
        vecPartialDeriv 2 (fun p ↦ u (cyclicCoordCLE.symm p)) q -
      Real.sqrt 3 * (-vecPartialDeriv 1 (fun p ↦ v (cyclicCoordCLE.symm p)) q -
        vecPartialDeriv 2 (fun p ↦ v (cyclicCoordCLE.symm p)) q) = 0 := by
    set u0 := vecPartialDeriv 0 (fun p ↦ u (cyclicCoordCLE.symm p)) q
    set u1 := vecPartialDeriv 1 (fun p ↦ u (cyclicCoordCLE.symm p)) q
    set u2 := vecPartialDeriv 2 (fun p ↦ u (cyclicCoordCLE.symm p)) q
    set v0 := vecPartialDeriv 0 (fun p ↦ v (cyclicCoordCLE.symm p)) q
    set v1 := vecPartialDeriv 1 (fun p ↦ v (cyclicCoordCLE.symm p)) q
    set v2 := vecPartialDeriv 2 (fun p ↦ v (cyclicCoordCLE.symm p)) q
    have hmul : Real.sqrt 3 *
        (-2 * u0 - u1 + u2 - Real.sqrt 3 * (-v1 - v2)) = 0 := by
      calc Real.sqrt 3 * (-2 * u0 - u1 + u2 - Real.sqrt 3 * (-v1 - v2))
          = ((-u1 + u2) * Real.sqrt 3 + v1 + v2) +
              (-Real.sqrt 3 * u0 - v0 + 2 * v1) -
              (Real.sqrt 3 * u0 - v0 - 2 * v2) +
              (-v1 - v2) * (3 - Real.sqrt 3 ^ 2) := by ring
        _ = 0 := by rw [he2, he3, he4, hs]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hne
  field_simp [hne]
  linarith

/-- **Erratum 9 counterexample (`\eqref{eq:2D-CR}`, line 1621)**: for the linear solution
$\tilde{\mathrm{u}}(x, y, z) = \frac{1}{\sqrt{3}} x - \frac{1}{\sqrt{3}} y - \frac{2}{\sqrt{3}} z$,
$\tilde{\mathrm{v}}(x, y, z) = x + y$ of `SatisfiesDesgloseSystem`, we have
$D_{w_3}\tilde{\mathrm{u}}(0) = -1 = D_{w_2}\tilde{\mathrm{v}}(0)$, whereas the literal formula
$\frac{1}{3} D_{w_2}\tilde{\mathrm{v}}(0)$ evaluates to $-1/3 \neq -1$. -/
theorem erratum_2D_CR_factor_third_counterexample :
    let uTil : Euclid3 → ℝ := fun q ↦
      (1 / Real.sqrt 3) * q 0 - (1 / Real.sqrt 3) * q 1 - (2 / Real.sqrt 3) * q 2
    let vTil : Euclid3 → ℝ := fun q ↦ q 0 + q 1
    let u : Euclid3 → ℝ := fun w ↦ uTil (cyclicCoordCLE w)
    let v : Euclid3 → ℝ := fun w ↦ vTil (cyclicCoordCLE w)
    let w2 : Euclid3 := (lamellarMap cyclicBasisV2).toEuclid
    let w3 : Euclid3 := (lamellarMap cyclicBasisV3).toEuclid
    SatisfiesDesgloseSystem u v 0 ∧
      directionalDeriv w3 uTil 0 = -1 ∧
      directionalDeriv w2 vTil 0 = -1 ∧
      directionalDeriv w3 uTil 0 ≠ (1 / 3 : ℝ) * directionalDeriv w2 vTil 0 := by
  intro uTil vTil u v w2 w3
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  have hp : ∀ j : Fin 3, HasFDerivAt (fun q : Euclid3 ↦ q j)
      (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ) 0 :=
    fun j ↦ (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  have hud : HasFDerivAt uTil _ 0 :=
    (((hp 0).const_mul (1 / Real.sqrt 3)).sub ((hp 1).const_mul (1 / Real.sqrt 3))).sub
      ((hp 2).const_mul (2 / Real.sqrt 3))
  have hvd : HasFDerivAt vTil _ 0 := (hp 0).add (hp 1)
  have hu0 : vecPartialDeriv 0 uTil 0 = 1 / Real.sqrt 3 := by
    rw [vecPartialDeriv_eq_fderiv, hud.fderiv]; simp
  have hu1 : vecPartialDeriv 1 uTil 0 = -(1 / Real.sqrt 3) := by
    rw [vecPartialDeriv_eq_fderiv, hud.fderiv]; simp
  have hu2 : vecPartialDeriv 2 uTil 0 = -(2 / Real.sqrt 3) := by
    rw [vecPartialDeriv_eq_fderiv, hud.fderiv]; simp
  have hv0 : vecPartialDeriv 0 vTil 0 = 1 := by
    rw [vecPartialDeriv_eq_fderiv, hvd.fderiv]; simp
  have hv1 : vecPartialDeriv 1 vTil 0 = 1 := by
    rw [vecPartialDeriv_eq_fderiv, hvd.fderiv]; simp
  have hv2 : vecPartialDeriv 2 vTil 0 = 0 := by
    rw [vecPartialDeriv_eq_fderiv, hvd.fderiv]; simp
  have hu_comp : (fun p ↦ u (cyclicCoordCLE.symm p)) = uTil :=
    funext fun p ↦ by simp [u]
  have hv_comp : (fun p ↦ v (cyclicCoordCLE.symm p)) = vTil :=
    funext fun p ↦ by simp [v]
  have hdes : SatisfiesDesgloseSystem u v 0 := by
    simp only [satisfiesDesgloseSystem_iff, hu_comp, hv_comp, hu0, hu1, hu2, hv0, hv1, hv2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [hne]; ring_nf
    · field_simp [hne]; ring
    · field_simp [hne]; ring
    · field_simp [hne]; ring
  have hcr := directionalDeriv_w2_w3_cr_of_satisfiesDesgloseSystem hdes
  dsimp only at hcr
  rw [hu_comp, hv_comp] at hcr
  have hw2_v : directionalDeriv w2 vTil 0 = -1 := by
    have hw2_coords : w2 0 = 0 ∧ w2 1 = -1 ∧ w2 2 = -1 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        change coord _ (lamellarMap cyclicBasisV2) = _ <;>
        simp [lamellarMap_cyclicBasisV2]
    rw [directionalDeriv_def, fderiv_apply_eq_sum_vecPartialDeriv, Fin.sum_univ_three,
      hw2_coords.1, hw2_coords.2.1, hw2_coords.2.2, hv0, hv1, hv2]
    simp only [smul_eq_mul]
    ring
  have hw3_u : directionalDeriv w3 uTil 0 = -1 := by
    rw [hcr.2, hw2_v]
  refine ⟨hdes, hw3_u, hw2_v, ?_⟩
  rw [hw3_u, hw2_v]
  norm_num

end Papers.arxiv_2312_05093
