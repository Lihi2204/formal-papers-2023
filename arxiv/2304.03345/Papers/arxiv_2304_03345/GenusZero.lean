module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Ji, "A note on regular polyhedra over
   finite fields", arXiv:2304.03345v1 (2023-04-06), https://arxiv.org/abs/2304.03345v1. Original
   paper copyright (c) 2023 Caleb Ji, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2304_03345.Cartographic
public import Papers.arxiv_2304_03345.UniversalPolyhedron

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Genus-$0$ Classical Regular Polyhedra and Finite-Field Specializations

Following Section 2 (cartographic and real triangle-group bridges) and Section 3.1 (genus-$0$
classical regular polyhedra and their reductions to finite fields) of Caleb Ji, *A note on regular
polyhedra over finite fields* (`arXiv:2304.03345v1`), this module formalizes in Lean with standard
axioms:

1. Universal linear representations of Grothendieck's cartographic group $\underline{C}_2$ and
   oriented cartographic group $\underline{C}_2^+$ into $\mathrm{GL}(3, R)$ at $(x, y) \in R^2$,
   compatible with $\underline{C}_2^+ \hookrightarrow \underline{C}_2$ and surjecting onto
   `polyhedronGroup R x y`.
2. The real realization $G_{p, q} \simeq^* \mathrm{polyhedronGroup}(\mathbb{R}, \cos\theta_q,
   \cos\gamma_{p, q})$ for all $p, q \ge 3$ and exact algebraic evaluations of Table 2's Platonic
   angle cosines.
3. Field-level and $\mathbb{Z}/p\mathbb{Z}$ automorphism group identifications ($A_4$, $S_4$,
   $A_5$) for all five classical regular polyhedra wherever their cosines are defined, together
   with the characteristic-$2$ collapse of the cube to $S_3$ with $\mathrm{ord}(\rho_v) = 3$ and
   $\mathrm{ord}(\rho_f) = 2$.

## Main declarations

* `cartographicRep`, `orientedCartographicRep`, `orientedCartographicOntoPolyhedronGroup`,
  `orientedCartographicOntoPolyhedronGroup_surjective`: linear representations of $\underline{C}_2$
  and $\underline{C}_2^+$ and surjection onto `polyhedronGroup R x y`.
* `realPolyhedronGroupEquiv`, `tetrahedron_realCosTheta`, `tetrahedron_realCosGamma`,
  `cube_realCosTheta`, `cube_realCosGamma`, `octahedron_realCosTheta`, `octahedron_realCosGamma`,
  `dodecahedron_realCosTheta`, `dodecahedron_realCosGamma`, `icosahedron_realCosTheta`,
  `icosahedron_realCosGamma`: real realization of $G_{p, q}$ and Table 2 Platonic cosines.
* `tetrahedronGroupEquiv`, `tetrahedronGroupZModEquiv`, `cubeGroupEquiv_of_two_ne_zero`,
  `cubeGroupEquiv_of_two_eq_zero`, `cubeGroupZModEquiv_of_ne_two`, `cubeGroupZModTwoEquiv`,
  `cube_orderOf_rotV_zmod_two`, `cube_orderOf_rotF_zmod_two`, `octahedronGroupEquiv`,
  `octahedronGroupZModEquiv`, `dodecahedronGroupEquiv`, `dodecahedronGroupZModEquiv`,
  `dodecahedronGroupZModElevenEquiv`, `icosahedronGroupEquiv`, `icosahedronGroupZModEquiv`,
  `icosahedronGroupZModFiveEquiv`, `icosahedronGroupZModElevenEquiv`: field and finite-field
  Platonic automorphism groups and generator orders.

## Source correspondence

* Section 2 (lines 278–357): `cartographicRep`, `orientedCartographicRep`,
  `cartographicRep_comp_orientedToCartographic`, `orientedCartographicRep_range`,
  `orientedCartographicOntoPolyhedronGroup`, `orientedCartographicOntoPolyhedronGroup_surjective`,
  `realPolyhedronGroupEquiv`.
* Section 3.1, Table 2 (lines 418–433) and Proposition 3.1 (lines 436–448):
  `tetrahedron_realCosTheta`, `tetrahedron_realCosGamma`, `cube_realCosTheta`, `cube_realCosGamma`,
  `octahedron_realCosTheta`, `octahedron_realCosGamma`, `dodecahedron_realCosTheta`,
  `dodecahedron_realCosGamma`, `icosahedron_realCosTheta`, `icosahedron_realCosGamma`,
  `tetrahedronGroupEquiv`, `tetrahedronGroupZModEquiv`, `cubeGroupEquiv_of_two_ne_zero`,
  `cubeGroupEquiv_of_two_eq_zero`, `cubeGroupZModEquiv_of_ne_two`, `cubeGroupZModTwoEquiv`,
  `cube_orderOf_rotV_zmod_two`, `cube_orderOf_rotF_zmod_two`, `octahedronGroupEquiv`,
  `octahedronGroupZModEquiv`, `dodecahedronGroupEquiv`, `dodecahedronGroupZModEquiv`,
  `dodecahedronGroupZModElevenEquiv`, `icosahedronGroupEquiv`, `icosahedronGroupZModEquiv`,
  `icosahedronGroupZModFiveEquiv`, `icosahedronGroupZModElevenEquiv`.

## Formalization Notes

* In Section 3.1 (line 394), the prose swaps the excluded prime sets of the dodecahedron and
  icosahedron: Table 2 (lines 428–429) gives $((1 - \sqrt{5})/4, -\sqrt{5}/5)$ for the dodecahedron
  ($p \ne 2, 5$; `dodecahedronGroupZModEquiv`) and $(1/2, -\sqrt{5}/3)$ for the icosahedron
  ($p \ne 2, 3$; `icosahedronGroupZModEquiv`), which is well-defined at $p = 5$ with $s = 0$
  (`icosahedronGroupZModFiveEquiv`).
-/

public section

namespace Papers.arxiv_2304_03345

/-! ### 1. Cartographic and Oriented Cartographic Linear Representations -/

section CartographicRepresentations

variable (R : Type*) [CommRing R]

/-- Universal linear representation of Grothendieck's cartographic group $\underline{C}_2$ into
$\mathrm{GL}(3, R)$ at angle-cosine parameters $(x, y)$, sending $\sigma_v \mapsto \mathrm{reflV}$,
$\sigma_e \mapsto \mathrm{reflE}(x)$, and $\sigma_f \mapsto \mathrm{reflF}(y)$. -/
def cartographicRep (x y : R) : CartographicGroup →* Matrix.GeneralLinearGroup (Fin 3) R :=
  cartographicLift (reflV R) (reflE R x) (reflF R y)
    (reflV_sq R) (reflE_sq R x) (reflF_sq R y) (reflV_mul_reflF_sq R y)
/-- Defining formula for `cartographicRep R x y` in terms of `cartographicLift`. -/
theorem cartographicRep_def (x y : R) :
    cartographicRep R x y =
      cartographicLift (reflV R) (reflE R x) (reflF R y)
        (reflV_sq R) (reflE_sq R x) (reflF_sq R y) (reflV_mul_reflF_sq R y) := (rfl)
/-- `cartographicRep R x y` sends the vertex reflection `sigmaV` to `reflV R`. -/
@[simp, grind =] theorem cartographicRep_sigmaV (x y : R) :
    cartographicRep R x y sigmaV = reflV R := by rw [cartographicRep_def, cartographicLift_sigmaV]
/-- `cartographicRep R x y` sends the edge reflection `sigmaE` to `reflE R x`. -/
@[simp, grind =] theorem cartographicRep_sigmaE (x y : R) :
    cartographicRep R x y sigmaE = reflE R x := by rw [cartographicRep_def, cartographicLift_sigmaE]
/-- `cartographicRep R x y` sends the face reflection `sigmaF` to `reflF R y`. -/
@[simp, grind =] theorem cartographicRep_sigmaF (x y : R) :
    cartographicRep R x y sigmaF = reflF R y := by rw [cartographicRep_def, cartographicLift_sigmaF]

/-- Universal linear representation of the oriented cartographic group $\underline{C}_2^+$ into
$\mathrm{GL}(3, R)$ at parameters $(x, y)$, sending $\rho_v \mapsto \mathrm{rotV}(x, y)^{-1}$,
$\rho_e \mapsto \mathrm{rotE}(y)$, and $\rho_f \mapsto \mathrm{rotF}(x)^{-1}$. -/
def orientedCartographicRep (x y : R) :
    OrientedCartographicGroup →* Matrix.GeneralLinearGroup (Fin 3) R :=
  orientedCartographicLift (rotV R x y)⁻¹ (rotE R y) (rotF R x)⁻¹
    (rotF_inv_mul_rotE_mul_rotV_inv R x y) (rotE_sq R y)
/-- Defining formula for `orientedCartographicRep R x y` in terms of `orientedCartographicLift`. -/
theorem orientedCartographicRep_def (x y : R) :
    orientedCartographicRep R x y =
      orientedCartographicLift (rotV R x y)⁻¹ (rotE R y) (rotF R x)⁻¹
        (rotF_inv_mul_rotE_mul_rotV_inv R x y) (rotE_sq R y) := (rfl)
/-- `orientedCartographicRep R x y` sends `rhoV` to `(rotV R x y)⁻¹`. -/
@[simp, grind =] theorem orientedCartographicRep_rhoV (x y : R) :
    orientedCartographicRep R x y rhoV = (rotV R x y)⁻¹ := by
  rw [orientedCartographicRep_def, orientedCartographicLift_rhoV]
/-- `orientedCartographicRep R x y` sends `rhoE` to `rotE R y`. -/
@[simp, grind =] theorem orientedCartographicRep_rhoE (x y : R) :
    orientedCartographicRep R x y rhoE = rotE R y := by
  rw [orientedCartographicRep_def, orientedCartographicLift_rhoE]
/-- `orientedCartographicRep R x y` sends `rhoF` to `(rotF R x)⁻¹`. -/
@[simp, grind =] theorem orientedCartographicRep_rhoF (x y : R) :
    orientedCartographicRep R x y rhoF = (rotF R x)⁻¹ := by
  rw [orientedCartographicRep_def, orientedCartographicLift_rhoF]

/-- Restricting `cartographicRep R x y` along the index-$2$ embedding `orientedToCartographic`
recovers `orientedCartographicRep R x y`. -/
theorem cartographicRep_comp_orientedToCartographic (x y : R) :
    (cartographicRep R x y).comp orientedToCartographic = orientedCartographicRep R x y := by
  ext
  · simp only [MonoidHom.comp_apply, orientedToCartographic_rhoV, map_mul, cartographicRep_sigmaF,
      cartographicRep_sigmaE, orientedCartographicRep_rhoV, rotV_eq_reflE_mul_reflF, mul_inv_rev,
      reflF_inv, reflE_inv]
  · simp only [MonoidHom.comp_apply, orientedToCartographic_rhoF, map_mul, cartographicRep_sigmaE,
      cartographicRep_sigmaV, orientedCartographicRep_rhoF, rotF_eq_reflV_mul_reflE, mul_inv_rev,
      reflE_inv, reflV_inv]
/-- Compatibility of `orientedCartographicRep R x y` with `triangleZeroTwoZeroRep R x y` along the
canonical isomorphism `orientedCartographicEquivTriangle : C₂⁺ ≃* Δ(0, 2, 0)`. -/
theorem orientedCartographicRep_eq_comp_triangle (x y : R) :
    orientedCartographicRep R x y =
      (triangleZeroTwoZeroRep R x y).comp orientedCartographicEquivTriangle.toMonoidHom := by
  ext <;> simp
/-- The image of `orientedCartographicRep R x y` in $\mathrm{GL}(3, R)$ is precisely
`polyhedronGroup R x y`. -/
theorem orientedCartographicRep_range (x y : R) :
    (orientedCartographicRep R x y).range = polyhedronGroup R x y := by
  rw [orientedCartographicRep_eq_comp_triangle, MonoidHom.range_comp,
    MonoidHom.range_eq_top.mpr orientedCartographicEquivTriangle.surjective, Subgroup.map_top,
    range_triangleZeroTwoZeroRep]

/-- Canonical quotient homomorphism from `OrientedCartographicGroup` onto `polyhedronGroup R x y`,
exhibiting every regular polyhedron group over $R$ as a quotient of $\underline{C}_2^+$. -/
def orientedCartographicOntoPolyhedronGroup (x y : R) :
    OrientedCartographicGroup →* polyhedronGroup R x y :=
  (orientedCartographicRep R x y).codRestrict (polyhedronGroup R x y) fun g ↦
    orientedCartographicRep_range R x y ▸ ⟨g, rfl⟩
/-- Defining coercion formula for `orientedCartographicOntoPolyhedronGroup R x y`. -/
theorem orientedCartographicOntoPolyhedronGroup_def (x y : R) (g : OrientedCartographicGroup) :
    (orientedCartographicOntoPolyhedronGroup R x y g : Matrix.GeneralLinearGroup (Fin 3) R) =
      orientedCartographicRep R x y g := (rfl)
/-- Coercing `orientedCartographicOntoPolyhedronGroup R x y g` to $\mathrm{GL}(3, R)$ evaluates
`orientedCartographicRep R x y g`. -/
@[simp, grind =] theorem orientedCartographicOntoPolyhedronGroup_coe (x y : R)
    (g : OrientedCartographicGroup) :
    (orientedCartographicOntoPolyhedronGroup R x y g : Matrix.GeneralLinearGroup (Fin 3) R) =
      orientedCartographicRep R x y g := (rfl)
/-- For every commutative ring $R$ and parameters $(x, y) \in R^2$, the homomorphism
`orientedCartographicOntoPolyhedronGroup R x y` is surjective onto `polyhedronGroup R x y`. -/
theorem orientedCartographicOntoPolyhedronGroup_surjective (x y : R) :
    Function.Surjective (orientedCartographicOntoPolyhedronGroup R x y) := by
  rintro ⟨h, hh⟩; rw [← orientedCartographicRep_range R x y] at hh; rcases hh with ⟨g, rfl⟩
  exact ⟨g, rfl⟩

end CartographicRepresentations

/-! ### 2. Real Realization of $G_{p, q}$ and Classical Platonic Angle Cosines -/

section RealPolyhedronAndPlatonicAngles

/-- For all integers $p, q \ge 3$, the combinatorial regular polyhedron quotient $G_{p, q}$ is
isomorphic to the real matrix group `polyhedronGroup ℝ (realCosTheta q) (realCosGamma p q)`. -/
noncomputable def realPolyhedronGroupEquiv {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    RegularPolyhedronQuotient p q ≃*
      polyhedronGroup ℝ (realCosTheta q) (realCosGamma p q) :=
  (regularPolyhedronQuotientEquivTriangle p q).trans (realPolyhedronGroupEquivTriangle hp hq)
/-- Defining formula for `realPolyhedronGroupEquiv hp hq`. -/
theorem realPolyhedronGroupEquiv_def {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    realPolyhedronGroupEquiv hp hq =
      (regularPolyhedronQuotientEquivTriangle p q).trans
        (realPolyhedronGroupEquivTriangle hp hq) := (rfl)
/-- Coercing `realPolyhedronGroupEquiv hp hq g` to $\mathrm{GL}(3, \mathbb{R})$ applies
`realTriangleToGL hp hq` after `regularPolyhedronQuotientEquivTriangle p q`. -/
@[simp, grind =] theorem realPolyhedronGroupEquiv_coe {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (g : RegularPolyhedronQuotient p q) :
    (realPolyhedronGroupEquiv hp hq g : Matrix.GeneralLinearGroup (Fin 3) ℝ) =
      realTriangleToGL hp hq (regularPolyhedronQuotientEquivTriangle p q g) := by
  rw [realPolyhedronGroupEquiv_def, MulEquiv.trans_apply,
    coe_realPolyhedronGroupEquivTriangle_apply]
/-- `realPolyhedronGroupEquiv hp hq` sends `quotRhoV p q` to `rotV` at the real $(p, q)$ cosines. -/
theorem realPolyhedronGroupEquiv_quotRhoV {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (realPolyhedronGroupEquiv hp hq (quotRhoV p q) : Matrix.GeneralLinearGroup (Fin 3) ℝ) =
      rotV ℝ (realCosTheta q) (realCosGamma p q) := by simp
/-- `realPolyhedronGroupEquiv hp hq` sends `quotRhoE p q` to `rotV * rotF` at the real $(p, q)$
cosines. -/
theorem realPolyhedronGroupEquiv_quotRhoE {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (realPolyhedronGroupEquiv hp hq (quotRhoE p q) : Matrix.GeneralLinearGroup (Fin 3) ℝ) =
      rotV ℝ (realCosTheta q) (realCosGamma p q) * rotF ℝ (realCosTheta q) := by simp
/-- `realPolyhedronGroupEquiv hp hq` sends `quotRhoF p q` to `rotF` at the real $(p, q)$ cosines. -/
theorem realPolyhedronGroupEquiv_quotRhoF {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (realPolyhedronGroupEquiv hp hq (quotRhoF p q) : Matrix.GeneralLinearGroup (Fin 3) ℝ) =
      rotF ℝ (realCosTheta q) := by simp

/-- Face-angle cosine of the regular tetrahedron $(3, 3)$: $\cos\theta = 1/2$. -/
theorem tetrahedron_realCosTheta : realCosTheta 3 = 1 / 2 := by
  rw [realCosTheta_def, Nat.cast_ofNat]
  have hang : ((3 : ℝ) - 2) * Real.pi / 3 = Real.pi / 3 := by ring
  rw [hang, Real.cos_pi_div_three]
/-- Face-angle cosine of the regular cube $(3, 4)$: $\cos\theta = 0$. -/
theorem cube_realCosTheta : realCosTheta 4 = 0 := by
  rw [realCosTheta_def, Nat.cast_ofNat]
  have hang : ((4 : ℝ) - 2) * Real.pi / 4 = Real.pi / 2 := by ring
  rw [hang, Real.cos_pi_div_two]

private theorem sin_sq_pi_div_three : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
  have h := one_add_realCosTheta (by decide : 3 ≠ 0)
  rw [tetrahedron_realCosTheta, Nat.cast_ofNat] at h; linarith
private theorem sin_sq_pi_div_four : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
  have h := one_add_realCosTheta (by decide : 4 ≠ 0)
  rw [cube_realCosTheta, Nat.cast_ofNat] at h; linarith
private theorem cos_sq_pi_div_four : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
  linarith [Real.sin_sq_add_cos_sq (Real.pi / 4), sin_sq_pi_div_four]
private theorem cos_sq_pi_div_five : Real.cos (Real.pi / 5) ^ 2 = (3 + Real.sqrt 5) / 8 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_pi_div_five]; linear_combination (1 / 16) * hs5
private theorem sin_sq_pi_div_five : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
  linarith [Real.sin_sq_add_cos_sq (Real.pi / 5), cos_sq_pi_div_five]

/-- Dihedral-angle cosine of the regular tetrahedron $(3, 3)$: $\cos\gamma = 1/3$. -/
theorem tetrahedron_realCosGamma : realCosGamma 3 3 = 1 / 3 := by
  rw [realCosGamma_def, Nat.cast_ofNat, Real.cos_pi_div_three, sin_sq_pi_div_three]; norm_num
/-- Dihedral-angle cosine of the regular cube $(3, 4)$: $\cos\gamma = 0$. -/
theorem cube_realCosGamma : realCosGamma 3 4 = 0 := by
  rw [realCosGamma_def, Nat.cast_ofNat, Nat.cast_ofNat, Real.cos_pi_div_three, sin_sq_pi_div_four]
  norm_num
/-- Face-angle cosine of the regular octahedron $(4, 3)$: $\cos\theta = 1/2$. -/
theorem octahedron_realCosTheta : realCosTheta 3 = 1 / 2 := tetrahedron_realCosTheta
/-- Dihedral-angle cosine of the regular octahedron $(4, 3)$: $\cos\gamma = -1/3$. -/
theorem octahedron_realCosGamma : realCosGamma 4 3 = -1 / 3 := by
  rw [realCosGamma_def, Nat.cast_ofNat, Nat.cast_ofNat, cos_sq_pi_div_four, sin_sq_pi_div_three]
  norm_num
/-- Face-angle cosine of the regular dodecahedron $(3, 5)$: $\cos\theta = (1 - \sqrt{5}) / 4$. -/
theorem dodecahedron_realCosTheta : realCosTheta 5 = (1 - Real.sqrt 5) / 4 := by
  have h := one_sub_realCosTheta (by decide : 5 ≠ 0)
  rw [Nat.cast_ofNat, cos_sq_pi_div_five] at h; linarith
/-- Dihedral-angle cosine of the regular dodecahedron $(3, 5)$: $\cos\gamma = -\sqrt{5} / 5$. -/
theorem dodecahedron_realCosGamma : realCosGamma 3 5 = -Real.sqrt 5 / 5 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hden : (5 : ℝ) - Real.sqrt 5 ≠ 0 := fun h0 ↦ by
    have hsq : Real.sqrt 5 ^ 2 = 25 := by linear_combination -(5 + Real.sqrt 5) * h0
    linarith
  rw [realCosGamma_def, Nat.cast_ofNat, Nat.cast_ofNat, Real.cos_pi_div_three, sin_sq_pi_div_five]
  field_simp [hden]; ring_nf; linarith [hs5]
/-- Face-angle cosine of the regular icosahedron $(5, 3)$: $\cos\theta = 1/2$. -/
theorem icosahedron_realCosTheta : realCosTheta 3 = 1 / 2 := tetrahedron_realCosTheta
/-- Dihedral-angle cosine of the regular icosahedron $(5, 3)$: $\cos\gamma = -\sqrt{5} / 3$. -/
theorem icosahedron_realCosGamma : realCosGamma 5 3 = -Real.sqrt 5 / 3 := by
  rw [realCosGamma_def, Nat.cast_ofNat, Nat.cast_ofNat, cos_sq_pi_div_five, sin_sq_pi_div_three]
  ring

private noncomputable def polyhedronGroupCongr {R : Type*} [CommRing R] {x₁ y₁ x₂ y₂ : R}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    polyhedronGroup R x₁ y₁ ≃* polyhedronGroup R x₂ y₂ :=
  MulEquiv.subgroupCongr (by subst hx; subst hy; rfl)

/-- Real realization of the tetrahedral quotient $G_{3, 3}$ as
`polyhedronGroup ℝ (1 / 2) (1 / 3)`. -/
noncomputable def realPolyhedronGroupEquiv_tetrahedron :
    RegularPolyhedronQuotient 3 3 ≃* polyhedronGroup ℝ (1 / 2) (1 / 3) :=
  (realPolyhedronGroupEquiv (le_refl 3) (le_refl 3)).trans
    (polyhedronGroupCongr tetrahedron_realCosTheta tetrahedron_realCosGamma)
/-- Real realization of the cube quotient $G_{3, 4}$ as `polyhedronGroup ℝ 0 0`. -/
noncomputable def realPolyhedronGroupEquiv_cube :
    RegularPolyhedronQuotient 3 4 ≃* polyhedronGroup ℝ 0 0 :=
  (realPolyhedronGroupEquiv (le_refl 3) (by decide)).trans
    (polyhedronGroupCongr cube_realCosTheta cube_realCosGamma)
/-- Real realization of the octahedral quotient $G_{4, 3}$ as
`polyhedronGroup ℝ (1 / 2) (-1 / 3)`. -/
noncomputable def realPolyhedronGroupEquiv_octahedron :
    RegularPolyhedronQuotient 4 3 ≃* polyhedronGroup ℝ (1 / 2) (-1 / 3) :=
  (realPolyhedronGroupEquiv (by decide) (le_refl 3)).trans
    (polyhedronGroupCongr octahedron_realCosTheta octahedron_realCosGamma)
/-- Real realization of the dodecahedral quotient $G_{3, 5}$ as
`polyhedronGroup ℝ ((1 - Real.sqrt 5) / 4) (-Real.sqrt 5 / 5)`. -/
noncomputable def realPolyhedronGroupEquiv_dodecahedron :
    RegularPolyhedronQuotient 3 5 ≃*
      polyhedronGroup ℝ ((1 - Real.sqrt 5) / 4) (-Real.sqrt 5 / 5) :=
  (realPolyhedronGroupEquiv (le_refl 3) (by decide)).trans
    (polyhedronGroupCongr dodecahedron_realCosTheta dodecahedron_realCosGamma)
/-- Real realization of the icosahedral quotient $G_{5, 3}$ as
`polyhedronGroup ℝ (1 / 2) (-Real.sqrt 5 / 3)`. -/
noncomputable def realPolyhedronGroupEquiv_icosahedron :
    RegularPolyhedronQuotient 5 3 ≃* polyhedronGroup ℝ (1 / 2) (-Real.sqrt 5 / 3) :=
  (realPolyhedronGroupEquiv (by decide) (le_refl 3)).trans
    (polyhedronGroupCongr icosahedron_realCosTheta icosahedron_realCosGamma)

end RealPolyhedronAndPlatonicAngles

/-! ### 3. Cayley–Hamilton Cyclotomic Powers and Normal-Subgroup Injectivity Helpers -/

section PrivateHelpers

private theorem mat_pow_three_of_charpoly {R : Type*} [CommRing R] {M : Matrix (Fin 3) (Fin 3) R}
    {c : R} (hchar : M.charpoly =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + 1))
    (hc : c = 1) : M ^ 3 = 1 := by
  have hpoly : M.charpoly = Polynomial.X ^ 3 - 1 := by rw [hchar, hc, map_one]; ring
  have haeval := Matrix.aeval_self_charpoly M
  rw [hpoly, map_sub, map_pow, Polynomial.aeval_X, map_one] at haeval; exact sub_eq_zero.mp haeval
private theorem mat_pow_four_of_charpoly {R : Type*} [CommRing R] {M : Matrix (Fin 3) (Fin 3) R}
    {c : R} (hchar : M.charpoly =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + 1))
    (hc : c = 0) : M ^ 4 = 1 := by
  have hpoly : (Polynomial.X + 1) * M.charpoly = Polynomial.X ^ 4 - 1 := by
    rw [hchar, hc, map_zero]; ring
  have haeval := congrArg (Polynomial.aeval M) hpoly
  rw [map_mul, Matrix.aeval_self_charpoly, mul_zero, map_sub, map_pow, Polynomial.aeval_X,
    map_one] at haeval
  exact sub_eq_zero.mp haeval.symm
private theorem mat_pow_five_of_charpoly {R : Type*} [CommRing R] {M : Matrix (Fin 3) (Fin 3) R}
    {c : R} (hchar : M.charpoly =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + 1))
    (hc : c ^ 2 - c - 1 = 0) : M ^ 5 = 1 := by
  have hpoly :
      (Polynomial.X ^ 2 + Polynomial.C (1 - c) * Polynomial.X + 1) * M.charpoly =
        Polynomial.X ^ 5 - 1 -
          Polynomial.C (c ^ 2 - c - 1) * (Polynomial.X ^ 3 - Polynomial.X ^ 2) := by
    rw [hchar]; simp only [map_sub, map_one, map_pow]; ring
  rw [hc, map_zero, zero_mul, sub_zero] at hpoly
  have haeval := congrArg (Polynomial.aeval M) hpoly
  rw [map_mul, Matrix.aeval_self_charpoly, mul_zero, map_sub, map_pow, Polynomial.aeval_X,
    map_one] at haeval
  exact sub_eq_zero.mp haeval.symm

private theorem rotV_pow_three_of_param {R : Type*} [CommRing R] {x y : R}
    (hxy : (1 + x) * (1 - y) = 1) : rotV R x y ^ 3 = 1 := by
  apply Units.ext; rw [Units.val_pow_eq_pow_val, val_rotV, Units.val_one]
  exact mat_pow_three_of_charpoly (charpoly_rotVMat R x y) (by linear_combination -hxy)
private theorem rotV_pow_four_of_param {R : Type*} [CommRing R] {x y : R}
    (hxy : (1 + x) * (1 - y) = 2) : rotV R x y ^ 4 = 1 := by
  apply Units.ext; rw [Units.val_pow_eq_pow_val, val_rotV, Units.val_one]
  exact mat_pow_four_of_charpoly (charpoly_rotVMat R x y) (by linear_combination -hxy)
private theorem rotV_pow_five_of_param {R : Type*} [CommRing R] {x y : R}
    (hxy : (2 - (1 + x) * (1 - y)) ^ 2 - (2 - (1 + x) * (1 - y)) - 1 = 0) :
    rotV R x y ^ 5 = 1 := by
  apply Units.ext; rw [Units.val_pow_eq_pow_val, val_rotV, Units.val_one]
  exact mat_pow_five_of_charpoly (charpoly_rotVMat R x y) hxy
private theorem rotF_pow_three_of_param {R : Type*} [CommRing R] {x : R}
    (hx : 2 * x = 1) : rotF R x ^ 3 = 1 := by
  apply Units.ext; rw [Units.val_pow_eq_pow_val, val_rotF, Units.val_one]
  exact mat_pow_three_of_charpoly (charpoly_rotFMat R x) hx
private theorem rotF_pow_four_of_param {R : Type*} [CommRing R] {x : R}
    (hx : 2 * x = 0) : rotF R x ^ 4 = 1 := by
  apply Units.ext; rw [Units.val_pow_eq_pow_val, val_rotF, Units.val_one]
  exact mat_pow_four_of_charpoly (charpoly_rotFMat R x) hx
private theorem rotF_pow_five_of_param {R : Type*} [CommRing R] {x : R}
    (hx : (2 * x) ^ 2 - 2 * x - 1 = 0) : rotF R x ^ 5 = 1 := by
  apply Units.ext; rw [Units.val_pow_eq_pow_val, val_rotF, Units.val_one]
  exact mat_pow_five_of_charpoly (charpoly_rotFMat R x) hx
private theorem gl_entry_of_eq_one {R : Type*} [CommRing R]
    {u : Matrix.GeneralLinearGroup (Fin 3) R} (hu : u = 1) (i j : Fin 3) (hij : i ≠ j) :
    (u : Matrix (Fin 3) (Fin 3) R) i j = 0 := by rw [hu, Units.val_one, Matrix.one_apply_ne hij]
private theorem rotE_ne_one_of_two_ne_zero {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) (y : R) :
    rotE R y ≠ 1 := fun h ↦ by
  have h10 := gl_entry_of_eq_one h 1 0 (by decide)
  rw [val_rotE, rotEMat_one_zero] at h10; exact h2 h10
private theorem rotV_mul_rotF_ne_one_of_two_ne_zero {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0)
    (x y : R) : rotV R x y * rotF R x ≠ 1 := fun h ↦
  rotE_ne_one_of_two_ne_zero h2 y <| by
    calc rotE R y = rotF R x * rotV R x y := (rotF_mul_rotV R x y).symm
      _ = rotF R x * (rotV R x y * rotF R x) * (rotF R x)⁻¹ := by group
      _ = 1 := by rw [h, mul_one, mul_inv_cancel]
private theorem injective_of_comp_equiv {A B C : Type*} [MulOneClass A] [MulOneClass B]
    [MulOneClass C] (rep : B →* C) (e : A ≃* B)
    (h : Function.Injective (rep.comp e.toMonoidHom)) : Function.Injective rep := by
  intro a b hab
  have heq : (rep.comp e.toMonoidHom) (e.symm a) = (rep.comp e.toMonoidHom) (e.symm b) := by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]; exact hab
  exact e.symm.injective (h heq)

private def isKleinDoubleSwap (g : Equiv.Perm (Fin 4)) : Bool :=
  decide (g = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ g = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
    g = Equiv.swap 0 3 * Equiv.swap 1 2)
private def altFourK1 : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private theorem altFour_generates_kleinDoubleSwap :
    ∀ g : alternatingGroup (Fin 4), g = 1 ∨ isKleinDoubleSwap g.1 = true ∨
      ∃ a : alternatingGroup (Fin 4), isKleinDoubleSwap ((a * g * a⁻¹) * g⁻¹).1 = true := by decide
private theorem altFour_kleinDoubleSwap_conj_k1 :
    ∀ h : alternatingGroup (Fin 4), isKleinDoubleSwap h.1 = true →
      ∃ b : alternatingGroup (Fin 4), altFourK1 = b * h * b⁻¹ := by decide

private theorem injective_of_alternatingFour {H : Type*} [Group H]
    (ψ : alternatingGroup (Fin 4) →* H) (hk : ψ altFourK1 ≠ 1) :
    Function.Injective ψ := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro g hg
  have hmem_of_klein : ∀ h : alternatingGroup (Fin 4),
      h ∈ ψ.ker → isKleinDoubleSwap h.1 = true → False := fun h hh hklein ↦ by
    obtain ⟨b, hb⟩ := altFour_kleinDoubleSwap_conj_k1 h hklein
    exact hk (MonoidHom.mem_ker.mp (hb ▸ ψ.normal_ker.conj_mem h hh b))
  rcases altFour_generates_kleinDoubleSwap g with rfl | hklein | ⟨a, ha⟩
  · exact Subgroup.mem_bot.mpr rfl
  · exact False.elim (hmem_of_klein g hg hklein)
  · exact False.elim
      (hmem_of_klein _ (mul_mem (ψ.normal_ker.conj_mem g hg a) (inv_mem hg)) ha)

private theorem permFour_generates_kleinDoubleSwap :
    ∀ g : Equiv.Perm (Fin 4), g = 1 ∨ isKleinDoubleSwap g = true ∨ isKleinDoubleSwap (g ^ 2) = true
      ∨ ∃ a : Equiv.Perm (Fin 4), isKleinDoubleSwap ((a * g * a⁻¹) * g⁻¹) = true := by decide
private theorem permFour_kleinDoubleSwap_conj_k3 :
    ∀ h : Equiv.Perm (Fin 4), isKleinDoubleSwap h = true →
      ∃ b : Equiv.Perm (Fin 4), Equiv.swap 0 3 * Equiv.swap 1 2 = b * h * b⁻¹ := by decide
private theorem injective_of_permFour {H : Type*} [Group H]
    (ψ : Equiv.Perm (Fin 4) →* H) (hk : ψ (Equiv.swap 0 3 * Equiv.swap 1 2) ≠ 1) :
    Function.Injective ψ := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro g hg
  have hmem_of_klein : ∀ h : Equiv.Perm (Fin 4),
      h ∈ ψ.ker → isKleinDoubleSwap h = true → False := fun h hh hklein ↦ by
    obtain ⟨b, hb⟩ := permFour_kleinDoubleSwap_conj_k3 h hklein
    exact hk (MonoidHom.mem_ker.mp (hb ▸ ψ.normal_ker.conj_mem h hh b))
  rcases permFour_generates_kleinDoubleSwap g with rfl | hklein | hsq | ⟨a, ha⟩
  · exact Subgroup.mem_bot.mpr rfl
  · exact False.elim (hmem_of_klein g hg hklein)
  · exact False.elim (hmem_of_klein (g ^ 2) (pow_mem hg 2) hsq)
  · exact False.elim
      (hmem_of_klein _ (mul_mem (ψ.normal_ker.conj_mem g hg a) (inv_mem hg)) ha)
private theorem injective_of_alternatingFive {H : Type*} [Group H]
    (ψ : alternatingGroup (Fin 5) →* H) {g : alternatingGroup (Fin 5)} (hg : ψ g ≠ 1) :
    Function.Injective ψ := by
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases hsimple.eq_bot_or_eq_top_of_normal ψ.ker with hbot | htop
  · exact hbot
  · exact False.elim (hg (MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g)))
private theorem permThree_generates_finRotate :
    ∀ g : Equiv.Perm (Fin 3), g = 1 ∨ finRotate 3 = g ∨ finRotate 3 = g ^ 2 ∨
      ∃ a : Equiv.Perm (Fin 3), finRotate 3 = (a * g * a⁻¹) * g⁻¹ := by decide
private theorem injective_of_permThree {H : Type*} [Group H]
    (ψ : Equiv.Perm (Fin 3) →* H) (hc : ψ (finRotate 3) ≠ 1) :
    Function.Injective ψ := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro g hg
  rcases permThree_generates_finRotate g with rfl | heq | hsq | ⟨a, ha⟩
  · exact Subgroup.mem_bot.mpr rfl
  · exact False.elim (hc (MonoidHom.mem_ker.mp (heq ▸ hg)))
  · exact False.elim (hc (MonoidHom.mem_ker.mp (hsq ▸ pow_mem hg 2)))
  · exact False.elim
      (hc (MonoidHom.mem_ker.mp (ha ▸ mul_mem (ψ.normal_ker.conj_mem g hg a) (inv_mem hg))))
private def triangle322ToPermThree : TauCeti.TriangleGroup 3 2 2 →* Equiv.Perm (Fin 3) :=
  TauCeti.TriangleGroup.lift (finRotate 3) (Equiv.swap 0 1) (Equiv.swap 1 2)
    (by decide) (by decide) (by decide) (by decide)
private theorem permThree_in_words :
    ∀ σ : Equiv.Perm (Fin 3), ∃ a b c : Fin 3,
      (finRotate 3) ^ (a : ℕ) * (Equiv.swap 0 1) ^ (b : ℕ) * (Equiv.swap 1 2) ^ (c : ℕ) = σ := by
  decide
private theorem triangle322ToPermThree_surjective :
    Function.Surjective triangle322ToPermThree := fun σ ↦ by
  obtain ⟨a, b, c, rfl⟩ := permThree_in_words σ
  exact ⟨TauCeti.TriangleGroup.x 3 2 2 ^ (a : ℕ) * TauCeti.TriangleGroup.y 3 2 2 ^ (b : ℕ) *
    TauCeti.TriangleGroup.z 3 2 2 ^ (c : ℕ), by simp [triangle322ToPermThree]⟩
private noncomputable def triangle322EquivPermThree :
    TauCeti.TriangleGroup 3 2 2 ≃* Equiv.Perm (Fin 3) := by
  have hcard : Nat.card (TauCeti.TriangleGroup 3 2 2) = 6 := by
    rw [Nat.card_congr (TauCeti.TriangleGroup.swapXZ 3 2 2).toEquiv,
      TauCeti.TriangleGroup.natCard_two_two]
  have : Finite (TauCeti.TriangleGroup 3 2 2) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  exact MulEquiv.ofBijective triangle322ToPermThree
    (triangle322ToPermThree_surjective.bijective_of_nat_card_le
      (by rw [hcard, Nat.card_perm, Nat.card_fin]; decide))

private noncomputable def polyhedronGroupEquivTriangleOfInjective {R : Type*} [CommRing R]
    {x y : R} {p q : ℕ} {hv : rotV R x y ^ p = 1} {hf : rotF R x ^ q = 1}
    (hinj : Function.Injective (triangleRepOfPow hv hf)) :
    polyhedronGroup R x y ≃* TauCeti.TriangleGroup p 2 q :=
  ((MonoidHom.ofInjective hinj).trans
    (MulEquiv.subgroupCongr (range_triangleRepOfPow hv hf))).symm

private theorem orderOf_rot_triple_of_injective {R : Type*} [CommRing R]
    {x y : R} {p q : ℕ} (hp1 : p ≠ 1) (hq1 : q ≠ 1)
    {hv : rotV R x y ^ p = 1} {hf : rotF R x ^ q = 1}
    (hinj : Function.Injective (triangleRepOfPow hv hf)) :
    orderOf (rotV R x y) = p ∧ orderOf (rotE R y) = 2 ∧ orderOf (rotF R x) = q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← triangleRepOfPow_x hv hf, orderOf_injective (triangleRepOfPow hv hf) hinj,
      TauCeti.TriangleGroup.orderOf_x_of_ne_one hp1 (by decide) hq1]
  · have hconj : rotE R y = MulAut.conj (rotF R x) (rotV R x y * rotF R x) := by
      rw [MulAut.conj_apply, ← rotF_mul_rotV R x y]; group
    rw [hconj, MulEquiv.orderOf_eq, ← triangleRepOfPow_y hv hf,
      orderOf_injective (triangleRepOfPow hv hf) hinj,
      TauCeti.TriangleGroup.orderOf_y_of_ne_one hp1 (by decide) hq1]
  · rw [← triangleRepOfPow_z hv hf, orderOf_injective (triangleRepOfPow hv hf) hinj,
      TauCeti.TriangleGroup.orderOf_z_of_ne_one hp1 (by decide) hq1]

private theorem zmod_ne_zero_of_prime_ne (p q : ℕ) [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q) :
    ((q : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]; intro hdvd
  rcases (Nat.dvd_prime hq).mp hdvd with rfl | rfl
  · exact Nat.not_prime_one Fact.out
  · exact hpq rfl
private theorem zmod_two_ne_zero (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  exact_mod_cast zmod_ne_zero_of_prime_ne p 2 Nat.prime_two hp
private theorem zmod_three_ne_zero (p : ℕ) [Fact p.Prime] (hp : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  exact_mod_cast zmod_ne_zero_of_prime_ne p 3 Nat.prime_three hp
private theorem zmod_five_ne_zero (p : ℕ) [Fact p.Prime] (hp : p ≠ 5) : (5 : ZMod p) ≠ 0 := by
  exact_mod_cast zmod_ne_zero_of_prime_ne p 5 (by decide) hp

end PrivateHelpers

/-! ### 4. Classical Regular Polyhedra over Fields and Prime Fields $\mathbb{F}_p$ -/

section Tetrahedron

/-- Over any field $K$ with $2, 3 \ne 0$, `rotV K (1 / 2) (1 / 3) ^ 3 = 1`. -/
theorem tetrahedron_rotV_pow_three {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    rotV K (1 / 2) (1 / 3) ^ 3 = 1 :=
  rotV_pow_three_of_param (by field_simp [h2, h3]; ring)
/-- Over any field $K$ with $2 \ne 0$, `rotF K (1 / 2) ^ 3 = 1`. -/
theorem tetrahedron_rotF_pow_three {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    rotF K (1 / 2) ^ 3 = 1 :=
  rotF_pow_three_of_param (by field_simp [h2])

private theorem tetrahedron_triangleRep_injective {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    Function.Injective
      (triangleRepOfPow (tetrahedron_rotV_pow_three h2 h3) (tetrahedron_rotF_pow_three h2)) := by
  let e : alternatingGroup (Fin 4) ≃* TauCeti.TriangleGroup 3 2 3 :=
    TauCeti.TriangleGroup.equivTetrahedral.symm.trans (TauCeti.TriangleGroup.swapXY 2 3 3)
  let rep := triangleRepOfPow (tetrahedron_rotV_pow_three h2 h3) (tetrahedron_rotF_pow_three h2)
  refine injective_of_comp_equiv rep e (injective_of_alternatingFour (rep.comp e.toMonoidHom) ?_)
  have hx : altFourK1 = TauCeti.TriangleGroup.equivTetrahedral (TauCeti.TriangleGroup.x 2 3 3) := by
    ext1; simp [altFourK1]
  rw [hx]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply, TauCeti.TriangleGroup.swapXY_x, map_inv, rep,
    triangleRepOfPow_y, ne_eq, inv_eq_one]
  exact rotV_mul_rotF_ne_one_of_two_ne_zero h2 (1 / 2) (1 / 3)

/-- Over any field $K$ with $2, 3 \ne 0$, the regular tetrahedron group is isomorphic to $A_4$. -/
noncomputable def tetrahedronGroupEquiv {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    polyhedronGroup K (1 / 2) (1 / 3) ≃* alternatingGroup (Fin 4) :=
  (polyhedronGroupEquivTriangleOfInjective (tetrahedron_triangleRep_injective h2 h3)).trans
    ((TauCeti.TriangleGroup.swapXY 3 2 3).trans TauCeti.TriangleGroup.equivTetrahedral)
/-- Over any field $K$ with $2, 3 \ne 0$, the tetrahedron group has order $12$. -/
theorem tetrahedron_natCard {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    Nat.card (polyhedronGroup K (1 / 2) (1 / 3)) = 12 := by
  rw [Nat.card_congr (tetrahedronGroupEquiv h2 h3).toEquiv, nat_card_alternatingGroup,
    Nat.card_fin]; decide
/-- Over any field $K$ with $2, 3 \ne 0$, `rotV K (1 / 2) (1 / 3)` has exact order $3$. -/
theorem tetrahedron_orderOf_rotV {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    orderOf (rotV K (1 / 2) (1 / 3)) = 3 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (tetrahedron_triangleRep_injective h2 h3)).1
/-- Over any field $K$ with $2, 3 \ne 0$, `rotE K (1 / 3)` has exact order $2$. -/
theorem tetrahedron_orderOf_rotE {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    orderOf (rotE K (1 / 3)) = 2 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (tetrahedron_triangleRep_injective h2 h3)).2.1
/-- Over any field $K$ with $2, 3 \ne 0$, `rotF K (1 / 2)` has exact order $3$. -/
theorem tetrahedron_orderOf_rotF {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    orderOf (rotF K (1 / 2)) = 3 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (tetrahedron_triangleRep_injective h2 h3)).2.2
/-- For every prime $p \notin \{2, 3\}$, the tetrahedron group over $\mathbb{Z}/p\mathbb{Z}$ is
isomorphic to `alternatingGroup (Fin 4)`. -/
noncomputable def tetrahedronGroupZModEquiv (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    polyhedronGroup (ZMod p) (1 / 2) (1 / 3) ≃* alternatingGroup (Fin 4) :=
  tetrahedronGroupEquiv (zmod_two_ne_zero p hp2) (zmod_three_ne_zero p hp3)
/-- For every prime $p \notin \{2, 3\}$, the tetrahedron group over $\mathbb{Z}/p\mathbb{Z}$ has
order $12$. -/
theorem tetrahedron_natCard_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    Nat.card (polyhedronGroup (ZMod p) (1 / 2) (1 / 3)) = 12 :=
  tetrahedron_natCard (zmod_two_ne_zero p hp2) (zmod_three_ne_zero p hp3)

end Tetrahedron

section Cube

/-- Over every commutative ring $R$, the cube vertex rotation satisfies `rotV R 0 0 ^ 3 = 1`. -/
theorem cube_rotV_pow_three (R : Type*) [CommRing R] : rotV R 0 0 ^ 3 = 1 :=
  rotV_pow_three_of_param (by ring)
/-- Over every commutative ring $R$, the cube face rotation satisfies `rotF R 0 ^ 4 = 1`. -/
theorem cube_rotF_pow_four (R : Type*) [CommRing R] : rotF R 0 ^ 4 = 1 :=
  rotF_pow_four_of_param (by ring)
/-- In characteristic $2$ (`(2 : R) = 0`), the cube face rotation has square $1$. -/
theorem cube_rotF_sq_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    rotF R 0 ^ 2 = 1 := by
  apply Units.ext; rw [sq, Units.val_mul, val_rotF, Units.val_one]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    linear_combination h2

private theorem cube_rotF_sq_ne_one_of_two_ne_zero {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    rotF R 0 ^ 2 ≠ 1 := fun h ↦ by
  have h20 := gl_entry_of_eq_one h 2 0 (by decide)
  rw [sq, Units.val_mul, val_rotF] at h20
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, rotFMat_two_zero, rotFMat_zero_zero,
    mul_neg, mul_one, neg_zero, rotFMat_two_one, add_zero, one_mul, rotFMat_one_zero, zero_add,
    rotFMat_two_two] at h20
  exact h2 h20

private theorem cube_triangleRep_injective_of_two_ne_zero {R : Type*} [CommRing R]
    (h2 : (2 : R) ≠ 0) :
    Function.Injective (triangleRepOfPow (cube_rotV_pow_three R) (cube_rotF_pow_four R)) := by
  let e : Equiv.Perm (Fin 4) ≃* TauCeti.TriangleGroup 3 2 4 :=
    TauCeti.TriangleGroup.equivOctahedral.symm.trans (TauCeti.TriangleGroup.swapXY 2 3 4)
  let rep := triangleRepOfPow (cube_rotV_pow_three R) (cube_rotF_pow_four R)
  refine injective_of_comp_equiv rep e (injective_of_permFour (rep.comp e.toMonoidHom) ?_)
  let g4 : Equiv.Perm (Fin 4) := ([0, 1, 3, 2] : List (Fin 4)).formPerm
  have hg4_sq : Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 = g4 ^ 2 := by decide
  have hg4_eq : g4 = TauCeti.TriangleGroup.equivOctahedral (TauCeti.TriangleGroup.z 2 3 4) := by
    simp [g4]
  rw [hg4_sq, map_pow, hg4_eq]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply, TauCeti.TriangleGroup.swapXY_z, map_inv, rep,
    triangleRepOfPow_z, inv_pow, ne_eq, inv_eq_one]
  exact cube_rotF_sq_ne_one_of_two_ne_zero h2

/-- Over any field $K$ with `(2 : K) ≠ 0`, `polyhedronGroup K 0 0` is isomorphic to $S_4$. -/
noncomputable def cubeGroupEquiv_of_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    polyhedronGroup K 0 0 ≃* Equiv.Perm (Fin 4) :=
  (polyhedronGroupEquivTriangleOfInjective (cube_triangleRep_injective_of_two_ne_zero h2)).trans
    ((TauCeti.TriangleGroup.swapXY 3 2 4).trans TauCeti.TriangleGroup.equivOctahedral)
/-- Over any field $K$ with `(2 : K) ≠ 0`, the cube group has order $24$. -/
theorem cube_natCard_of_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Nat.card (polyhedronGroup K 0 0) = 24 := by
  rw [Nat.card_congr (cubeGroupEquiv_of_two_ne_zero h2).toEquiv, Nat.card_perm, Nat.card_fin]
  decide
/-- Over any field $K$ with `(2 : K) ≠ 0`, `rotV K 0 0` has exact order $3$. -/
theorem cube_orderOf_rotV_of_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    orderOf (rotV K 0 0) = 3 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (cube_triangleRep_injective_of_two_ne_zero h2)).1
/-- Over any field $K$ with `(2 : K) ≠ 0`, `rotE K 0` has exact order $2$. -/
theorem cube_orderOf_rotE_of_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    orderOf (rotE K 0) = 2 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (cube_triangleRep_injective_of_two_ne_zero h2)).2.1
/-- Over any field $K$ with `(2 : K) ≠ 0`, `rotF K 0` has exact order $4$. -/
theorem cube_orderOf_rotF_of_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    orderOf (rotF K 0) = 4 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (cube_triangleRep_injective_of_two_ne_zero h2)).2.2

private theorem cube_triangleRep_injective_of_two_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    (h2 : (2 : R) = 0) :
    Function.Injective
      (triangleRepOfPow (cube_rotV_pow_three R) (cube_rotF_sq_of_two_eq_zero h2)) := by
  let e := triangle322EquivPermThree.symm
  let rep := triangleRepOfPow (cube_rotV_pow_three R) (cube_rotF_sq_of_two_eq_zero h2)
  refine injective_of_comp_equiv rep e (injective_of_permThree (rep.comp e.toMonoidHom) ?_)
  have hx : e (finRotate 3) = TauCeti.TriangleGroup.x 3 2 2 :=
    triangle322EquivPermThree.symm_apply_eq.mpr
      (by simp [triangle322EquivPermThree, triangle322ToPermThree])
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hx, triangleRepOfPow_x]
  intro hv1
  have h01 := gl_entry_of_eq_one hv1 0 1 (by decide)
  rw [val_rotV, rotVMat_zero_one, sub_zero] at h01; exact one_ne_zero h01

/-- Over any field $K$ with `(2 : K) = 0`, `polyhedronGroup K 0 0` collapses to $S_3$. -/
noncomputable def cubeGroupEquiv_of_two_eq_zero {K : Type*} [Field K] (h2 : (2 : K) = 0) :
    polyhedronGroup K 0 0 ≃* Equiv.Perm (Fin 3) :=
  (polyhedronGroupEquivTriangleOfInjective
    (cube_triangleRep_injective_of_two_eq_zero h2)).trans triangle322EquivPermThree
/-- Over any field $K$ with `(2 : K) = 0`, the cube group has order $6$. -/
theorem cube_natCard_of_two_eq_zero {K : Type*} [Field K] (h2 : (2 : K) = 0) :
    Nat.card (polyhedronGroup K 0 0) = 6 := by
  rw [Nat.card_congr (cubeGroupEquiv_of_two_eq_zero h2).toEquiv, Nat.card_perm, Nat.card_fin]
  decide
/-- Over any field $K$ with `(2 : K) = 0`, `rotV K 0 0` retains exact order $3$. -/
theorem cube_orderOf_rotV_of_two_eq_zero {K : Type*} [Field K] (h2 : (2 : K) = 0) :
    orderOf (rotV K 0 0) = 3 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (cube_triangleRep_injective_of_two_eq_zero h2)).1
/-- Over any field $K$ with `(2 : K) = 0`, `rotE K 0` has exact order $2$. -/
theorem cube_orderOf_rotE_of_two_eq_zero {K : Type*} [Field K] (h2 : (2 : K) = 0) :
    orderOf (rotE K 0) = 2 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (cube_triangleRep_injective_of_two_eq_zero h2)).2.1
/-- Over any field $K$ with `(2 : K) = 0`, `rotF K 0` drops to exact order $2$. -/
theorem cube_orderOf_rotF_of_two_eq_zero {K : Type*} [Field K] (h2 : (2 : K) = 0) :
    orderOf (rotF K 0) = 2 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (cube_triangleRep_injective_of_two_eq_zero h2)).2.2
/-- For every odd prime $p \ne 2$, the cube group over $\mathbb{Z}/p\mathbb{Z}$ is isomorphic to
`Equiv.Perm (Fin 4)`. -/
noncomputable def cubeGroupZModEquiv_of_ne_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    polyhedronGroup (ZMod p) 0 0 ≃* Equiv.Perm (Fin 4) :=
  cubeGroupEquiv_of_two_ne_zero (zmod_two_ne_zero p hp2)
/-- For every odd prime $p \ne 2$, the cube group over $\mathbb{Z}/p\mathbb{Z}$ has order $24$. -/
theorem cube_natCard_zmod_of_ne_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card (polyhedronGroup (ZMod p) 0 0) = 24 :=
  cube_natCard_of_two_ne_zero (zmod_two_ne_zero p hp2)
/-- Over $\mathbb{Z}/2\mathbb{Z}$, the regular cube group is isomorphic to `Equiv.Perm (Fin 3)`. -/
noncomputable def cubeGroupZModTwoEquiv :
    polyhedronGroup (ZMod 2) 0 0 ≃* Equiv.Perm (Fin 3) :=
  cubeGroupEquiv_of_two_eq_zero (by decide)
/-- Over $\mathbb{Z}/2\mathbb{Z}$, the cube group has order $6$. -/
theorem cube_natCard_zmod_two : Nat.card (polyhedronGroup (ZMod 2) 0 0) = 6 :=
  cube_natCard_of_two_eq_zero (by decide)
/-- Over $\mathbb{Z}/2\mathbb{Z}$, `rotV (ZMod 2) 0 0` has exact order $3$. -/
theorem cube_orderOf_rotV_zmod_two : orderOf (rotV (ZMod 2) 0 0) = 3 :=
  cube_orderOf_rotV_of_two_eq_zero (by decide)
/-- Over $\mathbb{Z}/2\mathbb{Z}$, `rotE (ZMod 2) 0` has exact order $2$. -/
theorem cube_orderOf_rotE_zmod_two : orderOf (rotE (ZMod 2) 0) = 2 :=
  cube_orderOf_rotE_of_two_eq_zero (by decide)
/-- Over $\mathbb{Z}/2\mathbb{Z}$, `rotF (ZMod 2) 0` has exact order $2$. -/
theorem cube_orderOf_rotF_zmod_two : orderOf (rotF (ZMod 2) 0) = 2 :=
  cube_orderOf_rotF_of_two_eq_zero (by decide)

end Cube

section Octahedron

/-- Over any field $K$ with $2, 3 \ne 0$, `rotV K (1 / 2) (-1 / 3) ^ 4 = 1`. -/
theorem octahedron_rotV_pow_four {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    rotV K (1 / 2) (-1 / 3) ^ 4 = 1 :=
  rotV_pow_four_of_param (by field_simp [h2, h3]; ring)
/-- Over any field $K$ with $2 \ne 0$, `rotF K (1 / 2) ^ 3 = 1`. -/
theorem octahedron_rotF_pow_three {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    rotF K (1 / 2) ^ 3 = 1 :=
  rotF_pow_three_of_param (by field_simp [h2])

private theorem octahedron_rotV_sq_ne_one {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    rotV K (1 / 2) (-1 / 3) ^ 2 ≠ 1 := fun h ↦ by
  have h01 := gl_entry_of_eq_one h 0 1 (by decide)
  rw [sq, Units.val_mul, val_rotV] at h01
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, rotVMat_zero_zero, rotVMat_zero_one,
    one_mul, rotVMat_one_one, mul_neg, mul_one, rotVMat_zero_two, rotVMat_two_one] at h01
  have hcalc :
      (1 - (1 / 2 : K)) + -(1 - 1 / 2) + (1 - 1 / 2) * (1 - (-1 / 3)) * (1 + 1 / 2) = 1 := by
    field_simp [h2, h3]; ring
  rw [hcalc] at h01; exact one_ne_zero h01

private theorem octahedron_triangleRep_injective {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    Function.Injective
      (triangleRepOfPow (octahedron_rotV_pow_four h2 h3) (octahedron_rotF_pow_three h2)) := by
  let e : Equiv.Perm (Fin 4) ≃* TauCeti.TriangleGroup 4 2 3 :=
    TauCeti.TriangleGroup.equivOctahedral.symm.trans
      ((TauCeti.TriangleGroup.swapXY 2 3 4).trans (TauCeti.TriangleGroup.swapXZ 3 2 4))
  let rep := triangleRepOfPow (octahedron_rotV_pow_four h2 h3) (octahedron_rotF_pow_three h2)
  refine injective_of_comp_equiv rep e (injective_of_permFour (rep.comp e.toMonoidHom) ?_)
  let g4 : Equiv.Perm (Fin 4) := ([0, 1, 3, 2] : List (Fin 4)).formPerm
  have hg4_sq : Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 = g4 ^ 2 := by decide
  have hg4_eq : g4 = TauCeti.TriangleGroup.equivOctahedral (TauCeti.TriangleGroup.z 2 3 4) := by
    simp [g4]
  rw [hg4_sq, map_pow, hg4_eq]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply, TauCeti.TriangleGroup.swapXY_z, map_inv,
    TauCeti.TriangleGroup.swapXZ_z, inv_inv, rep, triangleRepOfPow_x]
  exact octahedron_rotV_sq_ne_one h2 h3

/-- Over any field $K$ with $2, 3 \ne 0$, the regular octahedron group is isomorphic to $S_4$. -/
noncomputable def octahedronGroupEquiv {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    polyhedronGroup K (1 / 2) (-1 / 3) ≃* Equiv.Perm (Fin 4) :=
  (polyhedronGroupEquivTriangleOfInjective (octahedron_triangleRep_injective h2 h3)).trans
    ((TauCeti.TriangleGroup.swapXZ 4 2 3).trans
      ((TauCeti.TriangleGroup.swapXY 3 2 4).trans TauCeti.TriangleGroup.equivOctahedral))
/-- Over any field $K$ with $2, 3 \ne 0$, the octahedron group has order $24$. -/
theorem octahedron_natCard {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    Nat.card (polyhedronGroup K (1 / 2) (-1 / 3)) = 24 := by
  rw [Nat.card_congr (octahedronGroupEquiv h2 h3).toEquiv, Nat.card_perm, Nat.card_fin]; decide
/-- Over any field $K$ with $2, 3 \ne 0$, `rotV K (1 / 2) (-1 / 3)` has exact order $4$. -/
theorem octahedron_orderOf_rotV {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    orderOf (rotV K (1 / 2) (-1 / 3)) = 4 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (octahedron_triangleRep_injective h2 h3)).1
/-- Over any field $K$ with $2, 3 \ne 0$, `rotE K (-1 / 3)` has exact order $2$. -/
theorem octahedron_orderOf_rotE {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    orderOf (rotE K (-1 / 3)) = 2 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (octahedron_triangleRep_injective h2 h3)).2.1
/-- Over any field $K$ with $2, 3 \ne 0$, `rotF K (1 / 2)` has exact order $3$. -/
theorem octahedron_orderOf_rotF {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    orderOf (rotF K (1 / 2)) = 3 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (octahedron_triangleRep_injective h2 h3)).2.2
/-- For every prime $p \notin \{2, 3\}$, the octahedron group over $\mathbb{Z}/p\mathbb{Z}$ is
isomorphic to `Equiv.Perm (Fin 4)`. -/
noncomputable def octahedronGroupZModEquiv (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    polyhedronGroup (ZMod p) (1 / 2) (-1 / 3) ≃* Equiv.Perm (Fin 4) :=
  octahedronGroupEquiv (zmod_two_ne_zero p hp2) (zmod_three_ne_zero p hp3)
/-- For every prime $p \notin \{2, 3\}$, the octahedron group over $\mathbb{Z}/p\mathbb{Z}$ has
order $24$. -/
theorem octahedron_natCard_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    Nat.card (polyhedronGroup (ZMod p) (1 / 2) (-1 / 3)) = 24 :=
  octahedron_natCard (zmod_two_ne_zero p hp2) (zmod_three_ne_zero p hp3)

end Octahedron

section Dodecahedron

/-- Over any field $K$ with $2, 5 \ne 0$ and $s^2 = 5$, `rotV K ((1 - s) / 4) (-s / 5) ^ 3 = 1`. -/
theorem dodecahedron_rotV_pow_three {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    rotV K ((1 - s) / 4) (-s / 5) ^ 3 = 1 := by
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  refine rotV_pow_three_of_param ?_; field_simp [h4, h5]; linear_combination -hs
/-- Over any field $K$ with $2 \ne 0$ and $s^2 = 5$, `rotF K ((1 - s) / 4) ^ 5 = 1`. -/
theorem dodecahedron_rotF_pow_five {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    rotF K ((1 - s) / 4) ^ 5 = 1 := by
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  refine rotF_pow_five_of_param ?_; field_simp [h4]; linear_combination 4 * hs

private theorem dodecahedron_triangleRep_injective {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    Function.Injective
      (triangleRepOfPow (dodecahedron_rotV_pow_three h2 h5 hs)
        (dodecahedron_rotF_pow_five h2 hs)) := by
  let e : alternatingGroup (Fin 5) ≃* TauCeti.TriangleGroup 3 2 5 :=
    TauCeti.TriangleGroup.equivIcosahedral.symm.trans (TauCeti.TriangleGroup.swapXY 2 3 5)
  let rep := triangleRepOfPow (dodecahedron_rotV_pow_three h2 h5 hs)
    (dodecahedron_rotF_pow_five h2 hs)
  refine injective_of_comp_equiv rep e
    (injective_of_alternatingFive (rep.comp e.toMonoidHom)
      (g := TauCeti.TriangleGroup.equivIcosahedral (TauCeti.TriangleGroup.x 2 3 5)) ?_)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply, TauCeti.TriangleGroup.swapXY_x, map_inv, rep,
    triangleRepOfPow_y, ne_eq, inv_eq_one]
  exact rotV_mul_rotF_ne_one_of_two_ne_zero h2 ((1 - s) / 4) (-s / 5)

/-- Over any field $K$ with $2, 5 \ne 0$ and $s^2 = 5$, the dodecahedron group is isomorphic to
`alternatingGroup (Fin 5)`. -/
noncomputable def dodecahedronGroupEquiv {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    polyhedronGroup K ((1 - s) / 4) (-s / 5) ≃* alternatingGroup (Fin 5) :=
  (polyhedronGroupEquivTriangleOfInjective (dodecahedron_triangleRep_injective h2 h5 hs)).trans
    ((TauCeti.TriangleGroup.swapXY 3 2 5).trans TauCeti.TriangleGroup.equivIcosahedral)
/-- Over any field $K$ with $2, 5 \ne 0$ and $s^2 = 5$, the dodecahedron group has order $60$. -/
theorem dodecahedron_natCard {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    Nat.card (polyhedronGroup K ((1 - s) / 4) (-s / 5)) = 60 := by
  rw [Nat.card_congr (dodecahedronGroupEquiv h2 h5 hs).toEquiv, nat_card_alternatingGroup,
    Nat.card_fin]; decide
/-- Over any field $K$ with $2, 5 \ne 0$ and $s^2 = 5$, `rotV` of the dodecahedron has order $3$. -/
theorem dodecahedron_orderOf_rotV {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    orderOf (rotV K ((1 - s) / 4) (-s / 5)) = 3 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (dodecahedron_triangleRep_injective h2 h5 hs)).1
/-- Over any field $K$ with $2, 5 \ne 0$ and $s^2 = 5$, `rotE` of the dodecahedron has order $2$. -/
theorem dodecahedron_orderOf_rotE {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    orderOf (rotE K (-s / 5)) = 2 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (dodecahedron_triangleRep_injective h2 h5 hs)).2.1
/-- Over any field $K$ with $2, 5 \ne 0$ and $s^2 = 5$, `rotF` of the dodecahedron has order $5$. -/
theorem dodecahedron_orderOf_rotF {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    orderOf (rotF K ((1 - s) / 4)) = 5 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (dodecahedron_triangleRep_injective h2 h5 hs)).2.2
/-- For primes $p \notin \{2, 5\}$ and $s^2 = 5$ in $\mathbb{Z}/p\mathbb{Z}$, the dodecahedron group
is isomorphic to `alternatingGroup (Fin 5)`. -/
noncomputable def dodecahedronGroupZModEquiv (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    {s : ZMod p} (hs : s ^ 2 = 5) :
    polyhedronGroup (ZMod p) ((1 - s) / 4) (-s / 5) ≃* alternatingGroup (Fin 5) :=
  dodecahedronGroupEquiv (zmod_two_ne_zero p hp2) (zmod_five_ne_zero p hp5) hs
/-- For primes $p \notin \{2, 5\}$ and $s^2 = 5$ in $\mathbb{Z}/p\mathbb{Z}$, the dodecahedron group
has order $60$. -/
theorem dodecahedron_natCard_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    {s : ZMod p} (hs : s ^ 2 = 5) :
    Nat.card (polyhedronGroup (ZMod p) ((1 - s) / 4) (-s / 5)) = 60 :=
  dodecahedron_natCard (zmod_two_ne_zero p hp2) (zmod_five_ne_zero p hp5) hs
/-- Scoped primality witness for $p = 11$ ($\mathbb{Z}/11\mathbb{Z}$). -/
scoped instance dodecahedronInstFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
/-- Specialization of the dodecahedron to $\mathbb{Z}/11\mathbb{Z}$ at $s = 4$ ($4^2 \equiv 5$). -/
noncomputable def dodecahedronGroupZModElevenEquiv :
    polyhedronGroup (ZMod 11) ((1 - 4) / 4) (-4 / 5) ≃* alternatingGroup (Fin 5) :=
  dodecahedronGroupZModEquiv 11 (by decide) (by decide) (s := 4) (by decide)

end Dodecahedron

section Icosahedron

/-- Over any field $K$ with $2, 3 \ne 0$ and $s^2 = 5$, `rotV K (1 / 2) (-s / 3) ^ 5 = 1`. -/
theorem icosahedron_rotV_pow_five {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    rotV K (1 / 2) (-s / 3) ^ 5 = 1 := by
  refine rotV_pow_five_of_param ?_; field_simp [h2, h3]; linear_combination 9 * hs
/-- Over any field $K$ with $2 \ne 0$, `rotF K (1 / 2) ^ 3 = 1`. -/
theorem icosahedron_rotF_pow_three {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    rotF K (1 / 2) ^ 3 = 1 :=
  rotF_pow_three_of_param (by field_simp [h2])

private theorem icosahedron_triangleRep_injective {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    Function.Injective
      (triangleRepOfPow (icosahedron_rotV_pow_five h2 h3 hs) (icosahedron_rotF_pow_three h2)) := by
  let e : alternatingGroup (Fin 5) ≃* TauCeti.TriangleGroup 5 2 3 :=
    TauCeti.TriangleGroup.equivIcosahedral.symm.trans
      ((TauCeti.TriangleGroup.swapXY 2 3 5).trans (TauCeti.TriangleGroup.swapXZ 3 2 5))
  let rep := triangleRepOfPow (icosahedron_rotV_pow_five h2 h3 hs) (icosahedron_rotF_pow_three h2)
  refine injective_of_comp_equiv rep e
    (injective_of_alternatingFive (rep.comp e.toMonoidHom)
      (g := TauCeti.TriangleGroup.equivIcosahedral (TauCeti.TriangleGroup.x 2 3 5)) ?_)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply, TauCeti.TriangleGroup.swapXY_x, map_inv,
    TauCeti.TriangleGroup.swapXZ_y, inv_inv, rep, triangleRepOfPow_y]
  exact rotV_mul_rotF_ne_one_of_two_ne_zero h2 (1 / 2) (-s / 3)

/-- Over any field $K$ with $2, 3 \ne 0$ and $s^2 = 5$, the icosahedron group is isomorphic to
`alternatingGroup (Fin 5)`. -/
noncomputable def icosahedronGroupEquiv {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    polyhedronGroup K (1 / 2) (-s / 3) ≃* alternatingGroup (Fin 5) :=
  (polyhedronGroupEquivTriangleOfInjective (icosahedron_triangleRep_injective h2 h3 hs)).trans
    ((TauCeti.TriangleGroup.swapXZ 5 2 3).trans
      ((TauCeti.TriangleGroup.swapXY 3 2 5).trans TauCeti.TriangleGroup.equivIcosahedral))
/-- Over any field $K$ with $2, 3 \ne 0$ and $s^2 = 5$, the icosahedron group has order $60$. -/
theorem icosahedron_natCard {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    Nat.card (polyhedronGroup K (1 / 2) (-s / 3)) = 60 := by
  rw [Nat.card_congr (icosahedronGroupEquiv h2 h3 hs).toEquiv, nat_card_alternatingGroup,
    Nat.card_fin]; decide
/-- Over any field $K$ with $2, 3 \ne 0$ and $s^2 = 5$, `rotV` of the icosahedron has order $5$. -/
theorem icosahedron_orderOf_rotV {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    orderOf (rotV K (1 / 2) (-s / 3)) = 5 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (icosahedron_triangleRep_injective h2 h3 hs)).1
/-- Over any field $K$ with $2, 3 \ne 0$ and $s^2 = 5$, `rotE` of the icosahedron has order $2$. -/
theorem icosahedron_orderOf_rotE {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    orderOf (rotE K (-s / 3)) = 2 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (icosahedron_triangleRep_injective h2 h3 hs)).2.1
/-- Over any field $K$ with $2, 3 \ne 0$ and $s^2 = 5$, `rotF` of the icosahedron has order $3$. -/
theorem icosahedron_orderOf_rotF {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {s : K} (hs : s ^ 2 = 5) :
    orderOf (rotF K (1 / 2)) = 3 :=
  (orderOf_rot_triple_of_injective (by decide) (by decide)
    (icosahedron_triangleRep_injective h2 h3 hs)).2.2
/-- For primes $p \notin \{2, 3\}$ and $s^2 = 5$ in $\mathbb{Z}/p\mathbb{Z}$, the icosahedron group
is isomorphic to `alternatingGroup (Fin 5)`. -/
noncomputable def icosahedronGroupZModEquiv (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {s : ZMod p} (hs : s ^ 2 = 5) :
    polyhedronGroup (ZMod p) (1 / 2) (-s / 3) ≃* alternatingGroup (Fin 5) :=
  icosahedronGroupEquiv (zmod_two_ne_zero p hp2) (zmod_three_ne_zero p hp3) hs
/-- For primes $p \notin \{2, 3\}$ and $s^2 = 5$ in $\mathbb{Z}/p\mathbb{Z}$, the icosahedron group
has order $60$. -/
theorem icosahedron_natCard_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {s : ZMod p} (hs : s ^ 2 = 5) :
    Nat.card (polyhedronGroup (ZMod p) (1 / 2) (-s / 3)) = 60 :=
  icosahedron_natCard (zmod_two_ne_zero p hp2) (zmod_three_ne_zero p hp3) hs
/-- Scoped primality witness for $p = 5$ ($\mathbb{Z}/5\mathbb{Z}$). -/
scoped instance icosahedronInstFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- Specialization of the icosahedron at $p = 5$ ($s = 0$), yielding `alternatingGroup (Fin 5)`. -/
noncomputable def icosahedronGroupZModFiveEquiv :
    polyhedronGroup (ZMod 5) (1 / 2) 0 ≃* alternatingGroup (Fin 5) :=
  (polyhedronGroupCongr rfl (by ring : (0 : ZMod 5) = -(0 : ZMod 5) / 3)).trans
    (icosahedronGroupZModEquiv 5 (by decide) (by decide) (s := 0) (by decide))
/-- Specialization of the icosahedron to $\mathbb{Z}/11\mathbb{Z}$ at $s = 4$ ($4^2 \equiv 5$). -/
noncomputable def icosahedronGroupZModElevenEquiv :
    polyhedronGroup (ZMod 11) (1 / 2) (-4 / 3) ≃* alternatingGroup (Fin 5) :=
  icosahedronGroupZModEquiv 11 (by decide) (by decide) (s := 4) (by decide)

end Icosahedron

end Papers.arxiv_2304_03345

end
