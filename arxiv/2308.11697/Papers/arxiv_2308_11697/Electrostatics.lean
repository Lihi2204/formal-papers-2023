module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian J. Dukes, Brian Shotwell, "A family
   of repulsive neutral conductor geometries via abstract vector spaces", arXiv:2308.11697 (v1),
   https://arxiv.org/abs/2308.11697v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Vector Space Formulation of Electrostatics on Conducting Surfaces

This module formalizes Section II (`sec:vector-space`) and Appendix A (`app:Invertibility`) of
Julian J. Dukes and Brian Shotwell, *"A family of repulsive neutral conductor geometries via
abstract vector spaces"* (`arXiv:2308.11697v1`).

We define the concrete three-dimensional electrostatic potential functions on
`EuclideanSpace ℝ (Fin 3)` (radial distance $r$, polar cosine $\cos\theta = -z/r$ relative to the
negative $z$-axis, monopole potential $m(\vec{r}) = 1/r$, dipole potential
$d(\vec{r}) = \cos\theta / r^2$, constant potential $c(\vec{r}) = 1$, quadrupole potential
$q(\vec{r}) = (3\cos^2\theta - 1)/(2r^3)$, and the Coulomb kernel
$S(\vec{r}_1, \vec{r}_2) = 1/\|\vec{r}_1 - \vec{r}_2\|$), verify their $z$-derivatives
($\partial_z m = d$ and $\partial_z d = 2q$) and spatial dilation laws, formalize the surface $L^2$
inner product and integral operators together with concrete Green's reciprocity and 2D Euclidean
Hausdorff measure scaling ($dA_\Omega = R^2 dA_{\Omega_0}$, $S = R S_0$), and develop the
inner-product space theory of a symmetric positive-definite single-layer operator $S$, its
domain-restricted inverse $S^{-1}$ on the subspace $\mathrm{Im}(S)$ of physical potentials, and
electrostatic energy minimization for grounded and isolated neutral conductors.

## Main declarations

- `Papers.arxiv_2308_11697.radius`: Euclidean radial distance $r = \|\vec{r}\|$ on
  `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2308_11697.cosTheta`: polar cosine $\cos\theta = -z/r$ with respect to the
  $-\hat{z}$ axis (`polar-angle-def`).
- `Papers.arxiv_2308_11697.monopolePotential`: unit monopole potential $m(\vec{r}) = 1/r$.
- `Papers.arxiv_2308_11697.dipolePotential`: unit dipole potential
  $d(\vec{r}) = \cos\theta / r^2$.
- `Papers.arxiv_2308_11697.constPotential`: unit constant potential $c(\vec{r}) = 1$
  (`const-funct`).
- `Papers.arxiv_2308_11697.quadrupolePotential`: quadrupole potential function
  $q(\vec{r}) = (3\cos^2\theta - 1)/(2r^3)$.
- `Papers.arxiv_2308_11697.coulombKernel`: Coulomb interaction kernel
  $S(\vec{r}_1, \vec{r}_2) = 1/\|\vec{r}_1 - \vec{r}_2\|$ (`S-kernel`).
- `Papers.arxiv_2308_11697.surfaceInner`: surface integral inner product
  $\langle f | g \rangle = \int_{\vec{r} \in \Omega} f(\vec{r}) g(\vec{r})\,dA$
  (`inner-product-def`).
- `Papers.arxiv_2308_11697.integralOperator`: surface integral operator associated to a kernel
  $O(\vec{r}, \vec{s})$ (`linear-operator-as-integral`).
- `Papers.arxiv_2308_11697.coulombPotentialOp`: electric potential integral operator induced by a
  surface charge distribution (`charge-potential`).
- `Papers.arxiv_2308_11697.surfaceInner_coulombPotentialOp_comm`: concrete Green's reciprocity
  for the Coulomb integral operator via Fubini's theorem.
- `Papers.arxiv_2308_11697.coulombPotentialOp_euclideanHausdorff_dilate`: exact $S = R S_0$
  dilation scaling of the Coulomb integral operator under 2D Hausdorff surface measure `μHE[2]`.
- `Papers.arxiv_2308_11697.validPotentials`: subspace $\mathrm{Im}(S)$ of physical potentials on
  the surface (`app:Invertibility`).
- `Papers.arxiv_2308_11697.potentialToCharge`: domain-restricted inverse operator
  $S^{-1} : \mathrm{Im}(S) \to F$ mapping physical potentials to surface charge distributions
  (`S-inv-property`, `app:Invertibility`).
- `Papers.arxiv_2308_11697.selfEnergy`: conductor electrostatic self-energy
  $U = \frac{1}{2}\langle \sigma | S | \sigma \rangle$ (`conductor-self-energy`).
- `Papers.arxiv_2308_11697.conductorEnergy`: total electrostatic potential energy
  $U = \frac{1}{2}\langle \sigma | S | \sigma \rangle + \langle m | \sigma \rangle$
  (`energy-conductor`).
- `Papers.arxiv_2308_11697.neutralConductorPotential`: equilibrium constant electric potential
  $\kappa = \langle c | S^{-1} | m \rangle / \langle c | S^{-1} | c \rangle$ on an isolated neutral
  conductor.
- `Papers.arxiv_2308_11697.neutralInducedCharge`: explicit induced surface charge distribution
  $|\sigma\rangle = S^{-1}|c\rangle
  \frac{\langle c | S^{-1} | m \rangle}{\langle c | S^{-1} | c \rangle} - S^{-1}|m\rangle$
  (`induced-dist`).

## Source correspondence

- `subsec:vector-space-intro` / `inner-product-def` (`Conductor-Repulsion.tex:66-71`):
  `surfaceInner`, `surfaceInner_comm`, `surfaceInner_self_nonneg`, `lp_inner_eq_surfaceInner`.
- `linear-operator-as-integral` (`Conductor-Repulsion.tex:74-77`): `integralOperator`,
  `integralOperator_add`, `integralOperator_smul`.
- `polar-angle-def` / `const-funct` (`Conductor-Repulsion.tex:82-90`): `radius`, `cosTheta`,
  `monopolePotential`, `dipolePotential`, `constPotential`, `quadrupolePotential`,
  `radius_eq_sqrt_coords`, `hasDerivAt_monopolePotential_z`, `hasDerivAt_dipolePotential_z`,
  `monopolePotential_pos_of_z_neg`, `dipolePotential_pos_of_z_neg`.
- `S-kernel` / `charge-potential` (`Conductor-Repulsion.tex:92-108`): `coulombKernel`,
  `coulombPotentialOp`, `surfaceInner_coulombPotentialOp_comm`, `greens_reciprocity`.
- `app:Scale-Dependence-Fz` concrete measure & operator scaling (`Conductor-Repulsion.tex:335-340`):
  `euclideanHausdorffMeasure_two_eq_smul_map_smul`, `surfaceInner_euclideanHausdorff_dilate`,
  `coulombPotentialOp_euclideanHausdorff_dilate`.
- `S-inv-property` / `app:Invertibility` (`Conductor-Repulsion.tex:110-125`, `310-320`):
  `injective_of_posDef`, `eq_of_apply_eq_of_posDef`, `validPotentials`,
  `mem_validPotentials_of_grounded`, `equivValidPotentials`, `potentialToCharge`,
  `potentialToCharge_symm`, `potentialToCharge_posDef`.
- `conductor-self-energy` / `energy-conductor` (`Conductor-Repulsion.tex:131-148`): `selfEnergy`,
  `selfEnergy_nonneg`, `selfEnergy_eq_zero_iff`, `conductorEnergy`,
  `conductorEnergy_sub_eq_of_grounded`, `grounded_minimizes_conductorEnergy`.
- `const-potential-on-conductor` / `sigma-on-conductor-part-1` / `induced-dist`
  (`Conductor-Repulsion.tex:150-170`): `sigma_eq_of_const_potential`,
  `neutralConductorPotential`, `kappa_eq_neutralConductorPotential`, `neutralInducedCharge`,
  `sigma_eq_neutralInducedCharge`, `neutralInducedCharge_minimizes_conductorEnergy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_11697

open MeasureTheory
open scoped RealInnerProductSpace Pointwise

/-! ### Section II.A: Euclidean 3D Coordinates and Electrostatic Potentials -/

/-- Three-dimensional Euclidean space $\mathbb{R}^3$ equipped with its standard $L^2$ norm and
inner product. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The $x$-coordinate (index `0`) of a vector in $\mathbb{R}^3$. -/
def xCoord (r : Vec3) : ℝ := r 0

/-- The $y$-coordinate (index `1`) of a vector in $\mathbb{R}^3$. -/
def yCoord (r : Vec3) : ℝ := r 1

/-- The $z$-coordinate (index `2`) of a vector in $\mathbb{R}^3$. -/
def zCoord (r : Vec3) : ℝ := r 2

lemma xCoord_apply (r : Vec3) : xCoord r = r 0 := by rfl

lemma yCoord_apply (r : Vec3) : yCoord r = r 1 := by rfl

lemma zCoord_apply (r : Vec3) : zCoord r = r 2 := by rfl

/-- Construct a vector in `Vec3` (`EuclideanSpace ℝ (Fin 3)`) from its Cartesian coordinates
$(x, y, z)$. -/
noncomputable def vec3Mk (x y z : ℝ) : Vec3 :=
  WithLp.toLp 2 ![x, y, z]

@[simp]
lemma xCoord_vec3Mk (x y z : ℝ) : xCoord (vec3Mk x y z) = x := by rfl

@[simp]
lemma yCoord_vec3Mk (x y z : ℝ) : yCoord (vec3Mk x y z) = y := by rfl

@[simp]
lemma zCoord_vec3Mk (x y z : ℝ) : zCoord (vec3Mk x y z) = z := by rfl

@[simp]
lemma vec3Mk_apply_zero (x y z : ℝ) : (vec3Mk x y z) 0 = x := by rfl

@[simp]
lemma vec3Mk_apply_one (x y z : ℝ) : (vec3Mk x y z) 1 = y := by rfl

@[simp]
lemma vec3Mk_apply_two (x y z : ℝ) : (vec3Mk x y z) 2 = z := by rfl

/-- Radial distance $r = \|\vec{r}\| = \sqrt{x^2 + y^2 + z^2}$ from the origin in $\mathbb{R}^3$. -/
noncomputable def radius (r : Vec3) : ℝ := ‖r‖

lemma radius_def (r : Vec3) : radius r = ‖r‖ := by rfl

@[simp]
lemma radius_nonneg (r : Vec3) : 0 ≤ radius r := norm_nonneg r

@[simp]
lemma radius_eq_zero_iff (r : Vec3) : radius r = 0 ↔ r = 0 := norm_eq_zero

@[simp]
lemma radius_pos_iff (r : Vec3) : 0 < radius r ↔ r ≠ 0 := norm_pos_iff

@[simp]
lemma radius_neg (r : Vec3) : radius (-r) = radius r := norm_neg r

lemma radius_smul (c : ℝ) (r : Vec3) : radius (c • r) = |c| * radius r := by
  simpa [radius] using norm_smul c r

lemma radius_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (r : Vec3) :
    radius (c • r) = c * radius r := by
  rw [radius_smul, abs_of_nonneg hc]

/-- Expresses the radial distance $r = \|\vec{r}\|$ in Cartesian coordinates as
$\sqrt{x^2 + y^2 + z^2}$. -/
theorem radius_eq_sqrt_coords (r : Vec3) :
    radius r = Real.sqrt (xCoord r ^ 2 + yCoord r ^ 2 + zCoord r ^ 2) := by
  rw [radius, EuclideanSpace.norm_eq]
  congr 1
  rw [Fin.sum_univ_three]
  simp [xCoord, yCoord, zCoord, sq_abs, add_assoc]

lemma radius_sq_eq_coords (r : Vec3) :
    radius r ^ 2 = xCoord r ^ 2 + yCoord r ^ 2 + zCoord r ^ 2 := by
  rw [radius_eq_sqrt_coords, Real.sq_sqrt]
  positivity

lemma radius_vec3Mk (x y z : ℝ) :
    radius (vec3Mk x y z) = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  simp [radius_eq_sqrt_coords]

/-- Any point strictly below the $xy$-plane ($z < 0$) is nonzero. -/
lemma ne_zero_of_zCoord_neg {r : Vec3} (hz : zCoord r < 0) : r ≠ 0 := by
  intro hr
  subst hr
  simp [zCoord] at hz

/-- Any point strictly below the $xy$-plane ($z < 0$) has strictly positive radial distance. -/
lemma radius_pos_of_zCoord_neg {r : Vec3} (hz : zCoord r < 0) : 0 < radius r :=
  (radius_pos_iff r).2 (ne_zero_of_zCoord_neg hz)

/-- Cosine of the polar angle $\theta$ that $\vec{r}$ makes with the $-\hat{z}$ direction:
$\cos\theta = -z / r$ (`polar-angle-def`). -/
noncomputable def cosTheta (r : Vec3) : ℝ :=
  -zCoord r / radius r

lemma cosTheta_def (r : Vec3) : cosTheta r = -zCoord r / radius r := by rfl

/-- In the lower half-space $z < 0$, $\cos\theta = -z/r$ is strictly positive. -/
theorem cosTheta_pos_of_z_neg {r : Vec3} (hz : zCoord r < 0) : 0 < cosTheta r := by
  rw [cosTheta]
  exact div_pos (neg_pos.2 hz) (radius_pos_of_zCoord_neg hz)

/-- For every $\vec{r} \in \mathbb{R}^3$, $\cos\theta(\vec{r}) \le 1$. -/
theorem cosTheta_le_one (r : Vec3) : cosTheta r ≤ 1 := by
  rw [cosTheta]
  by_cases hr : radius r = 0
  · simp [hr]
  · have hr_pos : 0 < radius r := lt_of_le_of_ne (radius_nonneg r) (Ne.symm hr)
    rw [div_le_one hr_pos]
    have hle : (-zCoord r) ^ 2 ≤ radius r ^ 2 := by
      rw [radius_sq_eq_coords]
      have hx : 0 ≤ xCoord r ^ 2 := sq_nonneg _
      have hy : 0 ≤ yCoord r ^ 2 := sq_nonneg _
      linarith
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (le_of_lt hr_pos) hle

/-- For every $\vec{r} \in \mathbb{R}^3$, $|\cos\theta(\vec{r})| \le 1$. -/
theorem abs_cosTheta_le_one (r : Vec3) : |cosTheta r| ≤ 1 := by
  rw [cosTheta]
  by_cases hr : radius r = 0
  · simp [hr]
  · have hr_pos : 0 < radius r := lt_of_le_of_ne (radius_nonneg r) (Ne.symm hr)
    rw [abs_div, abs_neg, abs_of_pos hr_pos, div_le_one hr_pos]
    have hle : |zCoord r| ^ 2 ≤ radius r ^ 2 := by
      rw [sq_abs, radius_sq_eq_coords]
      have hx : 0 ≤ xCoord r ^ 2 := sq_nonneg _
      have hy : 0 ≤ yCoord r ^ 2 := sq_nonneg _
      linarith
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (le_of_lt hr_pos) hle

/-- The polar cosine $\cos\theta(\vec{r})$ is scale-invariant under positive dilation
$\vec{r} \mapsto c \vec{r}$ ($c > 0$). -/
theorem cosTheta_smul_of_pos {c : ℝ} (hc : 0 < c) (r : Vec3) :
    cosTheta (c • r) = cosTheta r := by
  simp only [cosTheta, zCoord, PiLp.smul_apply, smul_eq_mul, radius_smul_of_nonneg (le_of_lt hc)]
  have hc0 : c ≠ 0 := ne_of_gt hc
  rw [neg_mul_eq_mul_neg, mul_div_mul_left (-r 2) (radius r) hc0]

/-- Monopole potential function $m(\vec{r}) = 1/r$ due to a unit point charge at the origin. -/
noncomputable def monopolePotential (r : Vec3) : ℝ :=
  1 / radius r

lemma monopolePotential_def (r : Vec3) : monopolePotential r = 1 / radius r := by rfl

/-- Dipole potential function $d(\vec{r}) = \cos\theta / r^2$ (for a unit dipole pointing in the
$-\hat{z}$ direction, and equivalently the $z$-component force kernel for a unit point charge). -/
noncomputable def dipolePotential (r : Vec3) : ℝ :=
  cosTheta r / radius r ^ 2

lemma dipolePotential_def (r : Vec3) : dipolePotential r = cosTheta r / radius r ^ 2 := by rfl

/-- Constant unit function $c(\vec{r}) = 1$ (`const-funct`). -/
def constPotential (_r : Vec3) : ℝ := 1

@[simp]
lemma constPotential_apply (r : Vec3) : constPotential r = 1 := by rfl

/-- Quadrupole / dipole-force potential function
$q(\vec{r}) = (3\cos^2\theta - 1) / (2r^3)$ from Section III.B. -/
noncomputable def quadrupolePotential (r : Vec3) : ℝ :=
  (3 * cosTheta r ^ 2 - 1) / (2 * radius r ^ 3)

lemma quadrupolePotential_def (r : Vec3) :
    quadrupolePotential r = (3 * cosTheta r ^ 2 - 1) / (2 * radius r ^ 3) := by rfl

/-- In Cartesian coordinates, the dipole potential is $d(\vec{r}) = -z / r^3$. -/
theorem dipolePotential_eq_neg_z_div_cube (r : Vec3) :
    dipolePotential r = -zCoord r / radius r ^ 3 := by
  rw [dipolePotential, cosTheta, div_div, ← pow_succ']

/-- Partial derivative along $z$ of the monopole potential away from the origin:
$\partial_z m(x, y, z) = d(x, y, z) = -z / r^3$, matching the $z$-component of the force functional
on a unit point charge at the origin (`Conductor-Repulsion.tex:180`). -/
theorem hasDerivAt_monopolePotential_z {x y z : ℝ} (hpos : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    HasDerivAt (fun t : ℝ ↦ monopolePotential (vec3Mk x y t))
      (dipolePotential (vec3Mk x y z)) z := by
  have hfun : (fun t : ℝ ↦ monopolePotential (vec3Mk x y t)) =
      fun t : ℝ ↦ (Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2))⁻¹ := by
    ext t
    rw [monopolePotential_def, radius_vec3Mk, one_div]
  rw [hfun]
  have hinner : HasDerivAt (fun t : ℝ ↦ x ^ 2 + y ^ 2 + t ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_pow 2 z).const_add (x ^ 2 + y ^ 2))
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2))
      ((2 * z) / (2 * Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))) z :=
    hinner.sqrt (ne_of_gt hpos)
  have hinv := hsqrt.inv (ne_of_gt (Real.sqrt_pos.2 hpos))
  refine hinv.congr_deriv ?_
  rw [dipolePotential_eq_neg_z_div_cube, zCoord_vec3Mk, radius_vec3Mk]
  set s := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  field_simp

/-- Partial derivative along $z$ of the dipole potential away from the origin:
$\partial_z d(x, y, z) = 2 q(x, y, z) = (3\cos^2\theta - 1) / r^3$, matching the dipole electric
field force kernel in Section III.B (`Fz-dipole-integral`). -/
theorem hasDerivAt_dipolePotential_z {x y z : ℝ} (hpos : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    HasDerivAt (fun t : ℝ ↦ dipolePotential (vec3Mk x y t))
      (2 * quadrupolePotential (vec3Mk x y z)) z := by
  have hfun : (fun t : ℝ ↦ dipolePotential (vec3Mk x y t)) =
      fun t : ℝ ↦ (-t) / (Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2)) ^ 3 := by
    ext t
    rw [dipolePotential_eq_neg_z_div_cube, zCoord_vec3Mk, radius_vec3Mk]
  rw [hfun]
  have hinner : HasDerivAt (fun t : ℝ ↦ x ^ 2 + y ^ 2 + t ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_pow 2 z).const_add (x ^ 2 + y ^ 2))
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2))
      ((2 * z) / (2 * Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))) z :=
    hinner.sqrt (ne_of_gt hpos)
  have hcube : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2)) ^ 3)
      (3 * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 *
        ((2 * z) / (2 * Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)))) z := by
    simpa using hsqrt.fun_pow 3
  have hnum : HasDerivAt (fun t : ℝ ↦ -t) (-1) z := (hasDerivAt_id z).neg
  have hdiv := hnum.div hcube (pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.2 hpos)))
  refine hdiv.congr_deriv ?_
  rw [quadrupolePotential_def, cosTheta_def, zCoord_vec3Mk, radius_vec3Mk]
  set s := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  have hs_sq : s ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  field_simp
  ring

/-- Everywhere below the $xy$-plane ($z < 0$), the monopole potential $m(\vec{r})$ is strictly
positive. -/
theorem monopolePotential_pos_of_z_neg {r : Vec3} (hz : zCoord r < 0) :
    0 < monopolePotential r := by
  rw [monopolePotential]
  exact one_div_pos.2 (radius_pos_of_zCoord_neg hz)

/-- Everywhere below the $xy$-plane ($z < 0$), the dipole potential $d(\vec{r})$ is strictly
positive. -/
theorem dipolePotential_pos_of_z_neg {r : Vec3} (hz : zCoord r < 0) :
    0 < dipolePotential r := by
  rw [dipolePotential]
  exact div_pos (cosTheta_pos_of_z_neg hz) (pow_pos (radius_pos_of_zCoord_neg hz) 2)

/-- For every $\vec{r} \in \mathbb{R}^3$, $|d(\vec{r})| \le 1 / r^2$. -/
theorem abs_dipolePotential_le (r : Vec3) :
    |dipolePotential r| ≤ 1 / radius r ^ 2 := by
  rw [dipolePotential, abs_div, abs_of_nonneg (sq_nonneg (radius r))]
  exact div_le_div_of_nonneg_right (abs_cosTheta_le_one r) (sq_nonneg (radius r))

/-- Under positive spatial dilation $\vec{r} = R\vec{u}$ ($R > 0$), the monopole potential scales
as $m(R\vec{u}) = R^{-1} m(\vec{u})$. -/
theorem monopolePotential_smul_of_pos {R : ℝ} (hR : 0 < R) (u : Vec3) :
    monopolePotential (R • u) = R⁻¹ * monopolePotential u := by
  simp only [monopolePotential, radius_smul_of_nonneg (le_of_lt hR), one_div, mul_inv_rev]
  ring

/-- Under positive spatial dilation $\vec{r} = R\vec{u}$ ($R > 0$), the dipole potential scales
as $d(R\vec{u}) = R^{-2} d(\vec{u})$. -/
theorem dipolePotential_smul_of_pos {R : ℝ} (hR : 0 < R) (u : Vec3) :
    dipolePotential (R • u) = (R ^ 2)⁻¹ * dipolePotential u := by
  simp only [dipolePotential, cosTheta_smul_of_pos hR, radius_smul_of_nonneg (le_of_lt hR)]
  ring

/-- Under positive spatial dilation $\vec{r} = R\vec{u}$ ($R > 0$), the quadrupole potential
scales as $q(R\vec{u}) = R^{-3} q(\vec{u})$. -/
theorem quadrupolePotential_smul_of_pos {R : ℝ} (hR : 0 < R) (u : Vec3) :
    quadrupolePotential (R • u) = (R ^ 3)⁻¹ * quadrupolePotential u := by
  simp only [quadrupolePotential, cosTheta_smul_of_pos hR, radius_smul_of_nonneg (le_of_lt hR)]
  ring

/-- Coulomb single-layer interaction kernel
$S(\vec{r}_1, \vec{r}_2) = 1 / \|\vec{r}_1 - \vec{r}_2\|$ (`S-kernel`). -/
noncomputable def coulombKernel (r₁ r₂ : Vec3) : ℝ :=
  1 / ‖r₁ - r₂‖

lemma coulombKernel_def (r₁ r₂ : Vec3) : coulombKernel r₁ r₂ = 1 / ‖r₁ - r₂‖ := by rfl

/-- The Coulomb kernel $S(\vec{r}_1, \vec{r}_2)$ is symmetric in its arguments. -/
theorem coulombKernel_comm (r₁ r₂ : Vec3) :
    coulombKernel r₁ r₂ = coulombKernel r₂ r₁ := by
  simp only [coulombKernel, norm_sub_rev]

/-- The Coulomb kernel $S(\vec{r}_1, \vec{r}_2)$ is non-negative everywhere. -/
theorem coulombKernel_nonneg (r₁ r₂ : Vec3) : 0 ≤ coulombKernel r₁ r₂ :=
  one_div_nonneg.2 (norm_nonneg _)

/-- Off the diagonal ($\vec{r}_1 \neq \vec{r}_2$), the Coulomb kernel is strictly positive. -/
theorem coulombKernel_pos {r₁ r₂ : Vec3} (hne : r₁ ≠ r₂) :
    0 < coulombKernel r₁ r₂ :=
  one_div_pos.2 (norm_sub_pos_iff.2 hne)

/-- Under positive spatial dilation $(\vec{r}_1, \vec{r}_2) = (R\vec{u}_1, R\vec{u}_2)$ ($R > 0$),
the Coulomb kernel scales as $S(R\vec{u}_1, R\vec{u}_2) = R^{-1} S(\vec{u}_1, \vec{u}_2)$. -/
theorem coulombKernel_smul_of_pos {R : ℝ} (hR : 0 < R) (u₁ u₂ : Vec3) :
    coulombKernel (R • u₁) (R • u₂) = R⁻¹ * coulombKernel u₁ u₂ := by
  simp only [coulombKernel, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, one_div,
    mul_inv_rev]
  ring

/-! ### Section II.A & II.B: Surface Inner Product, Integral Operators, and Measure Scaling -/

/-- Surface $L^2$ inner product $\langle f | g \rangle = \int_{\vec{r} \in \Omega} f(\vec{r})
g(\vec{r})\,dA$ over a surface $\Omega \subset \mathbb{R}^3$ equipped with surface area measure
$\mu$ (`inner-product-def`). -/
noncomputable def surfaceInner (μ : Measure Vec3) (Ω : Set Vec3)
    (f g : Vec3 → ℝ) : ℝ :=
  ∫ r in Ω, f r * g r ∂μ

lemma surfaceInner_def (μ : Measure Vec3) (Ω : Set Vec3) (f g : Vec3 → ℝ) :
    surfaceInner μ Ω f g = ∫ r in Ω, f r * g r ∂μ := by rfl

/-- Symmetry of the surface inner product $\langle f | g \rangle = \langle g | f \rangle$. -/
theorem surfaceInner_comm (μ : Measure Vec3) (Ω : Set Vec3) (f g : Vec3 → ℝ) :
    surfaceInner μ Ω f g = surfaceInner μ Ω g f := by
  simp only [surfaceInner, mul_comm]

/-- Non-negativity of the self-inner product $\langle f | f \rangle \ge 0$. -/
theorem surfaceInner_self_nonneg (μ : Measure Vec3) (Ω : Set Vec3) (f : Vec3 → ℝ) :
    0 ≤ surfaceInner μ Ω f f := by
  rw [surfaceInner]
  exact setIntegral_nonneg_of_ae_restrict
    (Filter.Eventually.of_forall fun r ↦ mul_self_nonneg (f r))

/-- Compatibility between `surfaceInner` and the canonical Mathlib $L^2$ Hilbert space inner
product on `MeasureTheory.Lp ℝ 2 (μ.restrict Ω)`. -/
theorem lp_inner_eq_surfaceInner (μ : Measure Vec3) (Ω : Set Vec3)
    (f g : Lp ℝ 2 (μ.restrict Ω)) :
    ⟪f, g⟫ = surfaceInner μ Ω f g := by
  rw [L2.inner_def, surfaceInner]
  congr 1
  ext r
  exact mul_comm (g r) (f r)

/-- Linear integral operator associated to a kernel $O : \mathbb{R}^3 \times \mathbb{R}^3 \to
\mathbb{R}$ on a surface $\Omega$ with measure $\mu$:
$(O f)(\vec{r}) = \int_{\vec{s} \in \Omega} O(\vec{r}, \vec{s}) f(\vec{s})\,dA$
(`linear-operator-as-integral`). -/
noncomputable def integralOperator (μ : Measure Vec3) (Ω : Set Vec3)
    (O : Vec3 → Vec3 → ℝ) (f : Vec3 → ℝ) (r : Vec3) : ℝ :=
  ∫ s in Ω, O r s * f s ∂μ

lemma integralOperator_def (μ : Measure Vec3) (Ω : Set Vec3)
    (O : Vec3 → Vec3 → ℝ) (f : Vec3 → ℝ) (r : Vec3) :
    integralOperator μ Ω O f r = ∫ s in Ω, O r s * f s ∂μ := by rfl

/-- Linearity of the integral operator in scalar multiplication. -/
theorem integralOperator_smul (μ : Measure Vec3) (Ω : Set Vec3)
    (O : Vec3 → Vec3 → ℝ) (c : ℝ) (f : Vec3 → ℝ) (r : Vec3) :
    integralOperator μ Ω O (fun s ↦ c * f s) r = c * integralOperator μ Ω O f r := by
  rw [integralOperator, integralOperator, ← integral_const_mul]
  congr 1
  ext s
  ring

/-- Linearity of the integral operator in addition of integrable functions. -/
theorem integralOperator_add (μ : Measure Vec3) (Ω : Set Vec3)
    (O : Vec3 → Vec3 → ℝ) {f₁ f₂ : Vec3 → ℝ} (r : Vec3)
    (hf₁ : IntegrableOn (fun s ↦ O r s * f₁ s) Ω μ)
    (hf₂ : IntegrableOn (fun s ↦ O r s * f₂ s) Ω μ) :
    integralOperator μ Ω O (fun s ↦ f₁ s + f₂ s) r =
      integralOperator μ Ω O f₁ r + integralOperator μ Ω O f₂ r := by
  simp only [integralOperator, mul_add]
  exact integral_add hf₁ hf₂

/-- Concrete symmetry (Fubini) for any symmetric integral kernel $O(\vec{r}, \vec{s}) =
O(\vec{s}, \vec{r})$ on a $\sigma$-finite surface measure $\mu|_{\Omega}$. -/
theorem surfaceInner_integralOperator_comm (μ : Measure Vec3) (Ω : Set Vec3)
    [SFinite (μ.restrict Ω)] {O : Vec3 → Vec3 → ℝ} (hO : ∀ r s, O r s = O s r)
    {σ₁ σ₂ : Vec3 → ℝ}
    (hint : Integrable (fun p : Vec3 × Vec3 ↦ σ₁ p.1 * (O p.1 p.2 * σ₂ p.2))
      ((μ.restrict Ω).prod (μ.restrict Ω))) :
    surfaceInner μ Ω σ₁ (integralOperator μ Ω O σ₂) =
      surfaceInner μ Ω (integralOperator μ Ω O σ₁) σ₂ := by
  simp only [surfaceInner, integralOperator]
  have h1 : ∀ r : Vec3, σ₁ r * ∫ s in Ω, O r s * σ₂ s ∂μ =
      ∫ s in Ω, σ₁ r * (O r s * σ₂ s) ∂μ :=
    fun r ↦ (integral_const_mul (σ₁ r) _).symm
  have h2 : ∀ s : Vec3, (∫ r in Ω, O s r * σ₁ r ∂μ) * σ₂ s =
      ∫ r in Ω, σ₁ r * (O r s * σ₂ s) ∂μ := by
    intro s
    rw [← integral_mul_const]
    congr 1
    ext r
    rw [hO s r]
    ring
  simp_rw [h1, h2]
  exact integral_integral_swap hint

/-- Electric potential induced on $\Omega$ by a surface charge density $\sigma$ via the Coulomb
kernel (`charge-potential`). -/
noncomputable def coulombPotentialOp (μ : Measure Vec3) (Ω : Set Vec3)
    (σ : Vec3 → ℝ) (r : Vec3) : ℝ :=
  integralOperator μ Ω coulombKernel σ r

lemma coulombPotentialOp_def (μ : Measure Vec3) (Ω : Set Vec3)
    (σ : Vec3 → ℝ) (r : Vec3) :
    coulombPotentialOp μ Ω σ r = ∫ s in Ω, (1 / ‖r - s‖) * σ s ∂μ := by rfl

/-- Concrete Green's reciprocity theorem for the Coulomb single-layer potential operator
(`Conductor-Repulsion.tex:105-108`). -/
theorem surfaceInner_coulombPotentialOp_comm (μ : Measure Vec3) (Ω : Set Vec3)
    [SFinite (μ.restrict Ω)] {σ₁ σ₂ : Vec3 → ℝ}
    (hint : Integrable (fun p : Vec3 × Vec3 ↦ σ₁ p.1 * (coulombKernel p.1 p.2 * σ₂ p.2))
      ((μ.restrict Ω).prod (μ.restrict Ω))) :
    surfaceInner μ Ω σ₁ (coulombPotentialOp μ Ω σ₂) =
      surfaceInner μ Ω (coulombPotentialOp μ Ω σ₁) σ₂ :=
  surfaceInner_integralOperator_comm μ Ω coulombKernel_comm hint

/-- Surface integral expression for the $z$-component of the electrostatic force exerted on a unit
point charge at the origin by a surface charge density $\sigma$ on $\Omega$:
$F_z = \int_{\vec{r} \in \Omega} \frac{-z}{r^3} \sigma(\vec{r})\,dA$
(`Conductor-Repulsion.tex:180`). -/
noncomputable def pointChargeForceIntegral (μ : Measure Vec3) (Ω : Set Vec3)
    (σ : Vec3 → ℝ) : ℝ :=
  ∫ r in Ω, (-zCoord r / radius r ^ 3) * σ r ∂μ

/-- The point-charge force surface integral equals $\langle d | \sigma \rangle$
(`Conductor-Repulsion.tex:180`). -/
theorem pointChargeForceIntegral_eq_surfaceInner (μ : Measure Vec3) (Ω : Set Vec3)
    (σ : Vec3 → ℝ) :
    pointChargeForceIntegral μ Ω σ = surfaceInner μ Ω dipolePotential σ := by
  rw [pointChargeForceIntegral, surfaceInner_def]
  congr 1
  ext r
  rw [dipolePotential_eq_neg_z_div_cube]

/-- Under positive dilation $\vec{u} \mapsto R\vec{u}$ ($R > 0$) on $\mathbb{R}^3$, the 2D
Euclidean Hausdorff surface area measure satisfies $dA_\Omega = R^2 dA_{\Omega_0}$, i.e.,
$\mu_{\mathrm{HE}}^2 = R^2 \cdot (R \cdot \cdot)_* \mu_{\mathrm{HE}}^2$
(`Conductor-Repulsion.tex:339`). -/
theorem euclideanHausdorffMeasure_two_eq_smul_map_smul {R : ℝ} (hR : 0 < R) :
    (μHE[2] : Measure Vec3) =
      ENNReal.ofReal (R ^ 2) • (μHE[2] : Measure Vec3).map (fun u : Vec3 ↦ R • u) := by
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hmeas : Measurable (fun u : Vec3 ↦ R • u) := continuous_const_smul R |>.measurable
  ext s hs
  rw [smul_apply, smul_eq_mul, Measure.map_apply hmeas hs]
  have hpre : (fun u : Vec3 ↦ R • u) ⁻¹' s = R⁻¹ • s := by
    ext u
    simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hR_ne), inv_inv]
  rw [hpre, Measure.euclideanHausdorffMeasure_smul₀ 2 (inv_ne_zero hR_ne) s, ENNReal.smul_def,
    smul_eq_mul, ENNReal.coe_pow]
  have hnorm : (‖R⁻¹‖₊ : ENNReal) ^ 2 = (ENNReal.ofReal (R ^ 2))⁻¹ := by
    rw [ENNReal.ofReal_pow (le_of_lt hR), ENNReal.inv_pow]
    congr 1
    rw [nnNorm_inv, ENNReal.coe_inv (nnNorm_ne_zero_iff.2 hR_ne)]
    congr 1
    rw [Real.nnNorm_of_nonneg (le_of_lt hR), ENNReal.ofReal_eq_coe_nnreal (le_of_lt hR)]
  have hR2_ne : ENNReal.ofReal (R ^ 2) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.2 (sq_pos_of_pos hR))
  rw [← mul_assoc, hnorm, ENNReal.mul_inv_cancel hR2_ne ENNReal.ofReal_ne_top, one_mul]

/-- Exact $R^2$ dilation scaling of the surface $L^2$ inner product under 2D Euclidean Hausdorff
measure (`Conductor-Repulsion.tex:339`):
$\langle f | g \rangle_{R\Omega_0} = R^2 \langle f(R\cdot) | g(R\cdot) \rangle_{\Omega_0}$. -/
theorem surfaceInner_euclideanHausdorff_dilate {R : ℝ} (hR : 0 < R)
    (Ω₀ : Set Vec3) (f g : Vec3 → ℝ) :
    surfaceInner μHE[2] ((fun u : Vec3 ↦ R • u) '' Ω₀) f g =
      R ^ 2 * surfaceInner μHE[2] Ω₀ (fun u ↦ f (R • u)) (fun u ↦ g (R • u)) := by
  have hR_ne : R ≠ 0 := ne_of_gt hR
  let e : Vec3 ≃ᵐ Vec3 := (Homeomorph.smulOfNeZero R hR_ne).toMeasurableEquiv
  have he_apply : ∀ u : Vec3, e u = R • u := fun _ ↦ rfl
  have hpre : e ⁻¹' ((fun u : Vec3 ↦ R • u) '' Ω₀) = Ω₀ := by
    ext u
    constructor
    · rintro ⟨v, hv, hvu⟩
      have : v = u := smul_right_injective Vec3 hR_ne hvu
      exact this ▸ hv
    · intro hu
      exact ⟨u, hu, rfl⟩
  rw [surfaceInner_def, surfaceInner_def]
  conv_lhs => rw [euclideanHausdorffMeasure_two_eq_smul_map_smul hR]
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg R),
    smul_eq_mul]
  congr 1
  change ∫ r in (fun u : Vec3 ↦ R • u) '' Ω₀, f r * g r ∂(μHE[2] : Measure Vec3).map e = _
  rw [setIntegral_map_equiv e (fun r ↦ f r * g r), hpre]
  simp_rw [he_apply]

/-- Exact $S = R S_0$ dilation scaling of the Coulomb single-layer potential operator under 2D
Euclidean Hausdorff measure (Appendix B Footnote 8, `Conductor-Repulsion.tex:339`): the $R^{-1}$
kernel scaling combined with the $R^2$ surface area element produces an overall factor of $R$. -/
theorem coulombPotentialOp_euclideanHausdorff_dilate {R : ℝ} (hR : 0 < R)
    (Ω₀ : Set Vec3) (σ : Vec3 → ℝ) (u : Vec3) :
    coulombPotentialOp μHE[2] ((fun v : Vec3 ↦ R • v) '' Ω₀) σ (R • u) =
      R * coulombPotentialOp μHE[2] Ω₀ (fun v ↦ σ (R • v)) u := by
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have h_eq : coulombPotentialOp μHE[2] ((fun v : Vec3 ↦ R • v) '' Ω₀) σ (R • u) =
      surfaceInner μHE[2] ((fun v : Vec3 ↦ R • v) '' Ω₀) (coulombKernel (R • u)) σ := rfl
  rw [h_eq, surfaceInner_euclideanHausdorff_dilate hR Ω₀, surfaceInner_def,
    coulombPotentialOp_def]
  have h_ker : ∀ v : Vec3, coulombKernel (R • u) (R • v) * σ (R • v) =
      R⁻¹ * ((1 / ‖u - v‖) * σ (R • v)) := by
    intro v
    rw [coulombKernel_smul_of_pos hR u v, coulombKernel_def, mul_assoc]
  simp_rw [h_ker, integral_const_mul]
  field_simp

/-! ### Section II.B & Appendix A: Operator $S$, Green's Reciprocity, and $S^{-1}$ -/

section InnerProductOperators

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- An operator $S : F \to_{\mathbb{R}} F$ on a real inner-product space is positive definite if
$\langle x, S x \rangle > 0$ for every nonzero $x \in F$. -/
def IsPosDef (S : F →ₗ[ℝ] F) : Prop :=
  ∀ x : F, x ≠ 0 → 0 < ⟪x, S x⟫

lemma isPosDef_iff (S : F →ₗ[ℝ] F) :
    IsPosDef S ↔ ∀ x : F, x ≠ 0 → 0 < ⟪x, S x⟫ := Iff.rfl

theorem IsPosDef.apply {S : F →ₗ[ℝ] F} (hS : IsPosDef S) {x : F} (hx : x ≠ 0) :
    0 < ⟪x, S x⟫ :=
  hS x hx

/-- For a positive-definite operator $S$, the quadratic form $\langle x, S x \rangle$ is
non-negative for all $x \in F$. -/
theorem inner_apply_nonneg_of_isPosDef {S : F →ₗ[ℝ] F} (hS : IsPosDef S) (x : F) :
    0 ≤ ⟪x, S x⟫ := by
  by_cases hx : x = 0
  · simp [hx]
  · exact le_of_lt (hS x hx)

/-- For a positive-definite operator $S$, $\langle x, S x \rangle = 0$ if and only if $x = 0$. -/
theorem inner_apply_eq_zero_iff_of_isPosDef {S : F →ₗ[ℝ] F} (hS : IsPosDef S) (x : F) :
    ⟪x, S x⟫ = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact ne_of_gt (hS x hx) h
  · rintro rfl
    simp

/-- Green's reciprocity theorem (`Conductor-Repulsion.tex:105-108`): if $S$ is symmetric and
$\phi_1 = S \sigma_1$, $\phi_2 = S \sigma_2$, then
$\langle \sigma_1, S \sigma_2 \rangle = \langle \sigma_1, \phi_2 \rangle =
\langle \phi_1, \sigma_2 \rangle$. -/
theorem greens_reciprocity {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric) (σ₁ σ₂ : F) :
    ⟪σ₁, S σ₂⟫ = ⟪S σ₁, σ₂⟫ :=
  (hSymm σ₁ σ₂).symm

/-- Every positive-definite linear operator $S : F \to_{\mathbb{R}} F$ is injective
(`Conductor-Repulsion.tex:118-122`). -/
theorem injective_of_posDef {S : F →ₗ[ℝ] F} (hS : IsPosDef S) :
    Function.Injective S := by
  intro σ₁ σ₂ hEq
  by_contra hne
  have hsub : σ₁ - σ₂ ≠ 0 := sub_ne_zero.2 hne
  have hpos : 0 < ⟪σ₁ - σ₂, S (σ₁ - σ₂)⟫ := hS (σ₁ - σ₂) hsub
  rw [map_sub, hEq, sub_self, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

/-- Distinct surface charge distributions cannot induce the same potential on the surface
(`Conductor-Repulsion.tex:118-122`). -/
theorem eq_of_apply_eq_of_posDef {S : F →ₗ[ℝ] F} (hS : IsPosDef S) {σ₁ σ₂ : F}
    (h : S σ₁ = S σ₂) : σ₁ = σ₂ :=
  injective_of_posDef hS h

/-- The subspace $\mathrm{Im}(S) \le F$ of valid physical potentials on the surface $\Omega$, i.e.
potentials produced by surface charge distributions (`app:Invertibility`). -/
def validPotentials (S : F →ₗ[ℝ] F) : Submodule ℝ F :=
  LinearMap.range S

@[simp]
lemma mem_validPotentials_iff (S : F →ₗ[ℝ] F) (φ : F) :
    φ ∈ validPotentials S ↔ ∃ σ : F, S σ = φ :=
  LinearMap.mem_range

/-- Any surface potential $S \sigma$ produced by a charge density $\sigma$ belongs to the subspace
of valid physical potentials (`Conductor-Repulsion.tex:315`). -/
theorem apply_mem_validPotentials (S : F →ₗ[ℝ] F) (σ : F) :
    S σ ∈ validPotentials S :=
  LinearMap.mem_range_self S σ

/-- Appendix A (`Conductor-Repulsion.tex:315-319`): if grounding the conductor in the presence of
an external potential $\phi_{\mathrm{ext}}$ induces a charge distribution $\sigma_{\mathrm{ind}}$
such that $S \sigma_{\mathrm{ind}} = -\phi_{\mathrm{ext}}$, then $\phi_{\mathrm{ext}}$ is produced
by $-\sigma_{\mathrm{ind}}$ and therefore lies in the subspace of valid physical potentials. -/
theorem mem_validPotentials_of_grounded (S : F →ₗ[ℝ] F) {σ_ind φ_ext : F}
    (h_ground : S σ_ind = -φ_ext) : φ_ext ∈ validPotentials S := by
  rw [mem_validPotentials_iff]
  refine ⟨-σ_ind, ?_⟩
  rw [map_neg, h_ground, neg_neg]

/-- Any linear combination of valid physical potentials is a valid physical potential
(`Conductor-Repulsion.tex:319-320`). -/
theorem linear_combination_mem_validPotentials (S : F →ₗ[ℝ] F) (a b : ℝ)
    {φ₁ φ₂ : F} (hφ₁ : φ₁ ∈ validPotentials S) (hφ₂ : φ₂ ∈ validPotentials S) :
    a • φ₁ + b • φ₂ ∈ validPotentials S :=
  (validPotentials S).add_mem ((validPotentials S).smul_mem a hφ₁)
    ((validPotentials S).smul_mem b hφ₂)

/-- Linear equivalence between the space of charge distributions $F$ and the subspace
`validPotentials S` of physical potentials induced by a positive-definite operator $S$. -/
noncomputable def equivValidPotentials (S : F →ₗ[ℝ] F) (hS : IsPosDef S) :
    F ≃ₗ[ℝ] validPotentials S :=
  LinearEquiv.ofInjective S (injective_of_posDef hS)

@[simp]
lemma equivValidPotentials_apply (S : F →ₗ[ℝ] F) (hS : IsPosDef S) (σ : F) :
    (equivValidPotentials S hS σ : F) = S σ := by rfl

/-- The domain-restricted inverse operator $S^{-1} : \mathrm{Im}(S) \to_{\mathbb{R}} F$ mapping
each physical potential $\phi \in \mathrm{Im}(S)$ to the unique surface charge distribution $\sigma$
that produces it (`S-inv-property`, `app:Invertibility`). -/
noncomputable def potentialToCharge (S : F →ₗ[ℝ] F) (hS : IsPosDef S) :
    validPotentials S →ₗ[ℝ] F :=
  (equivValidPotentials S hS).symm.toLinearMap

@[simp]
lemma apply_potentialToCharge (S : F →ₗ[ℝ] F) (hS : IsPosDef S)
    (φ : validPotentials S) :
    S (potentialToCharge S hS φ) = (φ : F) := by
  change (equivValidPotentials S hS ((equivValidPotentials S hS).symm φ) : F) = (φ : F)
  simp

@[simp]
lemma potentialToCharge_rangeRestrict (S : F →ₗ[ℝ] F) (hS : IsPosDef S) (σ : F) :
    potentialToCharge S hS ⟨S σ, apply_mem_validPotentials S σ⟩ = σ := by
  apply injective_of_posDef hS
  exact apply_potentialToCharge S hS ⟨S σ, apply_mem_validPotentials S σ⟩

/-- Symmetry of $S^{-1}$ on valid physical potentials:
$\langle \phi_1, S^{-1}\phi_2 \rangle = \langle S^{-1}\phi_1, \phi_2 \rangle$. -/
theorem potentialToCharge_symm {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    (φ₁ φ₂ : validPotentials S) :
    ⟪(φ₁ : F), potentialToCharge S hS φ₂⟫ = ⟪potentialToCharge S hS φ₁, (φ₂ : F)⟫ := by
  have h₁ := (apply_potentialToCharge S hS φ₁).symm
  have h₂ := (apply_potentialToCharge S hS φ₂).symm
  conv_lhs => rw [h₁]
  conv_rhs => rw [h₂]
  exact hSymm (potentialToCharge S hS φ₁) (potentialToCharge S hS φ₂)

/-- Commutativity of the symmetric bilinear form $\langle \phi_1, S^{-1} \phi_2 \rangle$. -/
theorem inner_potentialToCharge_comm {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    (φ₁ φ₂ : validPotentials S) :
    ⟪(φ₁ : F), potentialToCharge S hS φ₂⟫ = ⟪(φ₂ : F), potentialToCharge S hS φ₁⟫ := by
  rw [potentialToCharge_symm hSymm hS φ₁ φ₂, real_inner_comm]

/-- Positive definiteness of $S^{-1}$ on valid physical potentials: for every nonzero physical
potential $\phi \in \mathrm{Im}(S)$, $\langle \phi, S^{-1}\phi \rangle > 0$
(`Conductor-Repulsion.tex:188`). -/
theorem potentialToCharge_posDef {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {φ : validPotentials S} (hφ : φ ≠ 0) :
    0 < ⟪(φ : F), potentialToCharge S hS φ⟫ := by
  let σ := potentialToCharge S hS φ
  have hSσ : S σ = (φ : F) := apply_potentialToCharge S hS φ
  have hσ : σ ≠ 0 := by
    intro h0
    apply hφ
    ext
    simp [← hSσ, h0]
  rw [← hSσ, hSymm σ σ]
  exact hS σ hσ

/-- Non-negativity of the quadratic form $\langle \phi, S^{-1} \phi \rangle$ on valid physical
potentials. -/
theorem inner_potentialToCharge_self_nonneg {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric)
    (hS : IsPosDef S) (φ : validPotentials S) :
    0 ≤ ⟪(φ : F), potentialToCharge S hS φ⟫ := by
  by_cases hφ : φ = 0
  · simp [hφ]
  · exact le_of_lt (potentialToCharge_posDef hSymm hS hφ)

/-- Zero-locus characterization of $\langle \phi, S^{-1} \phi \rangle$ on valid physical
potentials. -/
theorem inner_potentialToCharge_self_eq_zero_iff {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric)
    (hS : IsPosDef S) (φ : validPotentials S) :
    ⟪(φ : F), potentialToCharge S hS φ⟫ = 0 ↔ φ = 0 := by
  constructor
  · intro h
    by_contra hφ
    exact ne_of_gt (potentialToCharge_posDef hSymm hS hφ) h
  · rintro rfl
    simp

/-! ### Section II.C: Conducting Surfaces and Electrostatic Energy Minimization -/

/-- Electrostatic self-energy $U = \frac{1}{2}\langle \sigma | S | \sigma \rangle$ of a surface
charge distribution $\sigma$ in the absence of external charges (`conductor-self-energy`). -/
noncomputable def selfEnergy (S : F →ₗ[ℝ] F) (σ : F) : ℝ :=
  (1 / 2 : ℝ) * ⟪σ, S σ⟫

lemma selfEnergy_def (S : F →ₗ[ℝ] F) (σ : F) :
    selfEnergy S σ = (1 / 2 : ℝ) * ⟪σ, S σ⟫ := by rfl

@[simp]
lemma selfEnergy_zero (S : F →ₗ[ℝ] F) : selfEnergy S 0 = 0 := by
  simp [selfEnergy]

/-- The electrostatic self-energy $U = \frac{1}{2}\langle \sigma | S | \sigma \rangle$ is
non-negative for every charge distribution $\sigma$ (`Conductor-Repulsion.tex:136`). -/
theorem selfEnergy_nonneg {S : F →ₗ[ℝ] F} (hS : IsPosDef S) (σ : F) :
    0 ≤ selfEnergy S σ :=
  mul_nonneg (by norm_num) (inner_apply_nonneg_of_isPosDef hS σ)

/-- The electrostatic self-energy achieves its minimum $0$ if and only if $\sigma = 0$
(`Conductor-Repulsion.tex:136`). -/
theorem selfEnergy_eq_zero_iff {S : F →ₗ[ℝ] F} (hS : IsPosDef S) (σ : F) :
    selfEnergy S σ = 0 ↔ σ = 0 := by
  rw [selfEnergy, mul_eq_zero, inner_apply_eq_zero_iff_of_isPosDef hS]
  constructor
  · rintro (h | h)
    · norm_num at h
    · exact h
  · intro h
    exact Or.inr h

/-- Total electrostatic potential energy $U(\sigma) = \frac{1}{2}\langle \sigma | S | \sigma \rangle
+ \langle m | \sigma \rangle$ of a surface charge distribution $\sigma$ interacting with an external
potential $m$ (`energy-conductor`). -/
noncomputable def conductorEnergy (S : F →ₗ[ℝ] F) (m σ : F) : ℝ :=
  selfEnergy S σ + ⟪m, σ⟫

lemma conductorEnergy_def (S : F →ₗ[ℝ] F) (m σ : F) :
    conductorEnergy S m σ = (1 / 2 : ℝ) * ⟪σ, S σ⟫ + ⟪m, σ⟫ := by rfl

/-- Exact quadratic expansion of the conductor energy around any charge distribution $\sigma_0$:
$U(\sigma) - U(\sigma_0) = \langle S \sigma_0 + m, \sigma - \sigma_0 \rangle +
\frac{1}{2}\langle \sigma - \sigma_0, S(\sigma - \sigma_0) \rangle$. -/
theorem conductorEnergy_sub_eq {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric) (m σ σ₀ : F) :
    conductorEnergy S m σ - conductorEnergy S m σ₀ =
      ⟪S σ₀ + m, σ - σ₀⟫ + selfEnergy S (σ - σ₀) := by
  simp only [conductorEnergy, selfEnergy]
  have h1 : ⟪σ - σ₀, S (σ - σ₀)⟫ =
      ⟪σ, S σ⟫ - ⟪σ, S σ₀⟫ - ⟪σ₀, S σ⟫ + ⟪σ₀, S σ₀⟫ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  have h2 : ⟪σ, S σ₀⟫ = ⟪S σ₀, σ⟫ := real_inner_comm (S σ₀) σ
  have h3 : ⟪σ₀, S σ⟫ = ⟪S σ₀, σ⟫ := (hSymm σ₀ σ).symm
  have h4 : ⟪S σ₀ + m, σ - σ₀⟫ =
      ⟪S σ₀, σ⟫ - ⟪σ₀, S σ₀⟫ + ⟪m, σ⟫ - ⟪m, σ₀⟫ := by
    simp only [inner_add_left, inner_sub_right, real_inner_comm (S σ₀) σ₀]
    ring
  linarith

/-- For a grounded conductor satisfying $S \sigma_0 + m = 0$ (`Conductor-Repulsion.tex:145`),
the energy difference reduces to the self-energy of $\sigma - \sigma_0$. -/
theorem conductorEnergy_sub_eq_of_grounded {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric)
    {m σ₀ : F} (h_ground : S σ₀ + m = 0) (σ : F) :
    conductorEnergy S m σ - conductorEnergy S m σ₀ = selfEnergy S (σ - σ₀) := by
  rw [conductorEnergy_sub_eq hSymm m σ σ₀, h_ground, inner_zero_left, zero_add]

/-- Grounded conductor energy minimization (`Conductor-Repulsion.tex:143-148`): if $\sigma_0$
satisfies the grounded equilibrium equation $S \sigma_0 + m = 0$, then $\sigma_0$ is the unique
global minimizer of the electrostatic potential energy $U(\sigma)$. -/
theorem grounded_minimizes_conductorEnergy {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric)
    (hS : IsPosDef S) {m σ₀ : F} (h_ground : S σ₀ + m = 0) (σ : F) :
    conductorEnergy S m σ₀ ≤ conductorEnergy S m σ ∧
      (conductorEnergy S m σ = conductorEnergy S m σ₀ ↔ σ = σ₀) := by
  have hdiff := conductorEnergy_sub_eq_of_grounded hSymm h_ground σ
  constructor
  · linarith [selfEnergy_nonneg hS (σ - σ₀)]
  · rw [← sub_eq_zero, hdiff, selfEnergy_eq_zero_iff hS, sub_eq_zero]

/-- Solving the equipotential surface equation $S \sigma + m = \kappa c$ for $\sigma$ via the
domain-restricted inverse $S^{-1}$ on `validPotentials S` yields
$\sigma = \kappa S^{-1} c - S^{-1} m$
(`const-potential-on-conductor`, `sigma-on-conductor-part-1`). -/
theorem sigma_eq_of_const_potential {S : F →ₗ[ℝ] F} (hS : IsPosDef S)
    {c m : validPotentials S} {σ : F} {κ : ℝ}
    (h_pot : S σ + (m : F) = κ • (c : F)) :
    σ = κ • potentialToCharge S hS c - potentialToCharge S hS m := by
  have hSσ : S σ = κ • (c : F) - (m : F) := eq_sub_of_add_eq h_pot
  apply injective_of_posDef hS
  rw [hSσ, map_sub, map_smul, apply_potentialToCharge, apply_potentialToCharge]

/-- Equilibrium electric potential $\kappa = \langle c | S^{-1} | m \rangle /
\langle c | S^{-1} | c \rangle$ on an isolated neutral conductor in an external potential
$m \in \mathrm{Im}(S)$ (`Conductor-Repulsion.tex:164`). -/
noncomputable def neutralConductorPotential (S : F →ₗ[ℝ] F) (hS : IsPosDef S)
    (c m : validPotentials S) : ℝ :=
  ⟪(c : F), potentialToCharge S hS m⟫ / ⟪(c : F), potentialToCharge S hS c⟫

lemma neutralConductorPotential_def (S : F →ₗ[ℝ] F) (hS : IsPosDef S)
    (c m : validPotentials S) :
    neutralConductorPotential S hS c m =
      ⟪(c : F), potentialToCharge S hS m⟫ / ⟪(c : F), potentialToCharge S hS c⟫ := by rfl

/-- Imposing charge neutrality $\langle c | \sigma \rangle = 0$ on
$\sigma = \kappa S^{-1} c - S^{-1} m$ uniquely determines the conductor potential
$\kappa = \langle c | S^{-1} | m \rangle / \langle c | S^{-1} | c \rangle$
(`Conductor-Repulsion.tex:161-165`). -/
theorem kappa_eq_neutralConductorPotential {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric)
    (hS : IsPosDef S) {c m : validPotentials S} (hc : c ≠ 0) {σ : F} {κ : ℝ}
    (hσ : σ = κ • potentialToCharge S hS c - potentialToCharge S hS m)
    (h_neutral : ⟪(c : F), σ⟫ = 0) :
    κ = neutralConductorPotential S hS c m := by
  have hc_pos : 0 < ⟪(c : F), potentialToCharge S hS c⟫ :=
    potentialToCharge_posDef hSymm hS hc
  have h1 : κ * ⟪(c : F), potentialToCharge S hS c⟫ -
      ⟪(c : F), potentialToCharge S hS m⟫ = 0 := by
    calc
      κ * ⟪(c : F), potentialToCharge S hS c⟫ - ⟪(c : F), potentialToCharge S hS m⟫
        = ⟪(c : F), κ • potentialToCharge S hS c - potentialToCharge S hS m⟫ := by
          rw [inner_sub_right, inner_smul_right]
      _ = ⟪(c : F), σ⟫ := by rw [← hσ]
      _ = 0 := h_neutral
  rw [neutralConductorPotential, eq_div_iff (ne_of_gt hc_pos)]
  linarith

/-- Explicit induced charge distribution on an isolated neutral conductor:
$\sigma = \frac{\langle c | S^{-1} | m \rangle}{\langle c | S^{-1} | c \rangle} S^{-1} c - S^{-1} m$
(`induced-dist`). -/
noncomputable def neutralInducedCharge (S : F →ₗ[ℝ] F) (hS : IsPosDef S)
    (c m : validPotentials S) : F :=
  neutralConductorPotential S hS c m • potentialToCharge S hS c - potentialToCharge S hS m

lemma neutralInducedCharge_def (S : F →ₗ[ℝ] F) (hS : IsPosDef S)
    (c m : validPotentials S) :
    neutralInducedCharge S hS c m =
      (⟪(c : F), potentialToCharge S hS m⟫ / ⟪(c : F), potentialToCharge S hS c⟫) •
        potentialToCharge S hS c - potentialToCharge S hS m := by rfl

/-- Derivation of Eq. (`induced-dist`): any charge distribution $\sigma$ satisfying the
equipotential condition $S \sigma + m = \kappa c$ and charge neutrality $\langle c | \sigma \rangle
= 0$ for physical potentials $c, m \in \mathrm{Im}(S)$ ($c \neq 0$) is given explicitly by
`neutralInducedCharge S hS c m`. -/
theorem sigma_eq_neutralInducedCharge {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric)
    (hS : IsPosDef S) {c m : validPotentials S} (hc : c ≠ 0) {σ : F} {κ : ℝ}
    (h_pot : S σ + (m : F) = κ • (c : F)) (h_neutral : ⟪(c : F), σ⟫ = 0) :
    σ = neutralInducedCharge S hS c m := by
  have hσ := sigma_eq_of_const_potential hS h_pot
  have hκ := kappa_eq_neutralConductorPotential hSymm hS hc hσ h_neutral
  rw [neutralInducedCharge, ← hκ, hσ]

/-- The induced charge distribution `neutralInducedCharge S hS c m` satisfies the equipotential
condition $S \sigma + m = \kappa c$ with $\kappa = \mathrm{neutralConductorPotential}$. -/
theorem apply_neutralInducedCharge (S : F →ₗ[ℝ] F) (hS : IsPosDef S)
    (c m : validPotentials S) :
    S (neutralInducedCharge S hS c m) + (m : F) =
      neutralConductorPotential S hS c m • (c : F) := by
  rw [neutralInducedCharge, map_sub, map_smul, apply_potentialToCharge, apply_potentialToCharge,
    sub_add_cancel]

/-- The induced charge distribution `neutralInducedCharge S hS c m` has zero total charge:
$\langle c | \sigma \rangle = 0$. -/
theorem inner_const_neutralInducedCharge {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric)
    (hS : IsPosDef S) {c : validPotentials S} (hc : c ≠ 0) (m : validPotentials S) :
    ⟪(c : F), neutralInducedCharge S hS c m⟫ = 0 := by
  have hc_ne : ⟪(c : F), potentialToCharge S hS c⟫ ≠ 0 :=
    ne_of_gt (potentialToCharge_posDef hSymm hS hc)
  rw [neutralInducedCharge, neutralConductorPotential, inner_sub_right, inner_smul_right,
    div_mul_cancel₀ _ hc_ne, sub_self]

/-- For an isolated neutral conductor whose equilibrium charge distribution $\sigma_0$ satisfies
$S \sigma_0 + m = \kappa c$ and $\langle c | \sigma_0 \rangle = 0$, $\sigma_0$ is the unique global
minimizer of the electrostatic energy $U(\sigma)$ over all neutral charge distributions
($\langle c | \sigma \rangle = 0$) (`Conductor-Repulsion.tex:131-170`). -/
theorem neutralInducedCharge_minimizes_conductorEnergy {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S) {c m σ₀ : F} {κ : ℝ}
    (h_pot : S σ₀ + m = κ • c) (h_neutral₀ : ⟪c, σ₀⟫ = 0)
    {σ : F} (h_neutral : ⟪c, σ⟫ = 0) :
    conductorEnergy S m σ₀ ≤ conductorEnergy S m σ ∧
      (conductorEnergy S m σ = conductorEnergy S m σ₀ ↔ σ = σ₀) := by
  have hdiff : conductorEnergy S m σ - conductorEnergy S m σ₀ = selfEnergy S (σ - σ₀) := by
    rw [conductorEnergy_sub_eq hSymm m σ σ₀, h_pot, inner_smul_left, inner_sub_right,
      h_neutral, h_neutral₀]
    simp
  constructor
  · linarith [selfEnergy_nonneg hS (σ - σ₀)]
  · rw [← sub_eq_zero, hdiff, selfEnergy_eq_zero_iff hS, sub_eq_zero]

/-- In particular, for physical potentials $c, m \in \mathrm{Im}(S)$ ($c \neq 0$), the explicit
induced charge `neutralInducedCharge S hS c m` uniquely minimizes electrostatic potential energy
among all charge-neutral distributions $\sigma$ with $\langle c | \sigma \rangle = 0$. -/
theorem neutralInducedCharge_is_unique_neutral_minimizer {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S) {c m : validPotentials S} (hc : c ≠ 0)
    {σ : F} (h_neutral : ⟪(c : F), σ⟫ = 0) :
    conductorEnergy S (m : F) (neutralInducedCharge S hS c m) ≤ conductorEnergy S (m : F) σ ∧
      (conductorEnergy S (m : F) σ = conductorEnergy S (m : F) (neutralInducedCharge S hS c m) ↔
        σ = neutralInducedCharge S hS c m) :=
  neutralInducedCharge_minimizes_conductorEnergy hSymm hS
    (apply_neutralInducedCharge S hS c m)
    (inner_const_neutralInducedCharge hSymm hS hc m) h_neutral

end InnerProductOperators

end Papers.arxiv_2308_11697
