module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ming Chan, "Wedge product matrices and
   orbits of principal congruence subgroups", arXiv:2306.12615,
   https://arxiv.org/abs/2306.12615, DOI: https://doi.org/10.1016/j.laa.2024.05.008. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.EllipticCurve.EisensteinCM
public import PaperLib.NumberTheory.Zsqrtd.GaussDivision

/-!
# Eisenstein Euclidean Domain, Units, Sector Transversals, and Canonical Residues

This module formalizes the arithmetic of the Eisenstein integers $\mathfrak{o} = \mathbb{Z}[\omega]$
underlying Sections 1–3 of Yao Ming Chan, *Wedge product matrices and orbits of principal congruence
subgroups* (`arXiv:2306.12615`, `main.tex`): the norm-Euclidean
domain structure, the six-element unit group $\mathfrak{o}^\times = \{\pm 1, \pm \omega,
\pm \omega^2\}$, the canonical unit-orbit sector transversal `IsSectorRep` / `sectorRep`,
sector-normalized greatest common divisors `gcdTwo` / `gcdThree`, modulo-$3\mathfrak{o}$ coordinate
reduction `modThree` with unit rigidity, and Hermite Normal Form canonical residues
`IsCanonicalResidue` / `canonicalResidue` for $\mathfrak{o} / c\mathfrak{o}$.

## Main declarations

* `Papers.arxiv_2306_12615.EisensteinInt.equivOmegaNegThree`,
  `Papers.arxiv_2306_12615.EisensteinInt.instEuclideanDomain`,
  `Papers.arxiv_2306_12615.EisensteinInt.unitFinset`,
  `Papers.arxiv_2306_12615.EisensteinInt.mem_unitFinset_iff_isUnit`,
  `Papers.arxiv_2306_12615.EisensteinInt.isUnit_iff_eq_six_units`: ring isomorphism to
  `QuadraticAlgebra.OmegaOrder 1 (-3)`, Euclidean domain structure, and classification of the six
  units of $\mathbb{Z}[\omega]$.
* `Papers.arxiv_2306_12615.EisensteinInt.IsSectorRep`,
  `Papers.arxiv_2306_12615.EisensteinInt.sectorRep`,
  `Papers.arxiv_2306_12615.EisensteinInt.existsUnique_unit_mul_sectorRep`,
  `Papers.arxiv_2306_12615.EisensteinInt.gcdTwo`,
  `Papers.arxiv_2306_12615.EisensteinInt.gcdThree`: canonical sector transversal for
  $(\mathfrak{o} \setminus \{0\}) / \mathfrak{o}^\times$ and sector-normalized GCDs.
* `Papers.arxiv_2306_12615.EisensteinInt.IsModThreeRep`,
  `Papers.arxiv_2306_12615.EisensteinInt.modThree`,
  `Papers.arxiv_2306_12615.EisensteinInt.eq_one_of_isUnit_of_three_dvd_sub_one`: modulo-$3$
  coordinate reduction $(-)_3$ and unit rigidity modulo $3\mathfrak{o}$.
* `Papers.arxiv_2306_12615.EisensteinInt.IsCanonicalResidue`,
  `Papers.arxiv_2306_12615.EisensteinInt.canonicalResidue`,
  `Papers.arxiv_2306_12615.EisensteinInt.existsUnique_isCanonicalResidue`: Hermite Normal Form
  transversal for $\mathfrak{o} / c\mathfrak{o}$.

## Source correspondence

* Section 1 (Example 1.1, lines 168–254): Euclidean domain structure, six units, and canonical
  sector representatives -> `EisensteinInt.instEuclideanDomain`, `EisensteinInt.unitFinset`,
  `EisensteinInt.isUnit_iff_eq_six_units`, `EisensteinInt.IsSectorRep`, `EisensteinInt.sectorRep`,
  `EisensteinInt.existsUnique_unit_mul_sectorRep`, `EisensteinInt.IsCanonicalResidue`,
  `EisensteinInt.canonicalResidue`.
* Subsection 2.2 (Eq. (2.16), lines 808–816): `EisensteinInt.IsModThreeRep`,
  `EisensteinInt.modThree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_12615

namespace EisensteinInt
open _root_.EisensteinInt

/-! ### Euclidean domain, units, and canonical sector transversal -/
/-- Ring isomorphism $\mathbb{Z}[\omega] \simeq \mathbb{Z}[\omega_{-3}]$ via $b \mapsto -b$. -/
@[expose, nolint defsWithUnderscore]
def equivOmegaNegThree : EisensteinInt ≃+* PaperLib.QuadraticAlgebra.OmegaOrder 1 (-3) where
  toFun z := ⟨z.re, -z.im⟩
  invFun w := ⟨w.re, -w.im⟩
  left_inv z := by ext <;> simp
  right_inv w := by ext <;> simp
  map_mul' z w := QuadraticAlgebra.ext (by simp [QuadraticAlgebra.re_mul])
    (by simp [QuadraticAlgebra.im_mul]; ring)
  map_add' z w := QuadraticAlgebra.ext rfl (by simp; ring)
/-- Definitional formula for `EisensteinInt.equivOmegaNegThree`. -/
theorem equivOmegaNegThree_def (z : EisensteinInt) : equivOmegaNegThree z = ⟨z.re, -z.im⟩ := rfl
/-- Coordinate evaluation of `EisensteinInt.equivOmegaNegThree`. -/
@[simp, grind =] theorem equivOmegaNegThree_apply (a b : ℤ) :
    equivOmegaNegThree ⟨a, b⟩ = ⟨a, -b⟩ := rfl
/-- Coordinate evaluation of `EisensteinInt.equivOmegaNegThree.symm`. -/
@[simp, grind =] theorem equivOmegaNegThree_symm_apply (a b : ℤ) :
    equivOmegaNegThree.symm ⟨a, b⟩ = ⟨a, -b⟩ := rfl
/-- Euclidean domain structure on $\mathbb{Z}[\omega]$, transported from `OmegaOrder 1 (-3)`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def instEuclideanDomain : EuclideanDomain EisensteinInt :=
  let _ : EuclideanDomain (PaperLib.QuadraticAlgebra.OmegaOrder 1 (-3)) :=
    QuadraticAlgebra.OmegaOrder.euclideanDomainOfGeNegEleven (d := -3)
      (by decide) (by decide) (by decide)
  equivOmegaNegThree.euclideanDomain

scoped[Papers.arxiv_2306_12615] attribute [instance] EisensteinInt.instEuclideanDomain
/-- An Eisenstein integer $z \in \mathbb{Z}[\omega]$ is a unit iff its algebraic norm equals $1$. -/
theorem isUnit_iff_eisensteinNorm_eq_one (z : EisensteinInt) :
    IsUnit z ↔ z.eisensteinNorm = 1 := by
  rw [eisensteinNorm_eq_norm]
  exact PaperLib.QuadraticAlgebra.isUnit_iff_norm_eq_one_of_discr_nonpos (a := -1) (b := -1)
    (by rw [QuadraticAlgebra.discr_def]; norm_num) z
/-- The finset $\{\pm 1, \pm \omega, \pm \omega^2\}$ of all six units in $\mathbb{Z}[\omega]$. -/
@[expose, nolint defsWithUnderscore] def unitFinset : Finset EisensteinInt :=
  {1, -1, QuadraticAlgebra.omega, -QuadraticAlgebra.omega,
    QuadraticAlgebra.omega ^ 2, -(QuadraticAlgebra.omega ^ 2)}
/-- Definitional formula for `EisensteinInt.unitFinset`. -/
theorem unitFinset_def :
    unitFinset = {1, -1, QuadraticAlgebra.omega, -QuadraticAlgebra.omega,
      QuadraticAlgebra.omega ^ 2, -(QuadraticAlgebra.omega ^ 2)} := rfl
/-- There are exactly $6$ units in $\mathbb{Z}[\omega]$. -/
theorem card_unitFinset : unitFinset.card = 6 := by decide
/-- Membership in `EisensteinInt.unitFinset` characterizes `IsUnit` in $\mathbb{Z}[\omega]$. -/
theorem mem_unitFinset_iff_isUnit (z : EisensteinInt) : z ∈ unitFinset ↔ IsUnit z := by
  rw [isUnit_iff_eisensteinNorm_eq_one, unitFinset_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun hn ↦ ?_⟩
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [eisensteinNorm_def, sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · have h4 : (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 = 4 := by
      rw [← four_mul_eisensteinNorm, hn, mul_one]
    have him_sq : z.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * z.re - z.im)]
    have him_cases : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by
      have : -1 ≤ z.im ∧ z.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases him_cases with him | him | him
    · rcases sq_eq_one_iff.mp (by rw [him] at h4; linarith : (2 * z.re + 1) ^ 2 = 1) with h | h
      · right; right; right; left; exact QuadraticAlgebra.ext (by simp; omega) (by simp [him])
      · right; right; right; right; left
        exact QuadraticAlgebra.ext (by simp [sq]; omega) (by simp [him, sq])
    · rcases sq_eq_one_iff.mp (by rw [him] at h4; nlinarith : z.re ^ 2 = 1) with hre | hre
      · left; ext <;> simp [hre, him, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      · right; left; ext <;> simp [hre, him, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    · rcases sq_eq_one_iff.mp (by rw [him] at h4; linarith : (2 * z.re - 1) ^ 2 = 1) with h | h
      · right; right; right; right; right
        exact QuadraticAlgebra.ext (by simp [sq]; omega) (by simp [him, sq])
      · right; right; left; exact QuadraticAlgebra.ext (by simp; omega) (by simp [him])
/-- Explicit six-case characterization of units in $\mathbb{Z}[\omega]$. -/
theorem isUnit_iff_eq_six_units (z : EisensteinInt) :
    IsUnit z ↔ z = 1 ∨ z = -1 ∨ z = QuadraticAlgebra.omega ∨ z = -QuadraticAlgebra.omega ∨
      z = QuadraticAlgebra.omega ^ 2 ∨ z = -(QuadraticAlgebra.omega ^ 2) := by
  rw [← mem_unitFinset_iff_isUnit, unitFinset_def]; simp
/-- Canonical sector predicate `0 ≤ z.im ∧ z.im < z.re` representing $0 \le \arg(z) < \pi / 3$. -/
@[nolint defsWithUnderscore] def IsSectorRep (z : EisensteinInt) : Prop := 0 ≤ z.im ∧ z.im < z.re
/-- Definitional equation for `EisensteinInt.IsSectorRep`. -/
theorem isSectorRep_def (z : EisensteinInt) : IsSectorRep z = (0 ≤ z.im ∧ z.im < z.re) := by rfl
/-- Coordinate characterization of `EisensteinInt.IsSectorRep`. -/
@[grind =] theorem isSectorRep_iff (z : EisensteinInt) :
    IsSectorRep z ↔ 0 ≤ z.im ∧ z.im < z.re := by rfl
/-- Every element in the canonical sector is nonzero. -/
theorem IsSectorRep.ne_zero {z : EisensteinInt} (hz : IsSectorRep z) : z ≠ 0 := by
  rintro rfl; simp [isSectorRep_iff] at hz
/-- $1 \in \mathbb{Z}[\omega]$ lies in the canonical sector. -/
theorem isSectorRep_one : IsSectorRep 1 := by
  simp [isSectorRep_iff, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
/-- $0 \in \mathbb{Z}[\omega]$ does not lie in the canonical sector. -/
theorem not_isSectorRep_zero : ¬ IsSectorRep 0 := by simp [isSectorRep_iff]
/-- The boundary unit $-\omega^2 = 1 + \omega$ ($\arg(-\omega^2) = \pi / 3$) is excluded. -/
theorem not_isSectorRep_neg_omega_sq : ¬ IsSectorRep (-(QuadraticAlgebra.omega ^ 2)) := by
  simp [isSectorRep_iff, sq]
/-- Every positive natural number cast into $\mathbb{Z}[\omega]$ lies in the canonical sector. -/
theorem isSectorRep_natCast {n : ℕ} (hn : 0 < n) : IsSectorRep (n : EisensteinInt) := by
  simp [isSectorRep_iff, hn]
/-- Every positive integer cast into $\mathbb{Z}[\omega]$ lies in the canonical sector. -/
theorem isSectorRep_intCast {n : ℤ} (hn : 0 < n) : IsSectorRep (n : EisensteinInt) := by
  simp [isSectorRep_iff, hn]
/-- The unique unit rotating $z \ne 0$ into `IsSectorRep` (defaulting to $1$ at $z = 0$). -/
@[nolint defsWithUnderscore] def sectorUnit (z : EisensteinInt) : EisensteinInt :=
  if z = 0 then 1 else if 0 ≤ z.im ∧ z.im < z.re then 1
  else if z.im < 0 ∧ 0 ≤ z.re then -(QuadraticAlgebra.omega ^ 2)
  else if z.im ≤ z.re ∧ z.re < 0 then QuadraticAlgebra.omega
  else if z.re < z.im ∧ z.im ≤ 0 then -1
  else if z.re ≤ 0 ∧ 0 < z.im then QuadraticAlgebra.omega ^ 2 else -QuadraticAlgebra.omega
/-- Definitional formula for `EisensteinInt.sectorUnit`. -/
theorem sectorUnit_def (z : EisensteinInt) :
    sectorUnit z = if z = 0 then 1 else if 0 ≤ z.im ∧ z.im < z.re then 1
      else if z.im < 0 ∧ 0 ≤ z.re then -(QuadraticAlgebra.omega ^ 2)
      else if z.im ≤ z.re ∧ z.re < 0 then QuadraticAlgebra.omega
      else if z.re < z.im ∧ z.im ≤ 0 then -1
      else if z.re ≤ 0 ∧ 0 < z.im then QuadraticAlgebra.omega ^ 2
      else -QuadraticAlgebra.omega := by rfl
/-- Canonical sector representative `sectorUnit z * z` of the unit orbit of $z$. -/
@[nolint defsWithUnderscore] def sectorRep (z : EisensteinInt) : EisensteinInt := sectorUnit z * z
/-- Definitional formula for `EisensteinInt.sectorRep`. -/
theorem sectorRep_def (z : EisensteinInt) : sectorRep z = sectorUnit z * z := by rfl
/-- `sectorRep` maps $0$ to $0$. -/
@[simp] theorem sectorRep_zero : sectorRep 0 = 0 := by rw [sectorRep_def, mul_zero]
/-- `EisensteinInt.sectorUnit z` is a unit for every $z \in \mathbb{Z}[\omega]$. -/
theorem isUnit_sectorUnit (z : EisensteinInt) : IsUnit (sectorUnit z) := by
  rw [sectorUnit_def]; split_ifs <;> rw [isUnit_iff_eq_six_units] <;> simp
/-- Multiplying $z$ on the left by `sectorUnit z` produces `sectorRep z`. -/
theorem sectorUnit_mul_eq_sectorRep (z : EisensteinInt) : sectorUnit z * z = sectorRep z := by rfl
/-- For every nonzero $z \in \mathbb{Z}[\omega]$, `sectorRep z` lies in the canonical sector. -/
theorem isSectorRep_sectorRep {z : EisensteinInt} (hz : z ≠ 0) : IsSectorRep (sectorRep z) := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by by_contra! h; exact hz (QuadraticAlgebra.ext h.1 h.2)
  rw [sectorRep_def, sectorUnit_def]; simp only [hz, ↓reduceIte]
  rw [isSectorRep_iff]
  split_ifs with h1 h2 h3 h4 h5
  · simpa using h1
  · simp [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; omega
  · simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; omega
  · simp; omega
  · simp [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; omega
  · simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; omega
/-- Every $z \in \mathbb{Z}[\omega]$ is associated to `sectorRep z`. -/
theorem associated_sectorRep (z : EisensteinInt) : Associated z (sectorRep z) :=
  ⟨(isUnit_sectorUnit z).unit, by rw [IsUnit.unit_spec, mul_comm, sectorRep_def]⟩
/-- Any element already satisfying `IsSectorRep` is fixed by `sectorRep`. -/
theorem sectorRep_eq_self_of_isSectorRep {z : EisensteinInt} (hz : IsSectorRep z) :
    sectorRep z = z := by
  have hz0 := hz.ne_zero; rw [isSectorRep_iff] at hz; simp [sectorRep_def, sectorUnit_def, hz0, hz]
/-- Associate elements in the canonical sector are equal. -/
theorem eq_of_isSectorRep_of_associated {x y : EisensteinInt}
    (hx : IsSectorRep x) (hy : IsSectorRep y) (h : Associated x y) : x = y := by
  rcases h with ⟨u, rfl⟩; rw [isSectorRep_iff] at hx hy
  rcases (isUnit_iff_eq_six_units (u : EisensteinInt)).mp u.isUnit with
      hu | hu | hu | hu | hu | hu
  · rw [hu, mul_one]
  · exfalso; rw [hu] at hy; simp at hy; omega
  · exfalso; rw [hu] at hy; simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at hy; omega
  · exfalso; rw [hu] at hy; simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at hy; omega
  · exfalso; rw [hu] at hy; simp [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at hy; omega
  · exfalso; rw [hu] at hy; simp [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at hy; omega
/-- $1$ is the unique unit in the canonical sector. -/
theorem isUnit_and_isSectorRep_iff_eq_one {z : EisensteinInt} :
    IsUnit z ∧ IsSectorRep z ↔ z = 1 :=
  ⟨fun ⟨hu, hz⟩ ↦ eq_of_isSectorRep_of_associated hz isSectorRep_one
    (associated_one_iff_isUnit.mpr hu), fun h ↦ h ▸ ⟨isUnit_one, isSectorRep_one⟩⟩
/-- Every nonzero $z \in \mathbb{Z}[\omega]$ has a unique associate in the canonical sector. -/
theorem existsUnique_sectorRep_associate {z : EisensteinInt} (hz : z ≠ 0) :
    ∃! r : EisensteinInt, IsSectorRep r ∧ Associated z r :=
  ⟨sectorRep z, ⟨isSectorRep_sectorRep hz, associated_sectorRep z⟩, fun _ ⟨hr, hzr⟩ ↦
    eq_of_isSectorRep_of_associated hr (isSectorRep_sectorRep hz)
      (hzr.symm.trans (associated_sectorRep z))⟩
/-- Every nonzero $z \in \mathbb{Z}[\omega]$ factors uniquely as $z = u \cdot r$ with
$u \in \mathbb{Z}[\omega]^\times$ and `IsSectorRep r`. -/
theorem existsUnique_unit_mul_sectorRep {z : EisensteinInt} (hz : z ≠ 0) :
    ∃! ur : EisensteinInt × EisensteinInt,
      IsUnit ur.1 ∧ IsSectorRep ur.2 ∧ z = ur.1 * ur.2 := by
  let u : EisensteinIntˣ := (isUnit_sectorUnit z).unit
  have hmul₀ : z = (↑u⁻¹ : EisensteinInt) * sectorRep z := by
    rw [sectorRep_def, ← IsUnit.unit_spec (isUnit_sectorUnit z), ← mul_assoc, Units.inv_mul,
      one_mul]
  refine ⟨((↑u⁻¹ : EisensteinInt), sectorRep z),
    ⟨Units.isUnit u⁻¹, isSectorRep_sectorRep hz, hmul₀⟩, ?_⟩
  rintro ⟨u₁, r₁⟩ ⟨⟨v, rfl⟩, hr₁, hmul⟩
  have hassoc : Associated z r₁ :=
    ⟨v⁻¹, by rw [hmul, mul_comm (v : EisensteinInt) r₁, mul_assoc, Units.mul_inv, mul_one]⟩
  have hr_eq : r₁ = sectorRep z :=
    eq_of_isSectorRep_of_associated hr₁ (isSectorRep_sectorRep hz)
      (hassoc.symm.trans (associated_sectorRep z))
  subst hr_eq
  exact Prod.ext (mul_right_cancel₀ (isSectorRep_sectorRep hz).ne_zero (hmul.symm.trans hmul₀)) rfl

/-! ### Canonical sector-normalized GCDs (`gcdTwo`, `gcdThree`) -/
/-- Canonical sector-normalized GCD of two Eisenstein integers (`0` at `(0, 0)`). -/
@[nolint defsWithUnderscore]
def gcdTwo (a b : EisensteinInt) : EisensteinInt := sectorRep (EuclideanDomain.gcd a b)
/-- Definitional formula for `EisensteinInt.gcdTwo`. -/
theorem gcdTwo_def (a b : EisensteinInt) : gcdTwo a b = sectorRep (EuclideanDomain.gcd a b) :=
  by rfl
/-- `gcdTwo 0 0 = 0`. -/
@[simp] theorem gcdTwo_zero_zero : gcdTwo 0 0 = 0 := by
  rw [gcdTwo_def, EuclideanDomain.gcd_zero_left, sectorRep_zero]
private theorem associated_gcd_gcdTwo (a b : EisensteinInt) :
    Associated (EuclideanDomain.gcd a b) (gcdTwo a b) := associated_sectorRep _
/-- `gcdTwo a b = 0` iff both `a = 0` and `b = 0`. -/
theorem gcdTwo_eq_zero_iff {a b : EisensteinInt} : gcdTwo a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [gcdTwo_def]
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, EuclideanDomain.gcd_zero_left, sectorRep_zero]⟩
  by_contra hne
  exact (isSectorRep_sectorRep
    ((ne_eq _ _).mpr (mt EuclideanDomain.gcd_eq_zero_iff.mp hne))).ne_zero h
/-- Whenever `a ≠ 0 ∨ b ≠ 0`, `gcdTwo a b` lies in the canonical sector. -/
theorem isSectorRep_gcdTwo {a b : EisensteinInt} (h : a ≠ 0 ∨ b ≠ 0) :
    IsSectorRep (gcdTwo a b) :=
  isSectorRep_sectorRep (by rw [ne_eq, EuclideanDomain.gcd_eq_zero_iff]; tauto)
/-- `gcdTwo a b` divides `a`. -/
theorem gcdTwo_dvd_left (a b : EisensteinInt) : gcdTwo a b ∣ a :=
  (associated_gcd_gcdTwo a b).symm.dvd.trans (EuclideanDomain.gcd_dvd_left a b)
/-- `gcdTwo a b` divides `b`. -/
theorem gcdTwo_dvd_right (a b : EisensteinInt) : gcdTwo a b ∣ b :=
  (associated_gcd_gcdTwo a b).symm.dvd.trans (EuclideanDomain.gcd_dvd_right a b)
/-- Any common divisor of `a` and `b` divides `gcdTwo a b`. -/
theorem dvd_gcdTwo {d a b : EisensteinInt} (ha : d ∣ a) (hb : d ∣ b) : d ∣ gcdTwo a b :=
  (EuclideanDomain.dvd_gcd ha hb).trans (associated_gcd_gcdTwo a b).dvd
/-- Bézout identity for `EisensteinInt.gcdTwo`. -/
theorem exists_bezout_gcdTwo (a b : EisensteinInt) :
    ∃ u v : EisensteinInt, u * a + v * b = gcdTwo a b :=
  ⟨sectorUnit (EuclideanDomain.gcd a b) * EuclideanDomain.gcdA a b,
    sectorUnit (EuclideanDomain.gcd a b) * EuclideanDomain.gcdB a b, by
    rw [gcdTwo_def, sectorRep_def, EuclideanDomain.gcd_eq_gcd_ab a b]; ring⟩
/-- The principal ideal generated by `gcdTwo a b` equals `Ideal.span {a, b}`. -/
theorem span_singleton_gcdTwo (a b : EisensteinInt) :
    Ideal.span {gcdTwo a b} = Ideal.span {a, b} := by
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]; exact exists_bezout_gcdTwo a b
  · rw [Ideal.span_le]; rintro t (ht | ht) <;> rw [ht]
    · exact Ideal.mem_span_singleton.mpr (gcdTwo_dvd_left a b)
    · exact Ideal.mem_span_singleton.mpr (gcdTwo_dvd_right a b)
/-- Commutativity of `EisensteinInt.gcdTwo`. -/
theorem gcdTwo_comm (a b : EisensteinInt) : gcdTwo a b = gcdTwo b a := by
  by_cases hab : a = 0 ∧ b = 0
  · rw [hab.1, hab.2]
  · have h1 : a ≠ 0 ∨ b ≠ 0 := by tauto
    exact eq_of_isSectorRep_of_associated (isSectorRep_gcdTwo h1) (isSectorRep_gcdTwo h1.symm)
      (associated_of_dvd_dvd (dvd_gcdTwo (gcdTwo_dvd_right a b) (gcdTwo_dvd_left a b))
        (dvd_gcdTwo (gcdTwo_dvd_right b a) (gcdTwo_dvd_left b a)))
/-- `gcdTwo a b = 1` iff `a` and `b` are coprime in $\mathbb{Z}[\omega]$. -/
theorem gcdTwo_eq_one_iff (a b : EisensteinInt) : gcdTwo a b = 1 ↔ IsCoprime a b := by
  refine ⟨fun h ↦ let ⟨u, v, huv⟩ := exists_bezout_gcdTwo a b; ⟨u, v, h ▸ huv⟩,
    fun ⟨u, v, huv⟩ ↦ ?_⟩
  have hdvd : gcdTwo a b ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right (gcdTwo_dvd_left a b) u)
    (dvd_mul_of_dvd_right (gcdTwo_dvd_right a b) v)
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h0; rw [h0.1, h0.2, mul_zero, mul_zero, add_zero] at huv; exact zero_ne_one huv
  exact isUnit_and_isSectorRep_iff_eq_one.mp ⟨isUnit_of_dvd_one hdvd, isSectorRep_gcdTwo hab⟩
/-- Canonical sector-normalized GCD of three Eisenstein integers. -/
@[nolint defsWithUnderscore]
def gcdThree (a b c : EisensteinInt) : EisensteinInt := gcdTwo (gcdTwo a b) c
/-- Definitional formula for `EisensteinInt.gcdThree`. -/
theorem gcdThree_def (a b c : EisensteinInt) : gcdThree a b c = gcdTwo (gcdTwo a b) c := by rfl
/-- `gcdThree a b c` divides `a`. -/
theorem gcdThree_dvd_first (a b c : EisensteinInt) : gcdThree a b c ∣ a :=
  (gcdTwo_dvd_left (gcdTwo a b) c).trans (gcdTwo_dvd_left a b)
/-- `gcdThree a b c` divides `b`. -/
theorem gcdThree_dvd_second (a b c : EisensteinInt) : gcdThree a b c ∣ b :=
  (gcdTwo_dvd_left (gcdTwo a b) c).trans (gcdTwo_dvd_right a b)
/-- `gcdThree a b c` divides `c`. -/
theorem gcdThree_dvd_third (a b c : EisensteinInt) : gcdThree a b c ∣ c :=
  gcdTwo_dvd_right (gcdTwo a b) c
/-- Any common divisor of `a`, `b`, and `c` divides `gcdThree a b c`. -/
theorem dvd_gcdThree {d a b c : EisensteinInt}
    (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c) : d ∣ gcdThree a b c :=
  dvd_gcdTwo (dvd_gcdTwo ha hb) hc
/-- Three-element Bézout identity for `EisensteinInt.gcdThree`. -/
theorem exists_bezout_gcdThree (a b c : EisensteinInt) :
    ∃ x y z : EisensteinInt, x * a + y * b + z * c = gcdThree a b c := by
  obtain ⟨u, v, huv⟩ := exists_bezout_gcdTwo (gcdTwo a b) c
  obtain ⟨p, q, hpq⟩ := exists_bezout_gcdTwo a b
  exact ⟨u * p, u * q, v, by rw [gcdThree_def, ← huv, ← hpq]; ring⟩
private theorem linear_mem_span_triple {a b c x y z : EisensteinInt} :
    x * a + y * b + z * c ∈ Ideal.span ({a, b, c} : Set EisensteinInt) :=
  Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ x (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ y (Ideal.subset_span (by simp))))
    (Ideal.mul_mem_left _ z (Ideal.subset_span (by simp)))
/-- The principal ideal generated by `gcdThree a b c` equals `Ideal.span {a, b, c}`. -/
theorem span_singleton_gcdThree (a b c : EisensteinInt) :
    Ideal.span {gcdThree a b c} = Ideal.span {a, b, c} := by
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨x, y, z, hxyz⟩ := exists_bezout_gcdThree a b c
    exact hxyz ▸ linear_mem_span_triple
  · rw [Ideal.span_le]; rintro t (ht | ht | ht) <;> rw [ht]
    · exact Ideal.mem_span_singleton.mpr (gcdThree_dvd_first a b c)
    · exact Ideal.mem_span_singleton.mpr (gcdThree_dvd_second a b c)
    · exact Ideal.mem_span_singleton.mpr (gcdThree_dvd_third a b c)
/-- `gcdThree a b c = 1` iff `a`, `b`, and `c` generate the unit ideal `⊤`. -/
theorem gcdThree_eq_one_iff (a b c : EisensteinInt) :
    gcdThree a b c = 1 ↔ Ideal.span ({a, b, c} : Set EisensteinInt) = ⊤ := by
  rw [← span_singleton_gcdThree]
  refine ⟨fun h ↦ by rw [h, Ideal.span_singleton_one], fun htop ↦ ?_⟩
  have hu : IsUnit (gcdThree a b c) := Ideal.span_singleton_eq_top.mp htop
  have hne : gcdTwo a b ≠ 0 ∨ c ≠ 0 := by
    by_contra! h0; exact hu.ne_zero (gcdTwo_eq_zero_iff.mpr h0)
  exact isUnit_and_isSectorRep_iff_eq_one.mp ⟨hu, isSectorRep_gcdTwo hne⟩
/-- When `gcdThree a b c = 1`, there exist $x, y, z \in \mathbb{Z}[\omega]$ with
$x a + y b + z c = 1$. -/
theorem exists_bezout_of_gcdThree_eq_one {a b c : EisensteinInt} (h : gcdThree a b c = 1) :
    ∃ x y z : EisensteinInt, x * a + y * b + z * c = 1 :=
  let ⟨x, y, z, hxyz⟩ := exists_bezout_gcdThree a b c; ⟨x, y, z, hxyz.trans h⟩
/-- Any Bézout relation $x a + y b + z c = 1$ implies `gcdThree a b c = 1`. -/
theorem gcdThree_eq_one_of_bezout {a b c x y z : EisensteinInt}
    (h : x * a + y * b + z * c = 1) : gcdThree a b c = 1 :=
  (gcdThree_eq_one_iff a b c).mpr (Ideal.eq_top_iff_one _ |>.mpr (h ▸ linear_mem_span_triple))

/-! ### Mod-3 residue map $(-)_3$ and Hermite Normal Form canonical residues -/
/-- Canonical mod-$3$ coordinate representative $\{0, 1, 2\} + \{0, 1, 2\}\omega$. -/
@[nolint defsWithUnderscore]
def IsModThreeRep (z : EisensteinInt) : Prop := 0 ≤ z.re ∧ z.re < 3 ∧ 0 ≤ z.im ∧ z.im < 3
/-- Definitional equation for `EisensteinInt.IsModThreeRep`. -/
theorem isModThreeRep_def (z : EisensteinInt) :
    IsModThreeRep z = (0 ≤ z.re ∧ z.re < 3 ∧ 0 ≤ z.im ∧ z.im < 3) := by rfl
/-- Coordinate characterization of `EisensteinInt.IsModThreeRep`. -/
@[grind =] theorem isModThreeRep_iff (z : EisensteinInt) :
    IsModThreeRep z ↔ 0 ≤ z.re ∧ z.re < 3 ∧ 0 ≤ z.im ∧ z.im < 3 := by rfl
/-- The canonical mod-$3$ reduction map $(a + b\omega)_3 = (a \bmod 3) + (b \bmod 3)\omega$. -/
@[expose,
  nolint defsWithUnderscore]
def modThree (z : EisensteinInt) : EisensteinInt := ⟨z.re % 3, z.im % 3⟩
/-- Definitional formula for `EisensteinInt.modThree`. -/
theorem modThree_def (z : EisensteinInt) : modThree z = ⟨z.re % 3, z.im % 3⟩ := rfl
/-- `modThree 0 = 0`. -/
@[simp] theorem modThree_zero : modThree 0 = 0 := by ext <;> simp [modThree_def]
/-- `modThree 1 = 1`. -/
@[simp] theorem modThree_one : modThree 1 = 1 := by
  ext <;> simp [modThree_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
/-- $0$ is a canonical mod-$3$ representative. -/
theorem isModThreeRep_zero : IsModThreeRep 0 := by simp [isModThreeRep_iff]
/-- $1$ is a canonical mod-$3$ representative. -/
theorem isModThreeRep_one : IsModThreeRep 1 := by
  simp [isModThreeRep_iff, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
/-- For every $z \in \mathbb{Z}[\omega]$, `modThree z` satisfies `IsModThreeRep`. -/
theorem isModThreeRep_modThree (z : EisensteinInt) : IsModThreeRep (modThree z) := by
  rw [isModThreeRep_iff]
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
    Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
/-- Divisibility by $3 \in \mathbb{Z}[\omega]$ holds iff $3$ divides both integer coordinates. -/
theorem three_dvd_iff (z : EisensteinInt) : (3 : EisensteinInt) ∣ z ↔ 3 ∣ z.re ∧ 3 ∣ z.im := by
  have hre3 : (3 : EisensteinInt).re = 3 := rfl
  have him3 : (3 : EisensteinInt).im = 0 := rfl
  refine ⟨?_, fun ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ ↦ ⟨⟨q₁, q₂⟩, ?_⟩⟩
  · rintro ⟨q, rfl⟩
    exact ⟨⟨q.re, by simp [QuadraticAlgebra.re_mul, hre3, him3]⟩,
      ⟨q.im, by simp [QuadraticAlgebra.im_mul, hre3, him3]⟩⟩
  · exact QuadraticAlgebra.ext (by simp [hq₁, QuadraticAlgebra.re_mul, hre3, him3])
      (by simp [hq₂, QuadraticAlgebra.im_mul, hre3, him3])
/-- Every $z \in \mathbb{Z}[\omega]$ is congruent to `modThree z` modulo $3\mathfrak{o}$. -/
theorem three_dvd_sub_modThree (z : EisensteinInt) : (3 : EisensteinInt) ∣ z - modThree z := by
  rw [three_dvd_iff, modThree_def]
  exact ⟨⟨z.re / 3, by simp; omega⟩, ⟨z.im / 3, by simp; omega⟩⟩
/-- `modThree z = z` when `IsModThreeRep z`. -/
theorem modThree_eq_self_of_isModThreeRep {z : EisensteinInt} (hz : IsModThreeRep z) :
    modThree z = z := by rw [isModThreeRep_iff] at hz; ext <;> simp [modThree_def] <;> omega
/-- `modThree z = z` iff `z` lies in `{0, 1, 2} + {0, 1, 2}ω`. -/
theorem modThree_eq_self_iff {z : EisensteinInt} : modThree z = z ↔ IsModThreeRep z :=
  ⟨fun h ↦ h ▸ isModThreeRep_modThree z, modThree_eq_self_of_isModThreeRep⟩
/-- Congruence modulo $3\mathfrak{o}$ is equivalent to equality of `modThree` representatives. -/
theorem modThree_eq_modThree_iff {x y : EisensteinInt} :
    modThree x = modThree y ↔ (3 : EisensteinInt) ∣ x - y := by
  rw [three_dvd_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hre, him⟩ ↦ ?_⟩
  · have hre := congrArg QuadraticAlgebra.re h; have him := congrArg QuadraticAlgebra.im h
    simp only [modThree_def] at hre him; exact ⟨by simp; omega, by simp; omega⟩
  · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub] at hre him
    ext <;> simp only [modThree_def] <;> omega
/-- `modThree z = 0` iff $3 \mid z$ in $\mathbb{Z}[\omega]$. -/
theorem modThree_eq_zero_iff {z : EisensteinInt} : modThree z = 0 ↔ (3 : EisensteinInt) ∣ z := by
  simpa using (modThree_eq_modThree_iff (x := z) (y := 0))
/-- `modThree z = 1` iff $3 \mid z - 1$ in $\mathbb{Z}[\omega]$. -/
theorem modThree_eq_one_iff {z : EisensteinInt} :
    modThree z = 1 ↔ (3 : EisensteinInt) ∣ z - 1 := by
  simpa using (modThree_eq_modThree_iff (x := z) (y := 1))
/-- Every coset of $3\mathfrak{o}$ in $\mathfrak{o}$ has a unique `IsModThreeRep` representative. -/
theorem existsUnique_modThreeRep (z : EisensteinInt) :
    ∃! r : EisensteinInt, IsModThreeRep r ∧ (3 : EisensteinInt) ∣ z - r :=
  ⟨modThree z, ⟨isModThreeRep_modThree z, three_dvd_sub_modThree z⟩, fun _ ⟨hr, hdvd⟩ ↦ by
    rw [← modThree_eq_self_of_isModThreeRep hr, eq_comm, modThree_eq_modThree_iff]; exact hdvd⟩
/-- **Unit rigidity mod $3\mathfrak{o}$.** Any unit $u \equiv 1 \pmod{3\mathfrak{o}}$ equals $1$. -/
theorem eq_one_of_isUnit_of_three_dvd_sub_one {u : EisensteinInt}
    (hu : IsUnit u) (h3 : (3 : EisensteinInt) ∣ u - 1) : u = 1 := by
  rw [three_dvd_iff] at h3
  rcases (isUnit_iff_eq_six_units u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; simp [sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at h3)
/-- Vertical HNF lattice step $\gcd(\mathrm{re}(c), \mathrm{im}(c))$ of $c\mathfrak{o}$. -/
@[expose, nolint defsWithUnderscore] def hnfImStep (c : EisensteinInt) : ℤ := ↑(Int.gcd c.re c.im)
/-- Definitional formula for `EisensteinInt.hnfImStep`. -/
theorem hnfImStep_def (c : EisensteinInt) : hnfImStep c = ↑(Int.gcd c.re c.im) := rfl
/-- Horizontal HNF lattice step $N_{\mathbb{Z}[\omega]}(c) / \mathrm{hnfImStep}(c)$. -/
@[expose,
  nolint defsWithUnderscore] def hnfReStep (c : EisensteinInt) : ℤ := c.eisensteinNorm / hnfImStep c
/-- Definitional formula for `EisensteinInt.hnfReStep`. -/
theorem hnfReStep_def (c : EisensteinInt) : hnfReStep c = c.eisensteinNorm / hnfImStep c := rfl
/-- Canonical Hermite Normal Form residue box for $\mathfrak{o} / c\mathfrak{o}$ ($c \ne 0$). -/
@[nolint defsWithUnderscore] def IsCanonicalResidue (c w : EisensteinInt) : Prop :=
  c ≠ 0 ∧ 0 ≤ w.im ∧ w.im < hnfImStep c ∧ 0 ≤ w.re ∧ w.re < hnfReStep c
/-- Definitional equation for `EisensteinInt.IsCanonicalResidue`. -/
theorem isCanonicalResidue_def (c w : EisensteinInt) : IsCanonicalResidue c w =
    (c ≠ 0 ∧ 0 ≤ w.im ∧ w.im < hnfImStep c ∧ 0 ≤ w.re ∧ w.re < hnfReStep c) := by rfl
/-- Coordinate characterization of `EisensteinInt.IsCanonicalResidue`. -/
@[grind =] theorem isCanonicalResidue_iff (c w : EisensteinInt) : IsCanonicalResidue c w ↔
    c ≠ 0 ∧ 0 ≤ w.im ∧ w.im < hnfImStep c ∧ 0 ≤ w.re ∧ w.re < hnfReStep c := by rfl
/-- For $c \ne 0$, `hnfImStep c` is strictly positive. -/
theorem hnfImStep_pos {c : EisensteinInt} (hc : c ≠ 0) : 0 < hnfImStep c := by
  rw [hnfImStep_def]
  have hne : Int.gcd c.re c.im ≠ 0 := by
    rw [ne_eq, Int.gcd_eq_zero_iff]; exact fun ⟨h1, h2⟩ ↦ hc (QuadraticAlgebra.ext h1 h2)
  omega
/-- `hnfImStep c` divides the Eisenstein norm of `c`. -/
theorem hnfImStep_dvd_eisensteinNorm (c : EisensteinInt) : hnfImStep c ∣ c.eisensteinNorm := by
  have hre : hnfImStep c ∣ c.re := Int.gcd_dvd_left c.re c.im
  have him : hnfImStep c ∣ c.im := Int.gcd_dvd_right c.re c.im
  rw [eisensteinNorm_def, sq, sq]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_left hre _) (dvd_mul_of_dvd_left hre _))
    (dvd_mul_of_dvd_left him _)
private theorem hnfImStep_mul_hnfReStep (c : EisensteinInt) :
    hnfImStep c * hnfReStep c = c.eisensteinNorm :=
  Int.mul_ediv_cancel' (hnfImStep_dvd_eisensteinNorm c)
/-- For $c \ne 0$, `hnfReStep c` is strictly positive. -/
theorem hnfReStep_pos {c : EisensteinInt} (hc : c ≠ 0) : 0 < hnfReStep c := by
  have hnorm_pos : 0 < c.eisensteinNorm := by
    have := eisensteinNorm_nonneg c; have := mt (eisensteinNorm_eq_zero_iff c).mp hc; omega
  nlinarith [hnfImStep_mul_hnfReStep c, hnfImStep_pos hc]
/-- Explicit Bézout multiplier $q$ satisfying $\mathrm{im}(c \cdot q) = m \cdot
\mathrm{hnfImStep}(c)$. -/
@[nolint defsWithUnderscore] def hnfImLift (c : EisensteinInt) (m : ℤ) : EisensteinInt :=
  ⟨m * (Int.gcdA c.re c.im + Int.gcdB c.re c.im), m * Int.gcdA c.re c.im⟩
/-- Definitional formula for `EisensteinInt.hnfImLift`. -/
theorem hnfImLift_def (c : EisensteinInt) (m : ℤ) :
    hnfImLift c m = ⟨m * (Int.gcdA c.re c.im + Int.gcdB c.re c.im), m * Int.gcdA c.re c.im⟩ :=
  by rfl
private theorem im_mul_hnfImLift (c : EisensteinInt) (m : ℤ) :
    (c * hnfImLift c m).im = m * hnfImStep c := by
  rw [hnfImLift_def, hnfImStep_def, QuadraticAlgebra.im_mul]
  calc
    c.re * (m * Int.gcdA c.re c.im) + c.im * (m * (Int.gcdA c.re c.im + Int.gcdB c.re c.im)) +
        (-1) * c.im * (m * Int.gcdA c.re c.im)
      = m * (c.re * Int.gcdA c.re c.im + c.im * Int.gcdB c.re c.im) := by ring
    _ = m * ↑(Int.gcd c.re c.im) := by rw [← Int.gcd_eq_gcd_ab]
/-- An integer $k \in \mathbb{Z}$ occurs as $\mathrm{im}(c q)$ iff
$\mathrm{hnfImStep}(c) \mid k$. -/
theorem exists_mul_im_eq_iff (c : EisensteinInt) (k : ℤ) :
    (∃ q : EisensteinInt, (c * q).im = k) ↔ hnfImStep c ∣ k := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨hnfImLift c m, by rw [im_mul_hnfImLift, mul_comm, hm]⟩⟩
  subst hq; rw [QuadraticAlgebra.im_mul]
  have hre : hnfImStep c ∣ c.re := Int.gcd_dvd_left c.re c.im
  have him : hnfImStep c ∣ c.im := Int.gcd_dvd_right c.re c.im
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left hre _) (dvd_mul_of_dvd_left him _))
    (by simpa using dvd_mul_of_dvd_left him q.im)
/-- An integer cast $(n : \mathbb{Z}[\omega])$ belongs to $c\mathfrak{o}$ iff
$\mathrm{hnfReStep}(c) \mid n$. -/
theorem dvd_intCast_iff (c : EisensteinInt) (n : ℤ) :
    c ∣ (n : EisensteinInt) ↔ hnfReStep c ∣ n := by
  by_cases hc : c = 0
  · subst hc; simp [hnfReStep_def, hnfImStep_def]
  · have hg_pos : 0 < hnfImStep c := hnfImStep_pos hc
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have hc_star : c * star c = (c.eisensteinNorm : EisensteinInt) := by
        rw [eisensteinNorm_eq_norm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]; rfl
      have hstar : (n : EisensteinInt) * star c = (c.eisensteinNorm : EisensteinInt) * q := by
        rw [hq, mul_right_comm, hc_star]
      have hsc := star_mk_eisenstein c.re c.im
      have h1 : c.eisensteinNorm ∣ n * (c.re - c.im) :=
        ⟨q.re, by have := congrArg (·.re) hstar; rw [hsc] at this
                  simpa [QuadraticAlgebra.re_mul] using this⟩
      have hnb : c.eisensteinNorm ∣ n * c.im := dvd_neg.mp
        ⟨q.im, by have := congrArg (·.im) hstar; rw [hsc] at this
                  simpa [QuadraticAlgebra.im_mul] using this⟩
      have hna : c.eisensteinNorm ∣ n * c.re := by
        simpa [show n * (c.re - c.im) + n * c.im = n * c.re by ring] using dvd_add h1 hnb
      have hng : c.eisensteinNorm ∣ n * hnfImStep c := by
        rw [hnfImStep_def, Int.gcd_eq_gcd_ab, mul_add, ← mul_assoc, ← mul_assoc]
        exact dvd_add (dvd_mul_of_dvd_left hna _) (dvd_mul_of_dvd_left hnb _)
      rw [← hnfImStep_mul_hnfReStep, mul_comm (hnfImStep c)] at hng
      exact Int.dvd_of_mul_dvd_mul_right hg_pos.ne' hng
    · subst hk
      obtain ⟨a₁, ha₁⟩ : hnfImStep c ∣ c.re := Int.gcd_dvd_left c.re c.im
      obtain ⟨b₁, hb₁⟩ : hnfImStep c ∣ c.im := Int.gcd_dvd_right c.re c.im
      have hmul : c * (⟨a₁ - b₁, -b₁⟩ : EisensteinInt) = (hnfReStep c : EisensteinInt) := by
        apply mul_left_cancel₀ (a := (hnfImStep c : EisensteinInt)) (by exact_mod_cast hg_pos.ne')
        refine QuadraticAlgebra.ext ?_ ?_
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
            QuadraticAlgebra.im_intCast, zero_mul, mul_zero, add_zero]
          have hstep := hnfImStep_mul_hnfReStep c; rw [eisensteinNorm_def] at hstep
          linear_combination -hstep + (by rw [ha₁, hb₁]; ring :
            hnfImStep c * (c.re * (a₁ - b₁) + (-1) * c.im * (-b₁)) =
              c.re ^ 2 - c.re * c.im + c.im ^ 2)
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
            QuadraticAlgebra.im_intCast, mul_zero, zero_mul, add_zero]; rw [ha₁, hb₁]; ring
      exact ⟨⟨a₁ - b₁, -b₁⟩ * (k : EisensteinInt), by rw [← mul_assoc, hmul]; push_cast; rfl⟩
/-- Computable Hermite Normal Form canonical residue of $x$ modulo $c\mathfrak{o}$. -/
@[nolint defsWithUnderscore] def canonicalResidue (c x : EisensteinInt) : EisensteinInt :=
  if c = 0 then 0 else ⟨(x - c * hnfImLift c (x.im / hnfImStep c)).re % hnfReStep c,
    x.im % hnfImStep c⟩
/-- Definitional formula for `EisensteinInt.canonicalResidue`. -/
theorem canonicalResidue_def (c x : EisensteinInt) : canonicalResidue c x =
    if c = 0 then 0 else ⟨(x - c * hnfImLift c (x.im / hnfImStep c)).re % hnfReStep c,
      x.im % hnfImStep c⟩ := by rfl
/-- For $c \ne 0$, `canonicalResidue c x` satisfies `IsCanonicalResidue c`. -/
theorem isCanonicalResidue_canonicalResidue {c : EisensteinInt} (hc : c ≠ 0)
    (x : EisensteinInt) : IsCanonicalResidue c (canonicalResidue c x) := by
  have hg := hnfImStep_pos hc; have hh := hnfReStep_pos hc
  rw [canonicalResidue_def]; simp only [hc, ↓reduceIte, isCanonicalResidue_iff]
  exact ⟨hc, Int.emod_nonneg _ hg.ne', Int.emod_lt_of_pos _ hg,
    Int.emod_nonneg _ hh.ne', Int.emod_lt_of_pos _ hh⟩
/-- For $c \ne 0$, $x$ is congruent to `canonicalResidue c x` modulo $c\mathfrak{o}$. -/
theorem dvd_sub_canonicalResidue {c : EisensteinInt} (hc : c ≠ 0) (x : EisensteinInt) :
    c ∣ x - canonicalResidue c x := by
  rw [canonicalResidue_def]; simp only [hc, ↓reduceIte]
  set q₁ := x.im / hnfImStep c; set x₁ := x - c * hnfImLift c q₁
  have hx₁_im : x₁.im = x.im % hnfImStep c := by
    simp only [x₁, QuadraticAlgebra.im_sub, im_mul_hnfImLift, q₁]; rw [Int.emod_def]; ring
  have hsub : x - ⟨x₁.re % hnfReStep c, x.im % hnfImStep c⟩ =
      c * hnfImLift c q₁ + ((x₁.re - x₁.re % hnfReStep c : ℤ) : EisensteinInt) := by
    apply QuadraticAlgebra.ext
    · change x.re - x₁.re % hnfReStep c = (c * hnfImLift c q₁).re + (x₁.re - x₁.re % hnfReStep c)
      have hx_re : x₁.re = x.re - (c * hnfImLift c q₁).re := rfl; omega
    · change x.im - x.im % hnfImStep c = (c * hnfImLift c q₁).im + 0
      have hx_im : x₁.im = x.im - (c * hnfImLift c q₁).im := rfl; omega
  rw [hsub]; exact dvd_add (dvd_mul_right c _)
    ((dvd_intCast_iff c _).mpr ⟨x₁.re / hnfReStep c, by rw [Int.emod_def]; ring⟩)
/-- Two elements in `IsCanonicalResidue c` congruent modulo $c\mathfrak{o}$ are equal. -/
theorem eq_of_isCanonicalResidue_of_dvd_sub {c w₁ w₂ : EisensteinInt}
    (hw₁ : IsCanonicalResidue c w₁) (hw₂ : IsCanonicalResidue c w₂) (hdvd : c ∣ w₁ - w₂) :
    w₁ = w₂ := by
  rcases hw₁ with ⟨hc, him₁_lo, him₁_hi, hre₁_lo, hre₁_hi⟩
  rcases hw₂ with ⟨_, him₂_lo, him₂_hi, hre₂_lo, hre₂_hi⟩
  obtain ⟨k, hk⟩ : hnfImStep c ∣ w₁.im - w₂.im :=
    (exists_mul_im_eq_iff c _).mp (let ⟨q, hq⟩ := hdvd; ⟨q, by simpa using congrArg (·.im) hq.symm⟩)
  have him_eq : w₁.im = w₂.im := by
    have hg := hnfImStep_pos hc
    have hk0 : k = 0 := by have : -1 < k ∧ k < 1 := ⟨by nlinarith, by nlinarith⟩; omega
    rw [hk0, mul_zero] at hk; omega
  obtain ⟨m, hm⟩ : hnfReStep c ∣ w₁.re - w₂.re := by
    rw [← dvd_intCast_iff]; convert hdvd using 1; ext <;> simp [him_eq]
  have hre_eq : w₁.re = w₂.re := by
    have hh := hnfReStep_pos hc
    have hm0 : m = 0 := by have : -1 < m ∧ m < 1 := ⟨by nlinarith, by nlinarith⟩; omega
    rw [hm0, mul_zero] at hm; omega
  exact QuadraticAlgebra.ext hre_eq him_eq
/-- `canonicalResidue c w = w` whenever `IsCanonicalResidue c w`. -/
theorem canonicalResidue_eq_self_of_isCanonicalResidue {c w : EisensteinInt}
    (hw : IsCanonicalResidue c w) : canonicalResidue c w = w :=
  eq_of_isCanonicalResidue_of_dvd_sub (isCanonicalResidue_canonicalResidue hw.1 w) hw
    (by simpa using dvd_neg.mpr (dvd_sub_canonicalResidue hw.1 w))
/-- Unique `IsCanonicalResidue c` representative of each coset of $c\mathfrak{o}$ ($c \ne 0$). -/
theorem existsUnique_canonicalResidue {c : EisensteinInt} (hc : c ≠ 0) (x : EisensteinInt) :
    ∃! w : EisensteinInt, IsCanonicalResidue c w ∧ c ∣ x - w := by
  refine ⟨canonicalResidue c x, ⟨isCanonicalResidue_canonicalResidue hc x,
    dvd_sub_canonicalResidue hc x⟩, fun w ⟨hw, hdvd⟩ ↦ ?_⟩
  apply eq_of_isCanonicalResidue_of_dvd_sub hw (isCanonicalResidue_canonicalResidue hc x)
  have hdiff : w - canonicalResidue c x = (x - canonicalResidue c x) - (x - w) := by ring
  rw [hdiff]; exact dvd_sub (dvd_sub_canonicalResidue hc x) hdvd
/-- `IsCanonicalResidue` for a positive integer modulus $(k : \mathbb{Z}[\omega])$. -/
theorem isCanonicalResidue_intCast_iff {k : ℤ} (hk : 0 < k) (w : EisensteinInt) :
    IsCanonicalResidue (k : EisensteinInt) w ↔ 0 ≤ w.im ∧ w.im < k ∧ 0 ≤ w.re ∧ w.re < k := by
  have hk0 : (k : EisensteinInt) ≠ 0 := by exact_mod_cast hk.ne'
  have him_step : hnfImStep (k : EisensteinInt) = k := by
    rw [hnfImStep_def]
    simp only [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.gcd_zero_right]
    exact Int.natAbs_of_nonneg hk.le
  have hre_step : hnfReStep (k : EisensteinInt) = k := by
    rw [hnfReStep_def, him_step, eisensteinNorm_def]
    simp only [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, mul_zero, sub_zero,
      add_zero, sq]
    exact Int.mul_ediv_cancel_left k hk.ne'
  rw [isCanonicalResidue_iff, him_step, hre_step]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hk0, h⟩⟩
/-- Modulo $1\mathfrak{o} = \mathfrak{o}$, the unique canonical residue is $0$. -/
theorem isCanonicalResidue_one_iff (w : EisensteinInt) :
    IsCanonicalResidue 1 w ↔ w = 0 := by
  simpa [QuadraticAlgebra.ext_iff, @eq_comm _ _ (0 : ℤ)] using
    (isCanonicalResidue_intCast_iff (k := 1) zero_lt_one w).trans
      (by constructor <;> intro h <;> omega)
/-- Modulo $3\mathfrak{o}$, `IsCanonicalResidue 3 w` agrees with `IsModThreeRep w`. -/
theorem isCanonicalResidue_three_iff (w : EisensteinInt) :
    IsCanonicalResidue 3 w ↔ IsModThreeRep w := by
  simpa [isModThreeRep_iff, and_comm, and_left_comm, and_assoc] using
    isCanonicalResidue_intCast_iff (k := 3) (by omega) w

end EisensteinInt

end Papers.arxiv_2306_12615

end
