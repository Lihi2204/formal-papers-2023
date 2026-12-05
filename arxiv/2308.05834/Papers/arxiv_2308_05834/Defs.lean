module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Chakrabarti, Isaac Cinzori, Ishani
   Gaidhane, Jonathan Gregory, Mary Wright, "Bergman kernels of monomial polyhedra",
   arXiv:2308.05834, https://arxiv.org/abs/2308.05834, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127723. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Reinhardt
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Monomial Polyhedra, Triangle Weights, and Kernel Polynomials

Core definitions, algebraic identities, and geometric invariance properties for monomial polyhedra
$\mathcal{U}_B \subset \mathbb{C}^n$, monomial maps $\phi_A$, deck subgroups $\Gamma$ and coordinate
projections $\Gamma_j$, the triangle-weight sequence $\mathrm{D}_k(r)$ with its Laurent generating
series and symmetry/multiplicativity laws, and the numerator and denominator polynomials of the
Bergman kernel formula on `EuclideanSpace ℂ (Fin n)`.

## Main declarations

* `monomialPolyhedron`, `IsMonomialPolyhedronMatrix`, `hartogsMatrix`:
  monomial polyhedra $\mathcal{U}_B \subset \mathbb{C}^n$, defining-matrix predicate (open,
  connected, bounded), Reinhardt and logarithmic-convexity properties, unit polydisc $B = I$,
  classical Hartogs triangle, row-permutation invariance, and positive row-scaling invariance.
* `onesEuclidean`, `hadamardProd`, `sesquiProd`, `vecPow`, `vecZPow`, `matrixPosPart`,
  `matrixNegPart`, `matrixAbs`, `rowGcd`: multi-index powers, Hadamard and sesquilinear coordinate
  products, entrywise positive/negative/absolute matrix parts, and row greatest common divisors.
* `triangleWeight`, `hasSum_triangleWeight_mul_zpow`, `tsum_triangleWeight_mul_zpow`,
  `triangleWeight_two_mul_sub_two_sub`, `triangleWeight_mul`: the sequence $\mathrm{D}_k(r)$, its
  generating identity $((1 - x^k)/(1 - x))^2 = \sum_{r \in \mathbb{Z}} \mathrm{D}_k(r) x^r$,
  reflection symmetry, and multiplicative dilation identity.
* `monomialKernelCoeff`, `monomialSupportBound`, `monomialFaceFactor`, `monomialDenominatorPoly`,
  `monomialNumeratorPoly`, `aeval_monomialDenominatorPoly_sesquiProd_ne_zero`: Bergman kernel
  coefficients $C_B(\nu)$, ceiling support quantities $\xi_j$, face binomials
  $p_j(t) = t^{(b_-)^j} - t^{(b_+)^j}$, numerator/denominator polynomials in
  `MvPolynomial (Fin n) ℂ`, and strict nonvanishing of the denominator on
  $\mathcal{U}_B \times \mathcal{U}_B$.
* `monomialMap`, `complexTorus`, `unitTorus`, `circleToEuclidean`, `monomialDeckSet`,
  `monomialDeckSubgroup`, `monomialDeckProj`: monomial maps $\phi_A(z) = z^A$, the algebraic torus
  $(\mathbb{C}^*)^n$, the unit torus $\mathbb{T}^n$, the deck group $\Gamma$, and its $j$-th factor
  projection $\Gamma_j$.

## Source correspondence

In `main.tex`:

* Eq. (1.1): `monomialPolyhedron`, `IsMonomialPolyhedronMatrix`,
  `isReinhardt_ofLp_image_monomialPolyhedron`, `isLogConvex_ofLp_image_monomialPolyhedron`,
  `monomialPolyhedron_one`, `hartogsMatrix`, `monomialPolyhedron_hartogsMatrix`,
  `isMonomialPolyhedronMatrix_hartogsMatrix`.
* Eqs. (2.3), (2.4), (2.8): `vecPow`, `vecZPow`, `onesEuclidean`, `hadamardProd`, `sesquiProd`,
  `matrixPosPart`, `matrixNegPart`, `matrixAbs`.
* Eqs. (2.5), (2.6): `triangleWeight`, `hasSum_triangleWeight_mul_zpow`,
  `tsum_triangleWeight_mul_zpow`.
* Eqs. (2.7a), (2.7b): `rowGcd`, `monomialPolyhedron_submatrix_row`,
  `monomialPolyhedron_row_scale`.
* Eqs. (2.9), (2.10), (2.12) (definitions): `monomialKernelCoeff`, `monomialSupportBound`,
  `monomialFaceFactor`, `monomialDenominatorPoly`, `monomialNumeratorPoly`,
  `aeval_monomialDenominatorPoly_sesquiProd_ne_zero`.
* Eqs. (3.1), (3.2), (3.5a), (3.6), (4.12): `monomialMap`, `complexTorus`, `unitTorus`,
  `circleToEuclidean`, `monomialDeckSet`, `monomialDeckSubgroup`, `monomialDeckProj`.
* Lemma 5.9 (parts (1) and (2)): `triangleWeight_two_mul_sub_two_sub`, `triangleWeight_mul`.
-/

public section

open Complex Filter Function Metric Set
open scoped BigOperators ComplexConjugate Matrix Topology

namespace Papers.arxiv_2308_05834

/-! ### 1. Multi-index powers, Hadamard products, and matrix sign decompositions -/

section VectorAndMatrixOps

/-- The all-ones vector $\mathbbm{1} = (1, \dots, 1)$ in `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def onesEuclidean (n : ℕ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℂ)

theorem onesEuclidean_def (n : ℕ) :
    onesEuclidean n = WithLp.toLp 2 fun _ ↦ (1 : ℂ) := by
  rfl

@[simp, grind =]
theorem onesEuclidean_apply (n : ℕ) (k : Fin n) : onesEuclidean n k = 1 := by
  rfl

/-- Entrywise (Hadamard–Schur) product $z \odot w$ on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def hadamardProd {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun k ↦ z k * w k

theorem hadamardProd_def {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    hadamardProd z w = WithLp.toLp 2 fun k ↦ z k * w k := by
  rfl

@[simp, grind =]
theorem hadamardProd_apply {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) (k : Fin n) :
    hadamardProd z w k = z k * w k := by
  rfl

@[simp]
theorem hadamardProd_ones_left {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    hadamardProd (onesEuclidean n) z = z := by
  ext k; simp

@[simp]
theorem hadamardProd_ones_right {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    hadamardProd z (onesEuclidean n) = z := by
  ext k; simp

theorem hadamardProd_assoc {n : ℕ} (u v w : EuclideanSpace ℂ (Fin n)) :
    hadamardProd (hadamardProd u v) w = hadamardProd u (hadamardProd v w) := by
  ext k; simp [mul_assoc]

theorem hadamardProd_comm {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    hadamardProd z w = hadamardProd w z := by
  ext k; simp [mul_comm]

/-- Sesquilinear coordinatewise product $t = p \odot \overline{q}$ with $t_k = p_k \overline{q_k}$
on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def sesquiProd {n : ℕ} (p q : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun k ↦ p k * conj (q k)

theorem sesquiProd_def {n : ℕ} (p q : EuclideanSpace ℂ (Fin n)) :
    sesquiProd p q = WithLp.toLp 2 fun k ↦ p k * conj (q k) := by
  rfl

@[simp, grind =]
theorem sesquiProd_apply {n : ℕ} (p q : EuclideanSpace ℂ (Fin n)) (k : Fin n) :
    sesquiProd p q k = p k * conj (q k) := by
  rfl

/-- Natural multi-index power $z^\alpha = \prod_k z_k^{\alpha_k}$ with $0^0 = 1$. -/
def vecPow {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℕ) : ℂ :=
  ∏ k, z k ^ α k

theorem vecPow_def {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℕ) :
    vecPow z α = ∏ k, z k ^ α k := by
  rfl

@[simp]
theorem vecPow_zero {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    vecPow z 0 = 1 := by
  simp [vecPow]

@[simp]
theorem vecPow_ones {n : ℕ} (α : Fin n → ℕ) :
    vecPow (onesEuclidean n) α = 1 := by
  simp [vecPow]

theorem vecPow_add {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (α β : Fin n → ℕ) :
    vecPow z (α + β) = vecPow z α * vecPow z β := by
  simp [vecPow, pow_add, Finset.prod_mul_distrib]

theorem vecPow_hadamardProd {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℕ) :
    vecPow (hadamardProd z w) α = vecPow z α * vecPow w α := by
  simp [vecPow, mul_pow, Finset.prod_mul_distrib]

/-- Integer multi-index power $z^\alpha = \prod_k z_k^{\alpha_k}$ for $\alpha : \mathrm{Fin}\; n \to
\mathbb{Z}$. -/
noncomputable def vecZPow {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℤ) : ℂ :=
  ∏ k, z k ^ α k

theorem vecZPow_def {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℤ) :
    vecZPow z α = ∏ k, z k ^ α k := by
  rfl

@[simp]
theorem vecZPow_zero {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    vecZPow z 0 = 1 := by
  simp [vecZPow]

@[simp]
theorem vecZPow_ones {n : ℕ} (α : Fin n → ℤ) :
    vecZPow (onesEuclidean n) α = 1 := by
  simp [vecZPow]

@[simp]
theorem vecZPow_natCast {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℕ) :
    vecZPow z (fun k ↦ (α k : ℤ)) = vecPow z α := by
  simp [vecZPow, vecPow]

theorem vecZPow_add {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : ∀ k, z k ≠ 0)
    (α β : Fin n → ℤ) :
    vecZPow z (α + β) = vecZPow z α * vecZPow z β := by
  simp_rw [vecZPow, Pi.add_apply, zpow_add₀ (hz _), Finset.prod_mul_distrib]

theorem vecZPow_hadamardProd {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℤ) :
    vecZPow (hadamardProd z w) α = vecZPow z α * vecZPow w α := by
  simp [vecZPow, mul_zpow, Finset.prod_mul_distrib]

/-- Entrywise positive part $B_+ = \max(B, 0) \in \mathbb{N}^{n \times n}$ of an integer matrix
$B \in \mathbb{Z}^{n \times n}$. -/
def matrixPosPart {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun j k ↦ (max (B j k) 0).natAbs

theorem matrixPosPart_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    matrixPosPart B = Matrix.of fun j k ↦ (max (B j k) 0).natAbs := by
  rfl

@[simp, grind =]
theorem matrixPosPart_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j k : Fin n) :
    matrixPosPart B j k = (max (B j k) 0).natAbs := by
  rfl

/-- Entrywise negative part $B_- = \max(-B, 0) \in \mathbb{N}^{n \times n}$ of an integer matrix
$B \in \mathbb{Z}^{n \times n}$. -/
def matrixNegPart {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun j k ↦ (max (-B j k) 0).natAbs

theorem matrixNegPart_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    matrixNegPart B = Matrix.of fun j k ↦ (max (-B j k) 0).natAbs := by
  rfl

@[simp, grind =]
theorem matrixNegPart_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j k : Fin n) :
    matrixNegPart B j k = (max (-B j k) 0).natAbs := by
  rfl

/-- Entrywise absolute-value matrix $|B| = B_+ + B_- \in \mathbb{N}^{n \times n}$. -/
def matrixAbs {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℕ :=
  matrixPosPart B + matrixNegPart B

theorem matrixAbs_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    matrixAbs B = matrixPosPart B + matrixNegPart B := by
  rfl

@[simp, grind =]
theorem matrixAbs_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j k : Fin n) :
    matrixAbs B j k = (B j k).natAbs := by
  rw [matrixAbs_def, Matrix.add_apply, matrixPosPart_apply, matrixNegPart_apply]
  omega

theorem natCast_matrixPosPart_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j k : Fin n) :
    (matrixPosPart B j k : ℤ) = max (B j k) 0 := by
  rw [matrixPosPart_apply]
  omega

theorem natCast_matrixNegPart_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j k : Fin n) :
    (matrixNegPart B j k : ℤ) = max (-B j k) 0 := by
  rw [matrixNegPart_apply]
  omega

/-- Every integer matrix decomposes entrywise as $B = B_+ - B_-$. -/
@[simp]
theorem matrixPosPart_sub_matrixNegPart {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    (matrixPosPart B).map (Nat.cast : ℕ → ℤ) - (matrixNegPart B).map (Nat.cast : ℕ → ℤ) = B := by
  ext j k
  simp only [Matrix.sub_apply, Matrix.map_apply, natCast_matrixPosPart_apply,
    natCast_matrixNegPart_apply]
  omega

/-- At each entry $(j, k)$, at least one of $(B_+)^j_k$ and $(B_-)^j_k$ vanishes. -/
theorem matrixPosPart_eq_zero_or_matrixNegPart_eq_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (j k : Fin n) :
    matrixPosPart B j k = 0 ∨ matrixNegPart B j k = 0 := by
  rw [matrixPosPart_apply, matrixNegPart_apply]
  omega

theorem matrixNegPart_pos_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j k : Fin n) :
    0 < matrixNegPart B j k ↔ B j k < 0 := by
  rw [matrixNegPart_apply]
  omega

theorem matrixPosPart_pos_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j k : Fin n) :
    0 < matrixPosPart B j k ↔ 0 < B j k := by
  rw [matrixPosPart_apply]
  omega

/-- Greatest common divisor $\gcd(b^j) \in \mathbb{N}$ of the $j$-th row of $B \in
\mathbb{Z}^{n \times n}$. -/
def rowGcd {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) : ℕ :=
  Finset.univ.gcd fun k : Fin n ↦ (B j k).natAbs

theorem rowGcd_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    rowGcd B j = Finset.univ.gcd fun k : Fin n ↦ (B j k).natAbs := by
  rfl

/-- The greatest common divisor of any row of $B$ divides $|\det B|$. -/
theorem rowGcd_dvd_natAbs_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    rowGcd B j ∣ B.det.natAbs := by
  classical
  let d : ℤ := (rowGcd B j : ℤ)
  have hd_dvd : ∀ k : Fin n, d ∣ B j k := fun k ↦
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ k))
  choose q hq using hd_dvd
  let B' : Matrix (Fin n) (Fin n) ℤ := B.updateRow j q
  have hB_eq : B = B'.updateRow j (d • q) := by
    ext r c
    by_cases hr : r = j
    · subst hr; simp [hq c]
    · simp [B', Matrix.updateRow_ne hr]
  have hdet : d ∣ B.det := by
    rw [hB_eq, Matrix.det_updateRow_smul]
    exact dvd_mul_right d _
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdet)

end VectorAndMatrixOps

/-! ### 2. Monomial polyhedra, basic geometry, benchmark domains, and row invariances -/

section MonomialPolyhedron

/-- The *monomial polyhedron* $\mathcal{U}_B \subset \mathbb{C}^n$ associated to $B \in
\mathbb{Z}^{n \times n}$, consisting of points $z$ where every negative-exponent coordinate is
nonzero ($B_{j,k} < 0 \implies z_k \neq 0$) and $\prod_k \|z_k\|^{B_{j,k}} < 1$ for every row
$j$. -/
def monomialPolyhedron {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  {z | (∀ j k, B j k < 0 → z k ≠ 0) ∧ ∀ j, ∏ k, ‖z k‖ ^ (B j k) < 1}

theorem monomialPolyhedron_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    monomialPolyhedron B =
      {z | (∀ j k, B j k < 0 → z k ≠ 0) ∧ ∀ j, ∏ k, ‖z k‖ ^ (B j k) < 1} := by
  rfl

@[simp, grind =]
theorem mem_monomialPolyhedron_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ monomialPolyhedron B ↔
      (∀ j k, B j k < 0 → z k ≠ 0) ∧ ∀ j, ∏ k, ‖z k‖ ^ (B j k) < 1 := by
  rfl

/-- An integer matrix $B \in \mathbb{Z}^{n \times n}$ *defines a monomial polyhedron* if
$\mathcal{U}_B$ is a bounded domain (open, connected, and bounded subset of $\mathbb{C}^n$). -/
def IsMonomialPolyhedronMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsOpen (monomialPolyhedron B) ∧ IsConnected (monomialPolyhedron B) ∧
    Bornology.IsBounded (monomialPolyhedron B)

theorem isMonomialPolyhedronMatrix_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    IsMonomialPolyhedronMatrix B =
      (IsOpen (monomialPolyhedron B) ∧ IsConnected (monomialPolyhedron B) ∧
        Bornology.IsBounded (monomialPolyhedron B)) := by
  rfl

@[simp, grind =]
theorem isMonomialPolyhedronMatrix_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} :
    IsMonomialPolyhedronMatrix B ↔
      IsOpen (monomialPolyhedron B) ∧ IsConnected (monomialPolyhedron B) ∧
        Bornology.IsBounded (monomialPolyhedron B) := by
  rfl

/-- Every set $\mathcal{U}_B$ is open in `EuclideanSpace ℂ (Fin n)`. -/
theorem isOpen_monomialPolyhedron {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    IsOpen (monomialPolyhedron B) := by
  let S : Set (EuclideanSpace ℂ (Fin n)) := {z | ∀ j k, B j k < 0 → z k ≠ 0}
  have hS_eq : S = ⋂ j, ⋂ k, if B j k < 0 then {z | z k ≠ 0} else univ := by
    ext z; simp [S]
  have hS_open : IsOpen S := by
    rw [hS_eq]
    refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun k ↦ ?_
    split_ifs
    · exact isOpen_ne.preimage (PiLp.continuous_apply 2 _ k)
    · exact isOpen_univ
  have hsub (j : Fin n) : IsOpen {z ∈ S | ∏ k, ‖z k‖ ^ (B j k) < 1} := by
    have hfac (k : Fin n) :
        ContinuousOn (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z k‖ ^ (B j k)) S := by
      rcases lt_trichotomy (B j k) 0 with hneg | hzero | hpos
      · exact ContinuousOn.zpow₀ (continuous_norm.comp (PiLp.continuous_apply 2 _ k)).continuousOn
          _ fun z hz ↦ Or.inl (norm_ne_zero_iff.mpr (hz j k hneg))
      · simp [hzero, continuousOn_const]
      · lift B j k to ℕ using hpos.le with m
        simp_rw [zpow_natCast]
        exact ((continuous_norm.comp (PiLp.continuous_apply 2 _ k)).pow m).continuousOn
    have hcont : ContinuousOn (fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ k, ‖z k‖ ^ (B j k)) S := by
      have hall : ∀ s : Finset (Fin n),
          ContinuousOn (fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ k ∈ s, ‖z k‖ ^ (B j k)) S := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [continuousOn_const]
        | cons k s _ ih =>
          simp_rw [Finset.prod_cons]
          exact (hfac k).mul ih
      exact hall Finset.univ
    exact hcont.isOpen_inter_preimage hS_open isOpen_Iio
  have htot : monomialPolyhedron B = S ∩ ⋂ j, {z ∈ S | ∏ k, ‖z k‖ ^ (B j k) < 1} := by
    ext z
    simp only [monomialPolyhedron, S, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ ⟨h1, h2 j⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ (h2 j).2⟩⟩
  rw [htot]
  exact hS_open.inter (isOpen_iInter_of_finite hsub)

/-- Every monomial polyhedron $\mathcal{U}_B$ is a Reinhardt set in coordinate space. -/
theorem isReinhardt_ofLp_image_monomialPolyhedron {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    IsReinhardt (WithLp.ofLp '' monomialPolyhedron B) := by
  rw [isReinhardt_iff]
  rintro _ w ⟨z, hz, rfl⟩ hnorm
  refine ⟨WithLp.toLp 2 w, ⟨fun j k hneg hw0 ↦ hz.1 j k hneg ?_, fun j ↦ ?_⟩, rfl⟩
  · have h0 := hnorm k
    change w k = 0 at hw0
    rw [hw0, norm_zero] at h0
    exact norm_eq_zero.mp h0.symm
  · simpa [hnorm] using hz.2 j

/-- Every monomial polyhedron $\mathcal{U}_B$ is logarithmically convex. -/
theorem isLogConvex_ofLp_image_monomialPolyhedron {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    IsLogConvex (WithLp.ofLp '' monomialPolyhedron B) := by
  rw [isLogConvex_iff]
  intro x hx y hy a b ha hb hab
  simp only [mem_logProfile_iff, mem_image] at hx hy ⊢
  obtain ⟨zx, hzx, hzx_eq⟩ := hx
  obtain ⟨zy, hzy, hzy_eq⟩ := hy
  have hexp_zpow (r : ℝ) (m : ℤ) : Real.exp r ^ m = Real.exp (m * r) := by
    cases m with
    | ofNat d => simp [← Real.exp_nat_mul]
    | negSucc d =>
      rw [zpow_negSucc, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; push_cast; ring
  have hnx (k : Fin n) : ‖zx k‖ = Real.exp (x k) := by
    have hk := congr_fun hzx_eq k
    change ‖zx k‖ = _
    rw [show zx k = zx.ofLp k from rfl, hk, Complex.norm_real, Real.norm_of_nonneg
      (Real.exp_pos _).le]
  have hny (k : Fin n) : ‖zy k‖ = Real.exp (y k) := by
    have hk := congr_fun hzy_eq k
    change ‖zy k‖ = _
    rw [show zy k = zy.ofLp k from rfl, hk, Complex.norm_real, Real.norm_of_nonneg
      (Real.exp_pos _).le]
  refine ⟨WithLp.toLp 2 fun k ↦ (Real.exp ((a • x + b • y) k) : ℂ), ⟨fun j k _ ↦ ?_, fun j ↦ ?_⟩,
    rfl⟩
  · exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  · have hlinx : ∑ k, (B j k : ℝ) * x k < 0 := by
      have h1 := hzx.2 j
      simp_rw [hnx, hexp_zpow, ← Real.exp_sum, Real.exp_lt_one_iff] at h1
      exact h1
    have hliny : ∑ k, (B j k : ℝ) * y k < 0 := by
      have h1 := hzy.2 j
      simp_rw [hny, hexp_zpow, ← Real.exp_sum, Real.exp_lt_one_iff] at h1
      exact h1
    have hcomb : ∑ k, (B j k : ℝ) * (a * x k + b * y k) < 0 := by
      have heq : (∑ k, (B j k : ℝ) * (a * x k + b * y k)) =
          a * (∑ k, (B j k : ℝ) * x k) + b * (∑ k, (B j k : ℝ) * y k) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [heq]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢
        subst hab; simpa using hliny
      · nlinarith
    have hnorm_comb (k : Fin n) :
        ‖(WithLp.toLp 2 (fun i ↦ (Real.exp ((a • x + b • y) i) : ℂ)) :
          EuclideanSpace ℂ (Fin n)) k‖ = Real.exp (a * x k + b * y k) := by
      change ‖(Real.exp (a * x k + b * y k) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    simp_rw [hnorm_comb, hexp_zpow, ← Real.exp_sum, Real.exp_lt_one_iff]
    exact hcomb

/-- Permuting the rows of $B$ leaves $\mathcal{U}_B$ unchanged. -/
@[simp]
theorem monomialPolyhedron_submatrix_row {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (σ : Equiv.Perm (Fin n)) :
    monomialPolyhedron (B.submatrix σ id) = monomialPolyhedron B := by
  ext z
  simp only [mem_monomialPolyhedron_iff, Matrix.submatrix_apply, id_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j k ↦ by simpa using h1 (σ.symm j) k,
      fun j ↦ by simpa using h2 (σ.symm j)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun j k ↦ h1 (σ j) k, fun j ↦ h2 (σ j)⟩⟩

/-- Scaling each row $j$ of $B$ by a positive integer $d_j > 0$ leaves $\mathcal{U}_B$ unchanged. -/
theorem monomialPolyhedron_row_scale {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    {d : Fin n → ℕ} (hd : ∀ j, 0 < d j) :
    monomialPolyhedron (Matrix.of fun j k ↦ (d j : ℤ) * B j k) = monomialPolyhedron B := by
  ext z
  simp only [mem_monomialPolyhedron_iff, Matrix.of_apply]
  have hneg_iff (j k : Fin n) : (d j : ℤ) * B j k < 0 ↔ B j k < 0 := by
    have hdj : (0 : ℤ) < d j := Nat.cast_pos.mpr (hd j)
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  simp_rw [hneg_iff]
  refine and_congr_right fun hz ↦ forall_congr' fun j ↦ ?_
  have hpow : (∏ k, ‖z k‖ ^ ((d j : ℤ) * B j k)) = (∏ k, ‖z k‖ ^ (B j k)) ^ d j := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [mul_comm, zpow_mul, zpow_natCast]
  have hnonneg : 0 ≤ ∏ k, ‖z k‖ ^ (B j k) :=
    Finset.prod_nonneg fun k _ ↦ zpow_nonneg (norm_nonneg _) _
  rw [hpow]
  exact ⟨fun h ↦ lt_of_pow_lt_pow_left₀ (d j) zero_le_one (by simpa using h),
    fun h ↦ pow_lt_one₀ hnonneg h (hd j).ne'⟩

/-- For the identity matrix $I_n$, $\mathcal{U}_{I_n}$ is the open unit polydisc
$\{z \in \mathbb{C}^n : \forall j,\; \|z_j\| < 1\}$. -/
@[simp]
theorem monomialPolyhedron_one (n : ℕ) :
    monomialPolyhedron (1 : Matrix (Fin n) (Fin n) ℤ) =
      {z : EuclideanSpace ℂ (Fin n) | ∀ j, ‖z j‖ < 1} := by
  classical
  ext z
  simp only [mem_monomialPolyhedron_iff, mem_ofPred_eq]
  have hno_neg : ∀ j k : Fin n, ¬ (1 : Matrix (Fin n) (Fin n) ℤ) j k < 0 := by
    intro j k
    by_cases h : j = k <;> simp [Matrix.one_apply, h]
  have hprod (j : Fin n) : (∏ k : Fin n, ‖z k‖ ^ (1 : Matrix (Fin n) (Fin n) ℤ) j k) = ‖z j‖ := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  simp [hno_neg, hprod]

/-- The identity matrix $I_n$ defines a bounded monomial polyhedron for every $n$. -/
theorem isMonomialPolyhedronMatrix_one (n : ℕ) :
    IsMonomialPolyhedronMatrix (1 : Matrix (Fin n) (Fin n) ℤ) := by
  refine ⟨isOpen_monomialPolyhedron 1, ?_, ?_⟩
  · rw [monomialPolyhedron_one]
    have hconv : Convex ℝ {z : EuclideanSpace ℂ (Fin n) | ∀ j, ‖z j‖ < 1} := by
      intro x hx y hy a b ha hb hab j
      calc ‖(a • x + b • y) j‖ = ‖a • x j + b • y j‖ := rfl
        _ ≤ a * ‖x j‖ + b * ‖y j‖ := by
          exact (norm_add_le _ _).trans (add_le_add
            (by rw [norm_smul, Real.norm_of_nonneg ha])
            (by rw [norm_smul, Real.norm_of_nonneg hb]))
        _ < a * 1 + b * 1 := by
          rcases eq_or_lt_of_le ha with rfl | hap
          · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using hy j
          · nlinarith [hx j, hy j]
        _ = 1 := by linarith
    exact ⟨⟨0, fun _ ↦ by simp⟩, hconv.isPreconnected⟩
  · rw [monomialPolyhedron_one, Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨n, fun z hz ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc (∑ i : Fin n, ‖z i‖ ^ 2) ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by nlinarith [hz i, norm_nonneg (z i)]
        _ = n := by simp
        _ ≤ (n : ℝ) ^ 2 := by
            have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            rcases Nat.eq_zero_or_pos n with rfl | hpos
            · simp
            · have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hpos
              nlinarith
    nlinarith [norm_nonneg z]

/-- Defining matrix $\begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix} \in \mathbb{Z}^{2 \times 2}$ of
the classical Hartogs triangle $\{z \in \mathbb{C}^2 : \|z_0\| < \|z_1\| < 1\}$. -/
def hartogsMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun j k ↦
    if j = 0 then (if k = 0 then 1 else -1) else (if k = 0 then 0 else 1)

theorem hartogsMatrix_def :
    hartogsMatrix = Matrix.of fun j k ↦
      if j = 0 then (if k = 0 then 1 else -1) else (if k = 0 then 0 else 1) := by
  rfl

@[simp] theorem hartogsMatrix_zero_zero : hartogsMatrix 0 0 = 1 := by rfl
@[simp] theorem hartogsMatrix_zero_one : hartogsMatrix 0 1 = -1 := by rfl
@[simp] theorem hartogsMatrix_one_zero : hartogsMatrix 1 0 = 0 := by rfl
@[simp] theorem hartogsMatrix_one_one : hartogsMatrix 1 1 = 1 := by rfl

/-- $\mathcal{U}_{\mathrm{hartogsMatrix}}$ is the classical Hartogs triangle
$\{(z_0, z_1) \in \mathbb{C}^2 : \|z_0\| < \|z_1\| < 1\}$. -/
theorem monomialPolyhedron_hartogsMatrix :
    monomialPolyhedron hartogsMatrix =
      {z : EuclideanSpace ℂ (Fin 2) | ‖z 0‖ < ‖z 1‖ ∧ ‖z 1‖ < 1} := by
  ext z
  simp only [mem_monomialPolyhedron_iff, Fin.forall_fin_two, Fin.prod_univ_two,
    hartogsMatrix_zero_zero, hartogsMatrix_zero_one, hartogsMatrix_one_zero,
    hartogsMatrix_one_one, mem_ofPred_eq, zpow_one, zpow_neg_one, zpow_zero, one_mul]
  constructor
  · rintro ⟨⟨⟨_, hne⟩, _⟩, h0, h1⟩
    have hz1_pos : 0 < ‖z 1‖ := norm_pos_iff.mpr (hne (by norm_num))
    exact ⟨by simpa using (mul_inv_lt_iff₀ hz1_pos).mp h0, h1⟩
  · rintro ⟨h01, h1⟩
    have hz1_pos : 0 < ‖z 1‖ := lt_of_le_of_lt (norm_nonneg _) h01
    have hz1_ne : z 1 ≠ 0 := norm_pos_iff.mp hz1_pos
    exact ⟨⟨⟨fun h ↦ by norm_num at h, fun _ ↦ hz1_ne⟩,
      ⟨fun h ↦ by norm_num at h, fun h ↦ by norm_num at h⟩⟩,
      (mul_inv_lt_iff₀ hz1_pos).mpr (by simpa using h01), h1⟩

/-- The classical Hartogs matrix defines a bounded open connected monomial polyhedron in
$\mathbb{C}^2$. -/
theorem isMonomialPolyhedronMatrix_hartogsMatrix :
    IsMonomialPolyhedronMatrix hartogsMatrix := by
  refine ⟨isOpen_monomialPolyhedron hartogsMatrix, ?_, ?_⟩
  · rw [monomialPolyhedron_hartogsMatrix]
    let ψ : ℂ × ℂ → EuclideanSpace ℂ (Fin 2) := fun p ↦
      WithLp.toLp 2 fun i ↦ if i = 0 then p.1 * p.2 else p.2
    have hψ_cont : Continuous ψ := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]; fun_prop
      · simp only [hi, ↓reduceIte]; fun_prop
    have hball_conn : IsConnected (ball (0 : ℂ) 1) :=
      ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
    have hpunc_conn : IsConnected (ball (0 : ℂ) 1 \ {0}) := by
      let γ : ℝ × ℝ → ℂ := fun q ↦ (Real.exp q.1 : ℂ) * Complex.exp (q.2 * Complex.I)
      have hγ_cont : Continuous γ := by fun_prop
      have hdom_conn : IsConnected (Iio (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
        isConnected_Iio.prod isConnected_univ
      have himg : γ '' (Iio (0 : ℝ) ×ˢ (univ : Set ℝ)) = ball (0 : ℂ) 1 \ {0} := by
        ext w
        simp only [mem_image, mem_prod, mem_Iio, mem_univ, and_true, Prod.exists, Set.mem_sdiff,
          mem_ball_zero_iff, mem_singleton_iff, γ]
        refine ⟨?_, fun ⟨hw1, hw0⟩ ↦ ?_⟩
        · rintro ⟨r, θ, hr, rfl⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact ⟨Real.exp_lt_one_iff.mpr hr,
            mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero r)) (Complex.exp_ne_zero _)⟩
        · have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
          refine ⟨Real.log ‖w‖, Complex.arg w, Real.log_neg hnw_pos hw1, ?_⟩
          rw [Real.exp_log hnw_pos]
          exact Complex.norm_mul_exp_arg_mul_I w
      rw [← himg]
      exact hdom_conn.image γ hγ_cont.continuousOn
    have himg_ψ : ψ '' (ball (0 : ℂ) 1 ×ˢ (ball (0 : ℂ) 1 \ {0})) =
        {z : EuclideanSpace ℂ (Fin 2) | ‖z 0‖ < ‖z 1‖ ∧ ‖z 1‖ < 1} := by
      ext z
      simp only [mem_image, mem_prod, Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff,
        Prod.exists, mem_ofPred_eq]
      refine ⟨?_, fun ⟨h01, h1⟩ ↦ ?_⟩
      · rintro ⟨u, v, ⟨hu, hv1, hv0⟩, rfl⟩
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        simpa [ψ, norm_mul] using ⟨mul_lt_of_lt_one_left hv_pos hu, hv1⟩
      · have hz1_pos : 0 < ‖z 1‖ := lt_of_le_of_lt (norm_nonneg _) h01
        have hz1_ne : z 1 ≠ 0 := norm_pos_iff.mp hz1_pos
        refine ⟨z 0 / z 1, z 1, ⟨by rwa [norm_div, div_lt_one hz1_pos], h1, hz1_ne⟩, ?_⟩
        ext i; fin_cases i <;> simp [ψ, div_mul_cancel₀ _ hz1_ne]
    rw [← himg_ψ]
    exact (hball_conn.prod hpunc_conn).image ψ hψ_cont.continuousOn
  · refine (isMonomialPolyhedronMatrix_one 2).2.2.subset ?_
    rw [monomialPolyhedron_hartogsMatrix, monomialPolyhedron_one]
    rintro z ⟨h01, h1⟩ j
    fin_cases j
    · exact h01.trans h1
    · exact h1

end MonomialPolyhedron

/-! ### 3. The triangle-weight function $\mathrm{D}_k(r)$, generating series, and symmetries -/

section TriangleWeight

/-- The sequence $\mathrm{D}_k(r)$ ($k, r \in \mathbb{Z}$) defined for $k \ge 1$ by
$\mathrm{D}_k(r) = 1 + r$ on $0 \le r \le k - 1$, $2k - (1 + r)$ on $k \le r \le 2k - 2$, and
$0$ otherwise. -/
def triangleWeight (k r : ℤ) : ℤ :=
  if 0 ≤ r ∧ r ≤ k - 1 then 1 + r
  else if k ≤ r ∧ r ≤ 2 * k - 2 then 2 * k - (1 + r)
  else 0

theorem triangleWeight_def (k r : ℤ) :
    triangleWeight k r =
      if 0 ≤ r ∧ r ≤ k - 1 then 1 + r
      else if k ≤ r ∧ r ≤ 2 * k - 2 then 2 * k - (1 + r)
      else 0 := by
  rfl

theorem triangleWeight_of_lt_zero {k r : ℤ} (hr : r < 0) :
    triangleWeight k r = 0 := by
  rw [triangleWeight_def]
  split_ifs <;> omega

theorem triangleWeight_of_gt {k r : ℤ} (hr : 2 * k - 2 < r) :
    triangleWeight k r = 0 := by
  rw [triangleWeight_def]
  split_ifs <;> omega

theorem triangleWeight_eq_zero_of_not_mem {k r : ℤ} (h : ¬ (0 ≤ r ∧ r ≤ 2 * k - 2)) :
    triangleWeight k r = 0 := by
  rw [triangleWeight_def]
  split_ifs <;> omega

theorem triangleWeight_nonneg (k r : ℤ) : 0 ≤ triangleWeight k r := by
  rw [triangleWeight_def]
  split_ifs <;> omega

@[simp]
theorem triangleWeight_one (r : ℤ) :
    triangleWeight 1 r = if r = 0 then 1 else 0 := by
  rw [triangleWeight_def]
  split_ifs <;> omega

theorem triangleWeight_sub_one {k : ℤ} (hk : 1 ≤ k) :
    triangleWeight k (k - 1) = k := by
  rw [triangleWeight_def]
  split_ifs <;> omega

/-- Reflection symmetry $\mathrm{D}_k(r) = \mathrm{D}_k(2k - 2 - r)$ for all $k \ge 1$ and
$r \in \mathbb{Z}$. -/
theorem triangleWeight_two_mul_sub_two_sub {k : ℤ} (hk : 1 ≤ k) (r : ℤ) :
    triangleWeight k (2 * k - 2 - r) = triangleWeight k r := by
  rw [triangleWeight_def, triangleWeight_def]
  split_ifs <;> omega

/-- Multiplicative dilation identity
$\mathrm{D}_{k_1 k_2}(k_2(r + 1) - 1) = k_2 \mathrm{D}_{k_1}(r)$ for positive integers
$k_1, k_2 \ge 1$ and $r \in \mathbb{Z}$. -/
theorem triangleWeight_mul {k₁ k₂ : ℤ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (r : ℤ) :
    triangleWeight (k₁ * k₂) (k₂ * (r + 1) - 1) = k₂ * triangleWeight k₁ r := by
  rcases lt_or_ge r 0 with hr_neg | hr_nonneg
  · have h1 : k₂ * (r + 1) - 1 < 0 := by nlinarith
    rw [triangleWeight_of_lt_zero h1, triangleWeight_of_lt_zero hr_neg, mul_zero]
  · rcases le_or_gt r (k₁ - 1) with hr_lo | hr_mid
    · have h0 : 0 ≤ k₂ * (r + 1) - 1 := by nlinarith
      have hle : k₂ * (r + 1) - 1 ≤ k₁ * k₂ - 1 := by nlinarith
      rw [triangleWeight_def, triangleWeight_def]
      split_ifs <;> first | omega | ring
    · rcases le_or_gt r (2 * k₁ - 2) with hr_hi | hr_gt
      · have hge : k₁ * k₂ ≤ k₂ * (r + 1) - 1 := by nlinarith
        have hle : k₂ * (r + 1) - 1 ≤ 2 * (k₁ * k₂) - 2 := by nlinarith
        rw [triangleWeight_def, triangleWeight_def]
        split_ifs <;> first | omega | ring
      · have hgt : 2 * (k₁ * k₂) - 2 < k₂ * (r + 1) - 1 := by nlinarith
        rw [triangleWeight_of_gt hgt, triangleWeight_of_gt hr_gt, mul_zero]

/-- Finite polynomial identity $\left(\sum_{j=0}^{k-1} x^j\right)^2 =
\sum_{r \in [0, 2k-2]} \mathrm{D}_k(r) x^r$ for $k \ge 1$ and any $x \in \mathbb{C}$. -/
theorem geom_sum_sq_eq_sum_triangleWeight {k : ℕ} (hk : 1 ≤ k) (x : ℂ) :
    (∑ i ∈ Finset.range k, x ^ i) ^ 2 =
      ∑ r ∈ Finset.Icc (0 : ℤ) (2 * (k : ℤ) - 2), (triangleWeight k r : ℂ) * x ^ r := by
  have hconv : ∀ m : ℕ, 1 ≤ m →
      (∑ i ∈ Finset.range m, x ^ i) ^ 2 =
        ∑ r ∈ Finset.Icc (0 : ℤ) (2 * (m : ℤ) - 2), (triangleWeight m r : ℂ) * x ^ r := by
    intro m hm
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← pow_add]
    have hbij : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, x ^ (i + j)) =
        ∑ s ∈ Finset.range (2 * m - 1),
          ((Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = s)
            (Finset.range m ×ˢ Finset.range m)).card : ℂ) * x ^ s := by
      rw [← Finset.sum_product']
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.range m ×ˢ Finset.range m)
        (t := Finset.range (2 * m - 1))
        (g := fun p : ℕ × ℕ ↦ p.1 + p.2)
        (f := fun p : ℕ × ℕ ↦ x ^ (p.1 + p.2))
        (fun p hp ↦ by
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
          rw [Finset.mem_range]
          omega)
      rw [← hfib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hconst : ∑ p ∈ Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = s)
          (Finset.range m ×ˢ Finset.range m), x ^ (p.1 + p.2) =
          ∑ _p ∈ Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = s)
            (Finset.range m ×ˢ Finset.range m), x ^ s :=
        Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hbij]
    have hcard (s : ℕ) (hs : s < 2 * m - 1) :
        ((Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = s)
          (Finset.range m ×ˢ Finset.range m)).card : ℤ) = triangleWeight m s := by
      have heq : (Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = s)
          (Finset.range m ×ˢ Finset.range m)) =
          (Finset.Icc (s + 1 - m) (min s (m - 1))).image (fun i ↦ (i, s - i)) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
          Finset.mem_Icc, Prod.mk.injEq]
        refine ⟨fun ⟨⟨hi, hj⟩, hij⟩ ↦ ⟨i, ⟨by omega, by omega⟩, rfl, by omega⟩, ?_⟩
        rintro ⟨a, ⟨ha1, ha2⟩, rfl, rfl⟩
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hinj : InjOn (fun i : ℕ ↦ (i, s - i)) (Finset.Icc (s + 1 - m) (min s (m - 1))) :=
        fun a _ b _ h ↦ congrArg Prod.fst h
      rw [heq, Finset.card_image_of_injOn hinj, Nat.card_Icc, triangleWeight_def]
      split_ifs <;> omega
    refine Finset.sum_bij (fun (s : ℕ) _ ↦ (s : ℤ))
      (fun s hs ↦ by simp only [Finset.mem_range] at hs; simp [Finset.mem_Icc]; omega)
      (fun a _ b _ hab ↦ Int.ofNat.inj hab)
      (fun r hr ↦ by
        simp only [Finset.mem_Icc] at hr
        exact ⟨r.natAbs, by simp only [Finset.mem_range]; omega, by omega⟩)
      (fun s hs ↦ by
        simp only [Finset.mem_range] at hs
        rw [← hcard s hs, Int.cast_natCast, zpow_natCast])
  exact hconv k hk

/-- For $k \ge 1$ and $x \in \mathbb{C}$ with $x \neq 1$, the Laurent series
$\sum_{r \in \mathbb{Z}} \mathrm{D}_k(r) x^r$ has finite support and sums to
$((1 - x^k) / (1 - x))^2$. -/
theorem hasSum_triangleWeight_mul_zpow {k : ℕ} (hk : 1 ≤ k) {x : ℂ} (hx : x ≠ 1) :
    HasSum (fun r : ℤ ↦ (triangleWeight k r : ℂ) * x ^ r) (((1 - x ^ k) / (1 - x)) ^ 2) := by
  have hgeom : ∑ i ∈ Finset.range k, x ^ i = (1 - x ^ k) / (1 - x) := by
    rw [geom_sum_eq hx, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [← hgeom, geom_sum_sq_eq_sum_triangleWeight hk x]
  refine hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
  simp only [Finset.mem_Icc] at hr
  rw [triangleWeight_eq_zero_of_not_mem hr, Int.cast_zero, zero_mul]

/-- `tsum` form of the Laurent generating identity for `triangleWeight` when $k \ge 1$ and
$x \neq 1$. -/
theorem tsum_triangleWeight_mul_zpow {k : ℕ} (hk : 1 ≤ k) {x : ℂ} (hx : x ≠ 1) :
    (∑' r : ℤ, (triangleWeight k r : ℂ) * x ^ r) = ((1 - x ^ k) / (1 - x)) ^ 2 :=
  (hasSum_triangleWeight_mul_zpow hk hx).tsum_eq

end TriangleWeight

/-! ### 4. Bergman kernel coefficients $C_B(\nu)$, support bounds, and polynomials -/

section KernelPolynomials

/-- The Bergman kernel numerator coefficient
$C_B(\nu) = \prod_{j=1}^n \mathrm{D}_{\det B}((\nu - 2\mathbbm{1} B_- + \mathbbm{1})
[\mathrm{adj}\, B]_j - 1)$ for $B \in \mathbb{Z}^{n \times n}$ and $\nu \in \mathbb{Z}^n$. -/
def monomialKernelCoeff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (ν : Fin n → ℤ) : ℤ :=
  ∏ j : Fin n,
    triangleWeight B.det
      ((∑ k : Fin n,
          (ν k - 2 * (∑ i : Fin n, (matrixNegPart B i k : ℤ)) + 1) * Matrix.adjugate B k j) - 1)

theorem monomialKernelCoeff_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (ν : Fin n → ℤ) :
    monomialKernelCoeff B ν =
      ∏ j : Fin n,
        triangleWeight B.det
          ((∑ k : Fin n,
              (ν k - 2 * (∑ i : Fin n, (matrixNegPart B i k : ℤ)) + 1) *
                Matrix.adjugate B k j) - 1) := by
  rfl

theorem monomialKernelCoeff_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (ν : Fin n → ℤ) :
    0 ≤ monomialKernelCoeff B ν :=
  Finset.prod_nonneg fun _ _ ↦ triangleWeight_nonneg _ _

/-- The support ceiling quantity
$\xi_j = \left\lceil \frac{1}{\det B} \sum_{k=1}^n |b^k_j| \right\rceil \in \mathbb{Z}$. -/
def monomialSupportBound {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) : ℤ :=
  ⌈((∑ k : Fin n, (matrixAbs B k j : ℚ)) / (B.det : ℚ))⌉

theorem monomialSupportBound_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    monomialSupportBound B j =
      ⌈((∑ k : Fin n, (matrixAbs B k j : ℚ)) / (B.det : ℚ))⌉ := by
  rfl

/-- The $j$-th face binomial $p_j(X) = X^{(b_-)^j} - X^{(b_+)^j}$ in
$\mathbb{C}[X_1, \dots, X_n]$. -/
noncomputable def monomialFaceFactor {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    MvPolynomial (Fin n) ℂ :=
  (∏ k : Fin n, MvPolynomial.X k ^ matrixNegPart B j k) -
    (∏ k : Fin n, MvPolynomial.X k ^ matrixPosPart B j k)

theorem monomialFaceFactor_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    monomialFaceFactor B j =
      (∏ k : Fin n, MvPolynomial.X k ^ matrixNegPart B j k) -
        (∏ k : Fin n, MvPolynomial.X k ^ matrixPosPart B j k) := by
  rfl

@[simp, grind =]
theorem aeval_monomialFaceFactor {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (t : EuclideanSpace ℂ (Fin n)) :
    MvPolynomial.aeval t (monomialFaceFactor B j) =
      vecPow t (matrixNegPart B j) - vecPow t (matrixPosPart B j) := by
  simp [monomialFaceFactor, vecPow]

/-- The Bergman kernel denominator polynomial
$\prod_{j=1}^n (X^{(b_-)^j} - X^{(b_+)^j})^2 \in \mathbb{C}[X_1, \dots, X_n]$. -/
noncomputable def monomialDenominatorPoly {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    MvPolynomial (Fin n) ℂ :=
  ∏ j : Fin n, monomialFaceFactor B j ^ 2

theorem monomialDenominatorPoly_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    monomialDenominatorPoly B = ∏ j : Fin n, monomialFaceFactor B j ^ 2 := by
  rfl

@[simp, grind =]
theorem aeval_monomialDenominatorPoly {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (t : EuclideanSpace ℂ (Fin n)) :
    MvPolynomial.aeval t (monomialDenominatorPoly B) =
      ∏ j : Fin n, (vecPow t (matrixNegPart B j) - vecPow t (matrixPosPart B j)) ^ 2 := by
  rw [monomialDenominatorPoly_def, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_pow, aeval_monomialFaceFactor]

/-- The Bergman kernel numerator polynomial
$\sum_{\nu} C_B(\nu) X^\nu \in \mathbb{C}[X_1, \dots, X_n]$ summed over the ambient natural box
$\nu_j \le 2 \sum_k |b^k_j|$. -/
noncomputable def monomialNumeratorPoly {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ ν ∈ Fintype.piFinset (fun j : Fin n ↦ Finset.range (2 * (∑ k : Fin n, matrixAbs B k j) + 1)),
    MvPolynomial.C (monomialKernelCoeff B (fun j ↦ (ν j : ℤ)) : ℂ) *
      ∏ j : Fin n, MvPolynomial.X j ^ ν j

theorem monomialNumeratorPoly_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    monomialNumeratorPoly B =
      ∑ ν ∈ Fintype.piFinset
          (fun j : Fin n ↦ Finset.range (2 * (∑ k : Fin n, matrixAbs B k j) + 1)),
        MvPolynomial.C (monomialKernelCoeff B (fun j ↦ (ν j : ℤ)) : ℂ) *
          ∏ j : Fin n, MvPolynomial.X j ^ ν j := by
  rfl

@[simp]
theorem aeval_monomialNumeratorPoly {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (t : EuclideanSpace ℂ (Fin n)) :
    MvPolynomial.aeval t (monomialNumeratorPoly B) =
      ∑ ν ∈ Fintype.piFinset
          (fun j : Fin n ↦ Finset.range (2 * (∑ k : Fin n, matrixAbs B k j) + 1)),
        (monomialKernelCoeff B (fun j ↦ (ν j : ℤ)) : ℂ) * vecPow t ν := by
  simp [monomialNumeratorPoly, vecPow]

/-- Strict nonvanishing of each face factor $p_j(p \odot \overline{q})$ for all
$p, q \in \mathcal{U}_B$. -/
theorem aeval_monomialFaceFactor_sesquiProd_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    {p q : EuclideanSpace ℂ (Fin n)} (hp : p ∈ monomialPolyhedron B)
    (hq : q ∈ monomialPolyhedron B) (j : Fin n) :
    MvPolynomial.aeval (sesquiProd p q) (monomialFaceFactor B j) ≠ 0 := by
  rw [aeval_monomialFaceFactor, sub_ne_zero]
  set t := sesquiProd p q
  have ht_neg_ne : vecPow t (matrixNegPart B j) ≠ 0 := by
    rw [vecPow_def]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    by_cases hk0 : matrixNegPart B j k = 0
    · rw [hk0, pow_zero]
      exact one_ne_zero
    · have hlt : B j k < 0 := (matrixNegPart_pos_iff B j k).mp (Nat.pos_of_ne_zero hk0)
      have htk : t k ≠ 0 := by
        rw [sesquiProd_apply]
        exact mul_ne_zero (hp.1 j k hlt) (star_ne_zero.mpr (hq.1 j k hlt))
      exact pow_ne_zero _ htk
  by_cases hpos_zero : ∃ k, 0 < matrixPosPart B j k ∧ t k = 0
  · obtain ⟨k₀, hk₀, htk₀⟩ := hpos_zero
    have hvp0 : vecPow t (matrixPosPart B j) = 0 := by
      rw [vecPow_def]
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [htk₀, zero_pow hk₀.ne'])
    rw [hvp0]
    exact ht_neg_ne
  · push Not at hpos_zero
    intro heq
    have hnorm_eq : ‖vecPow t (matrixPosPart B j)‖ = ‖vecPow t (matrixNegPart B j)‖ := by
      rw [heq]
    have hquot : ‖vecPow t (matrixPosPart B j)‖ / ‖vecPow t (matrixNegPart B j)‖ =
        (∏ k, ‖p k‖ ^ (B j k)) * (∏ k, ‖q k‖ ^ (B j k)) := by
      simp_rw [vecPow_def, Complex.norm_prod, norm_pow, ← Finset.prod_mul_distrib]
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have htk_norm : ‖t k‖ = ‖p k‖ * ‖q k‖ := by simp [t, sesquiProd_apply]
      rcases lt_trichotomy (B j k) 0 with hlt | hzero | hgt
      · have hp0 : matrixPosPart B j k = 0 := by rw [matrixPosPart_apply]; omega
        have hn_eq : (matrixNegPart B j k : ℤ) = -B j k := by
          rw [natCast_matrixNegPart_apply]; omega
        rw [hp0, pow_zero, one_div, ← zpow_natCast, hn_eq, zpow_neg, inv_inv, htk_norm, mul_zpow]
      · simp [hzero]
      · have hn0 : matrixNegPart B j k = 0 := by rw [matrixNegPart_apply]; omega
        have hp_eq : (matrixPosPart B j k : ℤ) = B j k := by
          rw [natCast_matrixPosPart_apply]; omega
        rw [hn0, pow_zero, div_one, ← zpow_natCast, hp_eq, htk_norm, mul_zpow]
    have hpos_den : 0 < ‖vecPow t (matrixNegPart B j)‖ := norm_pos_iff.mpr ht_neg_ne
    have h1 : ‖vecPow t (matrixPosPart B j)‖ / ‖vecPow t (matrixNegPart B j)‖ = 1 := by
      rw [hnorm_eq, div_self hpos_den.ne']
    have hlt1 : (∏ k, ‖p k‖ ^ (B j k)) * (∏ k, ‖q k‖ ^ (B j k)) < 1 := by
      have hp_nn : 0 ≤ ∏ k, ‖p k‖ ^ (B j k) :=
        Finset.prod_nonneg fun k _ ↦ zpow_nonneg (norm_nonneg _) _
      have hq_nn : 0 ≤ ∏ k, ‖q k‖ ^ (B j k) :=
        Finset.prod_nonneg fun k _ ↦ zpow_nonneg (norm_nonneg _) _
      nlinarith [hp.2 j, hq.2 j]
    linarith [hquot.symm.trans h1]

/-- Strict nonvanishing of the Bergman kernel denominator polynomial on
$\mathcal{U}_B \times \mathcal{U}_B$. -/
theorem aeval_monomialDenominatorPoly_sesquiProd_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    {p q : EuclideanSpace ℂ (Fin n)} (hp : p ∈ monomialPolyhedron B)
    (hq : q ∈ monomialPolyhedron B) :
    MvPolynomial.aeval (sesquiProd p q) (monomialDenominatorPoly B) ≠ 0 := by
  rw [monomialDenominatorPoly_def, map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
    rw [map_pow]
    exact pow_ne_zero 2 (aeval_monomialFaceFactor_sesquiProd_ne_zero hp hq j)

end KernelPolynomials

/-! ### 5. Monomial maps $\phi_A$, algebraic/unit tori, and deck subgroups $\Gamma, \Gamma_j$ -/

section MonomialMapAndDeck

/-- The entire *monomial map* $\phi_A : \mathbb{C}^n \to \mathbb{C}^n$ associated to a nonnegative
integer matrix $A \in \mathbb{N}^{n \times n}$, with $j$-th component $\prod_k z_k^{A_{j,k}}$. -/
noncomputable def monomialMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j ↦ vecPow z (A j)

theorem monomialMap_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    monomialMap A z = WithLp.toLp 2 fun j ↦ vecPow z (A j) := by
  rfl

@[simp, grind =]
theorem monomialMap_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    monomialMap A z j = ∏ k, z k ^ A j k := by
  rfl

@[simp]
theorem monomialMap_ones {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    monomialMap A (onesEuclidean n) = onesEuclidean n := by
  ext j; simp

theorem monomialMap_hadamardProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (z w : EuclideanSpace ℂ (Fin n)) :
    monomialMap A (hadamardProd z w) = hadamardProd (monomialMap A z) (monomialMap A w) := by
  ext j; simp [mul_pow, Finset.prod_mul_distrib]

theorem vecPow_monomialMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (z : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℕ) :
    vecPow (monomialMap A z) α = vecPow z (Matrix.vecMul α A) := by
  simp only [vecPow_def, monomialMap_apply, Matrix.vecMul, dotProduct]
  simp_rw [← Finset.prod_pow, ← pow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Nat.mul_comm _ _

theorem monomialMap_comp {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    monomialMap Q (monomialMap P z) = monomialMap (Q * P) z := by
  ext j
  rw [monomialMap_apply, ← vecPow_def, vecPow_monomialMap, monomialMap_apply, ← vecPow_def]
  rfl

/-- Every polynomial monomial map $\phi_A$ ($A \in \mathbb{N}^{n \times n}$) is entire
(`Differentiable ℂ`). -/
theorem differentiable_monomialMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    Differentiable ℂ (monomialMap A) := by
  rw [differentiable_piLp]
  intro j
  simp_rw [monomialMap_apply]
  have hall : ∀ s : Finset (Fin n),
      Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ k ∈ s, z k ^ A j k) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s _ ih =>
      simp_rw [Finset.prod_cons]
      exact (((PiLp.proj 2 (fun _ : Fin n ↦ ℂ) k).differentiable).pow (A j k)).mul ih
  exact hall Finset.univ

/-- The algebraic torus $(\mathbb{C}^*)^n = \{z \in \mathbb{C}^n : \forall k,\; z_k \neq 0\}$. -/
def complexTorus (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | ∀ k, z k ≠ 0}

theorem complexTorus_def (n : ℕ) :
    complexTorus n = {z | ∀ k, z k ≠ 0} := by
  rfl

@[simp, grind =]
theorem mem_complexTorus_iff {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ complexTorus n ↔ ∀ k, z k ≠ 0 := by
  rfl

/-- The unit polytorus $\mathbb{T}^n = \{z \in \mathbb{C}^n : \forall k,\; \|z_k\| = 1\}$. -/
def unitTorus (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | ∀ k, ‖z k‖ = 1}

theorem unitTorus_def (n : ℕ) :
    unitTorus n = {z | ∀ k, ‖z k‖ = 1} := by
  rfl

@[simp, grind =]
theorem mem_unitTorus_iff {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ unitTorus n ↔ ∀ k, ‖z k‖ = 1 := by
  rfl

theorem unitTorus_subset_complexTorus (n : ℕ) :
    unitTorus n ⊆ complexTorus n :=
  fun _ hz k hk0 ↦ by have h1 := hz k; rw [hk0, norm_zero] at h1; exact zero_ne_one h1

theorem mapsTo_monomialMap_complexTorus {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    MapsTo (monomialMap A) (complexTorus n) (complexTorus n) := by
  intro z hz j
  rw [monomialMap_apply]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hz k)

/-- Canonical embedding `(Fin n → Circle) → EuclideanSpace ℂ (Fin n)`. -/
noncomputable def circleToEuclidean {n : ℕ} (γ : Fin n → Circle) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun k ↦ (γ k : ℂ)

theorem circleToEuclidean_def {n : ℕ} (γ : Fin n → Circle) :
    circleToEuclidean γ = WithLp.toLp 2 fun k ↦ (γ k : ℂ) := by
  rfl

@[simp, grind =]
theorem circleToEuclidean_apply {n : ℕ} (γ : Fin n → Circle) (k : Fin n) :
    circleToEuclidean γ k = (γ k : ℂ) := by
  rfl

@[simp]
theorem circleToEuclidean_one (n : ℕ) :
    circleToEuclidean (1 : Fin n → Circle) = onesEuclidean n := by
  ext k; simp

@[simp]
theorem circleToEuclidean_mul {n : ℕ} (α β : Fin n → Circle) :
    circleToEuclidean (α * β) = hadamardProd (circleToEuclidean α) (circleToEuclidean β) := by
  ext k; simp

theorem circleToEuclidean_injective (n : ℕ) :
    Function.Injective (circleToEuclidean (n := n)) := by
  intro α β h
  ext k
  exact congrArg (fun z : EuclideanSpace ℂ (Fin n) ↦ z k) h

theorem circleToEuclidean_mem_unitTorus {n : ℕ} (γ : Fin n → Circle) :
    circleToEuclidean γ ∈ unitTorus n :=
  fun k ↦ Circle.norm_coe (γ k)

/-- The deck locus $\Gamma = \{\gamma \in \mathbb{T}^n : \gamma^A = \mathbbm{1}^T\} \subset
\mathbb{C}^n$. -/
def monomialDeckSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {γ ∈ unitTorus n | monomialMap A γ = onesEuclidean n}

theorem monomialDeckSet_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    monomialDeckSet A = {γ ∈ unitTorus n | monomialMap A γ = onesEuclidean n} := by
  rfl

@[simp, grind =]
theorem mem_monomialDeckSet_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    {γ : EuclideanSpace ℂ (Fin n)} :
    γ ∈ monomialDeckSet A ↔ γ ∈ unitTorus n ∧ monomialMap A γ = onesEuclidean n := by
  rfl

/-- The deck subgroup $\Gamma \le \mathbb{T}^n$ (`Subgroup (Fin n → Circle)`) of a monomial map
$\phi_A$. -/
def monomialDeckSubgroup {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Subgroup (Fin n → Circle) where
  carrier := {γ | monomialMap A (circleToEuclidean γ) = onesEuclidean n}
  one_mem' := by simp
  mul_mem' {α β} hα hβ := by
    change monomialMap A (circleToEuclidean (α * β)) = onesEuclidean n
    rw [circleToEuclidean_mul, monomialMap_hadamardProd, hα, hβ, hadamardProd_ones_left]
  inv_mem' {α} hα := by
    have hmul : hadamardProd (monomialMap A (circleToEuclidean α⁻¹))
        (monomialMap A (circleToEuclidean α)) = onesEuclidean n := by
      rw [← monomialMap_hadamardProd, ← circleToEuclidean_mul, inv_mul_cancel,
        circleToEuclidean_one, monomialMap_ones]
    rw [hα, hadamardProd_ones_right] at hmul
    exact hmul

@[simp, grind =]
theorem mem_monomialDeckSubgroup_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    {γ : Fin n → Circle} :
    γ ∈ monomialDeckSubgroup A ↔ monomialMap A (circleToEuclidean γ) = onesEuclidean n := by
  rfl

theorem image_circleToEuclidean_monomialDeckSubgroup {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    circleToEuclidean '' (monomialDeckSubgroup A : Set (Fin n → Circle)) = monomialDeckSet A := by
  ext z
  refine ⟨?_, fun ⟨hzT, hzA⟩ ↦ ?_⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨circleToEuclidean_mem_unitTorus γ, hγ⟩
  · let γ : Fin n → Circle := fun k ↦ ⟨z k, mem_sphere_zero_iff_norm.mpr (hzT k)⟩
    have hγz : circleToEuclidean γ = z := by ext k; rfl
    refine ⟨γ, ?_, hγz⟩
    rw [SetLike.mem_coe, mem_monomialDeckSubgroup_iff, hγz]
    exact hzA

/-- Bijection between the subgroup carrier `monomialDeckSubgroup A` and `monomialDeckSet A`. -/
noncomputable def monomialDeckSubgroupEquivSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    monomialDeckSubgroup A ≃ monomialDeckSet A :=
  Equiv.ofBijective
    (fun γ ↦ ⟨circleToEuclidean γ.1, circleToEuclidean_mem_unitTorus γ.1, γ.2⟩)
    ⟨fun α β h ↦ Subtype.ext (circleToEuclidean_injective n (congrArg Subtype.val h)),
      fun z ↦ by
        let γ : Fin n → Circle := fun k ↦ ⟨z.1 k, mem_sphere_zero_iff_norm.mpr (z.2.1 k)⟩
        have hγz : circleToEuclidean γ = z.1 := by ext k; rfl
        exact ⟨⟨γ, by rw [mem_monomialDeckSubgroup_iff, hγz]; exact z.2.2⟩,
          Subtype.ext hγz⟩⟩

@[simp]
theorem monomialDeckSubgroupEquivSet_coe {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (γ : monomialDeckSubgroup A) :
    ((monomialDeckSubgroupEquivSet A γ : monomialDeckSet A) : EuclideanSpace ℂ (Fin n)) =
      circleToEuclidean γ.1 := by
  rfl

/-- Coordinatewise Hadamard `MulAction` of `monomialDeckSubgroup A` on
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable instance instMulActionMonomialDeckSubgroup {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    MulAction (monomialDeckSubgroup A) (EuclideanSpace ℂ (Fin n)) where
  smul γ z := hadamardProd (circleToEuclidean γ.1) z
  one_smul z := by change hadamardProd (circleToEuclidean 1) z = z; simp
  mul_smul α β z := by
    change hadamardProd (circleToEuclidean (α.1 * β.1)) z =
      hadamardProd (circleToEuclidean α.1) (hadamardProd (circleToEuclidean β.1) z)
    rw [circleToEuclidean_mul, hadamardProd_assoc]

@[grind =]
theorem monomialDeckSubgroup_smul_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (γ : monomialDeckSubgroup A) (z : EuclideanSpace ℂ (Fin n)) :
    γ • z = hadamardProd (circleToEuclidean γ.1) z := by
  rfl

@[simp]
theorem monomialMap_smul_deck {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (γ : monomialDeckSubgroup A) (z : EuclideanSpace ℂ (Fin n)) :
    monomialMap A (γ • z) = monomialMap A z := by
  rw [monomialDeckSubgroup_smul_def, monomialMap_hadamardProd, γ.2, hadamardProd_ones_left]

/-- The $j$-th coordinate projection subgroup $\Gamma_j \le \mathbb{T}$. -/
noncomputable def monomialDeckProj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) :
    Subgroup Circle :=
  (monomialDeckSubgroup A).map (Pi.evalMonoidHom (fun _ : Fin n ↦ Circle) j)

theorem monomialDeckProj_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) :
    monomialDeckProj A j =
      (monomialDeckSubgroup A).map (Pi.evalMonoidHom (fun _ : Fin n ↦ Circle) j) := by
  rfl

@[simp, grind =]
theorem mem_monomialDeckProj_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} {j : Fin n} {u : Circle} :
    u ∈ monomialDeckProj A j ↔ ∃ γ ∈ monomialDeckSubgroup A, γ j = u := by
  rfl

end MonomialMapAndDeck

end Papers.arxiv_2308_05834
