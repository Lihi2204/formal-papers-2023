module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myungho Kim, SungSoon Kim, "Modified
   Ariki-Koike algebra and Yokounuma-Hecke like relations", arXiv:2308.10387,
   https://arxiv.org/abs/2308.10387, DOI: https://doi.org/10.1007/s10468-024-10286-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Vandermonde Determinants and Lagrange Interpolation Polynomials

This module establishes the Vandermonde determinant invertibility properties, Lagrange
interpolation basis polynomials, the scaled interpolation polynomials $F_c(X) \in R[X]$ from
Section 2 of `arXiv:2308.10387`, their uniqueness over arbitrary commutative rings $R$ when
$\Delta = \prod_{i > j} (u_i - u_j) \in R^\times$, the Vandermonde adjugate coefficient identity,
and the elementary symmetric polynomial expansion of the nodal polynomial.

## Main declarations

- `Papers.arxiv_2308_10387.vandermondeDet`: the Vandermonde determinant
  $\Delta = \prod_{i < j} (u_j - u_i)$.
- `Papers.arxiv_2308_10387.lagrangeBasisPoly`: the Lagrange interpolation basis polynomials
  $\prod_{j \ne c} (u_c - u_j)^{-1} (X - u_j) \in R[X]$.
- `Papers.arxiv_2308_10387.interpPoly`: the scaled interpolation polynomials
  $F_c(X) \in R[X]$ uniquely determined by $\deg(F_c) \le r - 1$ and
  $F_c(u_{c'}) = \delta_{c, c'} \Delta$, together with `interpPoly_coeff_matrix_eq_adjugate`.
- `Papers.arxiv_2308_10387.esymmVal`, `Papers.arxiv_2308_10387.prod_X_sub_C_eq_sum_esymmVal`:
  expansion of $\prod_{m=1}^r (X - u_m)$ via elementary symmetric polynomials $\sigma_j(u)$.

## Source correspondence

- `arXiv:2308.10387`, Section 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10387

open Polynomial MvPolynomial Matrix

section VandermondeAndInterpolation

variable {R : Type*} [CommRing R] {r : ℕ}

/-- The Vandermonde determinant $\Delta = \prod_{i < j} (u_j - u_i) = \prod_{j > i} (u_j - u_i)$
of the parameter tuple $u : \mathrm{Fin}\ r \to R$. -/
def vandermondeDet (u : Fin r → R) : R :=
  (Matrix.vandermonde u).det

theorem vandermondeDet_def (u : Fin r → R) :
    vandermondeDet u = (Matrix.vandermonde u).det := by
  rfl

theorem vandermondeDet_eq_prod (u : Fin r → R) :
    vandermondeDet u = ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (u j - u i) := by
  rw [vandermondeDet_def, Matrix.det_vandermonde]

/-- Every pairwise difference $u_i - u_j$ ($i \ne j$) divides $\pm \Delta$ and is therefore a
unit whenever $\Delta$ is a unit in $R$. -/
theorem isUnit_sub_of_isUnit_vandermondeDet {u : Fin r → R}
    (hΔ : IsUnit (vandermondeDet u)) {i j : Fin r} (hij : i ≠ j) :
    IsUnit (u i - u j) := by
  rw [vandermondeDet_eq_prod] at hΔ
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 : IsUnit (∏ k ∈ Finset.Ioi i, (u k - u i)) :=
      isUnit_of_mul_isUnit_left (by
        have := Finset.mul_prod_erase Finset.univ (fun a ↦ ∏ k ∈ Finset.Ioi a, (u k - u a))
          (Finset.mem_univ i)
        rwa [← this] at hΔ)
    have h2 : IsUnit (u j - u i) :=
      isUnit_of_mul_isUnit_left (by
        have := Finset.mul_prod_erase (Finset.Ioi i) (fun k ↦ u k - u i)
          (Finset.mem_Ioi.mpr hlt)
        rwa [← this] at h1)
    have : u i - u j = -(u j - u i) := by ring
    rw [this]
    exact h2.neg
  · have h1 : IsUnit (∏ k ∈ Finset.Ioi j, (u k - u j)) :=
      isUnit_of_mul_isUnit_left (by
        have := Finset.mul_prod_erase Finset.univ (fun a ↦ ∏ k ∈ Finset.Ioi a, (u k - u a))
          (Finset.mem_univ j)
        rwa [← this] at hΔ)
    exact isUnit_of_mul_isUnit_left (by
      have := Finset.mul_prod_erase (Finset.Ioi j) (fun k ↦ u k - u j)
        (Finset.mem_Ioi.mpr hgt)
      rwa [← this] at h1)

/-- Canonical unit witness for $u_i - u_j$ when $i \ne j$ and $\Delta \in R^\times$. -/
noncomputable def subUnit {u : Fin r → R} (hΔ : IsUnit (vandermondeDet u))
    {i j : Fin r} (hij : i ≠ j) : Rˣ :=
  (isUnit_sub_of_isUnit_vandermondeDet hΔ hij).unit

@[simp]
theorem coe_subUnit {u : Fin r → R} (hΔ : IsUnit (vandermondeDet u))
    {i j : Fin r} (hij : i ≠ j) :
    (subUnit hΔ hij : R) = u i - u j := by
  exact IsUnit.unit_spec _

@[simp]
theorem mul_inv_subUnit {u : Fin r → R} (hΔ : IsUnit (vandermondeDet u))
    {i j : Fin r} (hij : i ≠ j) :
    (u i - u j) * ↑(subUnit hΔ hij)⁻¹ = 1 := by
  have h := Units.mul_inv (subUnit hΔ hij)
  rwa [coe_subUnit] at h

@[simp]
theorem inv_subUnit_mul {u : Fin r → R} (hΔ : IsUnit (vandermondeDet u))
    {i j : Fin r} (hij : i ≠ j) :
    (↑(subUnit hΔ hij)⁻¹ : R) * (u i - u j) = 1 := by
  rw [mul_comm, mul_inv_subUnit]

/-- Multiplying a vector by the Vandermonde matrix is injective when $\Delta \in R^\times$. -/
theorem vandermonde_mulVec_eq_zero {u : Fin r → R} (hΔ : IsUnit (vandermondeDet u))
    {v : Fin r → R} (hv : Matrix.vandermonde u *ᵥ v = 0) :
    v = 0 := by
  have hadj := congrArg ((Matrix.vandermonde u).adjugate *ᵥ ·) hv
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, ← vandermondeDet_def] at hadj
  ext j
  have hj := congrFun hadj j
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Pi.zero_apply] at hj
  have hcancel := congrArg ((↑hΔ.unit⁻¹ : R) * ·) hj
  simpa [← mul_assoc, Units.inv_mul_eq_iff_eq_mul] using hcancel

/-- A polynomial of degree strictly less than $r$ over a commutative ring $R$ that vanishes at
$r$ nodes with invertible Vandermonde determinant is identically zero. -/
theorem eq_zero_of_natDegree_lt_of_eval_eq_zero {u : Fin r → R}
    (hΔ : IsUnit (vandermondeDet u)) {P : R[X]}
    (hdeg : P = 0 ∨ P.natDegree < r) (heval : ∀ c : Fin r, P.eval (u c) = 0) :
    P = 0 := by
  rcases hdeg with rfl | hdeg
  · rfl
  have hvec : Matrix.vandermonde u *ᵥ (fun j : Fin r ↦ P.coeff j) = 0 := by
    ext c
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    rw [← heval c, Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hcoeff := vandermonde_mulVec_eq_zero hΔ hvec
  ext m
  simp only [Polynomial.coeff_zero]
  by_cases hm : m < r
  · exact congrFun hcoeff ⟨m, hm⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (not_lt.mp hm))

/-- Two polynomials in $R[X]$ of degree strictly less than $r$ agreeing at $u_0, \ldots, u_{r-1}$
are equal whenever $\Delta \in R^\times$. -/
theorem eq_of_natDegree_lt_of_eval_eq {u : Fin r → R}
    (hΔ : IsUnit (vandermondeDet u)) {P Q : R[X]}
    (hP : P = 0 ∨ P.natDegree < r) (hQ : Q = 0 ∨ Q.natDegree < r)
    (heval : ∀ c : Fin r, P.eval (u c) = Q.eval (u c)) :
    P = Q := by
  suffices P - Q = 0 from sub_eq_zero.mp this
  apply eq_zero_of_natDegree_lt_of_eval_eq_zero hΔ
  · by_cases hPQ : P - Q = 0
    · exact Or.inl hPQ
    · right
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le P Q) (max_lt ?_ ?_)
      · rcases hP with rfl | hP'
        · rcases hQ with rfl | hQ'
          · exact absurd (sub_self 0) hPQ
          · simpa using lt_of_le_of_lt (Nat.zero_le _) hQ'
        · exact hP'
      · rcases hQ with rfl | hQ'
        · rcases hP with rfl | hP'
          · exact absurd (sub_self 0) hPQ
          · simpa using lt_of_le_of_lt (Nat.zero_le _) hP'
        · exact hQ'
  · intro c
    simp [heval c]

/-- Monic nodal polynomial $\prod_{j \ne c} (X - u_j) \in R[X]$ omitting node $c$. -/
noncomputable def nodalErase (u : Fin r → R) (c : Fin r) : R[X] :=
  ∏ j ∈ Finset.univ.erase c, (Polynomial.X - Polynomial.C (u j))

theorem nodalErase_def (u : Fin r → R) (c : Fin r) :
    nodalErase u c = ∏ j ∈ Finset.univ.erase c, (Polynomial.X - Polynomial.C (u j)) := by
  rfl

theorem monic_nodalErase (u : Fin r → R) (c : Fin r) :
    (nodalErase u c).Monic := by
  rw [nodalErase_def]
  exact Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (u j)

theorem natDegree_nodalErase [Nontrivial R] (u : Fin r → R) (c : Fin r) :
    (nodalErase u c).natDegree = r - 1 := by
  rw [nodalErase_def,
    Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (u j)]
  simp [Finset.card_erase_of_mem (Finset.mem_univ c)]

theorem natDegree_nodalErase_le (u : Fin r → R) (c : Fin r) :
    (nodalErase u c).natDegree ≤ r - 1 := by
  nontriviality R
  exact (natDegree_nodalErase u c).le

theorem eval_nodalErase_self (u : Fin r → R) (c : Fin r) :
    (nodalErase u c).eval (u c) = ∏ j ∈ Finset.univ.erase c, (u c - u j) := by
  simp [nodalErase_def, Polynomial.eval_prod]

theorem eval_nodalErase_of_ne (u : Fin r → R) {c c' : Fin r} (hne : c ≠ c') :
    (nodalErase u c).eval (u c') = 0 := by
  rw [nodalErase_def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c'⟩) (by simp)

theorem isUnit_eval_nodalErase_self {u : Fin r → R} (hΔ : IsUnit (vandermondeDet u)) (c : Fin r) :
    IsUnit ((nodalErase u c).eval (u c)) := by
  rw [eval_nodalErase_self]
  exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun j hj ↦
    isUnit_sub_of_isUnit_vandermondeDet hΔ (Finset.ne_of_mem_erase hj).symm

/-- Unit witness for $\prod_{j \ne c} (u_c - u_j)$ when $\Delta \in R^\times$. -/
noncomputable def nodalEraseUnit {u : Fin r → R} (hΔ : IsUnit (vandermondeDet u))
    (c : Fin r) : Rˣ :=
  (isUnit_eval_nodalErase_self hΔ c).unit

@[simp]
theorem coe_nodalEraseUnit {u : Fin r → R} (hΔ : IsUnit (vandermondeDet u)) (c : Fin r) :
    (nodalEraseUnit hΔ c : R) = ∏ j ∈ Finset.univ.erase c, (u c - u j) := by
  rw [← eval_nodalErase_self]
  exact IsUnit.unit_spec _

/-- The $c$-th Lagrange basis polynomial
$\prod_{j \ne c} (u_c - u_j)^{-1} (X - u_j) \in R[X]$. -/
noncomputable def lagrangeBasisPoly (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (c : Fin r) : R[X] :=
  Polynomial.C (↑(nodalEraseUnit hΔ c)⁻¹ : R) * nodalErase u c

theorem lagrangeBasisPoly_def (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (c : Fin r) :
    lagrangeBasisPoly u hΔ c =
      Polynomial.C (↑(nodalEraseUnit hΔ c)⁻¹ : R) * nodalErase u c := by
  rfl

/-- Product expansion of `lagrangeBasisPoly` matching
$\prod_{j \ne c} \frac{X - u_j}{u_c - u_j}$. -/
theorem lagrangeBasisPoly_eq_prod (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (c : Fin r) :
    lagrangeBasisPoly u hΔ c =
      ∏ j ∈ (Finset.univ.erase c).attach,
        Polynomial.C (↑(subUnit hΔ (Finset.ne_of_mem_erase j.2).symm)⁻¹ : R) *
          (Polynomial.X - Polynomial.C (u j.1)) := by
  rw [lagrangeBasisPoly_def, nodalErase_def, Finset.prod_mul_distrib]
  congr 1
  · rw [← map_prod Polynomial.C]
    congr 1
    symm
    apply Units.eq_inv_of_mul_eq_one_left
    rw [coe_nodalEraseUnit, ← Finset.prod_attach (Finset.univ.erase c) (fun j ↦ u c - u j),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ mul_inv_subUnit hΔ _
  · exact (Finset.prod_attach (Finset.univ.erase c) fun j ↦ Polynomial.X - Polynomial.C (u j)).symm

@[simp]
theorem eval_lagrangeBasisPoly (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (c c' : Fin r) :
    (lagrangeBasisPoly u hΔ c).eval (u c') = if c = c' then 1 else 0 := by
  rw [lagrangeBasisPoly_def, Polynomial.eval_mul, Polynomial.eval_C]
  split_ifs with hcc'
  · subst hcc'
    have h := Units.inv_mul (nodalEraseUnit hΔ c)
    rwa [coe_nodalEraseUnit, ← eval_nodalErase_self] at h
  · rw [eval_nodalErase_of_ne u hcc', mul_zero]

theorem natDegree_lagrangeBasisPoly_le (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (c : Fin r) :
    (lagrangeBasisPoly u hΔ c).natDegree ≤ r - 1 := by
  rw [lagrangeBasisPoly_def]
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) (natDegree_nodalErase_le u c)

theorem natDegree_lagrangeBasisPoly_lt (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (c : Fin r) :
    (lagrangeBasisPoly u hΔ c).natDegree < r := by
  have hr : 0 < r := c.pos
  exact lt_of_le_of_lt (natDegree_lagrangeBasisPoly_le u hΔ c) (by omega)

/-- Partition of unity $\sum_{c=1}^r L_c(X) = 1$ in $R[X]$. -/
theorem sum_lagrangeBasisPoly [NeZero r] (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) :
    ∑ c : Fin r, lagrangeBasisPoly u hΔ c = 1 := by
  have hr : 0 < r := NeZero.pos r
  refine eq_of_natDegree_lt_of_eval_eq hΔ (Or.inr ?_) (Or.inr ?_) ?_
  · exact lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
      ((Finset.sup_lt_iff hr).mpr fun c _ ↦ natDegree_lagrangeBasisPoly_lt u hΔ c)
  · simpa using hr
  · intro c'
    change Polynomial.evalRingHom (u c') (∑ c : Fin r, lagrangeBasisPoly u hΔ c) = _
    rw [map_sum]
    simp

/-- The scaled Lagrange interpolation polynomial $F_c(X) \in R[X]$ satisfying
$\deg(F_c) \le r - 1$ and $F_c(u_{c'}) = \delta_{c, c'} \Delta$. -/
noncomputable def interpPoly (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (c : Fin r) : R[X] :=
  Polynomial.C (vandermondeDet u) * lagrangeBasisPoly u hΔ c

theorem interpPoly_def (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (c : Fin r) :
    interpPoly u hΔ c = Polynomial.C (vandermondeDet u) * lagrangeBasisPoly u hΔ c := by
  rfl

@[simp]
theorem eval_interpPoly (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (c c' : Fin r) :
    (interpPoly u hΔ c).eval (u c') = if c = c' then vandermondeDet u else 0 := by
  simp [interpPoly_def, mul_ite]

theorem natDegree_interpPoly_le (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (c : Fin r) :
    (interpPoly u hΔ c).natDegree ≤ r - 1 := by
  rw [interpPoly_def]
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) (natDegree_lagrangeBasisPoly_le u hΔ c)

theorem natDegree_interpPoly [Nontrivial R] (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (c : Fin r) :
    (interpPoly u hΔ c).natDegree = r - 1 := by
  refine le_antisymm (natDegree_interpPoly_le u hΔ c) ?_
  apply Polynomial.le_natDegree_of_ne_zero
  rw [interpPoly_def, lagrangeBasisPoly_def, ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul, ← natDegree_nodalErase u c, Polynomial.coeff_natDegree,
    (monic_nodalErase u c).leadingCoeff, mul_one]
  exact (hΔ.mul (Units.isUnit _)).ne_zero

/-- Uniqueness of $F_c(X) \in R[X]$ determined by $\deg(F_c) < r$ and
$F_c(u_{c'}) = \delta_{c, c'} \Delta$. -/
theorem eq_interpPoly_of_natDegree_lt_of_eval {u : Fin r → R} (hΔ : IsUnit (vandermondeDet u))
    (c : Fin r) {P : R[X]} (hdeg : P = 0 ∨ P.natDegree < r)
    (heval : ∀ c' : Fin r, P.eval (u c') = if c = c' then vandermondeDet u else 0) :
    P = interpPoly u hΔ c := by
  refine eq_of_natDegree_lt_of_eval_eq hΔ hdeg (Or.inr ?_) fun c' ↦ by
    rw [heval c', eval_interpPoly]
  exact lt_of_le_of_lt (natDegree_interpPoly_le u hΔ c) (by have := c.pos; omega)

/-- The coefficient matrix $H(u)_{c, j} = [X^j] F_c(X)$ equals the adjugate of the Vandermonde
matrix $V(u)_{j, c'} = u_{c'}^j$. -/
theorem interpPoly_coeff_matrix_eq_adjugate {u : Fin r → R} (hΔ : IsUnit (vandermondeDet u)) :
    Matrix.of (fun c j : Fin r ↦ (interpPoly u hΔ c).coeff j) =
      ((Matrix.vandermonde u)ᵀ).adjugate := by
  let H : Matrix (Fin r) (Fin r) R := Matrix.of fun c j : Fin r ↦ (interpPoly u hΔ c).coeff j
  let V : Matrix (Fin r) (Fin r) R := (Matrix.vandermonde u)ᵀ
  have hHV : H * V = vandermondeDet u • (1 : Matrix (Fin r) (Fin r) R) := by
    ext c c'
    simp only [H, V, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    have hdeg : (interpPoly u hΔ c).natDegree < r :=
      lt_of_le_of_lt (natDegree_interpPoly_le u hΔ c) (by have := c.pos; omega)
    rw [← eval_interpPoly u hΔ c c', Polynomial.eval_eq_sum_range' hdeg,
      ← Fin.sum_univ_eq_sum_range]
  have hAdj : V.adjugate * V = vandermondeDet u • (1 : Matrix (Fin r) (Fin r) R) := by
    rw [Matrix.adjugate_mul, Matrix.det_transpose, ← vandermondeDet_def]
  have hdiff : (H - V.adjugate) * V = 0 := by
    rw [Matrix.sub_mul, hHV, hAdj, sub_self]
  have hmul := congrArg (· * V.adjugate) hdiff
  rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.det_transpose, ← vandermondeDet_def,
    Matrix.mul_smul, Matrix.mul_one, Matrix.zero_mul] at hmul
  have hzero : H - V.adjugate = 0 := by
    have hcancel := congrArg ((↑hΔ.unit⁻¹ : R) • ·) hmul
    simpa [smul_smul, Units.inv_mul_eq_iff_eq_mul] using hcancel
  exact sub_eq_zero.mp hzero

/-- Evaluation of the $m$-th elementary symmetric polynomial $\sigma_m(u_1, \ldots, u_r)$. -/
noncomputable def esymmVal (u : Fin r → R) (m : ℕ) : R :=
  MvPolynomial.aeval u (MvPolynomial.esymm (Fin r) R m)

theorem esymmVal_def (u : Fin r → R) (m : ℕ) :
    esymmVal u m = MvPolynomial.aeval u (MvPolynomial.esymm (Fin r) R m) := by
  rfl

@[simp]
theorem esymmVal_zero (u : Fin r → R) : esymmVal u 0 = 1 := by
  simp [esymmVal_def]

theorem esymmVal_card (u : Fin r → R) : esymmVal u r = ∏ i : Fin r, u i := by
  rw [esymmVal_def, MvPolynomial.esymm_eq_sum_monomial]
  have hpow : Finset.powersetCard r (Finset.univ : Finset (Fin r)) = {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hc ↦ Finset.eq_of_subset_of_card_le (Finset.subset_univ s) (by simp [hc]),
      fun h ↦ by simp [h]⟩
  rw [hpow, Finset.sum_singleton, MvPolynomial.aeval_monomial, map_one, one_mul]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsum : (∑ j : Fin r, Finsupp.single j (1 : ℕ)) i = 1 := by
    simp [Finsupp.single_apply]
  rw [hsum, pow_one]

theorem esymmVal_eq_zero_of_gt (u : Fin r → R) {m : ℕ} (hm : r < m) : esymmVal u m = 0 := by
  rw [esymmVal_def, MvPolynomial.esymm_eq_sum_monomial]
  have hemp : Finset.powersetCard m (Finset.univ : Finset (Fin r)) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa using hm)
  simp [hemp]

/-- Expansion of the nodal polynomial $\prod_{m=1}^r (X - u_m)$ in terms of elementary symmetric
polynomials $\sigma_m(u)$. -/
theorem prod_X_sub_C_eq_sum_esymmVal (u : Fin r → R) :
    ∏ m : Fin r, (Polynomial.X - Polynomial.C (u m)) =
      ∑ j ∈ Finset.range (r + 1),
        Polynomial.C ((-1 : R) ^ j * esymmVal u j) * Polynomial.X ^ (r - j) := by
  classical
  have hsub : ∀ m : Fin r,
      Polynomial.X - Polynomial.C (u m) = Polynomial.C (-u m) + Polynomial.X := fun m ↦ by
    rw [sub_eq_add_neg, map_neg, add_comm]
  simp_rw [hsub, Finset.prod_add]
  rw [Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hterm : ∀ s ∈ Finset.powersetCard j (Finset.univ : Finset (Fin r)),
      (∏ m ∈ s, Polynomial.C (-u m)) * (∏ _m ∈ Finset.univ \ s, (Polynomial.X : R[X])) =
        Polynomial.C ((-1 : R) ^ j * ∏ m ∈ s, u m) * Polynomial.X ^ (r - j) := by
    intro s hs
    have hcard : s.card = j := (Finset.mem_powersetCard.mp hs).2
    have hsdiff : (Finset.univ \ s).card = r - j := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin,
        hcard]
    rw [Finset.prod_const, hsdiff, ← map_prod]
    congr 2
    calc
      ∏ m ∈ s, -u m = ∏ m ∈ s, (-1 : R) * u m := by simp
      _ = (∏ _m ∈ s, (-1 : R)) * ∏ m ∈ s, u m := Finset.prod_mul_distrib
      _ = (-1 : R) ^ j * ∏ m ∈ s, u m := by rw [Finset.prod_const, hcard]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, ← Finset.mul_sum]
  have hesymm :
      ∑ s ∈ Finset.powersetCard j (Finset.univ : Finset (Fin r)), (∏ m ∈ s, u m) =
        esymmVal u j := by
    rw [esymmVal_def, MvPolynomial.esymm_eq_sum_monomial, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    have hsplit : ∏ i : Fin r, u i ^ ((∑ k ∈ s, Finsupp.single k (1 : ℕ)) i) =
        ∏ i ∈ s, u i := by
      rw [← Finset.prod_subset (s.subset_univ)]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have h1 : (∑ k ∈ s, Finsupp.single k (1 : ℕ)) i = 1 := by
          simp [Finsupp.single_apply, hi]
        rw [h1, pow_one]
      · intro i _ hi
        have h0 : (∑ k ∈ s, Finsupp.single k (1 : ℕ)) i = 0 := by
          simp [Finsupp.single_apply, hi]
        rw [h0, pow_zero]
    exact hsplit.symm
  rw [hesymm]

end VandermondeAndInterpolation

end Papers.arxiv_2308_10387
