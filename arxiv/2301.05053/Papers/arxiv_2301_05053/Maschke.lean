module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Merzel, "$G$-circulant Matrices and the
   Classical Maschke Theorem", arXiv:2301.05053, https://arxiv.org/abs/2301.05053. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Jacobson.Ideal

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# $G$-Circulant Matrices and the Classical Maschke Theorem

This module formalizes Jon Merzel's note *"G-circulant Matrices and the Classical Maschke
Theorem"* (`arXiv:2301.05053`, `main.tex`) in Lean with standard
axioms.

Given a finite group $G = \{g_1, \dots, g_n\}$ and a field $k$, the right regular representation
sends each $g \in G$ to the $n \times n$ Kronecker-delta permutation matrix $A^g_{i, j} =
\delta_{g_i g, g_j}$. The $k$-span of $\{A^g \mid g \in G\}$ forms the subalgebra of $G$-circulant
matrices in $M_{n, n}(k)$—characterized entrywise by $A_{i, j} = A_{l, m}$ whenever
$g_i^{-1} g_j = g_l^{-1} g_m$, and specializing to classical circulant matrices when $G$ is
cyclic—and is isomorphic as a $k$-algebra to the group ring $k[G]$. Combining an elementary
polynomial proof that every element of the Jacobson radical of a finite-dimensional $k$-algebra is
nilpotent with the trace identity $\mathrm{trace}(B) = n a_1$ on $G$-circulant matrices shows that
$\mathrm{rad}(k[G]) = 0$, and hence that $k[G]$ is semisimple whenever $\mathrm{char}(k) \nmid |G|$.

Every theorem in this module is proved from scratch without importing Mathlib's Maschke module.

## Main declarations

1. **Elementary nilpotency of the Jacobson radical of finite-dimensional algebras**:
   - `Papers.arxiv_2301_05053.isUnit_add_mul_of_mem_jacobson`: if $\alpha \in \mathrm{rad}(R)$
     and $u \in R$ is a unit, then $u + \alpha b$ is a unit for every $b \in R$.
   - `Papers.arxiv_2301_05053.isUnit_aeval_of_mem_jacobson_of_eval_ne_zero`: if
     $\alpha \in \mathrm{rad}(R)$ and $f \in k[X]$ satisfies $f(0) \neq 0$, then $f(\alpha)$ is a
     unit in $R$.
   - `Papers.arxiv_2301_05053.exists_aeval_eq_zero_of_finiteDimensional`: every element of a
     finite-dimensional $k$-algebra is annihilated by a nonzero polynomial in $k[X]$.
   - `Papers.arxiv_2301_05053.exists_pow_eq_zero_of_mem_jacobson_of_finiteDimensional` and
     `Papers.arxiv_2301_05053.isNilpotent_of_mem_jacobson_of_finiteDimensional`: every element
     $\alpha \in \mathrm{rad}(R)$ of a finite-dimensional $k$-algebra satisfies $\alpha^m = 0$ for
     some $m > 0$ and is therefore nilpotent.

2. **Right regular representation $A^g$ and $G$-circulant matrices**:
   - `Papers.arxiv_2301_05053.rightRegMatrix` and `Papers.arxiv_2301_05053.rightMulPerm`:
     the $n \times n$ matrix $A^g_{i, j} = \delta_{g_i g, g_j}$ associated to an enumeration
     $e : \mathrm{Fin}\, n \simeq G$ and the corresponding right-translation permutation.
   - `Papers.arxiv_2301_05053.rightRegMatrix_eq_permMatrix` and
     `Papers.arxiv_2301_05053.exists_permMatrix_eq_rightRegMatrix`: $A^g$ is a permutation
     matrix.
   - `Papers.arxiv_2301_05053.disjoint_support_rightRegMatrix`,
     `Papers.arxiv_2301_05053.linearIndependent_rightRegMatrix`, and
     `Papers.arxiv_2301_05053.linearIndependent_rightRegMatrix_fin`: pairwise disjoint entry
     supports and linear independence of $\{A^g\}_{g \in G}$ (and $\{A^{g_i}\}_{i=1}^n$).
   - `Papers.arxiv_2301_05053.rightRegMatrix_mul`, `Papers.arxiv_2301_05053.rightRegMonoidHom`,
     and `Papers.arxiv_2301_05053.rightRegGroupMulEquiv`: $A^g A^h = A^{g h}$ and the group
     isomorphism from $G$ onto $\{A^g \mid g \in G\}$.
   - `Papers.arxiv_2301_05053.IsGCirculant`, `Papers.arxiv_2301_05053.gCirculantSubalgebra`,
     `Papers.arxiv_2301_05053.mem_gCirculantSubalgebra_iff_exists_sum`, and
     `Papers.arxiv_2301_05053.monoidAlgebraEquivGCirculant`: entrywise $G$-circulant condition,
     equivalence with $k$-linear combinations $\sum_i a_i A^{g_i}$, and the $k$-algebra
     isomorphism $k[G] \simeq_k \mathcal{C}_G(k)$.
   - `Papers.arxiv_2301_05053.isGCirculant_cyclic_iff_exists_rowCirculant` and
     `Papers.arxiv_2301_05053.isGCirculant_cyclic_iff_exists_circulant`: for a cyclic group
     $G = \langle g \rangle$ ordered as $1, g, g^2, \dots, g^{n-1}$, $G$-circulant matrices are
     precisely classical circulant matrices.

3. **Proof of the Classical Maschke Theorem via $G$-circulant trace**:
   - `Papers.arxiv_2301_05053.exists_fin_equiv_zero_eq_one`,
     `Papers.arxiv_2301_05053.toGCirculantMatrix_diag`, and
     `Papers.arxiv_2301_05053.trace_toGCirculantMatrix`: enumeration with $g_1 = 1$, constant
     principal diagonal $a_1$, and trace formula $\mathrm{trace}(B) = n a_1$.
   - `Papers.arxiv_2301_05053.jacobson_monoidAlgebra_eq_bot`: $\mathrm{rad}(k[G]) = 0$ when
     $\mathrm{char}(k) \nmid |G|$.
   - `Papers.arxiv_2301_05053.isSemisimpleRing_monoidAlgebra`: the Classical Maschke Theorem
     that $k[G]$ is a semisimple ring whenever $\mathrm{char}(k) \nmid |G|$ (together with the
     cast-nonzero form `isSemisimpleRing_monoidAlgebra_of_natCard_ne_zero`).

4. **Non-abelian benchmarks, cyclic witness, and modular sharpness**:
   - `Papers.arxiv_2301_05053.isSemisimpleRing_monoidAlgebra_rat_perm_fin3` and
     `Papers.arxiv_2301_05053.isSemisimpleRing_monoidAlgebra_zmod5_perm_fin3`: semisimplicity of
     $\mathbb{Q}[S_3]$ and $\mathbb{F}_5[S_3]$.
   - `Papers.arxiv_2301_05053.jacobson_monoidAlgebra_zmod3_perm_fin3_ne_bot` and
     `Papers.arxiv_2301_05053.not_isSemisimpleRing_monoidAlgebra_zmod3_perm_fin3`: sharpness in
     modular characteristic $3 \mid |S_3| = 6$.
   - `Papers.arxiv_2301_05053.cyclic_zmod3_gCirculant_witness`: concrete non-scalar $3 \times 3$
     $C_3$-circulant witness over $\mathbb{Q}$.

## Source correspondence

- `main.tex` (`arXiv:2301.05053`):
  - Main Theorem (lines 202–205): `isSemisimpleRing_monoidAlgebra`,
    `isSemisimpleRing_monoidAlgebra_of_natCard_ne_zero`.
  - Artinian / finite-dimensional Jacobson nilpotency argument (lines 207–221):
    `isUnit_add_mul_of_mem_jacobson`, `isUnit_aeval_of_mem_jacobson_of_eval_ne_zero`,
    `exists_aeval_eq_zero_of_finiteDimensional`,
    `exists_pow_eq_zero_of_mem_jacobson_of_finiteDimensional`,
    `isNilpotent_of_mem_jacobson_of_finiteDimensional`.
  - Definition of $A^g$ and properties of the right regular matrix representation (lines 225–236):
    `rightRegMatrix`, `rightMulPerm`, `rightRegMatrix_eq_permMatrix`,
    `exists_permMatrix_eq_rightRegMatrix`, `disjoint_support_rightRegMatrix`,
    `linearIndependent_rightRegMatrix`, `rightRegMatrix_one`, `rightRegMatrix_mul`,
    `rightRegMonoidHom`, `rightRegGroupMulEquiv`.
  - Remark on $G$-circulant matrices and cyclic specialization (lines 237–245):
    `IsGCirculant`, `gCirculantSubalgebra`, `mem_gCirculantSubalgebra_iff_exists_sum`,
    `monoidAlgebraEquivGCirculant`, `sum_smul_rightRegMatrix_cyclic_eq_rowCirculant`,
    `isGCirculant_cyclic_iff_exists_rowCirculant`, `isGCirculant_cyclic_iff_exists_circulant`.
  - Proof of the Maschke theorem via $G$-circulant trace (lines 248–259):
    `exists_fin_equiv_zero_eq_one`, `coeff_one_mul_single_inv`, `toGCirculantMatrix_diag`,
    `trace_toGCirculantMatrix`, `sum_fin_smul_rightRegMatrix_diag_and_trace`,
    `jacobson_monoidAlgebra_eq_bot`, `isSemisimpleRing_monoidAlgebra`.
-/

public section

namespace Papers.arxiv_2301_05053

open scoped BigOperators Matrix Polynomial

/-! ### Section 1: Elementary nilpotency of the Jacobson radical of finite-dimensional algebras -/

section JacobsonNilpotency

/-- In any ring `R`, if `x` belongs to `Ring.jacobson R`, then `1 + x * y` is a two-sided unit for
every `y : R`. -/
private lemma isUnit_one_add_mul_of_mem_jacobson {R : Type*} [Ring R] {x : R}
    (hx : x ∈ Ring.jacobson R) (y : R) :
    IsUnit (1 + x * y) := by
  have hxbot : x ∈ Ideal.jacobson (⊥ : Ideal R) := by rwa [Ideal.jacobson_bot]
  have hxy : x * y ∈ Ideal.jacobson (⊥ : Ideal R) := Ideal.IsTwoSided.mul_mem_of_left y hxbot
  obtain ⟨z, hz⟩ := Ideal.exists_mul_add_sub_mem_of_mem_jacobson (x * y) hxy
  rw [Submodule.mem_bot, sub_eq_zero, add_comm] at hz
  have hzmem : z - 1 ∈ Ideal.jacobson (⊥ : Ideal R) := by
    have hmul : (-z) * (x * y) ∈ Ideal.jacobson (⊥ : Ideal R) := Ideal.mul_mem_left _ (-z) hxy
    have heq : (-z) * (x * y) = z - 1 := by
      calc
        (-z) * (x * y) = -(z * (1 + x * y) - z) := by noncomm_ring
        _ = -(1 - z) := by rw [hz]
        _ = z - 1 := neg_sub 1 z
    rwa [heq] at hmul
  obtain ⟨w, hw⟩ := Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson z hzmem
  rw [Submodule.mem_bot, sub_eq_zero] at hw
  have hw_eq : w = 1 + x * y := by
    calc
      w = w * (z * (1 + x * y)) := by rw [hz, mul_one]
      _ = (w * z) * (1 + x * y) := (mul_assoc w z _).symm
      _ = 1 + x * y := by rw [hw, one_mul]
  rw [← hw_eq] at hz
  exact isUnit_iff_exists.mpr ⟨z, hw_eq ▸ hw, hw_eq ▸ hz⟩

/-- If `α` belongs to the Jacobson radical `Ring.jacobson R` of a ring `R` and `u : R` is a unit,
then `u + α * b` is a unit in `R` for every `b : R`. -/
theorem isUnit_add_mul_of_mem_jacobson {R : Type*} [Ring R] {α u : R}
    (hα : α ∈ Ring.jacobson R) (hu : IsUnit u) (b : R) :
    IsUnit (u + α * b) := by
  obtain ⟨u₀, rfl⟩ := hu
  have hmem : ↑u₀⁻¹ * α ∈ Ring.jacobson R := Ideal.mul_mem_left _ (↑u₀⁻¹) hα
  have h1 : IsUnit (1 + (↑u₀⁻¹ * α) * b) := isUnit_one_add_mul_of_mem_jacobson hmem b
  have hprod : IsUnit ((u₀ : R) * (1 + (↑u₀⁻¹ * α) * b)) := u₀.isUnit.mul h1
  have heq : (u₀ : R) * (1 + (↑u₀⁻¹ * α) * b) = (u₀ : R) + α * b := by
    calc
      (u₀ : R) * (1 + (↑u₀⁻¹ * α) * b) = (u₀ : R) + ((u₀ : R) * ↑u₀⁻¹) * (α * b) := by
        noncomm_ring
      _ = (u₀ : R) + α * b := by simp
  rwa [heq] at hprod

/-- Over a field `k`, if `α` lies in the Jacobson radical `Ring.jacobson R` of a `k`-algebra `R`
and `f : k[X]` satisfies `f.eval 0 ≠ 0`, then `Polynomial.aeval α f` is a unit in `R`. -/
theorem isUnit_aeval_of_mem_jacobson_of_eval_ne_zero {k R : Type*} [Field k] [Ring R] [Algebra k R]
    {α : R} (hα : α ∈ Ring.jacobson R) {f : k[X]} (hf : f.eval 0 ≠ 0) :
    IsUnit (Polynomial.aeval α f) := by
  have hdiv : Polynomial.C (f.eval 0) + Polynomial.X * (f /ₘ Polynomial.X) = f := by
    have hmod := Polynomial.modByMonic_add_div f Polynomial.X
    rw [Polynomial.modByMonic_X] at hmod
    simpa [add_comm] using hmod
  have haeval :
      Polynomial.aeval α f =
        algebraMap k R (f.eval 0) + α * Polynomial.aeval α (f /ₘ Polynomial.X) := by
    conv_lhs => rw [← hdiv]
    simp [map_add, map_mul]
  rw [haeval]
  exact isUnit_add_mul_of_mem_jacobson hα ((IsUnit.mk0 (f.eval 0) hf).map (algebraMap k R)) _

/-- In a finite-dimensional algebra `R` over a field `k`, every element `α : R` satisfies
`Polynomial.aeval α g = 0` for some nonzero polynomial `g : k[X]`. -/
theorem exists_aeval_eq_zero_of_finiteDimensional {k R : Type*} [Field k] [Ring R] [Algebra k R]
    [FiniteDimensional k R] (α : R) :
    ∃ g : k[X], g ≠ 0 ∧ Polynomial.aeval α g = 0 := by
  have hint : IsIntegral k α := IsIntegral.of_finite k α
  exact ⟨minpoly k α, minpoly.ne_zero hint, minpoly.aeval k α⟩

/-- Every element `α` in the Jacobson radical of a finite-dimensional algebra `R` over a field `k`
satisfies `α ^ m = 0` for some positive integer `m > 0`, proved via factoring an annihilating
polynomial as `X ^ m * f` with `f(0) ≠ 0`. -/
theorem exists_pow_eq_zero_of_mem_jacobson_of_finiteDimensional {k R : Type*} [Field k] [Ring R]
    [Algebra k R] [FiniteDimensional k R] {α : R} (hα : α ∈ Ring.jacobson R) :
    ∃ m > 0, α ^ m = 0 := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact ⟨1, Nat.one_pos, Subsingleton.elim _ _⟩
  obtain ⟨g, hg0, hgaeval⟩ := exists_aeval_eq_zero_of_finiteDimensional (k := k) α
  obtain ⟨f, hgf, hndvd⟩ := g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hg0 0
  let m : ℕ := g.rootMultiplicity 0
  have hgf' : g = Polynomial.X ^ m * f := by simpa [m] using hgf
  have hf0 : f.eval 0 ≠ 0 := by
    intro heval
    apply hndvd
    simpa using Polynomial.dvd_iff_isRoot.mpr heval
  have hunit : IsUnit (Polynomial.aeval α f) :=
    isUnit_aeval_of_mem_jacobson_of_eval_ne_zero hα hf0
  have hmul : α ^ m * Polynomial.aeval α f = 0 := by
    calc
      α ^ m * Polynomial.aeval α f = Polynomial.aeval α (Polynomial.X ^ m * f) := by
        simp [map_mul, map_pow]
      _ = Polynomial.aeval α g := by rw [← hgf']
      _ = 0 := hgaeval
  obtain ⟨u, hu⟩ := hunit
  have hpow : α ^ m = 0 := by
    calc
      α ^ m = (α ^ m * (u : R)) * ↑u⁻¹ := by simp [mul_assoc]
      _ = (α ^ m * Polynomial.aeval α f) * ↑u⁻¹ := by rw [hu]
      _ = 0 := by rw [hmul, zero_mul]
  have hmpos : 0 < m := by
    refine Nat.pos_of_ne_zero ?_
    intro hm0
    rw [hm0, pow_zero] at hpow
    exact one_ne_zero hpow
  exact ⟨m, hmpos, hpow⟩

/-- Every element of the Jacobson radical `Ring.jacobson R` of a finite-dimensional algebra `R`
over a field `k` is nilpotent. -/
theorem isNilpotent_of_mem_jacobson_of_finiteDimensional {k R : Type*} [Field k] [Ring R]
    [Algebra k R] [FiniteDimensional k R] {α : R} (hα : α ∈ Ring.jacobson R) :
    IsNilpotent α := by
  obtain ⟨m, -, hm⟩ := exists_pow_eq_zero_of_mem_jacobson_of_finiteDimensional (k := k) hα
  exact ⟨m, hm⟩

end JacobsonNilpotency

/-! ### Section 2: Right regular representation $A^g$ and $G$-circulant matrices -/

section RightRegularRepresentation

/-- Given an enumeration `e : Fin n ≃ G` of a magma `G`, the `n × n` matrix `rightRegMatrix k e g`
representing right multiplication by `g : G` has `(i, j)`-entry `1` if `e i * g = e j` and `0`
otherwise ($A^g_{i, j} = \delta_{g_i g, g_j}$). -/
def rightRegMatrix (k : Type*) [Zero k] [One k] {G : Type*} [Mul G] [DecidableEq G] {n : ℕ}
    (e : Fin n ≃ G) (g : G) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j ↦ if e i * g = e j then 1 else 0

theorem rightRegMatrix_def (k : Type*) [Zero k] [One k] {G : Type*} [Mul G] [DecidableEq G] {n : ℕ}
    (e : Fin n ≃ G) (g : G) :
    rightRegMatrix k e g = Matrix.of fun i j ↦ if e i * g = e j then 1 else 0 := by
  rfl

@[simp, grind =]
theorem rightRegMatrix_apply (k : Type*) [Zero k] [One k] {G : Type*} [Mul G] [DecidableEq G]
    {n : ℕ} (e : Fin n ≃ G) (g : G) (i j : Fin n) :
    rightRegMatrix k e g i j = if e i * g = e j then 1 else 0 := by
  rfl

/-- Right multiplication by `g : G` transported along an enumeration `e : Fin n ≃ G` as a
permutation of `Fin n`. -/
def rightMulPerm {G : Type*} [Group G] {n : ℕ} (e : Fin n ≃ G) (g : G) : Equiv.Perm (Fin n) :=
  e.trans ((Equiv.mulRight g).trans e.symm)

theorem rightMulPerm_def {G : Type*} [Group G] {n : ℕ} (e : Fin n ≃ G) (g : G) :
    rightMulPerm e g = e.trans ((Equiv.mulRight g).trans e.symm) := by
  rfl

@[simp, grind =]
theorem rightMulPerm_apply {G : Type*} [Group G] {n : ℕ} (e : Fin n ≃ G) (g : G) (i : Fin n) :
    rightMulPerm e g i = e.symm (e i * g) := by
  rfl

@[simp, grind =]
theorem rightMulPerm_symm_apply {G : Type*} [Group G] {n : ℕ} (e : Fin n ≃ G) (g : G) (i : Fin n) :
    (rightMulPerm e g).symm i = e.symm (e i * g⁻¹) := by
  rfl

/-- Each right regular matrix `rightRegMatrix k e g` equals the permutation matrix associated to
`rightMulPerm e g`. -/
theorem rightRegMatrix_eq_permMatrix (k : Type*) [Zero k] [One k] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (g : G) :
    rightRegMatrix k e g = (rightMulPerm e g).permMatrix k := by
  ext i j
  rw [rightRegMatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply,
    Pi.single_apply, rightMulPerm_apply]
  by_cases h1 : e i * g = e j
  · have h2 : j = e.symm (e i * g) := by rw [h1, Equiv.symm_apply_apply]
    rw [ite_eq_left h1, ite_eq_left h2]
  · have h2 : j ≠ e.symm (e i * g) := fun hj ↦ h1 (by simpa using (congrArg e hj).symm)
    rw [ite_eq_right h1, ite_eq_right h2]

/-- Every matrix `rightRegMatrix k e g` is a permutation matrix. -/
theorem exists_permMatrix_eq_rightRegMatrix (k : Type*) [Zero k] [One k] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (g : G) :
    ∃ σ : Equiv.Perm (Fin n), σ.permMatrix k = rightRegMatrix k e g :=
  ⟨rightMulPerm e g, (rightRegMatrix_eq_permMatrix k e g).symm⟩

/-- For distinct group elements `g ≠ h`, the sets of index pairs `(i, j)` where `A^g` and `A^h`
have nonzero entries are disjoint. -/
theorem disjoint_support_rightRegMatrix (k : Type*) [Zero k] [One k] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) {g h : G} (hgh : g ≠ h) :
    Disjoint {p : Fin n × Fin n | rightRegMatrix k e g p.1 p.2 ≠ 0}
      {p : Fin n × Fin n | rightRegMatrix k e h p.1 p.2 ≠ 0} := by
  rw [Set.disjoint_left]
  rintro ⟨i, j⟩ hg hh
  simp only [Set.mem_ofPred_eq, rightRegMatrix_apply, ne_eq, ite_eq_right_iff, Classical.not_imp]
    at hg hh
  exact hgh (mul_left_cancel (hg.1.trans hh.1.symm))

/-- Recovering the coefficient of `g` from a linear combination of right regular matrices by
evaluating at row `e.symm 1` and column `e.symm g`. -/
@[simp]
theorem sum_smul_rightRegMatrix_apply {k : Type*} [Semiring k] {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (c : G → k) (i j : Fin n) :
    (∑ g : G, c g • rightRegMatrix k e g) i j = c ((e i)⁻¹ * e j) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, rightRegMatrix_apply, smul_ite, smul_zero]
  have hiff : ∀ g : G, (e i * g = e j) ↔ g = (e i)⁻¹ * e j := fun g ↦
    ⟨fun h ↦ eq_inv_mul_of_mul_eq h, fun h ↦ by rw [h, mul_inv_cancel_left]⟩
  simp_rw [hiff]
  simp

/-- Recovering the indexed coefficient `a m` from `∑ m : Fin n, a m • rightRegMatrix k e (e m)`. -/
@[simp]
theorem sum_fin_smul_rightRegMatrix_apply {k : Type*} [Semiring k] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (a : Fin n → k) (i j : Fin n) :
    (∑ m : Fin n, a m • rightRegMatrix k e (e m)) i j = a (e.symm ((e i)⁻¹ * e j)) := by
  let _ : Fintype G := Fintype.ofEquiv (Fin n) e
  have hsum :
      (∑ m : Fin n, a m • rightRegMatrix k e (e m)) =
        ∑ g : G, a (e.symm g) • rightRegMatrix k e g := by
    rw [← Equiv.sum_comp e (fun g ↦ a (e.symm g) • rightRegMatrix k e g)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Equiv.symm_apply_apply]
  rw [hsum, sum_smul_rightRegMatrix_apply]

/-- Over any semiring `k`, the family `g ↦ rightRegMatrix k e g` of right regular matrices is
`k`-linearly independent. -/
theorem linearIndependent_rightRegMatrix (k : Type*) [Semiring k] {G : Type*}
    [Group G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) :
    LinearIndependent k (fun g : G ↦ rightRegMatrix k e g) := by
  let _ : Fintype G := Fintype.ofEquiv (Fin n) e
  rw [Fintype.linearIndependent_iffₛ]
  intro c d hcd g
  have heval := congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M (e.symm 1) (e.symm g)) hcd
  simpa [sum_smul_rightRegMatrix_apply] using heval

/-- Indexed form matching the enumeration $A^{g_1}, \dots, A^{g_n}$: the family
`i ↦ rightRegMatrix k e (e i)` is `k`-linearly independent. -/
theorem linearIndependent_rightRegMatrix_fin (k : Type*) [Semiring k] {G : Type*}
    [Group G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) :
    LinearIndependent k (fun i : Fin n ↦ rightRegMatrix k e (e i)) :=
  (linearIndependent_rightRegMatrix k e).comp e e.injective

/-- The right regular matrix of `1 : G` is the identity matrix `1`. -/
@[simp, grind =]
theorem rightRegMatrix_one (k : Type*) [Zero k] [One k] {G : Type*} [MulOneClass G] [DecidableEq G]
    {n : ℕ} (e : Fin n ≃ G) :
    rightRegMatrix k e 1 = 1 := by
  ext i j
  simp [rightRegMatrix_apply, Matrix.one_apply]

/-- Multiplicativity of the right regular matrix representation: $A^g A^h = A^{g h}$. -/
@[simp, grind =]
theorem rightRegMatrix_mul (k : Type*) [NonAssocSemiring k] {G : Type*} [Group G] [DecidableEq G]
    {n : ℕ} (e : Fin n ≃ G) (g h : G) :
    rightRegMatrix k e g * rightRegMatrix k e h = rightRegMatrix k e (g * h) := by
  ext i j
  simp only [Matrix.mul_apply, rightRegMatrix_apply, mul_boole]
  rw [Finset.sum_eq_single (e.symm (e i * g))]
  · simp [mul_assoc]
  · intro l _ hl
    have hne : e i * g ≠ e l := fun heq ↦ hl (by rw [heq, Equiv.symm_apply_apply])
    simp [hne]
  · simp

/-- The bundled monoid homomorphism `g ↦ rightRegMatrix k e g` into `Matrix (Fin n) (Fin n) k`. -/
def rightRegMonoidHom (k : Type*) [NonAssocSemiring k] {G : Type*} [Group G] [DecidableEq G]
    {n : ℕ} (e : Fin n ≃ G) : G →* Matrix (Fin n) (Fin n) k where
  toFun := rightRegMatrix k e
  map_one' := rightRegMatrix_one k e
  map_mul' g h := (rightRegMatrix_mul k e g h).symm

@[simp, grind =]
theorem rightRegMonoidHom_apply (k : Type*) [NonAssocSemiring k] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (g : G) :
    rightRegMonoidHom k e g = rightRegMatrix k e g := by
  rfl

/-- Over any carrier `k` with `1 ≠ 0`, `g ↦ rightRegMatrix k e g` is injective. -/
theorem rightRegMatrix_injective (k : Type*) [Zero k] [One k] [NeZero (1 : k)] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) :
    Function.Injective (rightRegMatrix k e) := by
  intro g h hgh
  have heval := congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M (e.symm 1) (e.symm g)) hgh
  simp only [rightRegMatrix_apply, Equiv.apply_symm_apply, one_mul, ↓reduceIte] at heval
  by_cases heq : g = h
  · exact heq
  · simp only [Ne.symm heq, ↓reduceIte] at heval
    exact False.elim (one_ne_zero heval)

/-- Bundled homomorphism into `(Matrix (Fin n) (Fin n) k)ˣ` sending `g` to the invertible matrix
`A^g` with inverse `A^{g⁻¹}`. -/
def rightRegUnitsHom (k : Type*) [Semiring k] {G : Type*} [Group G] [DecidableEq G] {n : ℕ}
    (e : Fin n ≃ G) : G →* (Matrix (Fin n) (Fin n) k)ˣ :=
  Units.liftRight (rightRegMonoidHom k e)
    (fun g ↦ ⟨rightRegMatrix k e g, rightRegMatrix k e g⁻¹,
      by rw [rightRegMatrix_mul, mul_inv_cancel, rightRegMatrix_one],
      by rw [rightRegMatrix_mul, inv_mul_cancel, rightRegMatrix_one]⟩)
    (fun _ ↦ rfl)

@[simp, grind =]
theorem coe_rightRegUnitsHom (k : Type*) [Semiring k] {G : Type*} [Group G] [DecidableEq G]
    {n : ℕ} (e : Fin n ≃ G) (g : G) :
    ((rightRegUnitsHom k e g : (Matrix (Fin n) (Fin n) k)ˣ) : Matrix (Fin n) (Fin n) k) =
      rightRegMatrix k e g := by
  rfl

/-- Over a nontrivial semiring `k`, `G` is isomorphic as a multiplicative group to the subgroup
`{A^g | g ∈ G}` of invertible `n × n` matrices. -/
noncomputable def rightRegGroupMulEquiv (k : Type*) [Semiring k] [Nontrivial k] {G : Type*}
    [Group G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) :
    G ≃* (rightRegUnitsHom k e).range :=
  MulEquiv.ofBijective (rightRegUnitsHom k e).rangeRestrict
    ⟨fun _ _ hgh ↦
      rightRegMatrix_injective k e (congrArg (fun u ↦ (u.1.1 : Matrix (Fin n) (Fin n) k)) hgh),
     (rightRegUnitsHom k e).rangeRestrict_surjective⟩

theorem rightRegGroupMulEquiv_apply (k : Type*) [Semiring k] [Nontrivial k] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (g : G) :
    rightRegGroupMulEquiv k e g = (rightRegUnitsHom k e).rangeRestrict g := by
  rfl

@[simp, grind =]
theorem coe_rightRegGroupMulEquiv_apply (k : Type*) [Semiring k] [Nontrivial k] {G : Type*}
    [Group G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (g : G) :
    (rightRegGroupMulEquiv k e g : (Matrix (Fin n) (Fin n) k)ˣ) = rightRegUnitsHom k e g := by
  rfl

@[simp, grind =]
theorem rightRegGroupMulEquiv_symm_rangeRestrict (k : Type*) [Semiring k] [Nontrivial k] {G : Type*}
    [Group G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (g : G) :
    (rightRegGroupMulEquiv k e).symm ((rightRegUnitsHom k e).rangeRestrict g) = g := by
  rw [← rightRegGroupMulEquiv_apply, MulEquiv.symm_apply_apply]

/-! ### $G$-circulant matrices, algebra isomorphism with $k[G]$, and cyclic specialization -/

/-- A matrix `A : Matrix (Fin n) (Fin n) k` is $G$-circulant with respect to an enumeration
`e : Fin n ≃ G` if `A i j = A l m` whenever `(e i)⁻¹ * e j = (e l)⁻¹ * e m`. -/
def IsGCirculant {G : Type*} [Group G] {n : ℕ} (e : Fin n ≃ G) {k : Type*}
    (A : Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ i j l m : Fin n, (e i)⁻¹ * e j = (e l)⁻¹ * e m → A i j = A l m

theorem isGCirculant_def {G : Type*} [Group G] {n : ℕ} (e : Fin n ≃ G) {k : Type*}
    (A : Matrix (Fin n) (Fin n) k) :
    IsGCirculant e A = ∀ i j l m : Fin n, (e i)⁻¹ * e j = (e l)⁻¹ * e m → A i j = A l m := by
  rfl

@[simp, grind =]
theorem isGCirculant_iff {G : Type*} [Group G] {n : ℕ} (e : Fin n ≃ G) {k : Type*}
    {A : Matrix (Fin n) (Fin n) k} :
    IsGCirculant e A ↔ ∀ i j l m : Fin n, (e i)⁻¹ * e j = (e l)⁻¹ * e m → A i j = A l m := by
  rfl

/-- Every linear combination `∑ m, a m • A^{g_m}` satisfies `IsGCirculant e`, and conversely every
matrix satisfying `IsGCirculant e` has the unique expansion with `a m = A (e.symm 1) m`. -/
theorem isGCirculant_iff_exists_sum {k : Type*} [Semiring k] {G : Type*} [Group G] [DecidableEq G]
    {n : ℕ} (e : Fin n ≃ G) (A : Matrix (Fin n) (Fin n) k) :
    IsGCirculant e A ↔ ∃ a : Fin n → k, ∑ m : Fin n, a m • rightRegMatrix k e (e m) = A := by
  constructor
  · intro hA
    refine ⟨fun m ↦ A (e.symm 1) m, ?_⟩
    ext i j
    rw [sum_fin_smul_rightRegMatrix_apply]
    refine hA (e.symm 1) (e.symm ((e i)⁻¹ * e j)) i j ?_
    simp
  · rintro ⟨a, rfl⟩ i j l m hij
    rw [sum_fin_smul_rightRegMatrix_apply, sum_fin_smul_rightRegMatrix_apply, hij]

/-- The $k$-algebra homomorphism `MonoidAlgebra k G →ₐ[k] Matrix (Fin n) (Fin n) k` induced by the
right regular representation `g ↦ rightRegMatrix k e g`. -/
noncomputable def toGCirculantAlgHom (k : Type*) [CommSemiring k] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) :
    MonoidAlgebra k G →ₐ[k] Matrix (Fin n) (Fin n) k :=
  MonoidAlgebra.lift k (Matrix (Fin n) (Fin n) k) G (rightRegMonoidHom k e)

@[simp, grind =]
theorem toGCirculantAlgHom_single (k : Type*) [CommSemiring k] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (g : G) (c : k) :
    toGCirculantAlgHom k e (MonoidAlgebra.single g c) = c • rightRegMatrix k e g := by
  simp [toGCirculantAlgHom]

/-- Explicit expansion of `toGCirculantAlgHom k e x` as `∑ i : Fin n, x.coeff (e i) • A^{e i}`. -/
theorem toGCirculantAlgHom_eq_sum (k : Type*) [CommSemiring k] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (x : MonoidAlgebra k G) :
    toGCirculantAlgHom k e x = ∑ i : Fin n, x.coeff (e i) • rightRegMatrix k e (e i) := by
  let _ : Fintype G := Fintype.ofEquiv (Fin n) e
  have hx : x = ∑ g : G, MonoidAlgebra.single g (x.coeff g) := by
    ext g
    simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp_rw [toGCirculantAlgHom_single]
  exact (Equiv.sum_comp e (fun g ↦ x.coeff g • rightRegMatrix k e g)).symm

@[simp, grind =]
theorem toGCirculantAlgHom_apply_entry (k : Type*) [CommSemiring k] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (x : MonoidAlgebra k G) (i j : Fin n) :
    toGCirculantAlgHom k e x i j = x.coeff ((e i)⁻¹ * e j) := by
  rw [toGCirculantAlgHom_eq_sum, sum_fin_smul_rightRegMatrix_apply, Equiv.apply_symm_apply]

/-- The $k$-subalgebra of $G$-circulant matrices inside `Matrix (Fin n) (Fin n) k`. -/
def gCirculantSubalgebra (k : Type*) [CommSemiring k] {G : Type*} [Group G] {n : ℕ}
    (e : Fin n ≃ G) : Subalgebra k (Matrix (Fin n) (Fin n) k) where
  carrier := {A | IsGCirculant e A}
  mul_mem' {A B} hA hB i j l m hij := by
    classical
    obtain ⟨a, rfl⟩ := (isGCirculant_iff_exists_sum e A).mp hA
    obtain ⟨b, rfl⟩ := (isGCirculant_iff_exists_sum e B).mp hB
    let x : MonoidAlgebra k G := ∑ r : Fin n, MonoidAlgebra.single (e r) (a r)
    let y : MonoidAlgebra k G := ∑ r : Fin n, MonoidAlgebra.single (e r) (b r)
    have hx : toGCirculantAlgHom k e x = ∑ r : Fin n, a r • rightRegMatrix k e (e r) := by
      simp [x, map_sum]
    have hy : toGCirculantAlgHom k e y = ∑ r : Fin n, b r • rightRegMatrix k e (e r) := by
      simp [y, map_sum]
    rw [← hx, ← hy, ← map_mul, toGCirculantAlgHom_apply_entry, toGCirculantAlgHom_apply_entry, hij]
  one_mem' i j l m hij := by
    simp only [Matrix.one_apply]
    have h1 : i = j ↔ (e i)⁻¹ * e j = 1 :=
      ⟨fun h ↦ by simp [h], fun h ↦ e.injective (inv_mul_eq_one.mp h)⟩
    have h2 : l = m ↔ (e l)⁻¹ * e m = 1 :=
      ⟨fun h ↦ by simp [h], fun h ↦ e.injective (inv_mul_eq_one.mp h)⟩
    by_cases h : i = j
    · have hl : l = m := h2.mpr (hij.symm.trans (h1.mp h))
      simp [h, hl]
    · have hl : l ≠ m := fun hlm ↦ h (h1.mpr (hij.trans (h2.mp hlm)))
      simp [h, hl]
  add_mem' {A B} hA hB i j l m hij := by
    simp [hA i j l m hij, hB i j l m hij]
  zero_mem' _ _ _ _ _ := rfl
  algebraMap_mem' r i j l m hij := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
    have h1 : i = j ↔ (e i)⁻¹ * e j = 1 :=
      ⟨fun h ↦ by simp [h], fun h ↦ e.injective (inv_mul_eq_one.mp h)⟩
    have h2 : l = m ↔ (e l)⁻¹ * e m = 1 :=
      ⟨fun h ↦ by simp [h], fun h ↦ e.injective (inv_mul_eq_one.mp h)⟩
    by_cases h : i = j
    · have hl : l = m := h2.mpr (hij.symm.trans (h1.mp h))
      simp [h, hl]
    · have hl : l ≠ m := fun hlm ↦ h (h1.mpr (hij.trans (h2.mp hlm)))
      simp [h, hl]

@[simp, grind =]
theorem mem_gCirculantSubalgebra_iff (k : Type*) [CommSemiring k] {G : Type*} [Group G] {n : ℕ}
    (e : Fin n ≃ G) {A : Matrix (Fin n) (Fin n) k} :
    A ∈ gCirculantSubalgebra k e ↔ IsGCirculant e A := by
  rfl

/-- Membership in `gCirculantSubalgebra k e` is equivalent to being a $k$-linear combination
$\sum_{i=1}^n a_i A^{g_i}$. -/
theorem mem_gCirculantSubalgebra_iff_exists_sum (k : Type*) [CommSemiring k] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (A : Matrix (Fin n) (Fin n) k) :
    A ∈ gCirculantSubalgebra k e ↔
      ∃ a : Fin n → k, ∑ m : Fin n, a m • rightRegMatrix k e (e m) = A :=
  isGCirculant_iff_exists_sum e A

/-- The range of `toGCirculantAlgHom k e` is precisely `gCirculantSubalgebra k e`. -/
theorem range_toGCirculantAlgHom (k : Type*) [CommSemiring k] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) :
    (toGCirculantAlgHom k e).range = gCirculantSubalgebra k e := by
  ext A
  rw [AlgHom.mem_range, mem_gCirculantSubalgebra_iff_exists_sum]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun m ↦ x.coeff (e m), (toGCirculantAlgHom_eq_sum k e x).symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨∑ m : Fin n, MonoidAlgebra.single (e m) (a m), ?_⟩
    simp [map_sum]

/-- Explicit $k$-algebra isomorphism between the group algebra `MonoidAlgebra k G` and the
$G$-circulant subalgebra `gCirculantSubalgebra k e`. -/
noncomputable def monoidAlgebraEquivGCirculant (k : Type*) [CommSemiring k] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) :
    MonoidAlgebra k G ≃ₐ[k] gCirculantSubalgebra k e :=
  AlgEquiv.ofBijective
    ((toGCirculantAlgHom k e).codRestrict (gCirculantSubalgebra k e) fun x i j l m hij ↦ by
      simp [toGCirculantAlgHom_apply_entry, hij])
    ⟨fun x y hxy ↦ by
      ext g
      have hmat : toGCirculantAlgHom k e x = toGCirculantAlgHom k e y :=
        congrArg Subtype.val hxy
      have heval := congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M (e.symm 1) (e.symm g)) hmat
      simpa [toGCirculantAlgHom_apply_entry] using heval,
     fun ⟨A, hA⟩ ↦ by
      have hmem : A ∈ (toGCirculantAlgHom k e).range := by
        rwa [range_toGCirculantAlgHom k e]
      obtain ⟨x, hx⟩ := hmem
      exact ⟨x, Subtype.ext hx⟩⟩

@[simp, grind =]
theorem coe_monoidAlgebraEquivGCirculant_apply (k : Type*) [CommSemiring k] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (x : MonoidAlgebra k G) :
    (monoidAlgebraEquivGCirculant k e x : Matrix (Fin n) (Fin n) k) =
      toGCirculantAlgHom k e x := by
  rfl

@[simp, grind =]
theorem monoidAlgebraEquivGCirculant_symm_coeff (k : Type*) [CommSemiring k] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (A : gCirculantSubalgebra k e) (g : G) :
    ((monoidAlgebraEquivGCirculant k e).symm A).coeff g =
      (A : Matrix (Fin n) (Fin n) k) (e.symm 1) (e.symm g) := by
  have hmat :
      toGCirculantAlgHom k e ((monoidAlgebraEquivGCirculant k e).symm A) =
        (A : Matrix (Fin n) (Fin n) k) := by
    rw [← coe_monoidAlgebraEquivGCirculant_apply]
    exact congrArg Subtype.val ((monoidAlgebraEquivGCirculant k e).apply_symm_apply A)
  have heval := congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M (e.symm 1) (e.symm g)) hmat
  simpa [toGCirculantAlgHom_apply_entry] using heval

/-! ### Cyclic group specialization: $G$-circulant matrices are classical circulant matrices -/

/-- When `G` is cyclic of order `n` generated by `g` with enumeration `e i = g ^ (i : ℕ)`, the
linear combination `∑ m, a m • A^{g^m}` equals the classical row-circulant matrix
`Matrix.rowCirculant a`. -/
theorem sum_smul_rightRegMatrix_cyclic_eq_rowCirculant {k : Type*} [Semiring k] {G : Type*}
    [Group G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (g : G)
    (he : ∀ i : Fin n, e i = g ^ (i : ℕ)) (a : Fin n → k) :
    ∑ m : Fin n, a m • rightRegMatrix k e (e m) = Matrix.rowCirculant a := by
  have hgn : g ^ n = 1 := by
    let _ : Fintype G := Fintype.ofEquiv (Fin n) e
    have hcard : Fintype.card G = n := by simpa using Fintype.card_congr e.symm
    rw [← hcard]
    exact pow_card_eq_one
  ext i j
  rw [sum_fin_smul_rightRegMatrix_apply, Matrix.rowCirculant_apply]
  congr 1
  apply e.injective
  rw [Equiv.apply_symm_apply, he i, he j, he (j - i)]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · have hsub : ((j - i : Fin n) : ℕ) = (j : ℕ) - (i : ℕ) := Fin.coe_sub_iff_le.mpr hij
    rw [hsub, inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_of_le hij]
  · push Not at hij
    have hsub : ((j - i : Fin n) : ℕ) = n + (j : ℕ) - (i : ℕ) := Fin.coe_sub_iff_lt.mpr hij
    have hle : (i : ℕ) ≤ n + (j : ℕ) := i.isLt.le.trans (Nat.le_add_right n (j : ℕ))
    rw [hsub, inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_of_le hle, pow_add, hgn, one_mul]

/-- For a cyclic group `G = ⟨g⟩` of order `n` ordered as `1, g, g², …, g^{n-1}`, a matrix is
$G$-circulant if and only if it is a row-circulant matrix `Matrix.rowCirculant a`. -/
theorem isGCirculant_cyclic_iff_exists_rowCirculant {k : Type*} [Semiring k] {G : Type*} [Group G]
    {n : ℕ} (e : Fin n ≃ G) (g : G) (he : ∀ i : Fin n, e i = g ^ (i : ℕ))
    (A : Matrix (Fin n) (Fin n) k) :
    IsGCirculant e A ↔ ∃ a : Fin n → k, Matrix.rowCirculant a = A := by
  classical
  rw [isGCirculant_iff_exists_sum]
  refine exists_congr fun a ↦ ?_
  rw [sum_smul_rightRegMatrix_cyclic_eq_rowCirculant e g he a]

/-- Equivalently, for a cyclic group `G = ⟨g⟩` of order `n` ordered as `1, g, g², …, g^{n-1}`, a
matrix is $G$-circulant if and only if it is of the form `Matrix.circulant v`. -/
theorem isGCirculant_cyclic_iff_exists_circulant {k : Type*} [Semiring k] {G : Type*} [Group G]
    {n : ℕ} (e : Fin n ≃ G) (g : G) (he : ∀ i : Fin n, e i = g ^ (i : ℕ))
    (A : Matrix (Fin n) (Fin n) k) :
    IsGCirculant e A ↔ ∃ v : Fin n → k, Matrix.circulant v = A := by
  rw [isGCirculant_cyclic_iff_exists_rowCirculant e g he A]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun i ↦ a (-i), (Matrix.rowCirculant_eq_circulant_neg a).symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨fun i ↦ v (-i), ?_⟩
    rw [Matrix.rowCirculant_eq_circulant_neg]
    simp

end RightRegularRepresentation

/-! ### Section 3: Proof of the Classical Maschke Theorem via $G$-circulant trace -/

section MaschkeProof

/-- Every finite group `G` admits an enumeration `e : Fin (Nat.card G) ≃ G` whose initial element
`e ⟨0, Nat.card_pos⟩` is the identity `1 : G` (`g_1 = 1`). -/
theorem exists_fin_equiv_zero_eq_one (G : Type*) [Group G] [Finite G] :
    ∃ e : Fin (Nat.card G) ≃ G, e ⟨0, Nat.card_pos⟩ = 1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hcard : Fintype.card G = Nat.card G := Nat.card_eq_fintype_card.symm
  let e₁ : Fin (Nat.card G) ≃ G := (finCongr hcard.symm).trans (Fintype.equivFin G).symm
  let i₀ : Fin (Nat.card G) := ⟨0, Nat.card_pos⟩
  refine ⟨(Equiv.swap i₀ (e₁.symm 1)).trans e₁, ?_⟩
  change e₁ (Equiv.swap i₀ (e₁.symm 1) i₀) = 1
  rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]

/-- Shifting `x : MonoidAlgebra k G` on the right by `MonoidAlgebra.single g⁻¹ 1` moves the
coefficient `x.coeff g` into the identity position `1 : G`. -/
theorem coeff_one_mul_single_inv {k G : Type*} [Semiring k] [Group G] (x : MonoidAlgebra k G)
    (g : G) :
    (x * MonoidAlgebra.single g⁻¹ 1).coeff 1 = x.coeff g := by
  rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul g (fun _ _ ↦ mul_inv_eq_one), mul_one]

/-- Every entry on the principal diagonal of the $G$-circulant matrix `toGCirculantAlgHom k e x`
equals the identity coefficient `x.coeff 1`. -/
@[grind =]
theorem toGCirculantMatrix_diag (k : Type*) [CommSemiring k] {G : Type*} [Group G] [DecidableEq G]
    {n : ℕ} (e : Fin n ≃ G) (x : MonoidAlgebra k G) (i : Fin n) :
    toGCirculantAlgHom k e x i i = x.coeff 1 := by
  simp [toGCirculantAlgHom_apply_entry]

/-- The trace of the $G$-circulant matrix associated to `x : MonoidAlgebra k G` equals
`(n : k) * x.coeff 1` in `k`. -/
@[simp, grind =]
theorem trace_toGCirculantMatrix (k : Type*) [CommSemiring k] {G : Type*} [Group G] [DecidableEq G]
    {n : ℕ} (e : Fin n ≃ G) (x : MonoidAlgebra k G) :
    Matrix.trace (toGCirculantAlgHom k e x) = (n : k) * x.coeff 1 := by
  simp [Matrix.trace, Matrix.diag, nsmul_eq_mul]

/-- When `G` is ordered so that its initial element `e i₀ = 1` (`g_1 = 1`), every principal
diagonal entry of `B = ∑ m, a m • A^{e m}` equals `a i₀` and `Matrix.trace B = (n : k) * a i₀`. -/
theorem sum_fin_smul_rightRegMatrix_diag_and_trace {k : Type*} [Semiring k] {G : Type*} [Group G]
    [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) {i₀ : Fin n} (he0 : e i₀ = 1) (a : Fin n → k) :
    (∀ i : Fin n, (∑ m : Fin n, a m • rightRegMatrix k e (e m)) i i = a i₀) ∧
      Matrix.trace (∑ m : Fin n, a m • rightRegMatrix k e (e m)) = (n : k) * a i₀ := by
  have hdiag : ∀ i : Fin n, (∑ m : Fin n, a m • rightRegMatrix k e (e m)) i i = a i₀ := fun i ↦ by
    rw [sum_fin_smul_rightRegMatrix_apply, inv_mul_cancel, ← he0, Equiv.symm_apply_apply]
  refine ⟨hdiag, ?_⟩
  simp [Matrix.trace, Matrix.diag, hdiag, nsmul_eq_mul]

/-- If `G` is a finite group whose order is not divisible by the characteristic of the field `k`,
then the Jacobson radical of the group algebra `MonoidAlgebra k G` is `⊥`. -/
theorem jacobson_monoidAlgebra_eq_bot (k G : Type*) [Field k] [Group G] [Finite G]
    (hchar : ¬ ringChar k ∣ Nat.card G) :
    Ring.jacobson (MonoidAlgebra k G) = ⊥ := by
  classical
  have hn_ne : (Nat.card G : k) ≠ 0 := by
    rwa [Ne, CharP.cast_eq_zero_iff k (ringChar k)]
  obtain ⟨e, he0⟩ := exists_fin_equiv_zero_eq_one G
  let i₀ : Fin (Nat.card G) := ⟨0, Nat.card_pos⟩
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  have hex : ∃ g : G, x.coeff g ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hx0
    ext g
    exact h_all g
  obtain ⟨g, hxg⟩ := hex
  let y : MonoidAlgebra k G := x * MonoidAlgebra.single g⁻¹ 1
  have hy_jac : y ∈ Ring.jacobson (MonoidAlgebra k G) :=
    Ideal.IsTwoSided.mul_mem_of_left (MonoidAlgebra.single g⁻¹ 1) hx
  have hy_i₀ : y.coeff (e i₀) = x.coeff g := by
    rw [he0]
    exact coeff_one_mul_single_inv x g
  have hy_nil : IsNilpotent y :=
    isNilpotent_of_mem_jacobson_of_finiteDimensional (k := k) hy_jac
  let B : Matrix (Fin (Nat.card G)) (Fin (Nat.card G)) k := toGCirculantAlgHom k e y
  have hB_nil : IsNilpotent B := hy_nil.map (toGCirculantAlgHom k e)
  have htr_nil : IsNilpotent (Matrix.trace B) := Matrix.isNilpotent_trace_of_isNilpotent hB_nil
  have htr_zero : Matrix.trace B = 0 := htr_nil.eq_zero
  have hB_sum : B = ∑ m : Fin (Nat.card G), y.coeff (e m) • rightRegMatrix k e (e m) :=
    toGCirculantAlgHom_eq_sum k e y
  have htr_B : Matrix.trace B = (Nat.card G : k) * y.coeff (e i₀) := by
    rw [hB_sum]
    exact (sum_fin_smul_rightRegMatrix_diag_and_trace e he0 (fun m ↦ y.coeff (e m))).2
  rw [htr_B, hy_i₀] at htr_zero
  exact mul_ne_zero hn_ne hxg htr_zero

/-- **Classical Maschke Theorem**: Let `k` be a field and `G` a finite group whose order is not
divisible by the characteristic of `k`. Then the group ring `MonoidAlgebra k G` is semisimple. -/
theorem isSemisimpleRing_monoidAlgebra (k G : Type*) [Field k] [Group G] [Finite G]
    (hchar : ¬ ringChar k ∣ Nat.card G) :
    IsSemisimpleRing (MonoidAlgebra k G) := by
  have _ : IsArtinianRing (MonoidAlgebra k G) := IsArtinianRing.of_finite k (MonoidAlgebra k G)
  exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (jacobson_monoidAlgebra_eq_bot k G hchar)

/-- Equivalent cast-nonzero formulation of the Classical Maschke Theorem: if `(Nat.card G : k) ≠ 0`
for a field `k` and finite group `G`, then `MonoidAlgebra k G` is semisimple. -/
theorem isSemisimpleRing_monoidAlgebra_of_natCard_ne_zero (k G : Type*) [Field k] [Group G]
    [Finite G] (hcard : (Nat.card G : k) ≠ 0) :
    IsSemisimpleRing (MonoidAlgebra k G) := by
  refine isSemisimpleRing_monoidAlgebra k G ?_
  rwa [← CharP.cast_eq_zero_iff k (ringChar k)]

end MaschkeProof

/-! ### Section 4: Non-abelian benchmarks and modular characteristic sharpness -/

section Benchmarks

/-- Characteristic-zero non-abelian benchmark: the group algebra $\mathbb{Q}[S_3]$ of the symmetric
group on $3$ letters is semisimple, and its Jacobson radical is trivial. -/
theorem isSemisimpleRing_monoidAlgebra_rat_perm_fin3 :
    IsSemisimpleRing (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) ∧
      Ring.jacobson (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) = ⊥ := by
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hchar : ¬ ringChar ℚ ∣ Nat.card (Equiv.Perm (Fin 3)) := by
    rw [ringChar.eq_zero, hcard]
    simp
  exact ⟨isSemisimpleRing_monoidAlgebra ℚ (Equiv.Perm (Fin 3)) hchar,
    jacobson_monoidAlgebra_eq_bot ℚ (Equiv.Perm (Fin 3)) hchar⟩

/-- Positive-characteristic coprime non-abelian benchmark: $\mathbb{F}_5[S_3]$ is semisimple since
$5 \nmid |S_3| = 6$. -/
theorem isSemisimpleRing_monoidAlgebra_zmod5_perm_fin3 :
    IsSemisimpleRing (MonoidAlgebra (ZMod 5) (Equiv.Perm (Fin 3))) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hchar : ¬ ringChar (ZMod 5) ∣ Nat.card (Equiv.Perm (Fin 3)) := by
    rw [ZMod.ringChar_zmod_n 5, hcard]
    decide
  exact isSemisimpleRing_monoidAlgebra (ZMod 5) (Equiv.Perm (Fin 3)) hchar

/-- In modular characteristic $3 \mid |S_3| = 6$, the augmentation sum
$z = \sum_{\sigma \in S_3} \sigma \in \mathbb{F}_3[S_3]$ is a nonzero central element with
$z^2 = 0$ lying in `Ring.jacobson`, so
`Ring.jacobson (MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3))) ≠ ⊥`. -/
theorem jacobson_monoidAlgebra_zmod3_perm_fin3_ne_bot :
    Ring.jacobson (MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3))) ≠ ⊥ := by
  let G := Equiv.Perm (Fin 3)
  let z : MonoidAlgebra (ZMod 3) G := ∑ σ : G, MonoidAlgebra.single σ 1
  have hz_apply : ∀ σ : G, z.coeff σ = 1 := fun σ ↦ by
    change (∑ τ : G, MonoidAlgebra.single τ (1 : ZMod 3)).coeff σ = 1
    simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have h1 : z.coeff 1 = 0 := by rw [h0, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    rw [hz_apply 1] at h1
    exact one_ne_zero h1
  have hsingle_mul_z : ∀ τ : G, MonoidAlgebra.single τ 1 * z = z := fun τ ↦ by
    ext ρ
    rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff (τ⁻¹ * ρ)
      (fun _ _ ↦ eq_inv_mul_iff_mul_eq.symm), one_mul, hz_apply, hz_apply]
  have hyz_sq : ∀ y : MonoidAlgebra (ZMod 3) G, (y * z) * (y * z) = 0 := fun y ↦ by
    have hyz : y * z = (∑ τ : G, y.coeff τ) • z := by
      have hy : y = ∑ τ : G, y.coeff τ • MonoidAlgebra.single τ 1 := by
        ext τ
        simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
      conv_lhs => rw [hy]
      rw [Finset.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [smul_mul_assoc, hsingle_mul_z]
    have hz_sq : z * z = 0 := by
      have hz_sum : z * z = (Fintype.card G : ZMod 3) • z := by
        calc
          z * z = (∑ τ : G, MonoidAlgebra.single τ 1) * z := rfl
          _ = ∑ τ : G, MonoidAlgebra.single τ 1 * z := Finset.sum_mul _ _ _
          _ = ∑ _τ : G, z := Finset.sum_congr rfl fun τ _ ↦ hsingle_mul_z τ
          _ = Fintype.card G • z := Finset.sum_const z
          _ = (Fintype.card G : ZMod 3) • z := (Nat.cast_smul_eq_nsmul (ZMod 3) _ z).symm
      have hcard : (Fintype.card G : ZMod 3) = 0 := by
        have hc : Fintype.card G = 6 := by
          change Fintype.card (Equiv.Perm (Fin 3)) = 6
          rw [Fintype.card_perm, Fintype.card_fin]
          decide
        rw [hc]
        decide
      rw [hz_sum, hcard, zero_smul]
    rw [hyz, smul_mul_smul_comm, hz_sq, smul_zero]
  have hz_jac : z ∈ Ring.jacobson (MonoidAlgebra (ZMod 3) G) := by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    refine ⟨1 - y * z, ?_⟩
    rw [Submodule.mem_bot]
    calc
      (1 - y * z) * y * z + (1 - y * z) - 1 = -((y * z) * (y * z)) := by noncomm_ring
      _ = 0 := by rw [hyz_sq y, neg_zero]
  intro hbot
  rw [hbot, Submodule.mem_bot] at hz_jac
  exact hz_ne hz_jac

/-- Hypothesis-sharpness witness: when $\mathrm{char}(k) = 3$ divides $|S_3| = 6$, the group ring
`MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3))` is **not** semisimple. -/
theorem not_isSemisimpleRing_monoidAlgebra_zmod3_perm_fin3 :
    ¬ IsSemisimpleRing (MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3))) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : IsArtinianRing (MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3))) :=
    IsArtinianRing.of_finite (ZMod 3) (MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3)))
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  exact jacobson_monoidAlgebra_zmod3_perm_fin3_ne_bot

/-- Intended-domain witness for the cyclic-group $G$-circulant specialization: on
$C_3 = \mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ generated by $g = \mathrm{ofAdd}(1)$ with
enumeration $e(i) = g^i$, a non-scalar $3 \times 3$ matrix over $\mathbb{Q}$ is $G$-circulant and
is realized as both a `Matrix.rowCirculant` and a `Matrix.circulant` matrix. -/
theorem cyclic_zmod3_gCirculant_witness :
    ∃ (e : Fin 3 ≃ Multiplicative (ZMod 3)) (g : Multiplicative (ZMod 3))
      (A : Matrix (Fin 3) (Fin 3) ℚ),
      (∀ i : Fin 3, e i = g ^ (i : ℕ)) ∧
      A 0 1 ≠ A 1 0 ∧
      IsGCirculant e A ∧
      (∃ a : Fin 3 → ℚ, Matrix.rowCirculant a = A) ∧
      (∃ v : Fin 3 → ℚ, Matrix.circulant v = A) := by
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  let e : Fin 3 ≃ Multiplicative (ZMod 3) :=
    (ZMod.finEquiv 3).toEquiv.symm.trans Multiplicative.ofAdd
  have he : ∀ i : Fin 3, e i = g ^ (i : ℕ) := by
    intro i
    fin_cases i <;> rfl
  let a : Fin 3 → ℚ := ![1, 2, 3]
  let A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.rowCirculant a
  have hneq : A 0 1 ≠ A 1 0 := by
    change Matrix.rowCirculant a 0 1 ≠ Matrix.rowCirculant a 1 0
    rw [Matrix.rowCirculant_apply, Matrix.rowCirculant_apply]
    decide
  have hcirc : IsGCirculant e A :=
    (isGCirculant_cyclic_iff_exists_rowCirculant e g he A).mpr ⟨a, rfl⟩
  exact ⟨e, g, A, he, hneq, hcirc, ⟨a, rfl⟩,
    (isGCirculant_cyclic_iff_exists_circulant e g he A).mp hcirc⟩

end Benchmarks

end Papers.arxiv_2301_05053
