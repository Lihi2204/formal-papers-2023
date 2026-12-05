module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Makonzi, "Deformations and
   Simultaneous Resolution of Determinantal Surfaces", arXiv:2309.02982,
   https://arxiv.org/abs/2309.02982, DOI: https://doi.org/10.1093/qmath/haaf044. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.KrullDimension.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.Smooth.Hypersurface
import TauCeti.RingTheory.Smooth.Jacobian

/-!
# Jacobian Smoothness, Chart Non-Triviality, and Dimension Lemmas

Formalizes the commutative-algebra and Jacobian smoothness lemmas from Section 3 of
*Deformations and Simultaneous Resolution of Determinantal Surfaces* (`arXiv:2309.02982`)
by Brian Makonzi under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2309.02982».eulerProdPoly`, `Papers.«arxiv-2309.02982».jacobian_euler_identity`,
  `Papers.«arxiv-2309.02982».jacobian_euler_identity_vars`: Euler-type identity
  $x\,\partial_x f - y\,\partial_y f = f$ for $f = x \prod_{i=1}^n (xy - \alpha_i)$.
* `Papers.«arxiv-2309.02982».deformedRel1`, `Papers.«arxiv-2309.02982».deformedRel2`,
  `Papers.«arxiv-2309.02982».deformedChartRel2`,
  `Papers.«arxiv-2309.02982».f2_quotient_nontrivial`,
  `Papers.«arxiv-2309.02982».deformedChart_quotient_nontrivial`: non-triviality of the
  deformed affine chart coordinate rings over any nontrivial commutative ring.
* `Papers.«arxiv-2309.02982».algebraSmooth_one_rel`,
  `Papers.«arxiv-2309.02982».smoothOfRelativeDimension_one_rel`,
  `Papers.«arxiv-2309.02982».smooth_one_rel`,
  `Papers.«arxiv-2309.02982».algebraSmooth_two_rels`,
  `Papers.«arxiv-2309.02982».smoothOfRelativeDimension_two_rels`,
  `Papers.«arxiv-2309.02982».smooth_two_rels`: general 1-relator and 2-relator Jacobian
  criteria for standard smoothness and scheme-theoretic relative dimension.
* `Papers.«arxiv-2309.02982».hypersurfacePoly`,
  `Papers.«arxiv-2309.02982».hypersurfacePoly_algebraSmooth`,
  `Papers.«arxiv-2309.02982».hypersurfacePoly_smoothOfRelativeDimension`,
  `Papers.«arxiv-2309.02982».hypersurfacePoly_smooth`: smoothness of the undeformed affine
  hypersurface charts.
* `Papers.«arxiv-2309.02982».deformedChart_algebraSmooth`,
  `Papers.«arxiv-2309.02982».deformedChart_smoothOfRelativeDimension`,
  `Papers.«arxiv-2309.02982».deformedChart_smooth`,
  `Papers.«arxiv-2309.02982».isDomain_quotient_deformedRel1`,
  `Papers.«arxiv-2309.02982».deformedChart_ringKrullDim_eq_two`,
  `Papers.«arxiv-2309.02982».deformedRel2_ringKrullDim_eq_two`: smoothness and Krull dimension 2
  for the deformed affine moduli charts.

## Source correspondence

* `\label{ModuliSmooth}` (Cor 3.3): `hypersurfacePoly_smoothOfRelativeDimension`,
  `hypersurfacePoly_smooth`.
* `\label{Jacobianpr}` (Lemma 3.9): `eulerProdPoly`, `jacobian_euler_identity`.
* `\label{f2_not_aunit}` (Lemma 3.10): `deformedRel1`, `deformedRel2`, `f2_quotient_nontrivial`.
* `\label{ModuliDeformedReconSmooth}` (Cor 3.11): `deformedChart_smoothOfRelativeDimension`,
  `deformedChart_smooth`, `isDomain_quotient_deformedRel1`,
  `deformedChart_ringKrullDim_eq_two`.
-/

@[expose] public section

namespace Papers.arxiv_2309_02982

open MvPolynomial AlgebraicGeometry
open scoped nonZeroDivisors

/-! ### Section 1: Euler Jacobian Identity -/

section EulerIdentity

/-- The bivariate polynomial $X_0 \prod_{i=0}^{n-1} (X_0 X_1 - \alpha_i)$ appearing in the
Jacobian minor computation on deformed moduli charts. -/
noncomputable def eulerProdPoly (R : Type*) [CommRing R] (n : ℕ) (α : Fin n → R) :
    MvPolynomial (Fin 2) R :=
  X 0 * ∏ i : Fin n, (X 0 * X 1 - C (α i))

/-- Definitional unfolding of `eulerProdPoly`. -/
theorem eulerProdPoly_def (R : Type*) [CommRing R] (n : ℕ) (α : Fin n → R) :
    eulerProdPoly R n α = X 0 * ∏ i : Fin n, (X 0 * X 1 - C (α i)) :=
  rfl

/-- General-variable version of the Jacobian Euler identity: for distinct variables `X i` and
`X j` in `MvPolynomial σ R`, the polynomial $f = X_i \prod_{k=0}^{n-1} (X_i X_j - \alpha_k)$
satisfies $X_i \partial_i f - X_j \partial_j f = f$. -/
theorem jacobian_euler_identity_vars (R : Type*) [CommRing R] {σ : Type*} {i j : σ}
    (hij : i ≠ j) (n : ℕ) (α : Fin n → R) :
    X i * pderiv i (X i * ∏ k : Fin n, (X i * X j - C (α k))) -
      X j * pderiv j (X i * ∏ k : Fin n, (X i * X j - C (α k))) =
    X i * ∏ k : Fin n, (X i * X j - C (α k)) := by
  classical
  let g : MvPolynomial σ R := ∏ k : Fin n, (X i * X j - C (α k))
  have hpi :
      X i * pderiv i g =
        ∑ k : Fin n, (∏ l ∈ Finset.univ.erase k, (X i * X j - C (α l))) * (X i * X j) := by
    change X i * (pderiv i : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) g = _
    rw [Derivation.leibniz_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [smul_eq_mul, map_sub, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne hij.symm, pderiv_C, one_mul, mul_zero, add_zero, sub_zero]
    ring
  have hpj :
      X j * pderiv j g =
        ∑ k : Fin n, (∏ l ∈ Finset.univ.erase k, (X i * X j - C (α l))) * (X i * X j) := by
    change X j * (pderiv j : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) g = _
    rw [Derivation.leibniz_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [smul_eq_mul, map_sub, pderiv_mul, pderiv_X_of_ne hij,
      pderiv_X_self, pderiv_C, zero_mul, mul_one, zero_add, sub_zero]
    ring
  have hbal : X i * pderiv i g = X j * pderiv j g := hpi.trans hpj.symm
  change X i * pderiv i (X i * g) - X j * pderiv j (X i * g) = X i * g
  rw [pderiv_mul, pderiv_mul, pderiv_X_self, pderiv_X_of_ne hij]
  linear_combination X i * hbal

/-- Embedding `eulerProdPoly` into `MvPolynomial σ R` along variables `i` and `j`. -/
theorem rename_eulerProdPoly (R : Type*) [CommRing R] {σ : Type*} (i j : σ) (n : ℕ)
    (α : Fin n → R) :
    rename ![i, j] (eulerProdPoly R n α) = X i * ∏ k : Fin n, (X i * X j - C (α k)) := by
  rw [eulerProdPoly_def]
  simp

/-- The bivariate Jacobian Euler identity for `eulerProdPoly`:
$X_0 \partial_0 f - X_1 \partial_1 f = f$. -/
theorem jacobian_euler_identity (R : Type*) [CommRing R] (n : ℕ) (α : Fin n → R) :
    X 0 * pderiv 0 (eulerProdPoly R n α) - X 1 * pderiv 1 (eulerProdPoly R n α) =
      eulerProdPoly R n α := by
  rw [eulerProdPoly_def]
  exact jacobian_euler_identity_vars R (by decide : (0 : Fin 2) ≠ 1) n α

end EulerIdentity

/-! ### Section 2: Non-Triviality of Deformed Chart Quotients -/

section DeformedNontrivial

/-- The first deformed chart relation $X_0 X_1 - X_2 X_3 + \alpha_0$ in four variables. -/
noncomputable def deformedRel1 (R : Type*) [CommRing R] (α₀ : R) : MvPolynomial (Fin 4) R :=
  X 0 * X 1 - X 2 * X 3 + C α₀

/-- Definitional unfolding of `deformedRel1`. -/
theorem deformedRel1_def (R : Type*) [CommRing R] (α₀ : R) :
    deformedRel1 R α₀ = X 0 * X 1 - X 2 * X 3 + C α₀ :=
  rfl

/-- The second deformed chart relation
$1 - X_0 \prod_{i=0}^{n-1} (X_0 X_1 - \alpha_i) + X_2 \prod_{j=0}^{m-1} (X_2 X_3 - \beta_j)$
in four variables. -/
noncomputable def deformedRel2 (R : Type*) [CommRing R] (n m : ℕ) (α : Fin n → R)
    (β : Fin m → R) : MvPolynomial (Fin 4) R :=
  1 - X 0 * ∏ i : Fin n, (X 0 * X 1 - C (α i)) + X 2 * ∏ j : Fin m, (X 2 * X 3 - C (β j))

/-- Definitional unfolding of `deformedRel2`. -/
theorem deformedRel2_def (R : Type*) [CommRing R] (n m : ℕ) (α : Fin n → R) (β : Fin m → R) :
    deformedRel2 R n m α β =
      1 - X 0 * ∏ i : Fin n, (X 0 * X 1 - C (α i)) +
        X 2 * ∏ j : Fin m, (X 2 * X 3 - C (β j)) :=
  rfl

/-- Parameterized second deformed chart relation with scalar coefficients `c₀`, `c₁`, `c₂`,
covering all three chart sign conventions on the deformed moduli space. -/
noncomputable def deformedChartRel2 (R : Type*) [CommRing R] (c₀ c₁ c₂ : R) (n m : ℕ)
    (α : Fin n → R) (β : Fin m → R) : MvPolynomial (Fin 4) R :=
  C c₀ + C c₁ * (X 0 * ∏ i : Fin n, (X 0 * X 1 - C (α i))) +
    C c₂ * (X 2 * ∏ j : Fin m, (X 2 * X 3 - C (β j)))

/-- Definitional unfolding of `deformedChartRel2`. -/
theorem deformedChartRel2_def (R : Type*) [CommRing R] (c₀ c₁ c₂ : R) (n m : ℕ)
    (α : Fin n → R) (β : Fin m → R) :
    deformedChartRel2 R c₀ c₁ c₂ n m α β =
      C c₀ + C c₁ * (X 0 * ∏ i : Fin n, (X 0 * X 1 - C (α i))) +
        C c₂ * (X 2 * ∏ j : Fin m, (X 2 * X 3 - C (β j))) :=
  rfl

/-- `deformedRel2` is the `(1, -1, 1)` specialization of `deformedChartRel2`. -/
theorem deformedRel2_eq_deformedChartRel2 (R : Type*) [CommRing R] (n m : ℕ)
    (α : Fin n → R) (β : Fin m → R) :
    deformedRel2 R n m α β = deformedChartRel2 R 1 (-1) 1 n m α β := by
  rw [deformedRel2_def, deformedChartRel2_def, map_one, map_neg, map_one]
  ring

private noncomputable def evalAOneHom (R : Type*) [CommRing R] (α₀ : R) :
    MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval ![1, X 0 * X 1 - C α₀, X 0, X 1]

private theorem evalAOneHom_deformedRel1 (R : Type*) [CommRing R] (α₀ : R) :
    evalAOneHom R α₀ (deformedRel1 R α₀) = 0 := by
  rw [deformedRel1_def, evalAOneHom]
  simp only [map_add, map_sub, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, algHom_C, algebraMap_eq]
  ring

private theorem evalAOneHom_deformedChartRel2 (R : Type*) [CommRing R] (c₀ c₁ c₂ : R) (n m : ℕ)
    (α₀ : R) (α : Fin n → R) (β : Fin m → R) :
    evalAOneHom R α₀ (deformedChartRel2 R c₀ c₁ c₂ n m α β) =
      C c₀ + C c₁ * ∏ i : Fin n, (X 0 * X 1 - C (α₀ + α i)) +
        C c₂ * (X 0 * ∏ j : Fin m, (X 0 * X 1 - C (β j))) := by
  rw [deformedChartRel2_def, evalAOneHom]
  simp only [map_add, map_mul, map_prod, map_sub, algHom_C, algebraMap_eq, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
  have hprod :
      ∏ i : Fin n, ((X (0 : Fin 2) * X 1 - C α₀ - C (α i)) : MvPolynomial (Fin 2) R) =
        ∏ i : Fin n, (X 0 * X 1 - (C α₀ + C (α i))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  rw [hprod]

private theorem eval₂RingHom_coeff_ne {R : Type*} [CommRing R] (Q : Polynomial R)
    {d : Fin 2 →₀ ℕ} (hd : d 0 ≠ d 1) :
    (Polynomial.eval₂RingHom (C : R →+* MvPolynomial (Fin 2) R) (X 0 * X 1) Q).coeff d = 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
  | monomial k r =>
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, X,
      monomial_mul_monomial, mul_one]
    have hpow : (monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (1 : R)) ^ k =
        monomial (Finsupp.single 0 k + Finsupp.single 1 k) 1 := by
      rw [monomial_pow, one_pow, smul_add, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
        mul_one]
    rw [hpow, C_mul_monomial, mul_one, coeff_monomial]
    split_ifs with heq
    · exfalso
      apply hd
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0 h1
      omega
    · rfl

private theorem eval₂RingHom_coeff_diag {R : Type*} [CommRing R] (Q : Polynomial R) (m : ℕ) :
    (Polynomial.eval₂RingHom (C : R →+* MvPolynomial (Fin 2) R) (X 0 * X 1) Q).coeff
        (Finsupp.single 0 m + Finsupp.single 1 m) =
      Q.coeff m := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial k r =>
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, X,
      monomial_mul_monomial, mul_one, Polynomial.coeff_monomial]
    have hpow : (monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (1 : R)) ^ k =
        monomial (Finsupp.single 0 k + Finsupp.single 1 k) 1 := by
      rw [monomial_pow, one_pow, smul_add, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
        mul_one]
    rw [hpow, C_mul_monomial, mul_one, coeff_monomial]
    by_cases hkm : k = m
    · subst hkm; simp
    · have hne : Finsupp.single (0 : Fin 2) k + Finsupp.single 1 k ≠
          Finsupp.single 0 m + Finsupp.single 1 m := by
        intro heq
        apply hkm
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
        simpa using h0
      rw [ite_eq_right hne, Finsupp.single_eq_of_ne (Ne.symm hkm)]

private theorem evalAOneHom_deformedChartRel2_coeff (R : Type*) [CommRing R] (c₀ c₁ c₂ : R)
    (n m : ℕ) (α₀ : R) (α : Fin n → R) (β : Fin m → R) :
    (evalAOneHom R α₀ (deformedChartRel2 R c₀ c₁ c₂ n m α β)).coeff
        (Finsupp.single 0 (m + 1) + Finsupp.single 1 m) =
      c₂ := by
  nontriviality R
  rw [evalAOneHom_deformedChartRel2]
  let φ := Polynomial.eval₂RingHom (C : R →+* MvPolynomial (Fin 2) R) (X 0 * X 1)
  let Q₁ : Polynomial R :=
    Polynomial.C c₀ + Polynomial.C c₁ * ∏ i : Fin n, (Polynomial.X - Polynomial.C (α₀ + α i))
  let Q₂ : Polynomial R := ∏ j : Fin m, (Polynomial.X - Polynomial.C (β j))
  have hsplit :
      C c₀ + C c₁ * ∏ i : Fin n, (X 0 * X 1 - C (α₀ + α i)) +
          C c₂ * (X 0 * ∏ j : Fin m, (X 0 * X 1 - C (β j))) =
        φ Q₁ + C c₂ * (X 0 * φ Q₂) := by
    simp only [Q₁, Q₂, φ, map_add, map_mul, map_prod, map_sub, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
  rw [hsplit, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 (m + 1) + Finsupp.single 1 m
  have hd : d 0 ≠ d 1 := by simp [d]
  change (φ Q₁).coeff d + (C c₂ * (X 0 * φ Q₂)).coeff d = c₂
  rw [eval₂RingHom_coeff_ne Q₁ hd, zero_add, coeff_C_mul]
  have hshift : d = Finsupp.single 0 1 + (Finsupp.single 0 m + Finsupp.single 1 m) := by
    dsimp only [d]
    rw [← add_assoc, ← Finsupp.single_add, add_comm 1 m]
  rw [hshift, X, coeff_monomial_mul, one_mul, eval₂RingHom_coeff_diag]
  have hmonic : Q₂.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (β j)
  have hdeg : Q₂.natDegree = m := by
    dsimp only [Q₂]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (β j)]
    simp
  rw [← hdeg, Polynomial.coeff_natDegree, hmonic.leadingCoeff, mul_one]

private theorem evalAOneHom_deformedChartRel2_not_isUnit (R : Type*) [CommRing R] [Nontrivial R]
    (c₀ c₁ c₂ : R) (hc₂ : IsUnit c₂) (n m : ℕ) (α₀ : R) (α : Fin n → R) (β : Fin m → R) :
    ¬ IsUnit (evalAOneHom R α₀ (deformedChartRel2 R c₀ c₁ c₂ n m α β)) := by
  intro hu
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  have : 𝔪.IsMaximal := h𝔪
  let π : R →+* R ⧸ 𝔪 := Ideal.Quotient.mk 𝔪
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let p := evalAOneHom R α₀ (deformedChartRel2 R c₀ c₁ c₂ n m α β)
  let q : Polynomial (MvPolynomial (Fin 1) (R ⧸ 𝔪)) :=
    finSuccEquiv (R ⧸ 𝔪) 1 (map π p)
  have hqu : IsUnit q :=
    (hu.map (map π)).map (finSuccEquiv (R ⧸ 𝔪) 1).toRingHom
  have hqdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
  have hcoeff0 : (q.coeff (m + 1)).coeff (Finsupp.single 0 m) = 0 := by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
  have hcoeff1 : (q.coeff (m + 1)).coeff (Finsupp.single 0 m) = π c₂ := by
    rw [finSuccEquiv_coeff_coeff]
    have hcons : (Finsupp.single (0 : Fin 1) m).cons (m + 1) =
        Finsupp.single 0 (m + 1) + Finsupp.single 1 m := by
      ext i
      cases i using Fin.cases with
      | zero => simp
      | succ j =>
        rw [Fin.eq_zero j, Finsupp.cons_succ]
        simp [show (Fin.succ (0 : Fin 1) : Fin 2) = 1 from rfl]
    rw [hcons, coeff_map]
    exact congrArg π (evalAOneHom_deformedChartRel2_coeff R c₀ c₁ c₂ n m α₀ α β)
  exact (hc₂.map π).ne_zero (hcoeff1.symm.trans hcoeff0)

/-- Non-triviality of the deformed chart coordinate ring for any unit coefficient `c₂` over any
nontrivial commutative ring `R`. -/
theorem deformedChart_quotient_nontrivial (R : Type*) [CommRing R] [Nontrivial R]
    (c₀ c₁ c₂ : R) (hc₂ : IsUnit c₂) (n m : ℕ) (α₀ : R) (α : Fin n → R) (β : Fin m → R) :
    Nontrivial
      (MvPolynomial (Fin 4) R ⧸
        Ideal.span {deformedRel1 R α₀, deformedChartRel2 R c₀ c₁ c₂ n m α β}) := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
  let ψ := evalAOneHom R α₀
  let p := ψ (deformedChartRel2 R c₀ c₁ c₂ n m α β)
  have hle :
      Ideal.span {deformedRel1 R α₀, deformedChartRel2 R c₀ c₁ c₂ n m α β} ≤
        Ideal.comap ψ.toRingHom (Ideal.span {p}) := by
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩
    · simp only [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [evalAOneHom_deformedRel1]
      exact zero_mem _
    · exact Ideal.subset_span (Set.mem_singleton p)
  have h1 : (1 : MvPolynomial (Fin 2) R) ∈ Ideal.span {p} := by
    have hmem : (1 : MvPolynomial (Fin 4) R) ∈
        Ideal.comap ψ.toRingHom (Ideal.span {p}) :=
      hle (htop ▸ trivial)
    simpa only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_one] using hmem
  exact evalAOneHom_deformedChartRel2_not_isUnit R c₀ c₁ c₂ hc₂ n m α₀ α β
    (Ideal.span_singleton_eq_top.mp (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one))

/-- Non-triviality of the deformed chart coordinate ring
`MvPolynomial (Fin 4) R ⧸ Ideal.span {deformedRel1 R α₀, deformedRel2 R n m α β}`
over any nontrivial commutative ring `R`. -/
theorem f2_quotient_nontrivial (R : Type*) [CommRing R] [Nontrivial R] (n m : ℕ) (α₀ : R)
    (α : Fin n → R) (β : Fin m → R) :
    Nontrivial
      (MvPolynomial (Fin 4) R ⧸ Ideal.span {deformedRel1 R α₀, deformedRel2 R n m α β}) := by
  rw [deformedRel2_eq_deformedChartRel2]
  exact deformedChart_quotient_nontrivial R 1 (-1) 1 isUnit_one n m α₀ α β

end DeformedNontrivial

/-! ### Section 3: General 1-Relator and 2-Relator Jacobian Smoothness Bridges -/

section JacobianSmoothness

universe u

variable {R : Type u} [CommRing R] {σ : Type}

/-- A 1-relator quotient is locally standard smooth of relative dimension `card σ - 1` when the
relation and its partial derivatives generate the unit ideal. -/
theorem locally_isStandardSmooth_one_rel [Fintype σ] (g : MvPolynomial σ R)
    (hg : 1 ∈ Ideal.span (insert g (Set.range fun s : σ ↦ pderiv s g))) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (Fintype.card σ - 1))
      (algebraMap R (MvPolynomial σ R ⧸ Ideal.span {g})) :=
  locally_isStandardSmoothOfRelativeDimension_quotient g
    (Ideal.eq_top_of_isUnit_mem _ hg isUnit_one)

/-- A 1-relator quotient is smooth as an `R`-algebra when `1` lies in the ideal generated by `g`
and its partial derivatives. -/
theorem algebraSmooth_one_rel [Finite σ] (g : MvPolynomial σ R)
    (hg : 1 ∈ Ideal.span (insert g (Set.range fun s : σ ↦ pderiv s g))) :
    Algebra.Smooth R (MvPolynomial σ R ⧸ Ideal.span {g}) := by
  have : Fintype σ := Fintype.ofFinite σ
  rw [← RingHom.smooth_algebraMap, RingHom.smooth_iff_locally_isStandardSmooth]
  exact RingHom.locally_of_locally (fun hf ↦ hf.isStandardSmooth _)
    (locally_isStandardSmooth_one_rel g hg)

/-- Scheme-theoretic relative smoothness of a 1-relator hypersurface over `Spec R`. -/
theorem smoothOfRelativeDimension_one_rel [Fintype σ] (g : MvPolynomial σ R)
    (hg : 1 ∈ Ideal.span (insert g (Set.range fun s : σ ↦ pderiv s g))) :
    SmoothOfRelativeDimension (Fintype.card σ - 1)
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R ⧸ Ideal.span {g})))) :=
  (HasRingHomProperty.Spec_iff
    (P := @SmoothOfRelativeDimension (Fintype.card σ - 1))).mpr
    (locally_isStandardSmooth_one_rel g hg)

/-- Scheme-theoretic smoothness of a 1-relator hypersurface over `Spec R`. -/
theorem smooth_one_rel [Finite σ] (g : MvPolynomial σ R)
    (hg : 1 ∈ Ideal.span (insert g (Set.range fun s : σ ↦ pderiv s g))) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R ⧸ Ideal.span {g})))) :=
  have : Fintype σ := Fintype.ofFinite σ
  have : SmoothOfRelativeDimension (Fintype.card σ - 1)
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R ⧸ Ideal.span {g})))) :=
    smoothOfRelativeDimension_one_rel g hg
  SmoothOfRelativeDimension.smooth (Fintype.card σ - 1) _

private theorem isStandardSmoothOfRelativeDimension_localizationAway_two_rels [Fintype σ]
    (g₀ g₁ : MvPolynomial σ R) {i j : σ} (hij : i ≠ j) :
    Algebra.IsStandardSmoothOfRelativeDimension (Fintype.card σ - 2) R
      (Localization.Away
        (Ideal.Quotient.mk (Ideal.span {g₀, g₁})
          (pderiv i g₀ * pderiv j g₁ - pderiv j g₀ * pderiv i g₁))) := by
  classical
  let v : Fin 2 → MvPolynomial σ R := ![g₀, g₁]
  have hv : Set.range v = {g₀, g₁} := by
    ext x
    simp [v, or_comm]
  let P := Algebra.PreSubmersivePresentation.naive (v := v) ![i, j]
    (Matrix.injective_pair_iff_ne.mpr hij)
  have hJ :
      P.jacobian =
        Ideal.Quotient.mk (Ideal.span (Set.range v))
          (pderiv i g₀ * pderiv j g₁ - pderiv j g₀ * pderiv i g₁) := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_fin_two]
    simp only [P, Algebra.PreSubmersivePresentation.jacobiMatrix_naive, v,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change Ideal.Quotient.mk (Ideal.span (Set.range v)) _ = _
    congr 1
    ring
  have hloc :
      IsLocalization.Away P.jacobian
        (Localization.Away
          (Ideal.Quotient.mk (Ideal.span (Set.range v))
            (pderiv i g₀ * pderiv j g₁ - pderiv j g₀ * pderiv i g₁))) := by
    rw [hJ]
    infer_instance
  have hstd :=
    P.isStandardSmoothOfRelativeDimension_localizationAway
      (Localization.Away
        (Ideal.Quotient.mk (Ideal.span (Set.range v))
          (pderiv i g₀ * pderiv j g₁ - pderiv j g₀ * pderiv i g₁)))
  have hdim : P.dimension = Fintype.card σ - 2 := by
    simp [Algebra.Presentation.dimension]
  rw [hdim] at hstd
  rw [hv] at hstd
  exact hstd

/-- A 2-relator quotient is locally standard smooth of relative dimension `card σ - 2` when the
two relations and their $2 \times 2$ Jacobian minors generate the unit ideal. -/
theorem locally_isStandardSmooth_two_rels [Fintype σ] (g₀ g₁ : MvPolynomial σ R)
    (hg :
      1 ∈ Ideal.span
        ({g₀, g₁} ∪
          Set.range fun p : σ × σ ↦
            pderiv p.1 g₀ * pderiv p.2 g₁ - pderiv p.2 g₀ * pderiv p.1 g₁)) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (Fintype.card σ - 2))
      (algebraMap R (MvPolynomial σ R ⧸ Ideal.span {g₀, g₁})) := by
  let S := MvPolynomial σ R ⧸ Ideal.span {g₀, g₁}
  let mk : MvPolynomial σ R →+* S := Ideal.Quotient.mk (Ideal.span {g₀, g₁})
  let idx := {p : σ × σ // p.1 ≠ p.2}
  let minor : idx → S := fun p ↦
    mk (pderiv p.1.1 g₀ * pderiv p.1.2 g₁ - pderiv p.1.2 g₀ * pderiv p.1.1 g₁)
  have hspan : Ideal.span (Set.range minor) = ⊤ := by
    refine Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
    have hmap : Ideal.map mk
        (Ideal.span
          ({g₀, g₁} ∪
            Set.range fun p : σ × σ ↦
              pderiv p.1 g₀ * pderiv p.2 g₁ - pderiv p.2 g₀ * pderiv p.1 g₁)) ≤
        Ideal.span (Set.range minor) := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro y ⟨x, hx, rfl⟩
      rcases hx with hx | ⟨p, rfl⟩
      · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hx)]
        exact zero_mem _
      · dsimp only
        by_cases hne : p.1 = p.2
        · rw [hne, sub_self, map_zero]
          exact zero_mem _
        · exact Ideal.subset_span ⟨⟨p, hne⟩, rfl⟩
    exact hmap (Ideal.mem_map_of_mem mk hg)
  refine RingHom.locally_of_exists RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ _
    hspan (fun p ↦ Localization.Away (minor p)) fun p ↦ ?_
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact isStandardSmoothOfRelativeDimension_localizationAway_two_rels g₀ g₁ p.2

/-- A 2-relator quotient is smooth as an `R`-algebra when `1` lies in the ideal generated by
`g₀`, `g₁`, and all $2 \times 2$ Jacobian minors. -/
theorem algebraSmooth_two_rels [Finite σ] (g₀ g₁ : MvPolynomial σ R)
    (hg :
      1 ∈ Ideal.span
        ({g₀, g₁} ∪
          Set.range fun p : σ × σ ↦
            pderiv p.1 g₀ * pderiv p.2 g₁ - pderiv p.2 g₀ * pderiv p.1 g₁)) :
    Algebra.Smooth R (MvPolynomial σ R ⧸ Ideal.span {g₀, g₁}) := by
  have : Fintype σ := Fintype.ofFinite σ
  rw [← RingHom.smooth_algebraMap, RingHom.smooth_iff_locally_isStandardSmooth]
  exact RingHom.locally_of_locally (fun hf ↦ hf.isStandardSmooth _)
    (locally_isStandardSmooth_two_rels g₀ g₁ hg)

/-- Scheme-theoretic relative smoothness of a 2-relator quotient over `Spec R`. -/
theorem smoothOfRelativeDimension_two_rels [Fintype σ] (g₀ g₁ : MvPolynomial σ R)
    (hg :
      1 ∈ Ideal.span
        ({g₀, g₁} ∪
          Set.range fun p : σ × σ ↦
            pderiv p.1 g₀ * pderiv p.2 g₁ - pderiv p.2 g₀ * pderiv p.1 g₁)) :
    SmoothOfRelativeDimension (Fintype.card σ - 2)
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R ⧸ Ideal.span {g₀, g₁})))) :=
  (HasRingHomProperty.Spec_iff
    (P := @SmoothOfRelativeDimension (Fintype.card σ - 2))).mpr
    (locally_isStandardSmooth_two_rels g₀ g₁ hg)

/-- Scheme-theoretic smoothness of a 2-relator quotient over `Spec R`. -/
theorem smooth_two_rels [Finite σ] (g₀ g₁ : MvPolynomial σ R)
    (hg :
      1 ∈ Ideal.span
        ({g₀, g₁} ∪
          Set.range fun p : σ × σ ↦
            pderiv p.1 g₀ * pderiv p.2 g₁ - pderiv p.2 g₀ * pderiv p.1 g₁)) :
    Smooth
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R ⧸ Ideal.span {g₀, g₁})))) :=
  have : Fintype σ := Fintype.ofFinite σ
  have : SmoothOfRelativeDimension (Fintype.card σ - 2)
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R ⧸ Ideal.span {g₀, g₁})))) :=
    smoothOfRelativeDimension_two_rels g₀ g₁ hg
  SmoothOfRelativeDimension.smooth (Fintype.card σ - 2) _

end JacobianSmoothness

/-! ### Section 4: Applications to Undeformed and Deformed Moduli Charts -/

section ChartApplications

universe u

/-- Affine hypersurface relation
$c_0 + c_1 \prod_{i \in \sigma_1} X_i + c_2 \prod_{j \in \sigma_2} Y_j$
modeling the undeformed chart coordinate rings $U^1_{i,j}$, $U^2_{i,j}$, and $U^3_{i,j}$. -/
noncomputable def hypersurfacePoly (R : Type*) [CommRing R] (σ₀ σ₁ σ₂ : Type)
    [Fintype σ₁] [Fintype σ₂] (c₀ c₁ c₂ : R) : MvPolynomial (σ₀ ⊕ σ₁ ⊕ σ₂) R :=
  C c₀ + C c₁ * (∏ i : σ₁, X (.inr (.inl i))) + C c₂ * (∏ j : σ₂, X (.inr (.inr j)))

/-- Definitional unfolding of `hypersurfacePoly`. -/
theorem hypersurfacePoly_def (R : Type*) [CommRing R] (σ₀ σ₁ σ₂ : Type)
    [Fintype σ₁] [Fintype σ₂] (c₀ c₁ c₂ : R) :
    hypersurfacePoly R σ₀ σ₁ σ₂ c₀ c₁ c₂ =
      C c₀ + C c₁ * (∏ i : σ₁, X (.inr (.inl i))) +
        C c₂ * (∏ j : σ₂, X (.inr (.inr j))) :=
  rfl

private theorem pderiv_prod_inr_inl {R : Type*} [CommRing R] {σ₀ σ₁ σ₂ : Type}
    [Fintype σ₁] (i₀ : σ₁) :
    X (R := R) (σ := σ₀ ⊕ σ₁ ⊕ σ₂) (.inr (.inl i₀)) *
        pderiv (.inr (.inl i₀)) (∏ i : σ₁, X (R := R) (.inr (.inl i))) =
      ∏ i : σ₁, X (.inr (.inl i)) := by
  classical
  let D : Derivation R (MvPolynomial (σ₀ ⊕ σ₁ ⊕ σ₂) R) (MvPolynomial (σ₀ ⊕ σ₁ ⊕ σ₂) R) :=
    pderiv (.inr (.inl i₀))
  change X (R := R) (Sum.inr (Sum.inl i₀) : σ₀ ⊕ σ₁ ⊕ σ₂) *
      D (∏ i : σ₁, X (R := R) (Sum.inr (Sum.inl i) : σ₀ ⊕ σ₁ ⊕ σ₂)) = _
  rw [Derivation.leibniz_prod, Finset.mul_sum]
  rw [Finset.sum_eq_single i₀]
  · simp only [D, smul_eq_mul, pderiv_X_self, mul_one]
    exact Finset.mul_prod_erase Finset.univ
      (fun i ↦ X (R := R) (Sum.inr (Sum.inl i) : σ₀ ⊕ σ₁ ⊕ σ₂)) (Finset.mem_univ i₀)
  · intro i _ hne
    have hne' : (Sum.inr (Sum.inl i) : σ₀ ⊕ σ₁ ⊕ σ₂) ≠ Sum.inr (Sum.inl i₀) := by
      intro h
      exact hne (Sum.inl.inj (Sum.inr.inj h))
    simp [D, pderiv_X_of_ne hne']
  · intro hmem
    exact absurd (Finset.mem_univ i₀) hmem

private theorem pderiv_prod_inr_inr {R : Type*} [CommRing R] {σ₀ σ₁ σ₂ : Type}
    [Fintype σ₂] (j₀ : σ₂) :
    X (R := R) (σ := σ₀ ⊕ σ₁ ⊕ σ₂) (.inr (.inr j₀)) *
        pderiv (.inr (.inr j₀)) (∏ j : σ₂, X (R := R) (.inr (.inr j))) =
      ∏ j : σ₂, X (.inr (.inr j)) := by
  classical
  let D : Derivation R (MvPolynomial (σ₀ ⊕ σ₁ ⊕ σ₂) R) (MvPolynomial (σ₀ ⊕ σ₁ ⊕ σ₂) R) :=
    pderiv (.inr (.inr j₀))
  change X (R := R) (Sum.inr (Sum.inr j₀) : σ₀ ⊕ σ₁ ⊕ σ₂) *
      D (∏ j : σ₂, X (R := R) (Sum.inr (Sum.inr j) : σ₀ ⊕ σ₁ ⊕ σ₂)) = _
  rw [Derivation.leibniz_prod, Finset.mul_sum]
  rw [Finset.sum_eq_single j₀]
  · simp only [D, smul_eq_mul, pderiv_X_self, mul_one]
    exact Finset.mul_prod_erase Finset.univ
      (fun j ↦ X (R := R) (Sum.inr (Sum.inr j) : σ₀ ⊕ σ₁ ⊕ σ₂)) (Finset.mem_univ j₀)
  · intro j _ hne
    have hne' : (Sum.inr (Sum.inr j) : σ₀ ⊕ σ₁ ⊕ σ₂) ≠ Sum.inr (Sum.inr j₀) := by
      intro h
      exact hne (Sum.inr.inj (Sum.inr.inj h))
    simp [D, pderiv_X_of_ne hne']
  · intro hmem
    exact absurd (Finset.mem_univ j₀) hmem

private theorem pderiv_inr_inl_prod_inr_inr {R : Type*} [CommRing R] {σ₀ σ₁ σ₂ : Type}
    [Fintype σ₂] (i₀ : σ₁) :
    pderiv (R := R) (σ := σ₀ ⊕ σ₁ ⊕ σ₂) (.inr (.inl i₀)) (∏ j : σ₂, X (.inr (.inr j))) = 0 := by
  have hp : ∀ s : Finset σ₂,
      pderiv (R := R) (σ := σ₀ ⊕ σ₁ ⊕ σ₂) (.inr (.inl i₀)) (∏ j ∈ s, X (.inr (.inr j))) = 0 := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hne : (Sum.inr (Sum.inr a) : σ₀ ⊕ σ₁ ⊕ σ₂) ≠ Sum.inr (Sum.inl i₀) := by simp
      rw [Finset.prod_insert ha, pderiv_mul, ih, pderiv_X_of_ne hne, zero_mul, mul_zero, add_zero]
  exact hp Finset.univ

private theorem pderiv_inr_inr_prod_inr_inl {R : Type*} [CommRing R] {σ₀ σ₁ σ₂ : Type}
    [Fintype σ₁] (j₀ : σ₂) :
    pderiv (R := R) (σ := σ₀ ⊕ σ₁ ⊕ σ₂) (.inr (.inr j₀)) (∏ i : σ₁, X (.inr (.inl i))) = 0 := by
  have hp : ∀ s : Finset σ₁,
      pderiv (R := R) (σ := σ₀ ⊕ σ₁ ⊕ σ₂) (.inr (.inr j₀)) (∏ i ∈ s, X (.inr (.inl i))) = 0 := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hne : (Sum.inr (Sum.inl a) : σ₀ ⊕ σ₁ ⊕ σ₂) ≠ Sum.inr (Sum.inr j₀) := by simp
      rw [Finset.prod_insert ha, pderiv_mul, ih, pderiv_X_of_ne hne, zero_mul, mul_zero, add_zero]
  exact hp Finset.univ

/-- For nonempty variable blocks `σ₁`, `σ₂` and unit constant term `c₀`, `1` lies in the Jacobian
ideal of `hypersurfacePoly`. -/
theorem hypersurfacePoly_one_mem_jacobianIdeal (R : Type u) [CommRing R] (σ₀ σ₁ σ₂ : Type)
    [Fintype σ₁] [Fintype σ₂] [Nonempty σ₁] [Nonempty σ₂] (c₀ c₁ c₂ : R) (hc₀ : IsUnit c₀) :
    1 ∈ Ideal.span
      (insert (hypersurfacePoly R σ₀ σ₁ σ₂ c₀ c₁ c₂)
        (Set.range fun s : σ₀ ⊕ σ₁ ⊕ σ₂ ↦
          pderiv s (hypersurfacePoly R σ₀ σ₁ σ₂ c₀ c₁ c₂))) := by
  obtain ⟨i₀⟩ := ‹Nonempty σ₁›
  obtain ⟨j₀⟩ := ‹Nonempty σ₂›
  let f := hypersurfacePoly R σ₀ σ₁ σ₂ c₀ c₁ c₂
  let J := Ideal.span (insert f (Set.range fun s : σ₀ ⊕ σ₁ ⊕ σ₂ ↦ pderiv s f))
  have h1 :
      X (.inr (.inl i₀)) * pderiv (.inr (.inl i₀)) f =
        C c₁ * ∏ i : σ₁, X (.inr (.inl i)) := by
    simp only [f, hypersurfacePoly_def, map_add, pderiv_C, zero_add, pderiv_C_mul,
      pderiv_inr_inl_prod_inr_inr, mul_zero, add_zero]
    rw [mul_left_comm, pderiv_prod_inr_inl]
  have h2 :
      X (.inr (.inr j₀)) * pderiv (.inr (.inr j₀)) f =
        C c₂ * ∏ j : σ₂, X (.inr (.inr j)) := by
    simp only [f, hypersurfacePoly_def, map_add, pderiv_C, zero_add, pderiv_C_mul,
      pderiv_inr_inr_prod_inr_inl, mul_zero, add_zero]
    rw [mul_left_comm, pderiv_prod_inr_inr]
  have hc0_mem : C c₀ ∈ J := by
    have heq :
        C c₀ =
          f - X (.inr (.inl i₀)) * pderiv (.inr (.inl i₀)) f -
            X (.inr (.inr j₀)) * pderiv (.inr (.inr j₀)) f := by
      rw [h1, h2]
      dsimp only [f]
      rw [hypersurfacePoly_def]
      ring
    rw [heq]
    refine Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert f _)) ?_) ?_
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨_, rfl⟩))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨_, rfl⟩))
  change 1 ∈ J
  rw [Ideal.eq_top_of_isUnit_mem J hc0_mem (hc₀.map C)]
  trivial

/-- The undeformed hypersurface chart ring is smooth as an `R`-algebra. -/
theorem hypersurfacePoly_algebraSmooth (R : Type u) [CommRing R] (σ₀ σ₁ σ₂ : Type)
    [Finite σ₀] [Fintype σ₁] [Fintype σ₂] [Nonempty σ₁] [Nonempty σ₂] (c₀ c₁ c₂ : R)
    (hc₀ : IsUnit c₀) :
    Algebra.Smooth R
      (MvPolynomial (σ₀ ⊕ σ₁ ⊕ σ₂) R ⧸ Ideal.span {hypersurfacePoly R σ₀ σ₁ σ₂ c₀ c₁ c₂}) := by
  cases nonempty_fintype σ₀
  exact algebraSmooth_one_rel _ (hypersurfacePoly_one_mem_jacobianIdeal R σ₀ σ₁ σ₂ c₀ c₁ c₂ hc₀)

/-- The undeformed hypersurface chart scheme is smooth of relative dimension
`Fintype.card (σ₀ ⊕ σ₁ ⊕ σ₂) - 1` over `Spec R`. -/
theorem hypersurfacePoly_smoothOfRelativeDimension (R : Type u) [CommRing R] (σ₀ σ₁ σ₂ : Type)
    [Fintype σ₀] [Fintype σ₁] [Fintype σ₂] [Nonempty σ₁] [Nonempty σ₂] (c₀ c₁ c₂ : R)
    (hc₀ : IsUnit c₀) :
    SmoothOfRelativeDimension (Fintype.card (σ₀ ⊕ σ₁ ⊕ σ₂) - 1)
      (Spec.map
        (CommRingCat.ofHom
          (algebraMap R
            (MvPolynomial (σ₀ ⊕ σ₁ ⊕ σ₂) R ⧸
              Ideal.span {hypersurfacePoly R σ₀ σ₁ σ₂ c₀ c₁ c₂})))) :=
  smoothOfRelativeDimension_one_rel _
    (hypersurfacePoly_one_mem_jacobianIdeal R σ₀ σ₁ σ₂ c₀ c₁ c₂ hc₀)

/-- The undeformed hypersurface chart scheme is smooth over `Spec R`. -/
theorem hypersurfacePoly_smooth (R : Type u) [CommRing R] (σ₀ σ₁ σ₂ : Type)
    [Finite σ₀] [Fintype σ₁] [Fintype σ₂] [Nonempty σ₁] [Nonempty σ₂] (c₀ c₁ c₂ : R)
    (hc₀ : IsUnit c₀) :
    Smooth
      (Spec.map
        (CommRingCat.ofHom
          (algebraMap R
            (MvPolynomial (σ₀ ⊕ σ₁ ⊕ σ₂) R ⧸
              Ideal.span {hypersurfacePoly R σ₀ σ₁ σ₂ c₀ c₁ c₂})))) := by
  cases nonempty_fintype σ₀
  exact smooth_one_rel _ (hypersurfacePoly_one_mem_jacobianIdeal R σ₀ σ₁ σ₂ c₀ c₁ c₂ hc₀)

private theorem pderiv_prod_pair {R : Type*} [CommRing R] {i j k : Fin 4}
    (hki : k ≠ i) (hkj : k ≠ j) (n : ℕ) (γ : Fin n → R) :
    pderiv (R := R) k (X i * ∏ l : Fin n, (X i * X j - C (γ l))) = 0 := by
  classical
  rw [pderiv_mul, pderiv_X_of_ne hki.symm, zero_mul, zero_add]
  have hp : ∀ s : Finset (Fin n),
      pderiv (R := R) k (∏ l ∈ s, (X i * X j - C (γ l))) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, pderiv_mul, ih, mul_zero, add_zero, map_sub, pderiv_mul,
        pderiv_X_of_ne hki.symm, pderiv_X_of_ne hkj.symm, pderiv_C, zero_mul, mul_zero,
        add_zero, sub_zero, zero_mul]
  rw [hp Finset.univ, mul_zero]

/-- For unit `c₀`, `1` lies in the ideal generated by `deformedRel1`, `deformedChartRel2`, and
their $2 \times 2$ Jacobian minors. -/
theorem deformedChart_one_mem_jacobianIdeal (R : Type u) [CommRing R] (c₀ c₁ c₂ : R)
    (hc₀ : IsUnit c₀) (n m : ℕ) (α₀ : R) (α : Fin n → R) (β : Fin m → R) :
    1 ∈ Ideal.span
      ({deformedRel1 R α₀, deformedChartRel2 R c₀ c₁ c₂ n m α β} ∪
        Set.range fun p : Fin 4 × Fin 4 ↦
          pderiv p.1 (deformedRel1 R α₀) *
            pderiv p.2 (deformedChartRel2 R c₀ c₁ c₂ n m α β) -
          pderiv p.2 (deformedRel1 R α₀) *
            pderiv p.1 (deformedChartRel2 R c₀ c₁ c₂ n m α β)) := by
  let f₁ := deformedRel1 R α₀
  let f₂ := deformedChartRel2 R c₀ c₁ c₂ n m α β
  let P₁ : MvPolynomial (Fin 4) R := X 0 * ∏ i : Fin n, (X 0 * X 1 - C (α i))
  let P₂ : MvPolynomial (Fin 4) R := X 2 * ∏ j : Fin m, (X 2 * X 3 - C (β j))
  let J := Ideal.span
    ({f₁, f₂} ∪ Set.range fun p : Fin 4 × Fin 4 ↦
      pderiv p.1 f₁ * pderiv p.2 f₂ - pderiv p.2 f₁ * pderiv p.1 f₂)
  have hp10 : pderiv 1 f₁ * pderiv 0 f₂ - pderiv 0 f₁ * pderiv 1 f₂ = C c₁ * P₁ := by
    have hf₁0 : pderiv 0 f₁ = X 1 := by
      simp [f₁, deformedRel1_def]
    have hf₁1 : pderiv 1 f₁ = X 0 := by
      simp [f₁, deformedRel1_def]
    have hf₂0 : pderiv 0 f₂ = C c₁ * pderiv 0 P₁ := by
      dsimp only [f₂, P₁]
      rw [deformedChartRel2_def, map_add, map_add, pderiv_C, zero_add, pderiv_C_mul,
        pderiv_C_mul, pderiv_prod_pair (i := 2) (j := 3) (by decide) (by decide), mul_zero,
        add_zero]
    have hf₂1 : pderiv 1 f₂ = C c₁ * pderiv 1 P₁ := by
      dsimp only [f₂, P₁]
      rw [deformedChartRel2_def, map_add, map_add, pderiv_C, zero_add, pderiv_C_mul,
        pderiv_C_mul, pderiv_prod_pair (i := 2) (j := 3) (by decide) (by decide), mul_zero,
        add_zero]
    rw [hf₁0, hf₁1, hf₂0, hf₂1]
    have he := jacobian_euler_identity_vars R (by decide : (0 : Fin 4) ≠ 1) n α
    calc
      X 0 * (C c₁ * pderiv 0 P₁) - X 1 * (C c₁ * pderiv 1 P₁)
          = C c₁ * (X 0 * pderiv 0 P₁ - X 1 * pderiv 1 P₁) := by ring
      _ = C c₁ * P₁ := by rw [he]
  have hp32 : pderiv 3 f₁ * pderiv 2 f₂ - pderiv 2 f₁ * pderiv 3 f₂ = -(C c₂ * P₂) := by
    have hf₁2 : pderiv 2 f₁ = -X 3 := by
      simp [f₁, deformedRel1_def]
    have hf₁3 : pderiv 3 f₁ = -X 2 := by
      simp [f₁, deformedRel1_def]
    have hf₂2 : pderiv 2 f₂ = C c₂ * pderiv 2 P₂ := by
      dsimp only [f₂, P₂]
      rw [deformedChartRel2_def, map_add, map_add, pderiv_C, zero_add, pderiv_C_mul,
        pderiv_C_mul, pderiv_prod_pair (i := 0) (j := 1) (by decide) (by decide), mul_zero,
        zero_add]
    have hf₂3 : pderiv 3 f₂ = C c₂ * pderiv 3 P₂ := by
      dsimp only [f₂, P₂]
      rw [deformedChartRel2_def, map_add, map_add, pderiv_C, zero_add, pderiv_C_mul,
        pderiv_C_mul, pderiv_prod_pair (i := 0) (j := 1) (by decide) (by decide), mul_zero,
        zero_add]
    rw [hf₁2, hf₁3, hf₂2, hf₂3]
    have he := jacobian_euler_identity_vars R (by decide : (2 : Fin 4) ≠ 3) m β
    calc
      (-X 2) * (C c₂ * pderiv 2 P₂) - (-X 3) * (C c₂ * pderiv 3 P₂)
          = -(C c₂ * (X 2 * pderiv 2 P₂ - X 3 * pderiv 3 P₂)) := by ring
      _ = -(C c₂ * P₂) := by rw [he]
  have hf₂J : f₂ ∈ J := Ideal.subset_span (.inl (Set.mem_insert_of_mem f₁ rfl))
  have hm₁J : C c₁ * P₁ ∈ J := by
    rw [← hp10]
    exact Ideal.subset_span (.inr ⟨(1, 0), rfl⟩)
  have hm₂J : -(C c₂ * P₂) ∈ J := by
    rw [← hp32]
    exact Ideal.subset_span (.inr ⟨(3, 2), rfl⟩)
  have hc0_mem : C c₀ ∈ J := by
    have heq : C c₀ = f₂ - C c₁ * P₁ + -(C c₂ * P₂) := by
      simp only [f₂, deformedChartRel2_def, P₁, P₂]
      ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.sub_mem _ hf₂J hm₁J) hm₂J
  change 1 ∈ J
  rw [Ideal.eq_top_of_isUnit_mem J hc0_mem (hc₀.map C)]
  trivial

/-- Smoothness of the deformed chart coordinate ring as an `R`-algebra when `IsUnit c₀`. -/
theorem deformedChart_algebraSmooth (R : Type u) [CommRing R] (c₀ c₁ c₂ : R) (hc₀ : IsUnit c₀)
    (n m : ℕ) (α₀ : R) (α : Fin n → R) (β : Fin m → R) :
    Algebra.Smooth R
      (MvPolynomial (Fin 4) R ⧸
        Ideal.span {deformedRel1 R α₀, deformedChartRel2 R c₀ c₁ c₂ n m α β}) :=
  algebraSmooth_two_rels _ _ (deformedChart_one_mem_jacobianIdeal R c₀ c₁ c₂ hc₀ n m α₀ α β)

/-- The deformed chart scheme is smooth of relative dimension `2` over `Spec R` when
`IsUnit c₀`. -/
theorem deformedChart_smoothOfRelativeDimension (R : Type u) [CommRing R] (c₀ c₁ c₂ : R)
    (hc₀ : IsUnit c₀) (n m : ℕ) (α₀ : R) (α : Fin n → R) (β : Fin m → R) :
    SmoothOfRelativeDimension 2
      (Spec.map
        (CommRingCat.ofHom
          (algebraMap R
            (MvPolynomial (Fin 4) R ⧸
              Ideal.span {deformedRel1 R α₀, deformedChartRel2 R c₀ c₁ c₂ n m α β})))) := by
  simpa using
    smoothOfRelativeDimension_two_rels
      (deformedRel1 R α₀) (deformedChartRel2 R c₀ c₁ c₂ n m α β)
      (deformedChart_one_mem_jacobianIdeal R c₀ c₁ c₂ hc₀ n m α₀ α β)

/-- The deformed chart scheme is smooth over `Spec R` when `IsUnit c₀`. -/
theorem deformedChart_smooth (R : Type u) [CommRing R] (c₀ c₁ c₂ : R) (hc₀ : IsUnit c₀)
    (n m : ℕ) (α₀ : R) (α : Fin n → R) (β : Fin m → R) :
    Smooth
      (Spec.map
        (CommRingCat.ofHom
          (algebraMap R
            (MvPolynomial (Fin 4) R ⧸
              Ideal.span {deformedRel1 R α₀, deformedChartRel2 R c₀ c₁ c₂ n m α β})))) :=
  have : SmoothOfRelativeDimension 2
      (Spec.map
        (CommRingCat.ofHom
          (algebraMap R
            (MvPolynomial (Fin 4) R ⧸
              Ideal.span {deformedRel1 R α₀, deformedChartRel2 R c₀ c₁ c₂ n m α β})))) :=
    deformedChart_smoothOfRelativeDimension R c₀ c₁ c₂ hc₀ n m α₀ α β
  SmoothOfRelativeDimension.smooth 2 _

private theorem finSuccEquiv_deformedRel1 (R : Type*) [CommRing R] (α₀ : R) :
    finSuccEquiv R 3 (deformedRel1 R α₀) =
      Polynomial.C (X (0 : Fin 3)) * Polynomial.X -
        Polynomial.C (X (1 : Fin 3) * X 2 - C α₀) := by
  rw [deformedRel1_def]
  simp only [map_add, map_sub, map_mul, finSuccEquiv_X_zero,
    show (1 : Fin 4) = (0 : Fin 3).succ by decide,
    show (2 : Fin 4) = (1 : Fin 3).succ by decide,
    show (3 : Fin 4) = (2 : Fin 3).succ by decide,
    finSuccEquiv_X_succ]
  rw [finSuccEquiv_apply, eval₂Hom_C, RingHom.coe_comp, Function.comp_apply]
  ring

private theorem linear_poly_ker_eq_span {A : Type*} [CommRing A] [IsDomain A]
    {a b : A} (ha : a ≠ 0) (hdvd : ∀ {Q : Polynomial A}, Polynomial.C a ∣ Polynomial.C b * Q →
      Polynomial.C a ∣ Q) :
    RingHom.ker
        (Polynomial.eval₂RingHom (algebraMap A (FractionRing A))
          (-(algebraMap A (FractionRing A) b) / algebraMap A (FractionRing A) a)) =
      Ideal.span {Polynomial.C a * Polynomial.X + Polynomial.C b} := by
  let K := FractionRing A
  let g : Polynomial A := Polynomial.C a * Polynomial.X + Polynomial.C b
  let φ : Polynomial A →+* K :=
    Polynomial.eval₂RingHom (algebraMap A K) (-(algebraMap A K b) / algebraMap A K a)
  have haK : algebraMap A K a ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A K).ne ha
  have hφg : φ g = 0 := by
    simp only [g, φ, map_add, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    field_simp [haK]
    ring
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hφg)
  intro P hP
  rw [RingHom.mem_ker] at hP
  have hpow : ∀ (n : ℕ) (P : Polynomial A), P.natDegree ≤ n → φ P = 0 →
      ∃ m : ℕ, ∃ Q : Polynomial A, Polynomial.C a ^ m * P = g * Q := by
    intro n
    induction n with
    | zero =>
      intro P hdeg hφP
      have hP0 : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg
      rw [hP0] at hφP ⊢
      simp only [φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        map_eq_zero_iff _ (IsFractionRing.injective A K)] at hφP
      rw [hφP, map_zero]
      exact ⟨0, 0, by simp⟩
    | succ n ih =>
      intro P hdeg hφP
      let c := P.coeff (n + 1)
      let P' := Polynomial.C a * P - Polynomial.C c * Polynomial.X ^ n * g
      have hP'deg : P'.natDegree ≤ n := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro d hd
        by_cases hd1 : d = n + 1
        · subst hd1
          simp only [P', g, Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_add]
          have h1 : (Polynomial.C c * Polynomial.X ^ n * (Polynomial.C a * Polynomial.X)).coeff
              (n + 1) = c * a := by
            rw [show Polynomial.C c * Polynomial.X ^ n * (Polynomial.C a * Polynomial.X) =
                Polynomial.C (c * a) * Polynomial.X ^ (n + 1) by
              rw [Polynomial.C_mul, pow_succ]; ring, Polynomial.coeff_C_mul_X_pow]
            simp
          have h2 : (Polynomial.C c * Polynomial.X ^ n * Polynomial.C b).coeff (n + 1) = 0 := by
            rw [show Polynomial.C c * Polynomial.X ^ n * Polynomial.C b =
                Polynomial.C (c * b) * Polynomial.X ^ n by rw [Polynomial.C_mul]; ring,
              Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by intro h; omega)]
          simp only [Polynomial.coeff_add, h1, h2, add_zero, c]
          ring
        · have hPd : P.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hgdeg : (Polynomial.C c * Polynomial.X ^ n * g).natDegree ≤ n + 1 := by
            refine (Polynomial.natDegree_mul_le).trans ?_
            have h1 : (Polynomial.C c * Polynomial.X ^ n).natDegree ≤ n :=
              (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            have h2 : g.natDegree ≤ 1 := by
              refine (Polynomial.natDegree_add_le _ _).trans ?_
              exact max_le
                ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp)
            omega
          have hgd : (Polynomial.C c * Polynomial.X ^ n * g).coeff d = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [P', hPd, hgd]
      have hφP' : φ P' = 0 := by
        simp only [P', map_sub, map_mul, hφP, hφg, mul_zero, sub_self]
      obtain ⟨m, Q', hQ'⟩ := ih P' hP'deg hφP'
      refine ⟨m + 1, Q' + Polynomial.C a ^ m * Polynomial.C c * Polynomial.X ^ n, ?_⟩
      calc
        Polynomial.C a ^ (m + 1) * P
            = Polynomial.C a ^ m * (P' + Polynomial.C c * Polynomial.X ^ n * g) := by
              simp only [P']
              ring
        _ = g * Q' + Polynomial.C a ^ m * (Polynomial.C c * Polynomial.X ^ n * g) := by
              rw [mul_add, hQ']
        _ = g * (Q' + Polynomial.C a ^ m * Polynomial.C c * Polynomial.X ^ n) := by ring
  obtain ⟨m, Q, hQ⟩ := hpow P.natDegree P le_rfl hP
  have hcancel : ∀ (m : ℕ) (P Q : Polynomial A), Polynomial.C a ^ m * P = g * Q →
      ∃ Q₀ : Polynomial A, P = g * Q₀ := by
    intro m
    induction m with
    | zero =>
      intro P Q h
      exact ⟨Q, by simpa using h⟩
    | succ m ih =>
      intro P Q h
      have hdvd_prod : Polynomial.C a ∣ g * Q :=
        ⟨Polynomial.C a ^ m * P, by rw [← h, pow_succ', mul_assoc]⟩
      have hdvd_bQ : Polynomial.C a ∣ Polynomial.C b * Q := by
        obtain ⟨R, hR⟩ := hdvd_prod
        refine ⟨R - Polynomial.X * Q, ?_⟩
        calc
          Polynomial.C b * Q = g * Q - Polynomial.C a * (Polynomial.X * Q) := by
            simp only [g]
            ring
          _ = Polynomial.C a * R - Polynomial.C a * (Polynomial.X * Q) := by rw [hR]
          _ = Polynomial.C a * (R - Polynomial.X * Q) := by ring
      obtain ⟨Q', rfl⟩ := hdvd hdvd_bQ
      have hca : Polynomial.C a ≠ 0 := by simp [ha]
      have h' : Polynomial.C a ^ m * P = g * Q' := by
        apply mul_left_cancel₀ hca
        calc
          Polynomial.C a * (Polynomial.C a ^ m * P) = Polynomial.C a ^ (m + 1) * P := by
            rw [pow_succ', mul_assoc]
          _ = g * (Polynomial.C a * Q') := h
          _ = Polynomial.C a * (g * Q') := by ring
      exact ih P Q' h'
  obtain ⟨Q₀, rfl⟩ := hcancel m P Q hQ
  exact Ideal.mem_span_singleton.mpr ⟨Q₀, rfl⟩

/-- The hypersurface quotient `MvPolynomial (Fin 4) k ⧸ Ideal.span {deformedRel1 k α₀}`
is an integral domain over any field `k`. -/
theorem isDomain_quotient_deformedRel1 (k : Type*) [Field k] (α₀ : k) :
    IsDomain (MvPolynomial (Fin 4) k ⧸ Ideal.span {deformedRel1 k α₀}) := by
  let A := MvPolynomial (Fin 3) k
  let a : A := X 0
  let b : A := -(X 1 * X 2 - C α₀)
  let g : Polynomial A := Polynomial.C a * Polynomial.X + Polynomial.C b
  let e : MvPolynomial (Fin 4) k ≃ₐ[k] Polynomial A := finSuccEquiv k 3
  have he : e (deformedRel1 k α₀) = g := by
    rw [finSuccEquiv_deformedRel1]
    simp only [g, a, b, map_neg]
    ring
  let ev0 : A →+* MvPolynomial (Fin 2) k :=
    (Polynomial.evalRingHom 0).comp (finSuccEquiv k 2).toRingHom
  have hev0_a : ev0 a = 0 := by
    dsimp only [ev0, a]
    rw [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
      show (X (0 : Fin 3) : A) = X 0 from rfl, finSuccEquiv_X_zero,
      Polynomial.coe_evalRingHom, Polynomial.eval_X]
  have hev0_b : ev0 b ≠ 0 := by
    have hval : ev0 b = -(X 0 * X 1 - C α₀) := by
      dsimp only [ev0, b]
      rw [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, map_neg, map_sub, map_mul,
        show (X (1 : Fin 3) : A) = X (0 : Fin 2).succ from rfl,
        show (X (2 : Fin 3) : A) = X (1 : Fin 2).succ from rfl,
        finSuccEquiv_X_succ, finSuccEquiv_X_succ, finSuccEquiv_apply, eval₂Hom_C,
        RingHom.coe_comp, Function.comp_apply]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_neg, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C]
    intro h0
    rw [hval] at h0
    let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) k ↦ p.coeff d₀) h0
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ d₀ := by
      intro heq
      have h0' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
      simp [d₀] at h0'
    have h1 : (-(X (0 : Fin 2) * X 1 - C α₀ : MvPolynomial (Fin 2) k)).coeff d₀ = -1 := by
      rw [coeff_neg, coeff_sub, coeff_C_of_ne_zero hne0.symm, sub_zero, X, X,
        monomial_mul_monomial, one_mul, coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [h1, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    exact neg_ne_zero.mpr one_ne_zero hcoeff
  have ha0 : a ≠ 0 := X_ne_zero 0
  have hdvd : ∀ {Q : Polynomial A}, Polynomial.C a ∣ Polynomial.C b * Q →
      Polynomial.C a ∣ Q := by
    intro Q ⟨R, hR⟩
    have hmap : Polynomial.C (ev0 b) * Q.map ev0 = 0 := by
      have h := congrArg (Polynomial.map ev0) hR
      simp only [Polynomial.map_mul, Polynomial.map_C, hev0_a, Polynomial.C_0, zero_mul] at h
      exact h
    have hQ0 : Q.map ev0 = 0 :=
      (mul_eq_zero.mp hmap).resolve_left (Polynomial.C_ne_zero.mpr hev0_b)
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro n
    have hn : ev0 (Q.coeff n) = 0 := by
      have := congrArg (fun p : Polynomial (MvPolynomial (Fin 2) k) ↦ p.coeff n) hQ0
      simpa using this
    have hXdvd : Polynomial.X ∣ finSuccEquiv k 2 (Q.coeff n) := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      simpa [ev0] using hn
    obtain ⟨q, hq⟩ := hXdvd
    refine ⟨(finSuccEquiv k 2).symm q, ?_⟩
    apply (finSuccEquiv k 2).injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    simpa [a, show (X (0 : Fin 3) : A) = X 0 from rfl, finSuccEquiv_X_zero] using hq
  let φ : Polynomial A →+* FractionRing A :=
    Polynomial.eval₂RingHom (algebraMap A (FractionRing A))
      (-(algebraMap A (FractionRing A) b) / algebraMap A (FractionRing A) a)
  have hker : RingHom.ker φ = Ideal.span {g} := linear_poly_ker_eq_span ha0 hdvd
  let ψ : MvPolynomial (Fin 4) k →+* FractionRing A := φ.comp e.toRingHom
  have hkerψ : RingHom.ker ψ = Ideal.span {deformedRel1 k α₀} := by
    ext x
    simp only [ψ, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv]
    rw [← RingHom.mem_ker, hker, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨e.symm q, ?_⟩
      apply e.injective
      rw [map_mul, he, AlgEquiv.apply_symm_apply, hq]
    · rintro ⟨q, rfl⟩
      exact ⟨e q, by rw [map_mul, he]⟩
  let lift : MvPolynomial (Fin 4) k ⧸ Ideal.span {deformedRel1 k α₀} →+* FractionRing A :=
    Ideal.Quotient.lift (Ideal.span {deformedRel1 k α₀}) ψ
      (fun _ hx ↦ RingHom.mem_ker.mp (hkerψ ▸ hx))
  have hlift_inj : Function.Injective lift := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hkerψ ▸ RingHom.mem_ker.mpr hx)
  exact Function.Injective.isDomain lift hlift_inj

/-- Krull dimension `2` of the deformed chart coordinate ring over any field `k` when `c₂ ≠ 0`. -/
theorem deformedChart_ringKrullDim_eq_two (k : Type*) [Field k] (c₀ c₁ c₂ : k) (hc₂ : c₂ ≠ 0)
    (n m : ℕ) (α₀ : k) (α : Fin n → k) (β : Fin m → k) :
    ringKrullDim
        (MvPolynomial (Fin 4) k ⧸
          Ideal.span {deformedRel1 k α₀, deformedChartRel2 k c₀ c₁ c₂ n m α β}) =
      2 := by
  classical
  let A := MvPolynomial (Fin 4) k
  let f₁ : A := deformedRel1 k α₀
  let f₂ : A := deformedChartRel2 k c₀ c₁ c₂ n m α β
  let I : Ideal A := Ideal.span {f₁, f₂}
  have hnt : Nontrivial (A ⧸ I) :=
    deformedChart_quotient_nontrivial k c₀ c₁ c₂ (Ne.isUnit hc₂) n m α₀ α β
  have hIne : I ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp hnt
  have hdimA : ringKrullDim A = 4 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_fin]
    rfl
  have hle : ringKrullDim (A ⧸ I) ≤ 2 := by
    let I₁ : Ideal A := Ideal.span {f₁}
    let S := A ⧸ I₁
    have hf₁0 : f₁ ≠ 0 := by
      intro h0
      let d₀ : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
      have hcoeff := congrArg (fun p : A ↦ p.coeff d₀) h0
      have hne0 : (0 : Fin 4 →₀ ℕ) ≠ d₀ := by
        intro heq
        have h0' := congrArg (fun d : Fin 4 →₀ ℕ ↦ d 0) heq
        simp [d₀] at h0'
      have hne23 : Finsupp.single (2 : Fin 4) 1 + Finsupp.single 3 1 ≠ d₀ := by
        intro heq
        have h0' := congrArg (fun d : Fin 4 →₀ ℕ ↦ d 0) heq
        simp [d₀] at h0'
      have h1 : f₁.coeff d₀ = 1 := by
        rw [show f₁ = X 0 * X 1 - X 2 * X 3 + C α₀ from rfl]
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub,
          coeff_C_of_ne_zero hne0.symm, add_zero, X, X, monomial_mul_monomial, one_mul,
          coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          X, X, monomial_mul_monomial, one_mul, coeff_monomial,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne23), sub_zero]
      rw [h1, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
      exact one_ne_zero hcoeff
    have hdimS : ringKrullDim S + 1 ≤ ringKrullDim A :=
      ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf₁0)
    have hdomS : IsDomain S := isDomain_quotient_deformedRel1 k α₀
    let f₂' : S := Ideal.Quotient.mk I₁ f₂
    have hf₂'0 : f₂' ≠ 0 := by
      intro h0
      have hmem : f₂ ∈ I₁ := Ideal.Quotient.eq_zero_iff_mem.mp h0
      have hψf₂ : evalAOneHom k α₀ f₂ = 0 := by
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
        have := congrArg (evalAOneHom k α₀) hq
        rw [map_mul, evalAOneHom_deformedRel1, zero_mul] at this
        exact this
      let d₁ : Fin 2 →₀ ℕ := Finsupp.single 0 (m + 1) + Finsupp.single 1 m
      have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) k ↦ p.coeff d₁) hψf₂
      rw [evalAOneHom_deformedChartRel2_coeff, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply] at hcoeff
      exact hc₂ hcoeff
    have hdimQ : ringKrullDim (S ⧸ Ideal.span {f₂'}) + 1 ≤ ringKrullDim S :=
      ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf₂'0)
    have hI₁le : I₁ ≤ I :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_insert f₁ {f₂}))
    have hmapI : I.map (Ideal.Quotient.mk I₁) = Ideal.span {f₂'} := by
      rw [show I = Ideal.span ({f₁, f₂} : Set A) from rfl, Ideal.map_span, Set.image_insert_eq,
        Set.image_singleton, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f₁)]
      refine le_antisymm (Ideal.span_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      · rintro x (rfl | rfl)
        · exact zero_mem _
        · exact Ideal.mem_span_singleton_self _
      · exact Ideal.subset_span (Set.mem_insert_of_mem (0 : S) rfl)
    have heqdim : ringKrullDim (S ⧸ Ideal.span {f₂'}) = ringKrullDim (A ⧸ I) := by
      rw [← hmapI]
      exact ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hI₁le)
    rw [heqdim] at hdimQ
    have hsum : ringKrullDim (A ⧸ I) + 1 + 1 ≤ 4 :=
      (add_le_add_left hdimQ 1).trans (hdimS.trans hdimA.le)
    cases h : ringKrullDim (A ⧸ I) with
    | bot => simp
    | coe a =>
      cases a with
      | top =>
        exfalso
        have htop : (↑(⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((4 : ℕ) : WithBot ℕ∞) := by
          simpa [h] using hsum
        exact absurd (WithBot.coe_le_coe.mp htop) (by simp)
      | coe d =>
        have hd : ((d + 2 : ℕ) : WithBot ℕ∞) ≤ ((4 : ℕ) : WithBot ℕ∞) := by
          rw [Nat.cast_add, show ((2 : ℕ) : WithBot ℕ∞) = 1 + 1 by
            rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]]
          simpa [h, add_assoc] using hsum
        have hd' : d ≤ 2 := by
          have := WithBot.coe_le_coe.mp hd
          norm_cast at this
          omega
        change ((d : ℕ) : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞)
        exact_mod_cast hd'
  have hge : (2 : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ I) := by
    obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hIne
    have hPprime : P.IsPrime := hP.1.1
    let s : Finset A := {f₁, f₂}
    have hs : Ideal.span (s : Set A) = I := by
      simp [s, I]
    have hPht : P.height ≤ 2 := by
      have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (hs ▸ hP)
      exact h1.trans (by exact_mod_cast Finset.card_le_two)
    have hform : (P.height : WithBot ℕ∞) + ringKrullDim (A ⧸ P) = 4 := by
      have := Ideal.height_add_ringKrullDim_quotient_of_finiteType k P
      rwa [hdimA] at this
    have hsurj : ringKrullDim (A ⧸ P) ≤ ringKrullDim (A ⧸ I) :=
      ringKrullDim_le_of_surjective (Ideal.Quotient.factor hP.1.2)
        (Ideal.Quotient.factor_surjective hP.1.2)
    have hPge : (2 : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ P) := by
      cases h : ringKrullDim (A ⧸ P) with
      | bot =>
        exfalso
        exact Order.bot_lt_krullDim.ne' h
      | coe a =>
        cases a with
        | top =>
          exfalso
          have htop : (↑(⊤ : ℕ∞) : WithBot ℕ∞) = ((4 : ℕ) : WithBot ℕ∞) := by
            simpa [h] using hform
          exact absurd (WithBot.coe_inj.mp htop) (by simp)
        | coe d =>
          cases hht : P.height with
          | top =>
            exfalso
            have htop : (↑(⊤ : ℕ∞) : WithBot ℕ∞) = ((4 : ℕ) : WithBot ℕ∞) := by
              simpa [h, hht] using hform
            exact absurd (WithBot.coe_inj.mp htop) (by simp)
          | coe mht =>
            have hsum' : ((mht + d : ℕ) : WithBot ℕ∞) = ((4 : ℕ) : WithBot ℕ∞) := by
              push_cast
              simpa [h, hht] using hform
            have hmht : mht ≤ 2 := by
              rw [hht] at hPht
              exact_mod_cast hPht
            have hsum'' : mht + d = 4 := by
              have := WithBot.coe_inj.mp hsum'
              exact_mod_cast this
            have hd2 : 2 ≤ d := by omega
            change ((2 : ℕ) : WithBot ℕ∞) ≤ ((d : ℕ) : WithBot ℕ∞)
            exact_mod_cast hd2
    exact hPge.trans hsurj
  exact le_antisymm hle hge

/-- Krull dimension `2` of the deformed chart coordinate ring
`MvPolynomial (Fin 4) k ⧸ Ideal.span {deformedRel1 k α₀, deformedRel2 k n m α β}`
over any field `k`. -/
theorem deformedRel2_ringKrullDim_eq_two (k : Type*) [Field k] (n m : ℕ) (α₀ : k)
    (α : Fin n → k) (β : Fin m → k) :
    ringKrullDim
        (MvPolynomial (Fin 4) k ⧸ Ideal.span {deformedRel1 k α₀, deformedRel2 k n m α β}) =
      2 := by
  rw [deformedRel2_eq_deformedChartRel2]
  exact deformedChart_ringKrullDim_eq_two k 1 (-1) 1 one_ne_zero n m α₀ α β

end ChartApplications

end Papers.arxiv_2309_02982
