module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minchan Kang, "Integral periodic orbits on
   affine spaces", arXiv:2310.07404 (v1), https://arxiv.org/abs/2310.07404v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_07404.BaseChangeConjugacy
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Matrix.Mul

/-!
# Jacobian Matrices, Taylor Congruences, and Affine Line Orbit Bound

Differential-arithmetic lemmas for polynomial endomorphisms of $\mathbb{A}^N_{\mathbb{Z}}$
(Taylor congruences modulo $p^{2r}$ and chain rule modulo $p$ from Section 2) together with the
elementary bound $|\mathcal{O}_f(P)| \le 2$ for integral periodic orbits on the affine line
$\mathbb{A}^1_{\mathbb{Z}}$ (`arXiv:2310.07404v1`, Section 1).

## Main declarations

* `Papers.arxiv_2310_07404.jacobianAtZero`, `Papers.arxiv_2310_07404.endoJacobianAtZero`,
  `Papers.arxiv_2310_07404.intEndoJacobianAtZero`: Jacobian matrix at the origin for polynomial
  tuples and affine space endomorphisms.
* `Papers.arxiv_2310_07404.mvPolynomial_eval_sub_linear_mem_span_sq`,
  `Papers.arxiv_2310_07404.dvd_intPointEquiv_zeroSection_iterateEndo`,
  `Papers.arxiv_2310_07404.intEndo_iterate_zero_taylor_mod`,
  `Papers.arxiv_2310_07404.intEndo_iterate_zero_geomSum_mod`,
  `Papers.arxiv_2310_07404.intEndoJacobianAtZero_iterateEndo_map_zmod`: Taylor congruences modulo
  $p^{2r}$ and chain rule modulo $p$.
* `Papers.arxiv_2310_07404.primitivePeriod_affineLine_le_two`,
  `Papers.arxiv_2310_07404.affineLine_orbit_le_two`: upper bound of $2$ on the primitive period
  and orbit cardinality of any integral periodic point on $\mathbb{A}^1_{\mathbb{Z}}$.

## Source correspondence

`main.tex` (`arXiv:2310.07404v1`):
* Section 1 (`Introduction`, line 180): `primitivePeriod_affineLine_le_two`,
  `affineLine_orbit_le_two`.
* Section 2 (`Reduction Modulo Prime`, , , lines 234–272):
  `jacobianAtZero`, `endoJacobianAtZero`, `intEndoJacobianAtZero`,
  `mvPolynomial_eval_sub_linear_mem_span_sq`, `dvd_intPointEquiv_zeroSection_iterateEndo`,
  `intEndo_iterate_zero_taylor_mod`, `intEndo_iterate_zero_geomSum_mod`,
  `intEndoJacobianAtZero_iterateEndo_map_zmod`.

## Formalization Notes

None.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AffineSpace
open PaperLib.AlgebraicGeometry.AffineSpace
open scoped Matrix

namespace Papers.arxiv_2310_07404

open scoped Papers.arxiv_2310_07404

/-! ### 1. Jacobian Matrices, Taylor Congruence, and Chain Rule Modulo $p$ -/

section JacobianAndTaylor

/-- Jacobian matrix at `0` associated to `F : Fin N → MvPolynomial (Fin N) R`. -/
noncomputable def jacobianAtZero {N : ℕ} {R : Type*} [CommSemiring R]
    (F : Fin N → MvPolynomial (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ (MvPolynomial.pderiv j (F i)).eval 0

/-- Definitional characterization of `jacobianAtZero`. -/
lemma jacobianAtZero_def {N : ℕ} {R : Type*} [CommSemiring R]
    (F : Fin N → MvPolynomial (Fin N) R) :
    jacobianAtZero F = Matrix.of fun i j ↦ (MvPolynomial.pderiv j (F i)).eval 0 := by rfl

/-- Entrywise formula for `jacobianAtZero`. -/
@[simp] lemma jacobianAtZero_apply {N : ℕ} {R : Type*} [CommSemiring R]
    (F : Fin N → MvPolynomial (Fin N) R) (i j : Fin N) :
    jacobianAtZero F i j = (MvPolynomial.pderiv j (F i)).eval 0 := by rfl

/-- The Jacobian matrix at `0` of `MvPolynomial.X` is `1`. -/
@[simp] lemma jacobianAtZero_X {N : ℕ} {R : Type*} [CommRing R] :
    jacobianAtZero (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R) = 1 := by
  ext i j; rw [jacobianAtZero_apply, MvPolynomial.pderiv_X, Pi.single_apply, Matrix.one_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [Ne.symm h]

/-- Mapping coefficients along `φ : R →+* S` commutes with `jacobianAtZero`. -/
lemma jacobianAtZero_map {N : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Fin N → MvPolynomial (Fin N) R) :
    (jacobianAtZero F).map φ = jacobianAtZero (fun i ↦ MvPolynomial.map φ (F i)) := by
  ext i j; rw [Matrix.map_apply, jacobianAtZero_apply, jacobianAtZero_apply,
    MvPolynomial.pderiv_map, MvPolynomial.eval_map]
  change φ (MvPolynomial.eval₂ (RingHom.id R) 0 (MvPolynomial.pderiv j (F i))) =
    MvPolynomial.eval₂ φ 0 (MvPolynomial.pderiv j (F i))
  rw [MvPolynomial.hom_eval₂, RingHom.comp_id]; congr 1; funext k; simp

/-- Jacobian matrix at the origin of a `Spec (.of R)`-endomorphism. -/
noncomputable def endoJacobianAtZero {N : ℕ} {R : Type} [CommRing R]
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) }) :
    Matrix (Fin N) (Fin N) R := jacobianAtZero (affEndoEquiv N R f)

/-- Definitional characterization of `endoJacobianAtZero`. -/
lemma endoJacobianAtZero_def {N : ℕ} {R : Type} [CommRing R]
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) }) :
    endoJacobianAtZero f = jacobianAtZero (affEndoEquiv N R f) := by rfl

/-- Base change maps `endoJacobianAtZero` entrywise by `φ`. -/
@[simp] lemma endoJacobianAtZero_baseChangeEndo {N : ℕ} {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S)
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) }) :
    endoJacobianAtZero (baseChangeEndo N φ f) = (endoJacobianAtZero f).map φ := by
  rw [endoJacobianAtZero_def, affEndoEquiv_baseChangeEndo, ← jacobianAtZero_map,
    endoJacobianAtZero_def]

/-- Jacobian matrix at the origin of an integral endomorphism of `𝔸(Fin N; Spec (.of ℤ))`. -/
noncomputable def intEndoJacobianAtZero {N : ℕ}
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) : Matrix (Fin N) (Fin N) ℤ :=
  jacobianAtZero (intEndoEquiv N f)

/-- Definitional characterization of `intEndoJacobianAtZero`. -/
lemma intEndoJacobianAtZero_def {N : ℕ}
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    intEndoJacobianAtZero f = jacobianAtZero (intEndoEquiv N f) := by rfl

/-- `endoJacobianAtZero` of `reduceModPEndo p N f` is `intEndoJacobianAtZero f` mod `p`. -/
@[simp] lemma endoJacobianAtZero_reduceModPEndo {N p : ℕ}
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    endoJacobianAtZero (reduceModPEndo p N f) =
      (intEndoJacobianAtZero f).map (Int.castRingHom (ZMod p)) :=
  endoJacobianAtZero_baseChangeEndo (Int.castRingHom (ZMod p)) ⟨f, inferInstance⟩

/-- `endoJacobianAtZero` of `padicIntEndo p N f` is the `ℤ_[p]`-image of
`intEndoJacobianAtZero f`. -/
@[simp] lemma endoJacobianAtZero_padicIntEndo {N p : ℕ} [Fact p.Prime]
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    endoJacobianAtZero (padicIntEndo p N f) =
      (intEndoJacobianAtZero f).map (Int.castRingHom ℤ_[p]) :=
  endoJacobianAtZero_baseChangeEndo (Int.castRingHom ℤ_[p]) ⟨f, inferInstance⟩

private lemma mvPolynomial_eval_sub_eval_zero_mem_span {N : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin N) R) (x : Fin N → R) :
    P.eval x - P.eval 0 ∈ Ideal.span (Set.range x) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa [map_add, add_sub_add_comm] using Ideal.add_mem _ hp hq
  | mul_X p k _ =>
    simp only [map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero, sub_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)

/-- First-order Taylor expansion of a multivariate polynomial at `0`: the remainder lies in
`(Ideal.span (Set.range x)) ^ 2`. -/
theorem mvPolynomial_eval_sub_linear_mem_span_sq {N : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin N) R) (x : Fin N → R) :
    P.eval x - (P.eval 0 + ∑ j, (MvPolynomial.pderiv j P).eval 0 * x j) ∈
      (Ideal.span (Set.range x)) ^ 2 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have hlin : (p + q).eval x -
        ((p + q).eval 0 + ∑ j, (MvPolynomial.pderiv j (p + q)).eval 0 * x j) =
        (p.eval x - (p.eval 0 + ∑ j, (MvPolynomial.pderiv j p).eval 0 * x j)) +
          (q.eval x - (q.eval 0 + ∑ j, (MvPolynomial.pderiv j q).eval 0 * x j)) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [hlin]; exact Ideal.add_mem _ hp hq
  | mul_X p k _ =>
    have hsum : ∑ j, (MvPolynomial.pderiv j (p * MvPolynomial.X k)).eval 0 * x j =
        p.eval 0 * x k := by
      have hterm : ∀ j : Fin N,
          (MvPolynomial.pderiv j (p * MvPolynomial.X k)).eval 0 * x j =
            if j = k then p.eval 0 * x k else 0 := fun j ↦ by
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X,
          Pi.zero_apply, mul_zero, zero_add, MvPolynomial.pderiv_X, Pi.single_apply]
        by_cases hj : j = k <;> simp [hj, Ne.symm]
      simp_rw [hterm]; simp
    have hmul : (p * MvPolynomial.X k).eval x -
        ((p * MvPolynomial.X k).eval 0 +
          ∑ j, (MvPolynomial.pderiv j (p * MvPolynomial.X k)).eval 0 * x j) =
        (p.eval x - p.eval 0) * x k := by
      rw [hsum]; simp only [map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero, zero_add]; ring
    rw [hmul, sq]
    exact Ideal.mul_mem_mul (mvPolynomial_eval_sub_eval_zero_mem_span p x)
      (Ideal.subset_span ⟨k, rfl⟩)

private lemma dvd_eval_sub_zero_of_forall_dvd {N : ℕ} {d : ℤ}
    (P : MvPolynomial (Fin N) ℤ) {x : Fin N → ℤ} (hx : ∀ j, d ∣ x j) :
    d ∣ P.eval x - P.eval 0 := by
  have hle : Ideal.span (Set.range x) ≤ Ideal.span ({d} : Set ℤ) := by
    rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact Ideal.mem_span_singleton.mpr (hx j)
  exact Ideal.mem_span_singleton.mp (hle (mvPolynomial_eval_sub_eval_zero_mem_span P x))

private lemma dvd_eval_sub_linear_of_forall_dvd {N p r : ℕ}
    (P : MvPolynomial (Fin N) ℤ) {x : Fin N → ℤ} (hx : ∀ j, (p : ℤ) ^ r ∣ x j) :
    (p : ℤ) ^ (2 * r) ∣
      P.eval x - (P.eval 0 + ∑ j, (MvPolynomial.pderiv j P).eval 0 * x j) := by
  have hle : Ideal.span (Set.range x) ≤ Ideal.span ({(p : ℤ) ^ r} : Set ℤ) := by
    rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact Ideal.mem_span_singleton.mpr (hx j)
  have hpow : (Ideal.span (Set.range x)) ^ 2 ≤ Ideal.span ({(p : ℤ) ^ (2 * r)} : Set ℤ) := by
    calc (Ideal.span (Set.range x)) ^ 2
        ≤ (Ideal.span ({(p : ℤ) ^ r} : Set ℤ)) ^ 2 := Ideal.pow_right_mono hle 2
      _ = Ideal.span ({((p : ℤ) ^ r) ^ 2} : Set ℤ) := Ideal.span_singleton_pow _ 2
      _ = Ideal.span ({(p : ℤ) ^ (2 * r)} : Set ℤ) := by rw [← pow_mul, mul_comm r 2]
  exact Ideal.mem_span_singleton.mp (hpow (mvPolynomial_eval_sub_linear_mem_span_sq P x))

/-- If `f(0) ≡ 0 (mod p^r)`, then every iterate `f^k(0)` satisfies `f^k(0) ≡ 0 (mod p^r)`. -/
theorem dvd_intPointEquiv_zeroSection_iterateEndo {N p r : ℕ}
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hf : ∀ i, (p : ℤ) ^ r ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ f) i)
    (k : ℕ) (i : Fin N) :
    (p : ℤ) ^ r ∣
      intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo f k) i := by
  induction k generalizing i with
  | zero =>
    rw [iterateEndo_zero, Category.comp_id, intPointEquiv_zeroSection, Pi.zero_apply]
    exact dvd_zero _
  | succ k ih =>
    rw [iterateEndo_succ, ← Category.assoc, intPointEquiv_comp]; dsimp only
    have hsub := dvd_eval_sub_zero_of_forall_dvd (intEndoEquiv N f i) ih
    have h0 : (p : ℤ) ^ r ∣ (intEndoEquiv N f i).eval 0 := by simpa [intPointEquiv_comp] using hf i
    have heq : (intEndoEquiv N f i).eval
        (intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo f k)) =
        ((intEndoEquiv N f i).eval
          (intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo f k)) -
          (intEndoEquiv N f i).eval 0) + (intEndoEquiv N f i).eval 0 := by ring
    rw [heq]; exact dvd_add hsub h0

/-- One-step Taylor congruence modulo `p^(2r)`: if `f(0) ≡ 0 (mod p^r)`, then
`f^(k+1)(0) ≡ f(0) + D(f) *ᵥ f^k(0) (mod p^(2r))`. -/
theorem intEndo_iterate_zero_taylor_mod {N p r : ℕ}
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hf : ∀ i, (p : ℤ) ^ r ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ f) i)
    (k : ℕ) (i : Fin N) :
    intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo f (k + 1)) i ≡
      intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ f) i +
        (intEndoJacobianAtZero f *ᵥ
          intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo f k)) i
      [ZMOD (p : ℤ) ^ (2 * r)] := by
  rw [Int.modEq_iff_dvd]
  have h1 : intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo f (k + 1)) i =
      (intEndoEquiv N f i).eval
        (intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo f k)) := by
    rw [iterateEndo_succ, ← Category.assoc, intPointEquiv_comp]
  have h0 : intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ f) i =
      (intEndoEquiv N f i).eval 0 := by rw [intPointEquiv_comp, intPointEquiv_zeroSection]
  have hjac : (intEndoJacobianAtZero f *ᵥ
      intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo f k)) i =
      ∑ j, (MvPolynomial.pderiv j (intEndoEquiv N f i)).eval 0 *
        intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo f k) j := rfl
  rw [h1, h0, hjac, dvd_sub_comm]
  exact dvd_eval_sub_linear_of_forall_dvd (intEndoEquiv N f i)
    (dvd_intPointEquiv_zeroSection_iterateEndo f hf k)

private lemma int_modEq_sum {ι : Type*} (s : Finset ι) {m : ℤ} {a b : ι → ℤ}
    (h : ∀ j ∈ s, a j ≡ b j [ZMOD m]) : ∑ j ∈ s, a j ≡ ∑ j ∈ s, b j [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Geometric-sum congruence modulo `p^(2r)`: if `f(0) ≡ 0 (mod p^r)`, then
`f^k(0) ≡ (∑ j ∈ Finset.range k, D(f)^j) *ᵥ f(0) (mod p^(2r))`. -/
theorem intEndo_iterate_zero_geomSum_mod {N p r : ℕ}
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hf : ∀ i, (p : ℤ) ^ r ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ f) i)
    (k : ℕ) (i : Fin N) :
    intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo f k) i ≡
      ((∑ j ∈ Finset.range k, intEndoJacobianAtZero f ^ j) *ᵥ
        intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ f)) i
      [ZMOD (p : ℤ) ^ (2 * r)] := by
  induction k generalizing i with
  | zero => simp [iterateEndo_zero, Category.comp_id, intPointEquiv_zeroSection]
  | succ k ih =>
    have hstep := intEndo_iterate_zero_taylor_mod f hf k i
    have hmul :
        (intEndoJacobianAtZero f *ᵥ
          intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo f k)) i ≡
        (intEndoJacobianAtZero f *ᵥ
          ((∑ j ∈ Finset.range k, intEndoJacobianAtZero f ^ j) *ᵥ
            intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ f))) i
        [ZMOD (p : ℤ) ^ (2 * r)] := by
      simp only [Matrix.mulVec, dotProduct]
      exact int_modEq_sum Finset.univ fun j _ ↦ Int.ModEq.mul_left _ (ih j)
    have hrhs :
        intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ f) i +
          (intEndoJacobianAtZero f *ᵥ
            ((∑ j ∈ Finset.range k, intEndoJacobianAtZero f ^ j) *ᵥ
              intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ f))) i =
        ((∑ j ∈ Finset.range (k + 1), intEndoJacobianAtZero f ^ j) *ᵥ
          intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ f)) i := by
      rw [Finset.sum_range_succ', pow_zero, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
        add_comm]
      congr 1; rw [Matrix.mulVec_mulVec, Matrix.mul_sum]
      rw [Finset.sum_congr rfl fun j _ ↦ (pow_succ' (intEndoJacobianAtZero f) j).symm]
    exact hstep.trans (((Int.ModEq.refl _).add hmul).trans (hrhs ▸ Int.ModEq.refl _))

private lemma pderiv_bind₁ {N : ℕ} {R : Type*} [CommRing R]
    (G : Fin N → MvPolynomial (Fin N) R) (P : MvPolynomial (Fin N) R) (k : Fin N) :
    MvPolynomial.pderiv k (MvPolynomial.bind₁ G P) =
      ∑ j, MvPolynomial.bind₁ G (MvPolynomial.pderiv j P) * MvPolynomial.pderiv k (G j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p l hp =>
    have hmul : ∀ j : Fin N,
        MvPolynomial.bind₁ G (MvPolynomial.pderiv j (p * MvPolynomial.X l)) *
          MvPolynomial.pderiv k (G j) =
        MvPolynomial.bind₁ G (MvPolynomial.pderiv j p) * MvPolynomial.pderiv k (G j) * G l +
          if j = l then MvPolynomial.bind₁ G p * MvPolynomial.pderiv k (G l) else 0 := by
      intro j; rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.bind₁_X_right,
        MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases hj : j = l
      · subst hj; simp only [↓reduceIte, map_one, mul_one]; ring
      · simp [hj, Ne.symm hj]; ring
    rw [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.pderiv_mul, hp, Finset.sum_mul,
      Finset.sum_congr rfl (fun j _ ↦ hmul j), Finset.sum_add_distrib, ← Finset.sum_mul]
    simp [add_comm]

private lemma jacobianAtZero_comp_map_eq {N : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (F G : Fin N → MvPolynomial (Fin N) R) (hG : ∀ l, φ ((G l).eval 0) = 0) :
    (jacobianAtZero (fun i ↦ MvPolynomial.bind₁ G (F i))).map φ =
      (jacobianAtZero F).map φ * (jacobianAtZero G).map φ := by
  have hev : ∀ (Q : MvPolynomial (Fin N) R),
      (MvPolynomial.bind₁ G Q).eval 0 = Q.eval (fun l ↦ (G l).eval 0) := fun Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p l hp => simp only [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X, hp]
  ext i k
  rw [Matrix.map_apply, jacobianAtZero_apply, pderiv_bind₁, map_sum, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, Matrix.map_apply, Matrix.map_apply, jacobianAtZero_apply,
    jacobianAtZero_apply]
  congr 1; rw [hev]
  change φ (MvPolynomial.eval₂ (RingHom.id R) (fun l ↦ (G l).eval 0)
      (MvPolynomial.pderiv j (F i))) =
    φ (MvPolynomial.eval₂ (RingHom.id R) 0 (MvPolynomial.pderiv j (F i)))
  rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]; congr 1; funext l
  simp only [Pi.zero_apply, RingHom.map_zero, hG l]

/-- Chain rule modulo `p` for iterated integer endomorphisms: if `f(0) ≡ 0 (mod p)`, then the
reduction modulo `p` of `D(f^k)` equals `D(f)^k mod p`. -/
theorem intEndoJacobianAtZero_iterateEndo_map_zmod {N p : ℕ}
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hf : ∀ i, (p : ℤ) ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ f) i)
    (k : ℕ) :
    (intEndoJacobianAtZero (iterateEndo f k)).map (Int.castRingHom (ZMod p)) =
      ((intEndoJacobianAtZero f).map (Int.castRingHom (ZMod p))) ^ k := by
  have hG : ∀ l, Int.castRingHom (ZMod p) ((intEndoEquiv N f l).eval 0) = 0 := by
    intro l; rw [eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [intPointEquiv_comp] using hf l
  induction k with
  | zero =>
    rw [iterateEndo_zero, intEndoJacobianAtZero_def, intEndoEquiv_id, jacobianAtZero_X,
      Matrix.map_one (Int.castRingHom (ZMod p)) (map_zero _) (map_one _), pow_zero]
  | succ k ih =>
    rw [iterateEndo_succ_left, intEndoJacobianAtZero_def, intEndoEquiv_comp,
      jacobianAtZero_comp_map_eq _ _ _ hG, ← intEndoJacobianAtZero_def,
      ← intEndoJacobianAtZero_def, ih, pow_succ]

end JacobianAndTaylor

/-! ### 2. Integral Periodic Orbits on the Affine Line (§1) -/

section AffineLine

private lemma int_sub_dvd_mvPolynomial_fin_one_eval (Q : MvPolynomial (Fin 1) ℤ) (a b : ℤ) :
    a - b ∣ Q.eval (fun _ ↦ a) - Q.eval (fun _ ↦ b) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa [map_add, add_sub_add_comm] using dvd_add hp hq
  | mul_X p i hp =>
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    have heq : (p * MvPolynomial.X 0).eval (fun _ ↦ a) -
        (p * MvPolynomial.X 0).eval (fun _ ↦ b) =
        (p.eval (fun _ ↦ a) - p.eval (fun _ ↦ b)) * a + p.eval (fun _ ↦ b) * (a - b) := by
      simp only [map_mul, MvPolynomial.eval_X]; ring
    rw [heq]; exact dvd_add (dvd_mul_of_dvd_left hp a) (dvd_mul_left _ _)

/-- Every integral point on `𝔸(Fin 1; Spec (.of ℤ))` has primitive period at most `2` (and `0` if
not periodic). -/
theorem primitivePeriod_affineLine_le_two
    (f : 𝔸(Fin 1; Spec (.of ℤ)) ⟶ 𝔸(Fin 1; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin 1; Spec (.of ℤ))) :
    primitivePeriod (endoPointStep f) P ≤ 2 := by
  by_cases hP : IsPeriodicPoint (endoPointStep f) P
  swap
  · rw [(primitivePeriod_eq_zero_iff _ _).mpr hP]; exact Nat.zero_le 2
  set n := primitivePeriod (endoPointStep f) P
  have hn : 0 < n := primitivePeriod_pos hP
  let x : ℕ → ℤ := fun k ↦ intPointEquiv 1 ((endoPointStep f)^[k] P) 0
  let d : ℕ → ℤ := fun k ↦ x (k + 1) - x k
  have hstep : ∀ k, d k ∣ d (k + 1) := fun k ↦ by
    have hconst : ∀ m, intPointEquiv 1 ((endoPointStep f)^[m] P) = fun _ ↦ x m := fun m ↦
      funext fun i ↦ by rw [Subsingleton.elim i 0]
    have hx1 : x (k + 1) = (intEndoEquiv 1 f 0).eval (fun _ ↦ x k) := by
      dsimp only [x]
      rw [Function.iterate_succ_apply', endoPointStep_def, intPointEquiv_comp, hconst]
    have hx2 : x (k + 2) = (intEndoEquiv 1 f 0).eval (fun _ ↦ x (k + 1)) := by
      dsimp only [x]
      rw [Function.iterate_succ_apply', endoPointStep_def, intPointEquiv_comp, hconst]
    simpa [d, hx1, hx2] using
      int_sub_dvd_mvPolynomial_fin_one_eval (intEndoEquiv 1 f 0) (x (k + 1)) (x k)
  have hdvd_le : ∀ {a b : ℕ}, a ≤ b → d a ∣ d b := fun {a b} hab ↦ by
    induction b, hab using Nat.le_induction with
    | base => exact dvd_refl _ | succ b _ ih => exact dvd_trans ih (hstep b)
  have hper : (endoPointStep f)^[n] P = P := iterate_primitivePeriod (endoPointStep f) P
  have hxn : x n = x 0 := by dsimp [x]; rw [hper]
  have hdn : d n = d 0 := by
    have hxnp1 : x (n + 1) = x 1 := by
      dsimp only [x]; rw [Function.iterate_succ_apply', hper, Function.iterate_one]
    simp [d, hxn, hxnp1]
  by_cases hd0 : d 0 = 0
  · have hfp : (endoPointStep f)^[1] P = P := by
      apply (intPointEquiv 1).injective
      funext i; rw [Subsingleton.elim i 0]; exact sub_eq_zero.mp hd0
    exact (Nat.le_of_dvd Nat.one_pos (primitivePeriod_dvd_of_iterate_eq hfp)).trans (by decide)
  · have hsum : ∑ k ∈ Finset.range n, d k = 0 := by
      have htele : ∀ m, ∑ k ∈ Finset.range m, d k = x m - x 0 := fun m ↦ by
        induction m with | zero => simp | succ m ihm => rw [Finset.sum_range_succ, ihm]; simp [d]
      rw [htele n, hxn, sub_self]
    have hnotall : ¬ ∀ m ≤ n, d m = d 0 := fun hall ↦ by
      have hsum_eq : ∑ k ∈ Finset.range n, d k = (n : ℤ) * d 0 := by
        calc ∑ k ∈ Finset.range n, d k = ∑ _ ∈ Finset.range n, d 0 :=
              Finset.sum_congr rfl fun k hk ↦ hall k (Finset.mem_range.mp hk).le
          _ = (n : ℤ) * d 0 := by simp
      rw [hsum_eq] at hsum; rcases mul_eq_zero.mp hsum with hn0 | hd0'
      · exact hn.ne' (Int.natCast_eq_zero.mp hn0)
      · exact hd0 hd0'
    classical
    have hex : ∃ m, m ≤ n ∧ d m ≠ d 0 := by push Not at hnotall; exact hnotall
    let m0 := Nat.find hex
    have hm0_spec : m0 ≤ n ∧ d m0 ≠ d 0 := Nat.find_spec hex
    have hm0_pos : 0 < m0 := by
      by_contra h0; exact hm0_spec.2 ((Nat.eq_zero_of_not_pos h0) ▸ rfl)
    obtain ⟨k, hk⟩ : ∃ k, m0 = k + 1 := ⟨m0 - 1, (Nat.sub_add_cancel hm0_pos).symm⟩
    have hdk : d k = d 0 := by
      have hlt : k < m0 := hk ▸ Nat.lt_succ_self k
      by_contra hne; exact Nat.find_min hex hlt ⟨hlt.le.trans hm0_spec.1, hne⟩
    have hd_pm : d m0 = d 0 ∨ d m0 = -d 0 :=
      Int.natAbs_eq_natAbs_iff.mp (Nat.dvd_antisymm
        (Int.natAbs_dvd_natAbs.mpr (hdn ▸ hdvd_le hm0_spec.1))
        (Int.natAbs_dvd_natAbs.mpr (hdvd_le (Nat.zero_le m0))))
    have hx_eq : x (k + 2) = x k := by
      have hsum2 : d k + d (k + 1) = 0 := by
        rw [hdk, ← hk, hd_pm.resolve_left hm0_spec.2, add_neg_cancel]
      simp only [d] at hsum2; linarith
    have hQ : (endoPointStep f)^[2] ((endoPointStep f)^[k] P) = (endoPointStep f)^[k] P := by
      apply (intPointEquiv 1).injective
      funext i; rw [Subsingleton.elim i 0, ← Function.iterate_add_apply, add_comm 2 k]; exact hx_eq
    have hdvd2 := primitivePeriod_dvd_of_iterate_eq hQ
    rw [primitivePeriod_apply_iterate hP k] at hdvd2
    exact Nat.le_of_dvd (by decide) hdvd2

/-- Every integral periodic orbit on the affine line `𝔸(Fin 1; Spec (.of ℤ))` has size at most
`2`. -/
theorem affineLine_orbit_le_two
    (f : 𝔸(Fin 1; Spec (.of ℤ)) ⟶ 𝔸(Fin 1; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin 1; Spec (.of ℤ)))
    (hP : IsPeriodicPoint (endoPointStep f) P) :
    (orbit (endoPointStep f) P).ncard ≤ 2 := by
  rw [ncard_orbit_eq_primitivePeriod hP]; exact primitivePeriod_affineLine_le_two f P

end AffineLine

end Papers.arxiv_2310_07404
