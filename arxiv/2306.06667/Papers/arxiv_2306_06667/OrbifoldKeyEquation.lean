module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Doron Gepner,
   "Relationship between two Calabi--Yau orbifolds arising as hyper--surfaces in a quotient of
   the same weighted projective space", arXiv:2306.06667 (v2), https://arxiv.org/abs/2306.06667v2,
   DOI: https://doi.org/10.1016/j.nuclphysb.2023.116313. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Singularity.InvertiblePolynomial
public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2306_06667.BivariateLoop
public import Papers.arxiv_2306_06667.Defs
public import Papers.arxiv_2306_06667.Orbifold

/-!
# Orbifold Equivariance, Chiral Ring Generators, and the Section 4 Key Equation

Formalization of the orbifold equivariance framework and Section 4 of Belavin and Gepner
(`arXiv:2306.06667v2`, Sections 1 and 4):
1. The canonical cyclic Gorenstein grading action $\mathbb{Z}/d\mathbb{Z} \to (K^\times)^n$,
   its admissibility for every Calabi--Yau weighted hypersurface (including strict Calabi--Yau
   Berglund--Hübsch invertible polynomials), strict equivariance of all graded polynomial
   equivalences and resonance transformations under the Gorenstein action, and general
   $G$-equivariant orbifold descent $X_{W_2}/G \cong X_{W_1}/G$ for arbitrary admissible diagonal
   symmetry groups $G$.
2. Loop chiral-ring exponent sets (Kreuzer inequalities), weighted-homogeneous characterization
   of the weak Key equation by degree-$d$ Jacobian resonance generators
   $J_{n,i}(y)\,\partial_i W_2^0(y)$, the non-diagonal Jacobian resonance ideal
   `nonDiagJacobianIdeal` and strong relation `SatisfiesNonDiagKeyEquation`, and the weight-one
   resonance multiplicity lower bound $2m - 1 \le N$.
3. The Section 4 Key equation relation (`HasKeyEquationRelation`), its Milnor-algebra (chiral
   ring) interpretation, concrete verification for the bivariate loop-to-Fermat family for
   all $n \ge 3$ over algebraically closed fields of characteristic $0$, and sharpness witnesses
   for positive weights and bijectivity, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_06667.gorensteinZModHom`,
  `Papers.arxiv_2306_06667.gorensteinZModHom_gen`,
  `Papers.arxiv_2306_06667.isAdmissibleOrbifoldGroup_gorensteinZModHom`,
  `Papers.arxiv_2306_06667.diagPolyAlgEquiv_gorensteinDiagElem_of_isWeightedHomogeneous`,
  `Papers.arxiv_2306_06667.resonanceAlgHom_comm_gorensteinDiagElem`,
  `Papers.arxiv_2306_06667.calabiYauOrbifoldIsoOfGradedAlgEquiv_gorenstein`,
  `Papers.arxiv_2306_06667.calabiYauOrbifoldIsoOfResonance_gorenstein`,
  `Papers.arxiv_2306_06667.calabiYauOrbifoldIsoOfResonance_equivariant`: Gorenstein and
  admissible $G$-equivariant orbifold descent (`main.tex:111-114, 134-145, 410-425`).
- `Papers.arxiv_2306_06667.loopChiralExponents`,
  `Papers.arxiv_2306_06667.weakKeyEquation_of_jacobianDecomp`,
  `Papers.arxiv_2306_06667.satisfiesWeakKeyEquation_iff_exists_jacobianDecomp`,
  `Papers.arxiv_2306_06667.resonanceParamCount_ge_of_weight_one`,
  `Papers.arxiv_2306_06667.nonDiagJacobianIdeal`,
  `Papers.arxiv_2306_06667.SatisfiesNonDiagKeyEquation`: loop chiral-ring generators,
  Jacobian resonance span characterizations of the weak and non-diagonal Key equations, and
  weight-one resonance multiplicity (`main.tex:415-451, 622-623`).
- `Papers.arxiv_2306_06667.HasKeyEquationRelation`,
  `Papers.arxiv_2306_06667.hasKeyEquationRelation_bivariateLoop`: Section 4 Key equation
  relation (`main.tex:406-425`) and bivariate loop verification for
  all $n \ge 3$.

## Source correspondence

- `main.tex` (`arXiv:2306.06667v2`):
  - Lines 109--114, 134--145: admissible orbifold symmetry groups containing $j_w$ and the
    relation between two Calabi--Yau orbifolds $(W_1^0, G)$ and $(W_2^0, G)$.
  - Lines 404--452: Section 4 Key equation hypothesis modulo the Jacobian
    ideal, chiral ring generators (`\cite{KSS, Kr}`), Jacobian generators
    $J_{n,i}(y)\partial_i W_2^0(y)$ (captured by `nonDiagJacobianIdeal` and
    `SatisfiesNonDiagKeyEquation`), and increased resonance count when some weight equals $1$.
  - Lines 622--623: Kreuzer strict upper-bound inequalities for loop chiral-ring monomials.

## Formalization notes

- `HasKeyEquationRelation` explicitly enforces positive weights (`∀ i, 1 ≤ w i`), bijectivity
  of `resonanceAlgHom w a`, and reduction modulo `nonDiagJacobianIdeal`
  (`SatisfiesNonDiagKeyEquation`), ruling out degenerate rank-deficient transformations and
  trivial diagonal-ideal reductions.
-/

public section

namespace Papers.arxiv_2306_06667

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

section GorensteinAndAdmissibleEquivariance

private lemma pow_mod_eq_of_pow_eq_one {K : Type*} [CommMonoid K] {d : ℕ} {ζ : Kˣ}
    (hζ : ζ ^ d = 1) (m : ℕ) : ζ ^ (m % d) = ζ ^ m := by
  have hdiv := Nat.div_add_mod m d
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hζ, one_pow, one_mul]

/-- Cyclic Gorenstein grading action $\mathbb{Z}/d\mathbb{Z} \to (K^\times)^n$ sending
$k \mapsto (\zeta^{k w_0}, \dots, \zeta^{k w_{n-1}})$ for a $d$-th root of unity $\zeta$. -/
def gorensteinZModHom {K : Type*} [CommMonoid K] {n d : ℕ} [NeZero d] (w : Fin n → ℕ)
    {ζ : Kˣ} (hζ : ζ ^ d = 1) : Multiplicative (ZMod d) →* (Fin n → Kˣ) where
  toFun k := gorensteinDiagElem (ζ ^ k.toAdd.val) w
  map_one' := by
    ext i
    simp [gorensteinDiagElem_apply]
  map_mul' a b := by
    ext i
    simp only [toAdd_mul, Pi.mul_apply, gorensteinDiagElem_apply, ← pow_mul, ← pow_add, ← add_mul]
    rw [ZMod.val_add, pow_mul, pow_mod_eq_of_pow_eq_one hζ, ← pow_mul]

/-- Evaluation formula for `gorensteinZModHom`. -/
@[simp, grind =] theorem gorensteinZModHom_apply {K : Type*} [CommMonoid K] {n d : ℕ} [NeZero d]
    (w : Fin n → ℕ) {ζ : Kˣ} (hζ : ζ ^ d = 1) (k : Multiplicative (ZMod d)) :
    gorensteinZModHom w hζ k = gorensteinDiagElem (ζ ^ k.toAdd.val) w := by rfl

/-- Evaluation of `gorensteinZModHom` on any natural residue class `m : ZMod d`. -/
theorem gorensteinZModHom_ofAdd_natCast {K : Type*} [CommMonoid K] {n d : ℕ} [NeZero d]
    (w : Fin n → ℕ) {ζ : Kˣ} (hζ : ζ ^ d = 1) (m : ℕ) :
    gorensteinZModHom w hζ (Multiplicative.ofAdd (m : ZMod d)) =
      gorensteinDiagElem (ζ ^ m) w := by
  ext i
  simp only [gorensteinZModHom_apply, gorensteinDiagElem_apply, toAdd_ofAdd, ZMod.val_natCast,
    pow_mod_eq_of_pow_eq_one hζ]

/-- The generator `1 : ZMod d` maps to the Gorenstein grading element `gorensteinDiagElem ζ w`. -/
theorem gorensteinZModHom_gen {K : Type*} [CommMonoid K] {n d : ℕ} [NeZero d] (w : Fin n → ℕ)
    {ζ : Kˣ} (hζ : ζ ^ d = 1) :
    gorensteinZModHom w hζ (Multiplicative.ofAdd (1 : ZMod d)) = gorensteinDiagElem ζ w := by
  simpa only [Nat.cast_one, pow_one] using gorensteinZModHom_ofAdd_natCast w hζ 1

/-- Any $w$-weighted homogeneous polynomial $P$ of degree $m$ is an eigenvector of
`diagPolyAlgEquiv (gorensteinDiagElem ζ w)` with eigenvalue $\zeta^m$. -/
theorem diagPolyAlgEquiv_gorensteinDiagElem_of_isWeightedHomogeneous {K : Type*} [CommSemiring K]
    {n m : ℕ} {w : Fin n → ℕ} (ζ : Kˣ) {P : MvPolynomial (Fin n) K}
    (hP : P.IsWeightedHomogeneous w m) :
    diagPolyAlgEquiv (gorensteinDiagElem ζ w) P = C ((ζ : K) ^ m) * P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hc : P.coeff s ≠ 0 := mem_support_iff.mp hs
  have hwt : ∑ i ∈ s.support, s i * w i = m := by
    simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using hP hc
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq, Finsupp.prod,
    map_prod]
  have hprod : (∏ i ∈ s.support, diagPolyAlgEquiv (gorensteinDiagElem ζ w) (X i ^ s i)) =
      C ((ζ : K) ^ m) * ∏ i ∈ s.support, (X i : MvPolynomial (Fin n) K) ^ s i := by
    have hterm : (∏ i ∈ s.support, diagPolyAlgEquiv (gorensteinDiagElem ζ w) (X i ^ s i)) =
        ∏ i ∈ s.support, C ((ζ : K) ^ (s i * w i)) * X i ^ s i :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [map_pow, diagPolyAlgEquiv_X, gorensteinDiagElem_apply, Units.val_pow_eq_pow_val,
          mul_pow, ← map_pow, ← pow_mul, mul_comm (w i) (s i)]
    rw [hterm, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, hwt]
  rw [hprod]
  ring

/-- Every element of the cyclic Gorenstein group `gorensteinZModHom w hζ` fixes every
$w$-weighted homogeneous polynomial $W$ of degree $d$. -/
theorem diagPolyAlgEquiv_gorensteinZModHom_eq {K : Type*} [CommSemiring K] {n d : ℕ} [NeZero d]
    {w : Fin n → ℕ} {ζ : Kˣ} (hζ : ζ ^ d = 1) {W : MvPolynomial (Fin n) K}
    (hW : W.IsWeightedHomogeneous w d) (k : Multiplicative (ZMod d)) :
    diagPolyAlgEquiv (gorensteinZModHom w hζ k) W = W := by
  rw [gorensteinZModHom_apply, diagPolyAlgEquiv_gorensteinDiagElem_of_isWeightedHomogeneous _ hW]
  have hpow : ((ζ ^ k.toAdd.val : Kˣ) : K) ^ d = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, hζ, one_pow, Units.val_one]
  rw [hpow, map_one, one_mul]

/-- The cyclic Gorenstein grading group `gorensteinZModHom w hζ` is an admissible orbifold
symmetry group for every degree-$d$ $w$-weighted homogeneous Calabi--Yau polynomial $W$. -/
theorem isAdmissibleOrbifoldGroup_gorensteinZModHom {K : Type*} [CommSemiring K] {n d : ℕ}
    [NeZero d] {w : Fin n → ℕ} (hw : IsCalabiYauWeights w d) {ζ : Kˣ} (hζ : ζ ^ d = 1)
    {W : MvPolynomial (Fin n) K} (hW : W.IsWeightedHomogeneous w d) :
    IsAdmissibleOrbifoldGroup W ζ w (gorensteinZModHom w hζ) := by
  rw [isAdmissibleOrbifoldGroup_iff]
  refine ⟨fun k ↦ ?_, ⟨Multiplicative.ofAdd (1 : ZMod d), gorensteinZModHom_gen w hζ⟩⟩
  have hζk : (ζ ^ k.toAdd.val) ^ d = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  exact isSpecialDiagSymmetry_gorensteinDiagElem hw hζk hW

/-- Admissibility of `gorensteinZModHom` for any strict Calabi--Yau Berglund--Hübsch invertible
polynomial attached to an exponent matrix $A$ with positive rational weights. -/
theorem isAdmissibleOrbifoldGroup_gorensteinZModHom_invertiblePoly {K : Type*} [CommSemiring K]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (hA : A.HasPositiveRationalWeights)
    (hCY : A.IsStrictCalabiYauExponent) {ζ : Kˣ} (hζ : ζ ^ A.clearedWeightDegree = 1) :
    have : NeZero A.clearedWeightDegree := ⟨A.clearedWeightDegree_pos.ne'⟩
    IsAdmissibleOrbifoldGroup (MvPolynomial.invertiblePoly K A) ζ A.clearedWeight
      (gorensteinZModHom A.clearedWeight hζ) := by
  have : NeZero A.clearedWeightDegree := ⟨A.clearedWeightDegree_pos.ne'⟩
  exact isAdmissibleOrbifoldGroup_gorensteinZModHom
    ((isCalabiYauWeights_clearedWeight_iff A hA).mpr hCY) hζ
    (hA.isWeightedHomogeneous_invertiblePoly K)

/-- Any $K$-algebra endomorphism sending each coordinate $X_i$ to a $w$-weighted homogeneous
polynomial of degree $w_i$ commutes strictly with `diagPolyAlgEquiv (gorensteinDiagElem ζ w)`. -/
theorem gradedAlgHom_comm_gorensteinDiagElem {K : Type*} [CommSemiring K] {n : ℕ}
    {w : Fin n → ℕ} (ζ : Kˣ) (f : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K)
    (hf : ∀ i : Fin n, (f (X i)).IsWeightedHomogeneous w (w i))
    (P : MvPolynomial (Fin n) K) :
    f (diagPolyAlgEquiv (gorensteinDiagElem ζ w) P) =
      diagPolyAlgEquiv (gorensteinDiagElem ζ w) (f P) := by
  change (f.comp (diagPolyAlgEquiv (gorensteinDiagElem ζ w)).toAlgHom) P =
    ((diagPolyAlgEquiv (gorensteinDiagElem ζ w)).toAlgHom.comp f) P
  congr 1
  apply algHom_ext
  intro i
  change f (diagPolyAlgEquiv (gorensteinDiagElem ζ w) (X i)) =
    diagPolyAlgEquiv (gorensteinDiagElem ζ w) (f (X i))
  rw [diagPolyAlgEquiv_X, gorensteinDiagElem_apply, Units.val_pow_eq_pow_val,
    diagPolyAlgEquiv_gorensteinDiagElem_of_isWeightedHomogeneous ζ (hf i), map_mul,
    ← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

/-- The Gorenstein grading element `gorensteinDiagElem ζ w` is automatically weight-compatible
with every resonance exponent $e \in \mathcal{R}_i(w)$. -/
theorem gorensteinDiagElem_weight_compat {K : Type*} [CommMonoid K] {n : ℕ} {w : Fin n → ℕ}
    (hw : ∀ j : Fin n, 1 ≤ w j) (ζ : Kˣ) {i : Fin n} {e : Fin n → ℕ}
    (he : e ∈ resonanceExponents w i) :
    ∏ j : Fin n, gorensteinDiagElem ζ w j ^ e j = gorensteinDiagElem ζ w i := by
  have hdeg : weightedDegree w e = w i := (mem_resonanceExponents_iff hw).mp he
  simp only [gorensteinDiagElem_apply, ← pow_mul, mul_comm (w _)]
  rw [Finset.prod_pow_eq_pow_sum, ← weightedDegree_apply, hdeg]

/-- A resonance transformation `resonanceAlgHom w a` commutes with `diagPolyAlgEquiv γ` whenever
every nonzero resonance coefficient $a_{i, e} \neq 0$ satisfies the weight-compatibility identity
$\prod_j \gamma_j^{e_j} = \gamma_i$. -/
theorem resonanceAlgHom_comm_diagPolyAlgEquiv {K : Type*} [CommSemiring K] {n : ℕ}
    {w : Fin n → ℕ} (a : Fin n → (Fin n → ℕ) → K) (γ : Fin n → Kˣ)
    (hcompat : ∀ i : Fin n, ∀ e ∈ resonanceExponents w i, a i e ≠ 0 →
      ∏ j : Fin n, γ j ^ e j = γ i)
    (P : MvPolynomial (Fin n) K) :
    resonanceAlgHom w a (diagPolyAlgEquiv γ P) = diagPolyAlgEquiv γ (resonanceAlgHom w a P) := by
  change ((resonanceAlgHom w a).comp (diagPolyAlgEquiv γ).toAlgHom) P =
    ((diagPolyAlgEquiv γ).toAlgHom.comp (resonanceAlgHom w a)) P
  congr 1
  apply algHom_ext
  intro i
  change resonanceAlgHom w a (diagPolyAlgEquiv γ (X i)) =
    diagPolyAlgEquiv γ (resonanceAlgHom w a (X i))
  rw [diagPolyAlgEquiv_X, map_mul, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq,
    resonanceAlgHom_X, resonancePoly_def, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [map_mul, ← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq,
    diagPolyAlgEquiv_monomialOfTuple]
  by_cases ha : a i e = 0
  · simp [ha]
  · have hprod : (∏ j : Fin n, (γ j : K) ^ e j) = (γ i : K) := by
      have hunit := congrArg (Units.coeHom K) (hcompat i e he ha)
      simpa only [map_prod, map_pow, Units.coeHom_apply] using hunit
    rw [hprod]
    ring

/-- Every resonance transformation commutes strictly with
`diagPolyAlgEquiv (gorensteinDiagElem ζ w)` whenever all coordinate weights are positive. -/
theorem resonanceAlgHom_comm_gorensteinDiagElem {K : Type*} [CommSemiring K] {n : ℕ}
    {w : Fin n → ℕ} (hw : ∀ j : Fin n, 1 ≤ w j) (a : Fin n → (Fin n → ℕ) → K) (ζ : Kˣ)
    (P : MvPolynomial (Fin n) K) :
    resonanceAlgHom w a (diagPolyAlgEquiv (gorensteinDiagElem ζ w) P) =
      diagPolyAlgEquiv (gorensteinDiagElem ζ w) (resonanceAlgHom w a P) :=
  gradedAlgHom_comm_gorensteinDiagElem ζ (resonanceAlgHom w a)
    (fun i ↦ by rw [resonanceAlgHom_X]; exact isWeightedHomogeneous_resonancePoly hw a i) P

/-- General graded Gorenstein orbifold descent: any graded $K$-algebra equivalence
$e : K[X] \simeq_K K[Y]$ preserving $w$-weighted homogeneity of every degree $m$ and identifying
$\langle W_1 \rangle$ with $\langle W_2 \rangle$ descends to an isomorphism of cyclic Gorenstein
orbifolds $X_{W_2}/(\mathbb{Z}/d\mathbb{Z}) \cong X_{W_1}/(\mathbb{Z}/d\mathbb{Z})$. -/
noncomputable def calabiYauOrbifoldIsoOfGradedAlgEquiv_gorenstein (K : Type u) [Field K]
    {n d : ℕ} [NeZero d] {w : Fin n → ℕ} (hw : ∀ j : Fin n, 1 ≤ w j) {ζ : Kˣ} (hζ : ζ ^ d = 1)
    {W₁ W₂ : MvPolynomial (Fin n) K} (hW₁ : W₁.IsWeightedHomogeneous w d)
    (hW₂ : W₂.IsWeightedHomogeneous w d)
    (e : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K)
    (he_grad : ∀ m : ℕ, ∀ P : MvPolynomial (Fin n) K,
      P.IsWeightedHomogeneous w m → (e P).IsWeightedHomogeneous w m)
    (hesymm_grad : ∀ m : ℕ, ∀ P : MvPolynomial (Fin n) K,
      P.IsWeightedHomogeneous w m → (e.symm P).IsWeightedHomogeneous w m)
    (he_W₁ : e W₁ ∈ Ideal.span {W₂}) (he_W₂ : e.symm W₂ ∈ Ideal.span {W₁}) :
    calabiYauOrbifold K w W₂ hW₂ (gorensteinZModHom w hζ)
        (diagPolyAlgEquiv_gorensteinZModHom_eq hζ hW₂) ≅
      calabiYauOrbifold K w W₁ hW₁ (gorensteinZModHom w hζ)
        (diagPolyAlgEquiv_gorensteinZModHom_eq hζ hW₁) :=
  calabiYauOrbifoldIsoOfEquivariantGradedAlgEquiv K hw hw hW₁ hW₂
    (gorensteinZModHom w hζ) (gorensteinZModHom w hζ)
    (diagPolyAlgEquiv_gorensteinZModHom_eq hζ hW₁)
    (diagPolyAlgEquiv_gorensteinZModHom_eq hζ hW₂)
    e he_grad hesymm_grad he_W₁ he_W₂ fun k P ↦ by
      rw [gorensteinZModHom_apply]
      exact gradedAlgHom_comm_gorensteinDiagElem (ζ ^ k.toAdd.val) e.toAlgHom
        (fun i ↦ he_grad (w i) (X i) (isWeightedHomogeneous_X K w i)) P

/-- Gorenstein orbifold descent for an invertible resonance transformation on pairwise-distinct
positive weights: the identity $W_1(f_a(y)) = W_2(y)$ induces an orbifold isomorphism
$X_{W_2}/(\mathbb{Z}/d\mathbb{Z}) \cong X_{W_1}/(\mathbb{Z}/d\mathbb{Z})$. -/
noncomputable def calabiYauOrbifoldIsoOfResonance_gorenstein (K : Type u) [Field K] {n d : ℕ}
    [NeZero d] {w : Fin n → ℕ} (hw : ∀ j : Fin n, 1 ≤ w j) (hinj : Function.Injective w)
    {ζ : Kˣ} (hζ : ζ ^ d = 1) (a : Fin n → (Fin n → ℕ) → K)
    (hu : ∀ i : Fin n, a i (diagExponent i) ≠ 0) {W₁ W₂ : MvPolynomial (Fin n) K}
    (hW₁ : W₁.IsWeightedHomogeneous w d) (hW₂ : W₂.IsWeightedHomogeneous w d)
    (hkey : resonanceAlgHom w a W₁ = W₂) :
    calabiYauOrbifold K w W₂ hW₂ (gorensteinZModHom w hζ)
        (diagPolyAlgEquiv_gorensteinZModHom_eq hζ hW₂) ≅
      calabiYauOrbifold K w W₁ hW₁ (gorensteinZModHom w hζ)
        (diagPolyAlgEquiv_gorensteinZModHom_eq hζ hW₁) :=
  let hu' : ∀ i : Fin n, IsUnit (a i (diagExponent i)) := fun i ↦ (hu i).isUnit
  calabiYauOrbifoldIsoOfGradedAlgEquiv_gorenstein K hw hζ hW₁ hW₂
    (resonanceAlgEquivOfDistinctWeights hw hinj a hu')
    (fun _ _ hP ↦ by
      rw [resonanceAlgEquivOfDistinctWeights_apply]
      exact isWeightedHomogeneous_resonanceAlgHom hw a hP)
    (fun _ _ hP ↦ isWeightedHomogeneous_resonanceAlgEquivOfDistinctWeights_symm hw hinj a hu' hP)
    (by
      rw [resonanceAlgEquivOfDistinctWeights_apply, hkey]
      exact Ideal.mem_span_singleton_self _)
    (by
      have hsymm : (resonanceAlgEquivOfDistinctWeights hw hinj a hu').symm W₂ = W₁ :=
        (AlgEquiv.symm_apply_eq _).mpr (by rw [resonanceAlgEquivOfDistinctWeights_apply, hkey])
      rw [hsymm]
      exact Ideal.mem_span_singleton_self _)

/-- General $G$-equivariant resonance orbifold descent: for any finite group $G$ acting diagonally
via $\chi : G \to (K^\times)^n$ preserving both $W_1$ and $W_2$, if $a$ is
$\chi$-weight-compatible with invertible diagonal entries and $W_1(f_a(y)) = W_2(y)$, then the
resonance transformation descends to a scheme isomorphism $X_{W_2}/G \cong X_{W_1}/G$. -/
noncomputable def calabiYauOrbifoldIsoOfResonance_equivariant (K : Type u) [Field K] {G : Type*}
    [Group G] [Finite G] {n d : ℕ} {w : Fin n → ℕ} (hw : ∀ j : Fin n, 1 ≤ w j)
    (hinj : Function.Injective w) (a : Fin n → (Fin n → ℕ) → K)
    (hu : ∀ i : Fin n, a i (diagExponent i) ≠ 0) {W₁ W₂ : MvPolynomial (Fin n) K}
    (hW₁ : W₁.IsWeightedHomogeneous w d) (hW₂ : W₂.IsWeightedHomogeneous w d)
    (hkey : resonanceAlgHom w a W₁ = W₂) (χ : G →* (Fin n → Kˣ))
    (hχ₁ : ∀ g : G, diagPolyAlgEquiv (χ g) W₁ = W₁)
    (hχ₂ : ∀ g : G, diagPolyAlgEquiv (χ g) W₂ = W₂)
    (hcompat : ∀ g : G, ∀ i : Fin n, ∀ e ∈ resonanceExponents w i, a i e ≠ 0 →
      ∏ j : Fin n, χ g j ^ e j = χ g i) :
    calabiYauOrbifold K w W₂ hW₂ χ hχ₂ ≅ calabiYauOrbifold K w W₁ hW₁ χ hχ₁ :=
  let hu' : ∀ i : Fin n, IsUnit (a i (diagExponent i)) := fun i ↦ (hu i).isUnit
  calabiYauOrbifoldIsoOfEquivariantGradedAlgEquiv K hw hw hW₁ hW₂ χ χ hχ₁ hχ₂
    (resonanceAlgEquivOfDistinctWeights hw hinj a hu')
    (fun _ _ hP ↦ by
      rw [resonanceAlgEquivOfDistinctWeights_apply]
      exact isWeightedHomogeneous_resonanceAlgHom hw a hP)
    (fun _ _ hP ↦ isWeightedHomogeneous_resonanceAlgEquivOfDistinctWeights_symm hw hinj a hu' hP)
    (by
      rw [resonanceAlgEquivOfDistinctWeights_apply, hkey]
      exact Ideal.mem_span_singleton_self _)
    (by
      have hsymm : (resonanceAlgEquivOfDistinctWeights hw hinj a hu').symm W₂ = W₁ :=
        (AlgEquiv.symm_apply_eq _).mpr (by rw [resonanceAlgEquivOfDistinctWeights_apply, hkey])
      rw [hsymm]
      exact Ideal.mem_span_singleton_self _)
    (fun g P ↦ by
      rw [resonanceAlgEquivOfDistinctWeights_apply, resonanceAlgEquivOfDistinctWeights_apply]
      exact resonanceAlgHom_comm_diagPolyAlgEquiv a (χ g) (hcompat g) P)

end GorensteinAndAdmissibleEquivariance

section ChiralGeneratorsAndWeakKeyEquation

/-- Loop chiral-ring exponent set $\{e \in \mathbb{N}^n : \sum_j e_j w_j = d,\,
\forall r,\, e_r < A_r\}$ encoding Kreuzer's upper-bound inequalities for loop singularities. -/
def loopChiralExponents {n : ℕ} (A w : Fin n → ℕ) (d : ℕ) : Finset (Fin n → ℕ) :=
  (weightedMonomialFinsetOfWeights w d).filter fun e ↦ ∀ r : Fin n, e r < A r

/-- Definitional unfolding of `loopChiralExponents`. -/
theorem loopChiralExponents_def {n : ℕ} (A w : Fin n → ℕ) (d : ℕ) :
    loopChiralExponents A w d =
      (weightedMonomialFinsetOfWeights w d).filter fun e ↦ ∀ r : Fin n, e r < A r := by
  rfl

/-- Membership characterization of `loopChiralExponents` for positive weights $w_j \ge 1$. -/
@[simp, grind =] theorem mem_loopChiralExponents_iff {n : ℕ} {A w : Fin n → ℕ}
    (hw : ∀ j : Fin n, 1 ≤ w j) {d : ℕ} {e : Fin n → ℕ} :
    e ∈ loopChiralExponents A w d ↔ weightedDegree w e = d ∧ ∀ r : Fin n, e r < A r := by
  rw [loopChiralExponents_def, Finset.mem_filter, mem_weightedMonomialFinsetOfWeights_iff hw]

/-- For positive exponents $A_r \ge 1$, Fermat chiral exponents (`e r ≤ A r - 2`) form a subset
of loop chiral exponents (`e r < A r`). -/
theorem chiralExponents_subset_loopChiralExponents {n : ℕ} {A w : Fin n → ℕ}
    (hA : ∀ r : Fin n, 1 ≤ A r) (d : ℕ) :
    chiralExponents A w d ⊆ loopChiralExponents A w d := by
  intro e he
  rw [chiralExponents_def, Finset.mem_filter] at he
  rw [loopChiralExponents_def, Finset.mem_filter]
  exact ⟨he.1, fun r ↦ by have := he.2 r; have := hA r; omega⟩

/-- Partial derivative of a $w$-weighted homogeneous polynomial of degree $d$ vanishes when
$d < w_i$, and is $w$-weighted homogeneous of degree $d - w_i$ when $w_i \le d$. -/
theorem pderiv_eq_zero_of_lt_weight {R : Type*} [CommRing R] {m d : ℕ} {w : Fin m → ℕ}
    {W : MvPolynomial (Fin m) R} (hW : W.IsWeightedHomogeneous w d) {i : Fin m} (hlt : d < w i) :
    pderiv i W = 0 := by
  classical
  ext s
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hc
  have hcoeff : W.coeff (s + Finsupp.single i 1) ≠ 0 := by
    intro h0
    simp [h0] at hc
  have hwt := hW hcoeff
  rw [map_add] at hwt
  have hsingle : Finsupp.weight w (Finsupp.single i 1) = w i := by
    simp [Finsupp.weight_apply]
  omega

/-- Partial derivative `pderiv i W` of a $w$-weighted homogeneous polynomial of degree $d$ is
$w$-weighted homogeneous of degree $d - w_i$ whenever $w_i \le d$. -/
theorem isWeightedHomogeneous_pderiv {R : Type*} [CommRing R] {m d : ℕ} {w : Fin m → ℕ}
    {W : MvPolynomial (Fin m) R} (hW : W.IsWeightedHomogeneous w d) {i : Fin m} (hle : w i ≤ d) :
    (pderiv i W).IsWeightedHomogeneous w (d - w i) := by
  intro s hs
  rw [coeff_pderiv] at hs
  have hcoeff : W.coeff (s + Finsupp.single i 1) ≠ 0 := by
    intro h0
    simp [h0] at hs
  have hwt := hW hcoeff
  rw [map_add] at hwt
  have hsingle : Finsupp.weight w (Finsupp.single i 1) = w i := by
    simp [Finsupp.weight_apply]
  omega

/-- Every degree-$d$ Jacobian resonance generator $J_{e,i}(y)\,\partial_i W_2^0(y)$
($e \in \mathcal{R}_i(w)$) is $w$-weighted homogeneous of degree $d$. -/
theorem isWeightedHomogeneous_jacobianResonanceGen {R : Type*} [CommRing R] {m d : ℕ}
    {w : Fin m → ℕ} (hw : ∀ j : Fin m, 1 ≤ w j) {W₂₀ : MvPolynomial (Fin m) R}
    (hW₂₀ : W₂₀.IsWeightedHomogeneous w d) {i : Fin m} {e : Fin m → ℕ}
    (he : e ∈ resonanceExponents w i) :
    (jacobianResonanceGen W₂₀ i e).IsWeightedHomogeneous w d := by
  rw [jacobianResonanceGen_def]
  by_cases hle : w i ≤ d
  · have hdeg : weightedDegree w e = w i := (mem_resonanceExponents_iff hw).mp he
    have hmul := (hdeg ▸ isWeightedHomogeneous_monomialOfTuple R w e).mul
      (isWeightedHomogeneous_pderiv hW₂₀ hle)
    rwa [Nat.add_sub_of_le hle] at hmul
  · have h0 := pderiv_eq_zero_of_lt_weight hW₂₀ (Nat.lt_of_not_ge hle)
    rw [h0, mul_zero]
    exact isWeightedHomogeneous_zero R w d

/-- Sufficiency of a Jacobian-resonance decomposition for the weak Key equation. -/
theorem weakKeyEquation_of_jacobianDecomp {R : Type*} [CommRing R] {m : ℕ} {w : Fin m → ℕ}
    {a : Fin m → (Fin m → ℕ) → R} {W₁₀ W₂₀ W₂ : MvPolynomial (Fin m) R}
    (S : Fin m → Finset (Fin m → ℕ)) (c : Fin m → (Fin m → ℕ) → R)
    (hdecomp : resonanceAlgHom w a W₁₀ =
      W₂ + ∑ i : Fin m, ∑ e ∈ S i, C (c i e) * jacobianResonanceGen W₂₀ i e) :
    SatisfiesWeakKeyEquation w a W₁₀ W₂₀ W₂ := by
  rw [satisfiesWeakKeyEquation_iff, hdecomp, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun i _ ↦ Ideal.sum_mem _ fun e _ ↦ ?_
  exact Ideal.mul_mem_left _ _ (jacobianResonanceGen_mem_jacobianIdeal W₂₀ i e)

private lemma mem_jacobianIdeal_iff_exists_sum {R : Type*} [CommRing R] {m : ℕ}
    (W₂₀ P : MvPolynomial (Fin m) R) :
    P ∈ jacobianIdeal W₂₀ ↔
      ∃ Q : Fin m → MvPolynomial (Fin m) R, P = ∑ i : Fin m, Q i * pderiv i W₂₀ := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have hspan : jacobianIdeal W₂₀ = Ideal.span (Set.range fun i : Fin m ↦ pderiv i W₂₀) :=
      RingTheory.jacobianIdeal_def _ _
    rw [hspan, Ideal.mem_span_range_iff_exists_fun] at hP
    obtain ⟨Q, hQ⟩ := hP
    exact ⟨Q, by simpa [smul_eq_mul] using hQ.symm⟩
  · rintro ⟨Q, rfl⟩
    exact Ideal.sum_mem _ fun i _ ↦
      Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ _ i)

private lemma weight_equivFunOnFinite_symm {m : ℕ} (w e : Fin m → ℕ) :
    Finsupp.weight w (Finsupp.equivFunOnFinite.symm e) = weightedDegree w e := by
  rw [Finsupp.weight_apply, Finsupp.sum,
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by
      rw [Finsupp.notMem_support_iff.mp hj, zero_smul])]
  simp [weightedDegree_apply, smul_eq_mul]

/-- Exact homogeneous characterization of the weak Key equation: for $w$-weighted homogeneous
polynomials $W_1^0, W_2^0, W_2$ of degree $d$ with positive weights $w_j \ge 1$,
`SatisfiesWeakKeyEquation` holds if and only if $W_1^0(f_a(y)) - W_2(y)$ is a $R$-linear
combination of the degree-$d$ Jacobian resonance generators $J_{e,i}(y)\,\partial_i W_2^0(y)$
($e \in \mathcal{R}_i(w)$). -/
theorem exists_jacobianDecomp_of_weakKeyEquation {R : Type*} [CommRing R] {m d : ℕ}
    {w : Fin m → ℕ} (hw : ∀ j : Fin m, 1 ≤ w j) {a : Fin m → (Fin m → ℕ) → R}
    {W₁₀ W₂₀ W₂ : MvPolynomial (Fin m) R} (hW₁₀ : W₁₀.IsWeightedHomogeneous w d)
    (hW₂₀ : W₂₀.IsWeightedHomogeneous w d) (hW₂ : W₂.IsWeightedHomogeneous w d)
    (hweak : SatisfiesWeakKeyEquation w a W₁₀ W₂₀ W₂) :
    ∃ c : Fin m → (Fin m → ℕ) → R,
      resonanceAlgHom w a W₁₀ =
        W₂ + ∑ i : Fin m, ∑ e ∈ resonanceExponents w i,
          C (c i e) * jacobianResonanceGen W₂₀ i e := by
  classical
  obtain ⟨Q, hQ⟩ := (mem_jacobianIdeal_iff_exists_sum W₂₀ _).mp
    ((satisfiesWeakKeyEquation_iff w a W₁₀ W₂₀ W₂).mp hweak)
  let c : Fin m → (Fin m → ℕ) → R := fun i e ↦ tupleCoeff (Q i) e
  let Q' : Fin m → MvPolynomial (Fin m) R := fun i ↦
    ∑ e ∈ resonanceExponents w i, C (c i e) * monomialOfTuple R e
  refine ⟨c, ?_⟩
  have hdiff_hom : (resonanceAlgHom w a W₁₀ - W₂).IsWeightedHomogeneous w d :=
    (isWeightedHomogeneous_resonanceAlgHom hw a hW₁₀).sub hW₂
  have hsum_eq : (∑ i : Fin m, ∑ e ∈ resonanceExponents w i,
        C (c i e) * jacobianResonanceGen W₂₀ i e) =
      ∑ i : Fin m, Q' i * pderiv i W₂₀ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [jacobianResonanceGen_def, mul_assoc]
  have hR_hom : (∑ i : Fin m, Q' i * pderiv i W₂₀).IsWeightedHomogeneous w d := by
    rw [← hsum_eq]
    refine Submodule.sum_mem (weightedHomogeneousSubmodule R w d) fun i _ ↦
      Submodule.sum_mem _ fun e he ↦ ?_
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ (c i e) (isWeightedHomogeneous_jacobianResonanceGen hw hW₂₀ he)
  suffices hdiff : resonanceAlgHom w a W₁₀ - W₂ = ∑ i : Fin m, Q' i * pderiv i W₂₀ by
    rw [hsum_eq, ← hdiff, add_sub_cancel]
  refine mvPolynomial_ext_tupleCoeff fun f ↦ ?_
  by_cases hwt : weightedDegree w f = d
  · rw [hQ, tupleCoeff_sum, tupleCoeff_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hle : w i ≤ d
    · have hpd := isWeightedHomogeneous_pderiv hW₂₀ hle
      simp only [tupleCoeff_def, coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      by_cases hpd0 : (pderiv i W₂₀).coeff x.2 = 0
      · simp [hpd0]
      · have hx2 : Finsupp.weight w x.2 = d - w i := hpd hpd0
        have hxsum : x.1 + x.2 = Finsupp.equivFunOnFinite.symm f :=
          Finset.mem_antidiagonal.mp hx
        have hx1 : Finsupp.weight w x.1 = w i := by
          have hwsum : Finsupp.weight w x.1 + Finsupp.weight w x.2 = d := by
            rw [← map_add, hxsum, weight_equivFunOnFinite_symm, hwt]
          omega
        let e₁ : Fin m → ℕ := Finsupp.equivFunOnFinite x.1
        have he₁_symm : Finsupp.equivFunOnFinite.symm e₁ = x.1 :=
          Equiv.symm_apply_apply Finsupp.equivFunOnFinite x.1
        have he₁_mem : e₁ ∈ resonanceExponents w i := by
          rw [mem_resonanceExponents_iff hw, ← weight_equivFunOnFinite_symm, he₁_symm, hx1]
        have hQ'_coeff : (Q' i).coeff x.1 = (Q i).coeff x.1 := by
          rw [← he₁_symm, ← tupleCoeff_def]
          simp only [Q', tupleCoeff_sum, tupleCoeff_C_mul, tupleCoeff_monomialOfTuple]
          rw [Finset.sum_eq_single e₁]
          · simp [c, tupleCoeff_def, he₁_symm]
          · intro e _ hee; simp [hee]
          · intro hne; exact False.elim (hne he₁_mem)
        rw [hQ'_coeff]
    · have h0 := pderiv_eq_zero_of_lt_weight hW₂₀ (Nat.lt_of_not_ge hle)
      simp [h0]
  · rw [tupleCoeff_eq_zero_of_weightedDegree_ne hdiff_hom hwt,
      tupleCoeff_eq_zero_of_weightedDegree_ne hR_hom hwt]

/-- Equivalence between `SatisfiesWeakKeyEquation` and decomposability over degree-$d$ Jacobian
resonance generators for $w$-weighted homogeneous polynomials of degree $d$. -/
theorem satisfiesWeakKeyEquation_iff_exists_jacobianDecomp {R : Type*} [CommRing R] {m d : ℕ}
    {w : Fin m → ℕ} (hw : ∀ j : Fin m, 1 ≤ w j) {a : Fin m → (Fin m → ℕ) → R}
    {W₁₀ W₂₀ W₂ : MvPolynomial (Fin m) R} (hW₁₀ : W₁₀.IsWeightedHomogeneous w d)
    (hW₂₀ : W₂₀.IsWeightedHomogeneous w d) (hW₂ : W₂.IsWeightedHomogeneous w d) :
    SatisfiesWeakKeyEquation w a W₁₀ W₂₀ W₂ ↔
      ∃ c : Fin m → (Fin m → ℕ) → R,
        resonanceAlgHom w a W₁₀ =
          W₂ + ∑ i : Fin m, ∑ e ∈ resonanceExponents w i,
            C (c i e) * jacobianResonanceGen W₂₀ i e :=
  ⟨exists_jacobianDecomp_of_weakKeyEquation hw hW₁₀ hW₂₀ hW₂, fun ⟨c, hc⟩ ↦
    weakKeyEquation_of_jacobianDecomp (resonanceExponents w) c hc⟩

/-- Every positive weight tuple admits at least $m$ resonance parameters (the $m$ diagonal
coordinate rescalings). -/
theorem le_resonanceParamCount {m : ℕ} {w : Fin m → ℕ} (hw : ∀ j : Fin m, 1 ≤ w j) :
    m ≤ resonanceParamCount w := by
  rw [resonanceParamCount_def]
  have h1 : ∀ i : Fin m, 1 ≤ (resonanceExponents w i).card := fun i ↦
    Finset.card_pos.mpr ⟨diagExponent i, diagExponent_mem_resonanceExponents hw i⟩
  calc
    m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, (resonanceExponents w i).card := Finset.sum_le_sum fun i _ ↦ h1 i

/-- When some coordinate $j_0$ has unit weight $w_{j_0} = 1$, the total resonance parameter count
satisfies $2m - 1 \le N$. -/
theorem resonanceParamCount_ge_of_weight_one {m : ℕ} {w : Fin m → ℕ} (hw : ∀ j : Fin m, 1 ≤ w j)
    {j₀ : Fin m} (hj₀ : w j₀ = 1) :
    2 * m - 1 ≤ resonanceParamCount w := by
  rw [resonanceParamCount_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hj₀_card : 1 ≤ (resonanceExponents w j₀).card :=
    Finset.card_pos.mpr ⟨diagExponent j₀, diagExponent_mem_resonanceExponents hw j₀⟩
  have herase_card : (Finset.univ.erase j₀).card = m - 1 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ j₀)]
  have hrest : 2 * (m - 1) ≤ ∑ i ∈ Finset.univ.erase j₀, (resonanceExponents w i).card := by
    calc
      2 * (m - 1) = ∑ _i ∈ Finset.univ.erase j₀, 2 := by
        rw [Finset.sum_const, herase_card, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ Finset.univ.erase j₀, (resonanceExponents w i).card :=
        Finset.sum_le_sum fun i hi ↦
          two_le_card_resonanceExponents_of_weight_one hw hj₀ (Finset.ne_of_mem_erase hi)
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (Fin.pos j₀).ne'
  omega

/-- For $m \ge 2$ variables with at least one weight equal to $1$, the number of resonance
parameters strictly exceeds the number of variables ($m < N$). -/
theorem resonanceParamCount_gt_of_weight_one {m : ℕ} {w : Fin m → ℕ} (hw : ∀ j : Fin m, 1 ≤ w j)
    {j₀ : Fin m} (hj₀ : w j₀ = 1) (hm : 2 ≤ m) :
    m < resonanceParamCount w := by
  have hge := resonanceParamCount_ge_of_weight_one hw hj₀
  omega

end ChiralGeneratorsAndWeakKeyEquation

section KeyEquationRelation

/-- Identity resonance parameter table sending each diagonal exponent $\delta_i$ to `1` and all
other exponents to `0`. -/
def idResonance (R : Type*) [Zero R] [One R] {m : ℕ} (i : Fin m) (e : Fin m → ℕ) : R :=
  if e = diagExponent i then 1 else 0

/-- Evaluation formula for `idResonance`. -/
@[simp, grind =] theorem idResonance_apply (R : Type*) [Zero R] [One R] {m : ℕ}
    (i : Fin m) (e : Fin m → ℕ) :
    idResonance R i e = if e = diagExponent i then 1 else 0 := by rfl

/-- Under positive weights $w_j \ge 1$, the identity resonance transformation `idResonance R` acts
as the identity on `MvPolynomial (Fin m) R`. -/
@[simp] theorem resonanceAlgHom_idResonance {R : Type*} [CommSemiring R] {m : ℕ} {w : Fin m → ℕ}
    (hw : ∀ j : Fin m, 1 ≤ w j) (P : MvPolynomial (Fin m) R) :
    resonanceAlgHom w (idResonance R) P = P := by
  change (resonanceAlgHom w (idResonance R)) P = AlgHom.id R _ P
  congr 1
  apply algHom_ext
  intro i
  change resonanceAlgHom w (idResonance R) (X i) = X i
  rw [resonanceAlgHom_X, resonancePoly_def, Finset.sum_eq_single (diagExponent i)]
  · simp
  · intro e _ he
    simp [he]
  · intro hni
    exact False.elim (hni (diagExponent_mem_resonanceExponents hw i))

/-- Non-diagonal Jacobian resonance ideal generated by the degree-$d$ Jacobian resonance
generators $J_{e,i}(y)\,\partial_i W_2^0(y)$ with
$e \in \mathcal{R}_i(w) \setminus \{\delta_i\}$. -/
noncomputable def nonDiagJacobianIdeal {R : Type*} [CommRing R] {m : ℕ} (w : Fin m → ℕ)
    (W₂₀ : MvPolynomial (Fin m) R) : Ideal (MvPolynomial (Fin m) R) :=
  Ideal.span { p | ∃ i : Fin m, ∃ e ∈ nonDiagResonanceExponents w i,
    p = jacobianResonanceGen W₂₀ i e }

/-- Definitional unfolding of `nonDiagJacobianIdeal`. -/
theorem nonDiagJacobianIdeal_def {R : Type*} [CommRing R] {m : ℕ} (w : Fin m → ℕ)
    (W₂₀ : MvPolynomial (Fin m) R) :
    nonDiagJacobianIdeal w W₂₀ =
      Ideal.span { p | ∃ i : Fin m, ∃ e ∈ nonDiagResonanceExponents w i,
        p = jacobianResonanceGen W₂₀ i e } := by rfl

/-- Every non-diagonal Jacobian resonance generator lies in `nonDiagJacobianIdeal`. -/
theorem jacobianResonanceGen_mem_nonDiagJacobianIdeal {R : Type*} [CommRing R] {m : ℕ}
    {w : Fin m → ℕ} (W₂₀ : MvPolynomial (Fin m) R) {i : Fin m} {e : Fin m → ℕ}
    (he : e ∈ nonDiagResonanceExponents w i) :
    jacobianResonanceGen W₂₀ i e ∈ nonDiagJacobianIdeal w W₂₀ :=
  Ideal.subset_span ⟨i, e, he, rfl⟩

/-- `nonDiagJacobianIdeal w W₂₀` is contained in the full Jacobian ideal `jacobianIdeal W₂₀`. -/
theorem nonDiagJacobianIdeal_le_jacobianIdeal {R : Type*} [CommRing R] {m : ℕ} (w : Fin m → ℕ)
    (W₂₀ : MvPolynomial (Fin m) R) :
    nonDiagJacobianIdeal w W₂₀ ≤ jacobianIdeal W₂₀ := by
  rw [nonDiagJacobianIdeal_def, Ideal.span_le]
  rintro p ⟨i, e, _, rfl⟩
  exact jacobianResonanceGen_mem_jacobianIdeal W₂₀ i e

/-- Every $w$-weighted homogeneous degree-$d$ element of `nonDiagJacobianIdeal w W₂₀` (with
$W_2^0$ weighted homogeneous of degree $d$ and positive weights $w_j \ge 1$) is an $R$-linear
combination of the non-diagonal Jacobian resonance generators. -/
theorem exists_nonDiagJacobianDecomp_of_mem {R : Type*} [CommRing R] {m d : ℕ} {w : Fin m → ℕ}
    (hw : ∀ j : Fin m, 1 ≤ w j) {W₂₀ P : MvPolynomial (Fin m) R}
    (hW₂₀ : W₂₀.IsWeightedHomogeneous w d) (hP : P.IsWeightedHomogeneous w d)
    (hmem : P ∈ nonDiagJacobianIdeal w W₂₀) :
    ∃ c : Fin m → (Fin m → ℕ) → R,
      P = ∑ i : Fin m, ∑ e ∈ nonDiagResonanceExponents w i,
        C (c i e) * jacobianResonanceGen W₂₀ i e := by
  classical
  have hset : { p : MvPolynomial (Fin m) R |
        ∃ i : Fin m, ∃ e ∈ nonDiagResonanceExponents w i,
          p = jacobianResonanceGen W₂₀ i e } =
      Set.range (fun k : (i : Fin m) × { e // e ∈ nonDiagResonanceExponents w i } ↦
        jacobianResonanceGen W₂₀ k.1 k.2.1) := by
    ext p
    exact ⟨fun ⟨i, e, he, hp⟩ ↦ ⟨⟨i, ⟨e, he⟩⟩, hp.symm⟩,
      fun ⟨⟨i, ⟨e, he⟩⟩, hp⟩ ↦ ⟨i, e, he, hp.symm⟩⟩
  rw [nonDiagJacobianIdeal_def, hset, Ideal.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨Q, hQ⟩ := hmem
  let c : Fin m → (Fin m → ℕ) → R := fun i e ↦
    if he : e ∈ nonDiagResonanceExponents w i then (Q ⟨i, ⟨e, he⟩⟩).coeff 0 else 0
  refine ⟨c, ?_⟩
  have hS_eq : (∑ i : Fin m, ∑ e ∈ nonDiagResonanceExponents w i,
        C (c i e) * jacobianResonanceGen W₂₀ i e) =
      ∑ k : (i : Fin m) × { e // e ∈ nonDiagResonanceExponents w i },
        C ((Q k).coeff 0) * jacobianResonanceGen W₂₀ k.1 k.2.1 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_attach (nonDiagResonanceExponents w i)
      (fun e ↦ C (c i e) * jacobianResonanceGen W₂₀ i e), Finset.attach_eq_univ]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hc : c i e.1 = (Q ⟨i, e⟩).coeff 0 := dite_eq_left e.2
    rw [hc]
  have hgen_hom : ∀ k : (i : Fin m) × { e // e ∈ nonDiagResonanceExponents w i },
      (jacobianResonanceGen W₂₀ k.1 k.2.1).IsWeightedHomogeneous w d := fun k ↦
    isWeightedHomogeneous_jacobianResonanceGen hw hW₂₀
      ((mem_nonDiagResonanceExponents_iff w k.1 k.2.1).mp k.2.2).2
  have hR_hom : (∑ k : (i : Fin m) × { e // e ∈ nonDiagResonanceExponents w i },
        C ((Q k).coeff 0) * jacobianResonanceGen W₂₀ k.1 k.2.1).IsWeightedHomogeneous w d := by
    refine Submodule.sum_mem (weightedHomogeneousSubmodule R w d) fun k _ ↦ ?_
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ ((Q k).coeff 0) (hgen_hom k)
  rw [hS_eq]
  refine mvPolynomial_ext_tupleCoeff fun f ↦ ?_
  by_cases hwt : weightedDegree w f = d
  · rw [← hQ, tupleCoeff_sum, tupleCoeff_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [tupleCoeff_def, coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    by_cases hG0 : (jacobianResonanceGen W₂₀ k.1 k.2.1).coeff x.2 = 0
    · simp [hG0]
    · have hx2 : Finsupp.weight w x.2 = d := hgen_hom k hG0
      have hxsum : x.1 + x.2 = Finsupp.equivFunOnFinite.symm f := Finset.mem_antidiagonal.mp hx
      have hx1w : Finsupp.weight w x.1 = 0 := by
        have hwsum : Finsupp.weight w x.1 + Finsupp.weight w x.2 = d := by
          rw [← map_add, hxsum, weight_equivFunOnFinite_symm, hwt]
        omega
      have hx1 : x.1 = 0 := by
        ext j
        by_contra hj0
        have hj_mem : j ∈ x.1.support := Finsupp.mem_support_iff.mpr hj0
        have hle : x.1 j * w j ≤ Finsupp.weight w x.1 := by
          rw [Finsupp.weight_apply, Finsupp.sum]
          simpa [smul_eq_mul] using Finset.single_le_sum (f := fun t ↦ x.1 t * w t)
            (fun t _ ↦ Nat.zero_le _) hj_mem
        have h1 : 1 ≤ x.1 j := Nat.one_le_iff_ne_zero.mpr hj0
        nlinarith [hw j]
      simp [hx1]
  · rw [tupleCoeff_eq_zero_of_weightedDegree_ne hP hwt,
      tupleCoeff_eq_zero_of_weightedDegree_ne hR_hom hwt]

/-- Vanishing criterion for coefficients of degree-$d$ elements in `nonDiagJacobianIdeal w W₂₀`:
if every non-diagonal Jacobian resonance generator has zero coefficient at $f$, so does $P$. -/
theorem tupleCoeff_eq_zero_of_mem_nonDiagJacobianIdeal {R : Type*} [CommRing R] {m d : ℕ}
    {w : Fin m → ℕ} (hw : ∀ j : Fin m, 1 ≤ w j) {W₂₀ P : MvPolynomial (Fin m) R}
    (hW₂₀ : W₂₀.IsWeightedHomogeneous w d) (hP : P.IsWeightedHomogeneous w d)
    (hmem : P ∈ nonDiagJacobianIdeal w W₂₀) {f : Fin m → ℕ}
    (hgen : ∀ i : Fin m, ∀ e ∈ nonDiagResonanceExponents w i,
      tupleCoeff (jacobianResonanceGen W₂₀ i e) f = 0) :
    tupleCoeff P f = 0 := by
  obtain ⟨c, rfl⟩ := exists_nonDiagJacobianDecomp_of_mem hw hW₂₀ hP hmem
  simp only [tupleCoeff_sum, tupleCoeff_C_mul]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun e he ↦ by
    rw [hgen i e he, mul_zero]

/-- Strong (non-diagonal) Key equation: $W_1^0(f_a(y)) - W_2(y)$ lies in the non-diagonal
Jacobian resonance ideal `nonDiagJacobianIdeal w W₂₀`. -/
def SatisfiesNonDiagKeyEquation {R : Type*} [CommRing R] {m : ℕ} (w : Fin m → ℕ)
    (a : Fin m → (Fin m → ℕ) → R) (W₁₀ W₂₀ W₂ : MvPolynomial (Fin m) R) : Prop :=
  resonanceAlgHom w a W₁₀ - W₂ ∈ nonDiagJacobianIdeal w W₂₀

/-- Characterization of `SatisfiesNonDiagKeyEquation`. -/
@[simp, grind =] theorem satisfiesNonDiagKeyEquation_iff {R : Type*} [CommRing R] {m : ℕ}
    (w : Fin m → ℕ) (a : Fin m → (Fin m → ℕ) → R) (W₁₀ W₂₀ W₂ : MvPolynomial (Fin m) R) :
    SatisfiesNonDiagKeyEquation w a W₁₀ W₂₀ W₂ ↔
      resonanceAlgHom w a W₁₀ - W₂ ∈ nonDiagJacobianIdeal w W₂₀ :=
  Iff.rfl

/-- `SatisfiesNonDiagKeyEquation` implies the weak Key equation `SatisfiesWeakKeyEquation`. -/
theorem SatisfiesNonDiagKeyEquation.to_weak {R : Type*} [CommRing R] {m : ℕ} {w : Fin m → ℕ}
    {a : Fin m → (Fin m → ℕ) → R} {W₁₀ W₂₀ W₂ : MvPolynomial (Fin m) R}
    (h : SatisfiesNonDiagKeyEquation w a W₁₀ W₂₀ W₂) :
    SatisfiesWeakKeyEquation w a W₁₀ W₂₀ W₂ :=
  (satisfiesWeakKeyEquation_iff w a W₁₀ W₂₀ W₂).mpr
    (nonDiagJacobianIdeal_le_jacobianIdeal w W₂₀ h)

/-- Sufficiency of a non-diagonal Jacobian-resonance decomposition for
`SatisfiesNonDiagKeyEquation`. -/
theorem nonDiagKeyEquation_of_jacobianDecomp {R : Type*} [CommRing R] {m : ℕ} {w : Fin m → ℕ}
    {a : Fin m → (Fin m → ℕ) → R} {W₁₀ W₂₀ W₂ : MvPolynomial (Fin m) R}
    (S : Fin m → Finset (Fin m → ℕ))
    (hS : ∀ i : Fin m, ∀ e ∈ S i, e ∈ nonDiagResonanceExponents w i)
    (c : Fin m → (Fin m → ℕ) → R)
    (hdecomp : resonanceAlgHom w a W₁₀ =
      W₂ + ∑ i : Fin m, ∑ e ∈ S i, C (c i e) * jacobianResonanceGen W₂₀ i e) :
    SatisfiesNonDiagKeyEquation w a W₁₀ W₂₀ W₂ := by
  rw [satisfiesNonDiagKeyEquation_iff, hdecomp, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun i _ ↦ Ideal.sum_mem _ fun e he ↦ ?_
  exact Ideal.mul_mem_left _ _ (jacobianResonanceGen_mem_nonDiagJacobianIdeal W₂₀ (hS i e he))

/-- Equivalence between `SatisfiesNonDiagKeyEquation` and decomposability over non-diagonal
degree-$d$ Jacobian resonance generators for $w$-weighted homogeneous polynomials of degree $d$. -/
theorem satisfiesNonDiagKeyEquation_iff_exists_jacobianDecomp {R : Type*} [CommRing R] {m d : ℕ}
    {w : Fin m → ℕ} (hw : ∀ j : Fin m, 1 ≤ w j) {a : Fin m → (Fin m → ℕ) → R}
    {W₁₀ W₂₀ W₂ : MvPolynomial (Fin m) R} (hW₁₀ : W₁₀.IsWeightedHomogeneous w d)
    (hW₂₀ : W₂₀.IsWeightedHomogeneous w d) (hW₂ : W₂.IsWeightedHomogeneous w d) :
    SatisfiesNonDiagKeyEquation w a W₁₀ W₂₀ W₂ ↔
      ∃ c : Fin m → (Fin m → ℕ) → R,
        resonanceAlgHom w a W₁₀ =
          W₂ + ∑ i : Fin m, ∑ e ∈ nonDiagResonanceExponents w i,
            C (c i e) * jacobianResonanceGen W₂₀ i e := by
  refine ⟨fun hnon ↦ ?_, fun ⟨c, hc⟩ ↦
    nonDiagKeyEquation_of_jacobianDecomp (nonDiagResonanceExponents w) (fun _ _ he ↦ he) c hc⟩
  obtain ⟨c, hc⟩ := exists_nonDiagJacobianDecomp_of_mem hw hW₂₀
    ((isWeightedHomogeneous_resonanceAlgHom hw a hW₁₀).sub hW₂)
    ((satisfiesNonDiagKeyEquation_iff w a W₁₀ W₂₀ W₂).mp hnon)
  exact ⟨c, by rw [← hc, add_sub_cancel]⟩

/-- Key equation relation between two quasi-homogeneous polynomials $W_1^0, W_2^0$ of weighted
degree $d$ with respect to a chiral-ring exponent set $C_{\mathrm{chiral}}$: the weights $w_i$
are positive ($1 \le w_i$), all exponents in $C_{\mathrm{chiral}}$ have weighted degree $d$, and
there exist resonance parameters $a$ inducing a bijective transformation `resonanceAlgHom w a`
and moduli coordinates $\varphi$ such that
$W_1^0(f_a(y)) \equiv W_2^0(y) + \sum_{e \in C_{\mathrm{chiral}}} \varphi_e y^e$ modulo
`nonDiagJacobianIdeal w W₂₀`. -/
def HasKeyEquationRelation {K : Type*} [Field K] {n : ℕ} (w : Fin n → ℕ) (d : ℕ)
    (W₁₀ W₂₀ : MvPolynomial (Fin n) K) (C_chiral : Finset (Fin n → ℕ)) : Prop :=
  (∀ i : Fin n, 1 ≤ w i) ∧
  (∀ e ∈ C_chiral, weightedDegree w e = d) ∧
  ∃ (a : Fin n → (Fin n → ℕ) → K) (φ : (Fin n → ℕ) → K),
    Function.Bijective (resonanceAlgHom w a) ∧
    SatisfiesNonDiagKeyEquation w a W₁₀ W₂₀
      (W₂₀ + ∑ e ∈ C_chiral, C (φ e) * monomialOfTuple K e)

/-- Characterization of `HasKeyEquationRelation`. -/
theorem hasKeyEquationRelation_iff {K : Type*} [Field K] {n : ℕ}
    (w : Fin n → ℕ) (d : ℕ) (W₁₀ W₂₀ : MvPolynomial (Fin n) K)
    (C_chiral : Finset (Fin n → ℕ)) :
    HasKeyEquationRelation w d W₁₀ W₂₀ C_chiral ↔
      (∀ i : Fin n, 1 ≤ w i) ∧
      (∀ e ∈ C_chiral, weightedDegree w e = d) ∧
      ∃ (a : Fin n → (Fin n → ℕ) → K) (φ : (Fin n → ℕ) → K),
        Function.Bijective (resonanceAlgHom w a) ∧
        SatisfiesNonDiagKeyEquation w a W₁₀ W₂₀
          (W₂₀ + ∑ e ∈ C_chiral, C (φ e) * monomialOfTuple K e) :=
  Iff.rfl

/-- Positivity of coordinate weights extracted from `HasKeyEquationRelation`. -/
theorem HasKeyEquationRelation.weights_pos {K : Type*} [Field K] {n : ℕ} {w : Fin n → ℕ}
    {d : ℕ} {W₁₀ W₂₀ : MvPolynomial (Fin n) K} {C_chiral : Finset (Fin n → ℕ)}
    (h : HasKeyEquationRelation w d W₁₀ W₂₀ C_chiral) : ∀ i : Fin n, 1 ≤ w i :=
  h.1

/-- Chiral-ring (Milnor-algebra) consequence of `HasKeyEquationRelation`: the weights are
positive and there exists a bijective resonance transformation whose image of $W_1^0$ in
`MilnorAlgebra W₂₀` equals the class of the chiral deformation. -/
theorem HasKeyEquationRelation.exists_mkMilnor_eq {K : Type*} [Field K] {n : ℕ} {w : Fin n → ℕ}
    {d : ℕ} {W₁₀ W₂₀ : MvPolynomial (Fin n) K} {C_chiral : Finset (Fin n → ℕ)}
    (h : HasKeyEquationRelation w d W₁₀ W₂₀ C_chiral) :
    (∀ i : Fin n, 1 ≤ w i) ∧
      ∃ (a : Fin n → (Fin n → ℕ) → K) (φ : (Fin n → ℕ) → K),
        Function.Bijective (resonanceAlgHom w a) ∧
        mkMilnor W₂₀ (resonanceAlgHom w a W₁₀) =
          mkMilnor W₂₀ W₂₀ + ∑ e ∈ C_chiral, φ e • mkMilnor W₂₀ (monomialOfTuple K e) := by
  obtain ⟨hw, _, a, φ, hbij, hnon⟩ := h
  refine ⟨hw, a, φ, hbij, ?_⟩
  rw [(satisfiesWeakKeyEquation_iff_mkMilnor_eq w a W₁₀ W₂₀ _).mp hnon.to_weak, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← smul_eq_C_mul, map_smul]

/-- When $W_2^0$ is $w$-weighted homogeneous of degree $d$ with $(d : K) \neq 0$, Euler's identity
places $W_2^0$ in its own Jacobian ideal, so `HasKeyEquationRelation` implies that
`mkMilnor W₂₀ (resonanceAlgHom w a W₁₀)` is a $K$-linear combination of the chiral generators for
a bijective resonance transformation `resonanceAlgHom w a`. -/
theorem HasKeyEquationRelation.exists_mkMilnor_eq_sum {K : Type*} [Field K] {n : ℕ}
    {w : Fin n → ℕ} {d : ℕ} {W₁₀ W₂₀ : MvPolynomial (Fin n) K} {C_chiral : Finset (Fin n → ℕ)}
    (h : HasKeyEquationRelation w d W₁₀ W₂₀ C_chiral) (hW₂₀ : W₂₀.IsWeightedHomogeneous w d)
    (hd : (d : K) ≠ 0) :
    (∀ i : Fin n, 1 ≤ w i) ∧
      ∃ (a : Fin n → (Fin n → ℕ) → K) (φ : (Fin n → ℕ) → K),
        Function.Bijective (resonanceAlgHom w a) ∧
        mkMilnor W₂₀ (resonanceAlgHom w a W₁₀) =
          ∑ e ∈ C_chiral, φ e • mkMilnor W₂₀ (monomialOfTuple K e) := by
  obtain ⟨hw, a, φ, hbij, hmil⟩ := h.exists_mkMilnor_eq
  have hzero : mkMilnor W₂₀ W₂₀ = 0 :=
    (RingTheory.mkMilnor_eq_zero_iff (f := W₂₀)).mpr
      (mem_jacobianIdeal_of_isWeightedHomogeneous hW₂₀ hd.isUnit)
  exact ⟨hw, a, φ, hbij, by rw [hmil, hzero, zero_add]⟩

/-- For pairwise-distinct positive weights (`Function.Injective w`), nonzero diagonal resonance
coefficients together with `SatisfiesNonDiagKeyEquation` yield `HasKeyEquationRelation`. -/
theorem hasKeyEquationRelation_of_distinctWeights {K : Type*} [Field K] {n d : ℕ} {w : Fin n → ℕ}
    (hw : ∀ i : Fin n, 1 ≤ w i) (hinj : Function.Injective w)
    {W₁₀ W₂₀ : MvPolynomial (Fin n) K} {C_chiral : Finset (Fin n → ℕ)}
    (hC : ∀ e ∈ C_chiral, weightedDegree w e = d) (a : Fin n → (Fin n → ℕ) → K)
    (hu : ∀ i : Fin n, a i (diagExponent i) ≠ 0) (φ : (Fin n → ℕ) → K)
    (hnon : SatisfiesNonDiagKeyEquation w a W₁₀ W₂₀
      (W₂₀ + ∑ e ∈ C_chiral, C (φ e) * monomialOfTuple K e)) :
    HasKeyEquationRelation w d W₁₀ W₂₀ C_chiral := by
  refine ⟨hw, hC, a, φ, ?_, hnon⟩
  have hfn : (resonanceAlgHom w a : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K) =
      resonanceAlgEquivOfDistinctWeights hw hinj a (fun i ↦ (hu i).isUnit) :=
    funext fun P ↦ (resonanceAlgEquivOfDistinctWeights_apply hw hinj a _ P).symm
  rw [hfn]
  exact (resonanceAlgEquivOfDistinctWeights hw hinj a (fun i ↦ (hu i).isUnit)).bijective

/-- Any bijective resonance solution to the Fermat Key equations `SatisfiesFermatKeyEqs`
satisfies `HasKeyEquationRelation` with `C_chiral = chiralExponents A w d`. -/
theorem hasKeyEquationRelation_of_fermatKeyEqs {K : Type*} [Field K] {n d : ℕ} {w A : Fin n → ℕ}
    (hw : ∀ i : Fin n, 1 ≤ w i) (hA : ∀ i : Fin n, 2 ≤ A i) (hdeg : ∀ i : Fin n, A i * w i = d)
    {a : Fin n → (Fin n → ℕ) → K} (hbij : Function.Bijective (resonanceAlgHom w a))
    {W₁₀ : MvPolynomial (Fin n) K} (hW₁₀ : W₁₀.IsWeightedHomogeneous w d)
    (hkey : SatisfiesFermatKeyEqs w A a W₁₀) :
    HasKeyEquationRelation w d W₁₀ (brieskornPham A) (chiralExponents A w d) := by
  refine ⟨hw, fun _ he ↦ ((mem_chiralExponents_iff hw).mp he).1, a,
    tupleCoeff (resonanceAlgHom w a W₁₀), hbij, ?_⟩
  rw [satisfiesNonDiagKeyEquation_iff,
    ← resonanceAlgHom_eq_fermatDeformation hw hA hdeg hW₁₀ hkey, sub_self]
  exact Ideal.zero_mem _

/-- For pairwise-distinct positive weights, any solution to `SatisfiesFermatKeyEqs` with nonzero
diagonal resonance entries satisfies `HasKeyEquationRelation`. -/
theorem hasKeyEquationRelation_of_fermatKeyEqs_of_distinctWeights {K : Type*} [Field K] {n d : ℕ}
    {w A : Fin n → ℕ} (hw : ∀ i : Fin n, 1 ≤ w i) (hinj : Function.Injective w)
    (hA : ∀ i : Fin n, 2 ≤ A i) (hdeg : ∀ i : Fin n, A i * w i = d)
    {a : Fin n → (Fin n → ℕ) → K} (hu : ∀ i : Fin n, a i (diagExponent i) ≠ 0)
    {W₁₀ : MvPolynomial (Fin n) K} (hW₁₀ : W₁₀.IsWeightedHomogeneous w d)
    (hkey : SatisfiesFermatKeyEqs w A a W₁₀) :
    HasKeyEquationRelation w d W₁₀ (brieskornPham A) (chiralExponents A w d) :=
  hasKeyEquationRelation_of_fermatKeyEqs hw hA hdeg
    (by
      have hfn : (resonanceAlgHom w a : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K) =
          resonanceAlgEquivOfDistinctWeights hw hinj a (fun i ↦ (hu i).isUnit) :=
        funext fun P ↦ (resonanceAlgEquivOfDistinctWeights_apply hw hinj a _ P).symm
      rw [hfn]
      exact (resonanceAlgEquivOfDistinctWeights hw hinj a (fun i ↦ (hu i).isUnit)).bijective)
    hW₁₀ hkey

/-- Concrete verification of the Key equation relation for the bivariate loop-to-Fermat family
$W_1^0 = x_1^{n-1}x_2 + x_2^{n-1}x_1$ and $W_2^0 = y_1^n + y_2^n$ for all $n \ge 3$ over any
algebraically closed field of characteristic $0$. -/
theorem hasKeyEquationRelation_bivariateLoop {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} (hn : 3 ≤ n) :
    HasKeyEquationRelation (fun _ : Fin 2 ↦ 1) n (bivariateLoopPoly K n) (bivariateFermatPoly K n)
      (chiralExponents (fun _ : Fin 2 ↦ n) (fun _ : Fin 2 ↦ 1) n) := by
  obtain ⟨α, β, hdet, hq1, hq2⟩ := exists_symBivariate_keyEqs_solution (K := K) hn
  have hbij : Function.Bijective
      (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)) := by
    have hfn : (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β) :
          MvPolynomial (Fin 2) K → MvPolynomial (Fin 2) K) = symBivariateAlgEquiv hdet :=
      funext fun P ↦ (symBivariateAlgEquiv_apply hdet P).symm
    rw [hfn]
    exact (symBivariateAlgEquiv hdet).bijective
  rw [bivariateFermatPoly_def]
  exact hasKeyEquationRelation_of_fermatKeyEqs (fun _ ↦ le_rfl) (fun _ ↦ by omega)
    (fun _ ↦ mul_one n) hbij (isWeightedHomogeneous_bivariateLoopPoly K (by omega))
    ((satisfiesFermatKeyEqs_symBivariate_iff α β hn).mpr ⟨hq1, hq2⟩)

/-- Any chiral-ring deformation of `bivariateFermatPoly K n` is weighted homogeneous of degree `n`
for weights `(1, 1)`. -/
theorem isWeightedHomogeneous_bivariateFermatDeformation {K : Type*} [CommSemiring K] (n : ℕ)
    (φ : (Fin 2 → ℕ) → K) :
    (bivariateFermatPoly K n +
      ∑ e ∈ chiralExponents (fun _ : Fin 2 ↦ n) (fun _ : Fin 2 ↦ 1) n,
        C (φ e) * monomialOfTuple K e).IsWeightedHomogeneous (fun _ : Fin 2 ↦ 1) n := by
  rw [bivariateFermatPoly_def]
  exact isWeightedHomogeneous_fermatDeformation (fun _ ↦ le_rfl) (fun _ ↦ mul_one n) φ

/-- For every $n \ge 3$ and $n$-th root of unity $\zeta \in K^\times$ over an algebraically closed
field $K$ of characteristic $0$, the bivariate loop hypersurface and a chiral deformation of the
bivariate Fermat hypersurface have isomorphic cyclic $\mathbb{Z}/n\mathbb{Z}$-orbifold
quotients. -/
theorem exists_bivariateLoop_gorenstein_orbifoldIso {K : Type u} [Field K] [IsAlgClosed K]
    [CharZero K] {n : ℕ} (hn : 3 ≤ n) {ζ : Kˣ} (hζ : ζ ^ n = 1) :
    have : NeZero n := ⟨by omega⟩
    ∃ φ : (Fin 2 → ℕ) → K,
      Nonempty
        (calabiYauOrbifold K (fun _ : Fin 2 ↦ 1)
            (bivariateFermatPoly K n +
              ∑ e ∈ chiralExponents (fun _ : Fin 2 ↦ n) (fun _ : Fin 2 ↦ 1) n,
                C (φ e) * monomialOfTuple K e)
            (isWeightedHomogeneous_bivariateFermatDeformation n φ)
            (gorensteinZModHom (fun _ : Fin 2 ↦ 1) hζ)
            (diagPolyAlgEquiv_gorensteinZModHom_eq hζ
              (isWeightedHomogeneous_bivariateFermatDeformation n φ)) ≅
          calabiYauOrbifold K (fun _ : Fin 2 ↦ 1)
            (bivariateLoopPoly K n) (isWeightedHomogeneous_bivariateLoopPoly K (by omega))
            (gorensteinZModHom (fun _ : Fin 2 ↦ 1) hζ)
            (diagPolyAlgEquiv_gorensteinZModHom_eq hζ
              (isWeightedHomogeneous_bivariateLoopPoly K (by omega)))) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨α, β, hdet, hq1, hq2⟩ := exists_symBivariate_keyEqs_solution (K := K) hn
  have hkey := (satisfiesFermatKeyEqs_symBivariate_iff α β hn).mpr ⟨hq1, hq2⟩
  let φ : (Fin 2 → ℕ) → K :=
    tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
      (bivariateLoopPoly K n))
  have hdef : symBivariateAlgEquiv hdet (bivariateLoopPoly K n) =
      bivariateFermatPoly K n +
        ∑ e ∈ chiralExponents (fun _ : Fin 2 ↦ n) (fun _ : Fin 2 ↦ 1) n,
          C (φ e) * monomialOfTuple K e := by
    rw [symBivariateAlgEquiv_apply, bivariateFermatPoly_def]
    exact resonanceAlgHom_eq_fermatDeformation (fun _ ↦ le_rfl) (fun _ ↦ by omega)
      (fun _ ↦ mul_one n) (isWeightedHomogeneous_bivariateLoopPoly K (by omega)) hkey
  refine ⟨φ, ⟨calabiYauOrbifoldIsoOfGradedAlgEquiv_gorenstein K (fun _ ↦ le_rfl) hζ
    (isWeightedHomogeneous_bivariateLoopPoly K (by omega))
    (isWeightedHomogeneous_bivariateFermatDeformation n φ)
    (symBivariateAlgEquiv hdet)
    (fun _ _ hP ↦ symBivariateAlgEquiv_isHomogeneous hdet hP)
    (fun _ _ hP ↦ symBivariateAlgEquiv_symm_isHomogeneous hdet hP)
    (by rw [hdef]; exact Ideal.mem_span_singleton_self _)
    (by
      have hsymm : (symBivariateAlgEquiv hdet).symm
          (bivariateFermatPoly K n +
            ∑ e ∈ chiralExponents (fun _ : Fin 2 ↦ n) (fun _ : Fin 2 ↦ 1) n,
              C (φ e) * monomialOfTuple K e) = bivariateLoopPoly K n :=
        (AlgEquiv.symm_apply_eq _).mpr hdef.symm
      rw [hsymm]
      exact Ideal.mem_span_singleton_self _)⟩⟩

/-- Sharpness witness for weight positivity: `HasKeyEquationRelation` fails whenever any weight
equals `0`. -/
theorem not_hasKeyEquationRelation_of_weight_zero {K : Type*} [Field K] {n : ℕ} {w : Fin n → ℕ}
    (hw0 : ∃ i : Fin n, w i = 0) (d : ℕ) (W₁₀ W₂₀ : MvPolynomial (Fin n) K)
    (C_chiral : Finset (Fin n → ℕ)) :
    ¬ HasKeyEquationRelation w d W₁₀ W₂₀ C_chiral := by
  obtain ⟨i, hi⟩ := hw0
  intro h
  have h1 := h.weights_pos i
  omega

private lemma symBivariateResonance_not_bijective_of_eq {K : Type*} [CommRing K]
    (h10 : (1 : K) ≠ 0) {α β : K} (heq : α = β) :
    ¬ Function.Bijective (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)) := by
  intro hbij
  have hzero : resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
      (X 0 - X 1 : MvPolynomial (Fin 2) K) =
      resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β) 0 := by
    rw [resonanceAlgHom_symBivariateResonance, map_sub, aeval_X, aeval_X, map_zero]
    change (C α * X 0 + C β * X 1) - (C α * X 1 + C β * X 0) = 0
    rw [heq]
    ring
  have hinj := hbij.1 hzero
  have hcoeff := congrArg (fun P ↦ tupleCoeff P (diagExponent (0 : Fin 2))) hinj
  rw [← monomialOfTuple_diagExponent K 0, ← monomialOfTuple_diagExponent K 1,
    tupleCoeff_sub, tupleCoeff_monomialOfTuple, tupleCoeff_monomialOfTuple,
    tupleCoeff_zero] at hcoeff
  have h01 : (diagExponent (1 : Fin 2)) ≠ diagExponent 0 := by
    intro h
    have := congrFun h 0
    simp at this
  simp only [↓reduceIte, h01, sub_zero] at hcoeff
  exact h10 hcoeff

private lemma symBivariateResonance_not_bijective_of_eq_neg {K : Type*} [CommRing K]
    (h10 : (1 : K) ≠ 0) {α β : K} (heq : α = -β) :
    ¬ Function.Bijective (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)) := by
  intro hbij
  have hzero : resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
      (X 0 + X 1 : MvPolynomial (Fin 2) K) =
      resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β) 0 := by
    rw [resonanceAlgHom_symBivariateResonance, map_add, aeval_X, aeval_X, map_zero]
    change (C α * X 0 + C β * X 1) + (C α * X 1 + C β * X 0) = 0
    rw [heq, map_neg]
    ring
  have hinj := hbij.1 hzero
  have hcoeff := congrArg (fun P ↦ tupleCoeff P (diagExponent (0 : Fin 2))) hinj
  rw [← monomialOfTuple_diagExponent K 0, ← monomialOfTuple_diagExponent K 1,
    tupleCoeff_add, tupleCoeff_monomialOfTuple, tupleCoeff_monomialOfTuple,
    tupleCoeff_zero] at hcoeff
  have h01 : (diagExponent (1 : Fin 2)) ≠ diagExponent 0 := by
    intro h
    have := congrFun h 0
    simp at this
  simp only [↓reduceIte, h01, add_zero] at hcoeff
  exact h10 hcoeff

/-- Sharpness witness for bijectivity of symmetric bivariate resonance transformations: whenever
$\alpha^2 - \beta^2 = 0$, `resonanceAlgHom (fun _ ↦ 1) (symBivariateResonance α β)` is not
bijective. -/
theorem symBivariateResonance_not_bijective_of_det_eq_zero {K : Type*} [Field K] {α β : K}
    (hdet : α ^ 2 - β ^ 2 = 0) :
    ¬ Function.Bijective (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hdet) with heq | heq
  · exact symBivariateResonance_not_bijective_of_eq one_ne_zero heq
  · exact symBivariateResonance_not_bijective_of_eq_neg one_ne_zero heq

private lemma tupleCoeff_resonancePoly_of_mem {R : Type*} [CommSemiring R] {m : ℕ}
    {w : Fin m → ℕ} (a : Fin m → (Fin m → ℕ) → R) {i : Fin m} {e : Fin m → ℕ}
    (he : e ∈ resonanceExponents w i) :
    tupleCoeff (resonancePoly w a i) e = a i e := by
  classical
  rw [resonancePoly_def, tupleCoeff_sum, Finset.sum_eq_single e]
  · simp
  · intro e' _ he'; simp [he']
  · intro hne; exact False.elim (hne he)

private lemma symBivariateResonance_diag {K : Type*} [CommSemiring K] (α β : K) (i : Fin 2) :
    symBivariateResonance α β i (diagExponent i) = α := by
  classical
  have hmem : diagExponent i ∈ resonanceExponents (fun _ : Fin 2 ↦ 1) i :=
    diagExponent_mem_resonanceExponents (fun _ ↦ le_rfl) i
  rw [← tupleCoeff_resonancePoly_of_mem (w := fun _ : Fin 2 ↦ 1) (symBivariateResonance α β) hmem]
  have h01 : (diagExponent (0 : Fin 2)) ≠ diagExponent 1 := fun h ↦ by
    have := congrFun h 0; simp at this
  fin_cases i
  · change tupleCoeff (resonancePoly (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β) 0)
      (diagExponent 0) = α
    rw [resonancePoly_symBivariateResonance_zero, tupleCoeff_add, tupleCoeff_C_mul,
      tupleCoeff_C_mul, ← monomialOfTuple_diagExponent K 0, ← monomialOfTuple_diagExponent K 1,
      tupleCoeff_monomialOfTuple, tupleCoeff_monomialOfTuple]
    simp only [↓reduceIte, h01.symm]
    ring
  · change tupleCoeff (resonancePoly (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β) 1)
      (diagExponent 1) = α
    rw [resonancePoly_symBivariateResonance_one, tupleCoeff_add, tupleCoeff_C_mul,
      tupleCoeff_C_mul, ← monomialOfTuple_diagExponent K 0, ← monomialOfTuple_diagExponent K 1,
      tupleCoeff_monomialOfTuple, tupleCoeff_monomialOfTuple]
    simp only [↓reduceIte, h01]
    ring

/-- Rank-one counterexample in characteristic `3`: for equal weights `(1, 1)`, the symmetric
resonance table `a := symBivariateResonance (2 : ZMod 3) 2` has nonzero diagonal entries and
satisfies `SatisfiesFermatKeyEqs` for the cubic Fermat polynomial $y_1^3 + y_2^3$, yet
`resonanceAlgHom (fun _ ↦ 1) a` fails to be bijective. -/
theorem zmod3_rankOne_fermat_not_bijective :
    let a : Fin 2 → (Fin 2 → ℕ) → ZMod 3 := symBivariateResonance 2 2
    (∀ i : Fin 2, a i (diagExponent i) ≠ 0) ∧
    SatisfiesFermatKeyEqs (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 3) a
      (brieskornPham (fun _ : Fin 2 ↦ 3)) ∧
    ¬ Function.Bijective (resonanceAlgHom (fun _ : Fin 2 ↦ 1) a) := by
  let a : Fin 2 → (Fin 2 → ℕ) → ZMod 3 := symBivariateResonance 2 2
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · rw [symBivariateResonance_diag]
    decide
  · have hW₁₀ : IsWeightedHomogeneous (fun _ : Fin 2 ↦ 1)
        (brieskornPham (fun _ : Fin 2 ↦ 3) : MvPolynomial (Fin 2) (ZMod 3)) 3 :=
      isWeightedHomogeneous_brieskornPham (fun _ ↦ mul_one 3)
    refine (fermat_keyEquation_iff (fun _ ↦ le_rfl) (fun _ ↦ by omega)
      (fun _ ↦ mul_one 3) a hW₁₀).mpr ⟨0, ?_⟩
    simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [brieskornPham_def, Fin.sum_univ_two, resonanceAlgHom_symBivariateResonance, map_add,
      map_pow, map_pow, aeval_X, aeval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h16 : (2 : ZMod 3) ^ 3 + (2 : ZMod 3) ^ 3 = 1 := by decide
    have h3 : (1 + 1 + 1 : MvPolynomial (Fin 2) (ZMod 3)) = 0 := by
      rw [← map_one C, ← map_add, ← map_add, show (1 + 1 + 1 : ZMod 3) = 0 by decide, map_zero]
    have hlhs :
        (C (2 : ZMod 3) * (X 0 : MvPolynomial (Fin 2) (ZMod 3)) + C (2 : ZMod 3) * X 1) ^ 3 +
          (C (2 : ZMod 3) * X 1 + C (2 : ZMod 3) * X 0) ^ 3 =
        C ((2 : ZMod 3) ^ 3 + (2 : ZMod 3) ^ 3) * (X 0 + X 1) ^ 3 := by
      rw [map_add, map_pow]; ring
    have hrhs : (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3 = X 0 ^ 3 + X 1 ^ 3 := by
      calc (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3
          = X 0 ^ 3 + X 1 ^ 3 + (1 + 1 + 1) * (X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2) := by ring
        _ = X 0 ^ 3 + X 1 ^ 3 := by rw [h3, zero_mul, add_zero]
    simp only [h16, map_one, one_mul] at hlhs
    exact hlhs.trans hrhs
  · exact symBivariateResonance_not_bijective_of_eq (by decide : (1 : ZMod 3) ≠ 0) rfl

end KeyEquationRelation

end Papers.arxiv_2306_06667
