module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Doron Gepner,
   "Relationship between two Calabi--Yau orbifolds arising as hyper--surfaces in a quotient of
   the same weighted projective space", arXiv:2306.06667 (v1), https://arxiv.org/abs/2306.06667v1,
   DOI: https://doi.org/10.1016/j.nuclphysb.2023.116313. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Singularity.InvertiblePolynomial
public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import PaperLib.AlgebraicGeometry.Threefold.WeightedHypersurface

/-!
# Calabi--Yau Weights, Resonance Transformations, and the Key Equation

Core algebraic definitions and foundational API for Belavin and Gepner (`arXiv:2306.06667v1`,
Sections 1, 2, and 4): Calabi--Yau weight tuples and their equivalence with strict Calabi--Yau
Berglund--Hübsch exponent matrices, quasi-homogeneous resonance exponent sets and polynomial
transformations, weight-one resonance multiplicity, graded polynomial invertibility for
pairwise-distinct weights, and the weak Key equation in the Milnor (chiral) algebra.

## Main declarations

- `Papers.arxiv_2306_06667.IsCalabiYauWeights`,
  `Papers.arxiv_2306_06667.isCalabiYauWeights_clearedWeight_iff`: Calabi--Yau weight balance
  $\sum_i k_i = d$ (`main.tex:106-108`) and equivalence with `Matrix.IsStrictCalabiYauExponent`.
- `Papers.arxiv_2306_06667.monomialOfTuple`,
  `Papers.arxiv_2306_06667.tupleCoeff`,
  `Papers.arxiv_2306_06667.resonanceExponents`,
  `Papers.arxiv_2306_06667.resonanceParamCount`,
  `Papers.arxiv_2306_06667.two_le_card_resonanceExponents_of_weight_one`,
  `Papers.arxiv_2306_06667.resonancePoly`,
  `Papers.arxiv_2306_06667.resonanceAlgHom`,
  `Papers.arxiv_2306_06667.resonanceAlgEquivOfDistinctWeights`: resonance transformations,
  weight-one resonance multiplicity (`main.tex:446-451`), and triangular graded invertibility.
- `Papers.arxiv_2306_06667.jacobianResonanceGen`,
  `Papers.arxiv_2306_06667.SatisfiesWeakKeyEquation`: degree-$d$ Jacobian generators
  $J_{n,i}(y)\partial_i W_2^0(y)$ and the weak Key equation (`main.tex:415-445`).

## Source correspondence

- `main.tex` (`arXiv:2306.06667v1`):
  - Lines 98--108: quasi-homogeneous weights and Calabi--Yau condition $\sum_i k_i = d$.
  - Lines 173--190 and 410--451: resonance monomials $J_{n,i}(y)$, parameter
    count $N = \sum_i n_i$, Jacobian generators $J_{n,i}(y)\partial_i W_2^0(y)$, weight-one
    resonance multiplicity, and the Key equation modulo $(\partial_i W_2^0)$.

## Formalization Notes

None in this module (tacit non-negativity $P(n)_{ij} \in \mathbb{N}$ from `main.tex:182` and
summation index $\sum_j S_{lj} k_j = d$ at `main.tex:438` follow Section 2's definitions).
-/

public section

namespace Papers.arxiv_2306_06667

open AlgebraicGeometry MvPolynomial

section CalabiYauWeights

/-- Positive integer weight tuple $w : \mathrm{Fin}\,n \to \mathbb{N}$ satisfying the Calabi--Yau
degree balance $\sum_{i=0}^{n-1} w_i = d$. -/
def IsCalabiYauWeights {n : ℕ} (w : Fin n → ℕ) (d : ℕ) : Prop :=
  (∀ i : Fin n, 1 ≤ w i) ∧ ∑ i : Fin n, w i = d

/-- Characterization of `IsCalabiYauWeights`. -/
@[simp, grind =] theorem isCalabiYauWeights_iff {n : ℕ} (w : Fin n → ℕ) (d : ℕ) :
    IsCalabiYauWeights w d ↔ (∀ i : Fin n, 1 ≤ w i) ∧ ∑ i : Fin n, w i = d := Iff.rfl

/-- Every coordinate weight in an `IsCalabiYauWeights` tuple is at least `1`. -/
theorem IsCalabiYauWeights.one_le {n : ℕ} {w : Fin n → ℕ} {d : ℕ}
    (hw : IsCalabiYauWeights w d) (i : Fin n) : 1 ≤ w i := hw.1 i

/-- Positivity of the total degree $d$ for an `IsCalabiYauWeights` tuple on a nonempty index set. -/
theorem IsCalabiYauWeights.degree_pos {n : ℕ} [NeZero n] {w : Fin n → ℕ} {d : ℕ}
    (hw : IsCalabiYauWeights w d) : 0 < d := by
  rw [← hw.2]
  exact Finset.sum_pos (fun i _ ↦ hw.1 i) Finset.univ_nonempty

/-- For a Berglund--Hübsch exponent matrix $A \in M_n(\mathbb{N})$ with positive rational weights,
its cleared integer weights satisfy $\sum_i (w_A)_i = d_A$ if and only if $A$ is strict
Calabi--Yau ($\sum_i (q_A)_i = 1$). -/
theorem isCalabiYauWeights_clearedWeight_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (hA : A.HasPositiveRationalWeights) :
    IsCalabiYauWeights A.clearedWeight A.clearedWeightDegree ↔ A.IsStrictCalabiYauExponent := by
  obtain ⟨hns, hqpos⟩ := (Matrix.hasPositiveRationalWeights_iff A).mp hA
  rw [isCalabiYauWeights_iff, Matrix.isStrictCalabiYauExponent_iff]
  have hpos : ∀ i : Fin n, 1 ≤ A.clearedWeight i := fun i ↦ hA.clearedWeight_pos i
  have hd_pos : (0 : ℚ) < (A.clearedWeightDegree : ℚ) :=
    Nat.cast_pos.mpr A.clearedWeightDegree_pos
  refine ⟨fun ⟨_, hsum⟩ ↦ ⟨hns, ?_⟩, fun ⟨_, hq⟩ ↦ ⟨hpos, ?_⟩⟩
  · have hcast : (∑ i : Fin n, (A.clearedWeight i : ℚ)) = (A.clearedWeightDegree : ℚ) := by
      exact_mod_cast hsum
    have hcw : ∀ i : Fin n,
        (A.clearedWeight i : ℚ) = (A.clearedWeightDegree : ℚ) * A.rationalWeight i :=
      fun i ↦ Matrix.clearedWeight_cast_eq (hqpos i).le
    simp_rw [hcw, ← Finset.mul_sum] at hcast
    exact mul_left_cancel₀ hd_pos.ne' (hcast.trans (mul_one _).symm)
  · have hcw : ∀ i : Fin n,
        (A.clearedWeight i : ℚ) = (A.clearedWeightDegree : ℚ) * A.rationalWeight i :=
      fun i ↦ Matrix.clearedWeight_cast_eq (hqpos i).le
    have hcast : ((∑ i : Fin n, A.clearedWeight i : ℕ) : ℚ) = (A.clearedWeightDegree : ℚ) := by
      push_cast
      simp_rw [hcw, ← Finset.mul_sum, hq, mul_one]
    exact_mod_cast hcast

end CalabiYauWeights

section MonomialsAndResonances

/-- Monic monomial $\prod_{j=0}^{m-1} X_j^{e_j} \in R[X_0, \dots, X_{m-1}]$ attached to an exponent
tuple $e : \mathrm{Fin}\,m \to \mathbb{N}$. -/
noncomputable def monomialOfTuple (R : Type*) [CommSemiring R] {m : ℕ} (e : Fin m → ℕ) :
    MvPolynomial (Fin m) R :=
  monomial (Finsupp.equivFunOnFinite.symm e) 1

/-- Definitional unfolding of `monomialOfTuple`. -/
theorem monomialOfTuple_def (R : Type*) [CommSemiring R] {m : ℕ} (e : Fin m → ℕ) :
    monomialOfTuple R e = monomial (Finsupp.equivFunOnFinite.symm e) 1 := by rfl

/-- Product expansion $\mathrm{monomialOfTuple}(e) = \prod_j X_j^{e_j}$. -/
theorem monomialOfTuple_eq_prod (R : Type*) [CommSemiring R] {m : ℕ} (e : Fin m → ℕ) :
    monomialOfTuple R e = ∏ j : Fin m, (X j : MvPolynomial (Fin m) R) ^ e j := by
  rw [monomialOfTuple, monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Finsupp.equivFunOnFinite_symm_apply_apply]

/-- Zero-exponent tuple gives `1`. -/
@[simp, grind =] theorem monomialOfTuple_zero (R : Type*) [CommSemiring R] {m : ℕ} :
    monomialOfTuple R (0 : Fin m → ℕ) = 1 := by
  rw [monomialOfTuple_eq_prod]; simp

/-- Addition of exponent tuples corresponds to multiplication of monic monomials. -/
@[simp, grind =] theorem monomialOfTuple_add (R : Type*) [CommSemiring R] {m : ℕ}
    (e₁ e₂ : Fin m → ℕ) :
    monomialOfTuple R (e₁ + e₂) = monomialOfTuple R e₁ * monomialOfTuple R e₂ := by
  have h : Finsupp.equivFunOnFinite.symm (e₁ + e₂) =
      Finsupp.equivFunOnFinite.symm e₁ + Finsupp.equivFunOnFinite.symm e₂ := by
    ext j; simp
  rw [monomialOfTuple, monomialOfTuple, monomialOfTuple, monomial_mul_monomial, mul_one, h]

/-- Evaluating `monomialOfTuple R e` via `aeval` computes $\prod_j y_j^{e_j}$. -/
@[simp, grind =] theorem aeval_monomialOfTuple {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {m : ℕ} (y : Fin m → S) (e : Fin m → ℕ) :
    aeval y (monomialOfTuple R e) = ∏ j : Fin m, y j ^ e j := by
  rw [monomialOfTuple_eq_prod]; simp

/-- Coefficient $C(P, Y^e)$ of an exponent tuple $e$ in $P \in R[X_0, \dots, X_{m-1}]$. -/
noncomputable def tupleCoeff {R : Type*} [CommSemiring R] {m : ℕ}
    (P : MvPolynomial (Fin m) R) (e : Fin m → ℕ) : R :=
  P.coeff (Finsupp.equivFunOnFinite.symm e)

/-- Definitional unfolding of `tupleCoeff`. -/
theorem tupleCoeff_def {R : Type*} [CommSemiring R] {m : ℕ}
    (P : MvPolynomial (Fin m) R) (e : Fin m → ℕ) :
    tupleCoeff P e = P.coeff (Finsupp.equivFunOnFinite.symm e) := by rfl

@[simp, grind =] theorem tupleCoeff_zero {R : Type*} [CommSemiring R] {m : ℕ} (e : Fin m → ℕ) :
    tupleCoeff (0 : MvPolynomial (Fin m) R) e = 0 := by
  simp [tupleCoeff]

@[simp, grind =] theorem tupleCoeff_add {R : Type*} [CommSemiring R] {m : ℕ}
    (P Q : MvPolynomial (Fin m) R) (e : Fin m → ℕ) :
    tupleCoeff (P + Q) e = tupleCoeff P e + tupleCoeff Q e := by
  simp [tupleCoeff]

@[simp, grind =] theorem tupleCoeff_sub {R : Type*} [CommRing R] {m : ℕ}
    (P Q : MvPolynomial (Fin m) R) (e : Fin m → ℕ) :
    tupleCoeff (P - Q) e = tupleCoeff P e - tupleCoeff Q e := by
  simp [tupleCoeff]

@[simp, grind =] theorem tupleCoeff_neg {R : Type*} [CommRing R] {m : ℕ}
    (P : MvPolynomial (Fin m) R) (e : Fin m → ℕ) :
    tupleCoeff (-P) e = -tupleCoeff P e := by
  simp [tupleCoeff]

@[simp, grind =] theorem tupleCoeff_C_mul {R : Type*} [CommSemiring R] {m : ℕ}
    (c : R) (P : MvPolynomial (Fin m) R) (e : Fin m → ℕ) :
    tupleCoeff (C c * P) e = c * tupleCoeff P e := by
  simp [tupleCoeff]

@[simp, grind =] theorem tupleCoeff_smul {R : Type*} [CommSemiring R] {m : ℕ}
    (c : R) (P : MvPolynomial (Fin m) R) (e : Fin m → ℕ) :
    tupleCoeff (c • P) e = c * tupleCoeff P e := by
  simp [tupleCoeff]

@[simp, grind =] theorem tupleCoeff_sum {R ι : Type*} [CommSemiring R] {m : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin m) R) (e : Fin m → ℕ) :
    tupleCoeff (∑ x ∈ s, f x) e = ∑ x ∈ s, tupleCoeff (f x) e := by
  simp [tupleCoeff]

@[simp, grind =] theorem tupleCoeff_monomialOfTuple (R : Type*) [CommSemiring R] {m : ℕ}
    (e₁ e₂ : Fin m → ℕ) [Decidable (e₁ = e₂)] :
    tupleCoeff (monomialOfTuple R e₁) e₂ = if e₁ = e₂ then 1 else 0 := by
  simp only [tupleCoeff, monomialOfTuple, coeff_monomial, Equiv.apply_eq_iff_eq]

/-- Polynomial extensionality via `tupleCoeff`. -/
theorem mvPolynomial_ext_tupleCoeff {R : Type*} [CommSemiring R] {m : ℕ}
    {P Q : MvPolynomial (Fin m) R} (h : ∀ e : Fin m → ℕ, tupleCoeff P e = tupleCoeff Q e) :
    P = Q := by
  ext d
  have hd := h (Finsupp.equivFunOnFinite d)
  simpa only [tupleCoeff, Equiv.symm_apply_apply] using hd

/-- `monomialOfTuple R e` is weighted homogeneous of degree $\sum_j e_j w_j$. -/
theorem isWeightedHomogeneous_monomialOfTuple (R : Type*) [CommSemiring R] {m : ℕ}
    (w e : Fin m → ℕ) :
    (monomialOfTuple R e).IsWeightedHomogeneous w (weightedDegree w e) := by
  refine isWeightedHomogeneous_monomial w _ (1 : R) ?_
  rw [Finsupp.weight_apply, Finsupp.sum,
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by
      rw [Finsupp.notMem_support_iff.mp hj, zero_smul])]
  simp [weightedDegree_apply, smul_eq_mul]

/-- If $P$ is $w$-weighted homogeneous of degree $d$ and $e$ has weighted degree $\neq d$, then
`tupleCoeff P e = 0`. -/
theorem tupleCoeff_eq_zero_of_weightedDegree_ne {R : Type*} [CommSemiring R] {m d : ℕ}
    {w e : Fin m → ℕ} {P : MvPolynomial (Fin m) R} (hP : P.IsWeightedHomogeneous w d)
    (hne : weightedDegree w e ≠ d) : tupleCoeff P e = 0 := by
  by_contra hc
  have hw := hP (show P.coeff (Finsupp.equivFunOnFinite.symm e) ≠ 0 from hc)
  rw [Finsupp.weight_apply, Finsupp.sum,
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by
      rw [Finsupp.notMem_support_iff.mp hj, zero_smul])] at hw
  exact hne (by simpa [weightedDegree_apply, smul_eq_mul] using hw)

/-- Standard unit exponent vector $\delta_i : \mathrm{Fin}\,m \to \mathbb{N}$. -/
def diagExponent {m : ℕ} (i : Fin m) : Fin m → ℕ := Pi.single i 1

/-- Coordinate evaluation of `diagExponent`. -/
@[simp, grind =] theorem diagExponent_apply {m : ℕ} (i j : Fin m) [Decidable (j = i)] :
    diagExponent i j = if j = i then 1 else 0 := by
  simp [diagExponent, Pi.single_apply]

/-- The monic monomial of `diagExponent i` is the coordinate generator `X i`. -/
@[simp, grind =] theorem monomialOfTuple_diagExponent (R : Type*) [CommSemiring R] {m : ℕ}
    (i : Fin m) : monomialOfTuple R (diagExponent i) = X i := by
  rw [monomialOfTuple_eq_prod, Finset.prod_eq_single i]
  · simp [diagExponent]
  · intro j _ hji; simp [diagExponent, Pi.single_eq_of_ne hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Weighted degree of `diagExponent i` equals $w_i$. -/
theorem weightedDegree_diagExponent {m : ℕ} (w : Fin m → ℕ) (i : Fin m) :
    weightedDegree w (diagExponent i) = w i := by
  simp

/-- Finite set $\mathcal{R}_i(w) = \{e \in \mathbb{N}^m : \sum_j e_j w_j = w_i\}$ of resonance
exponent tuples for coordinate $x_i$ (`main.tex:180-185, 427-432`). -/
def resonanceExponents {m : ℕ} (w : Fin m → ℕ) (i : Fin m) : Finset (Fin m → ℕ) :=
  weightedMonomialFinsetOfWeights w (w i)

/-- Definitional unfolding of `resonanceExponents`. -/
theorem resonanceExponents_def {m : ℕ} (w : Fin m → ℕ) (i : Fin m) :
    resonanceExponents w i = weightedMonomialFinsetOfWeights w (w i) := by rfl

/-- Membership characterization of `resonanceExponents w i` for positive weights $w_j \ge 1$. -/
@[simp, grind =] theorem mem_resonanceExponents_iff {m : ℕ} {w : Fin m → ℕ}
    (hw : ∀ j : Fin m, 1 ≤ w j) {i : Fin m} {e : Fin m → ℕ} :
    e ∈ resonanceExponents w i ↔ weightedDegree w e = w i :=
  mem_weightedMonomialFinsetOfWeights_iff hw

/-- The diagonal exponent $\delta_i$ always belongs to `resonanceExponents w i` when $w_j \ge 1$. -/
theorem diagExponent_mem_resonanceExponents {m : ℕ} {w : Fin m → ℕ}
    (hw : ∀ j : Fin m, 1 ≤ w j) (i : Fin m) :
    diagExponent i ∈ resonanceExponents w i := by
  rw [mem_resonanceExponents_iff hw, weightedDegree_diagExponent]

/-- Set of non-diagonal resonance exponent tuples $\mathcal{R}_i(w) \setminus \{\delta_i\}$. -/
def nonDiagResonanceExponents {m : ℕ} (w : Fin m → ℕ) (i : Fin m) : Finset (Fin m → ℕ) :=
  (resonanceExponents w i).erase (diagExponent i)

/-- Membership in `nonDiagResonanceExponents`. -/
@[simp, grind =] theorem mem_nonDiagResonanceExponents_iff {m : ℕ} (w : Fin m → ℕ) (i : Fin m)
    (e : Fin m → ℕ) :
    e ∈ nonDiagResonanceExponents w i ↔ e ≠ diagExponent i ∧ e ∈ resonanceExponents w i :=
  Finset.mem_erase

/-- Total number of resonance parameters $N = \sum_{i=0}^{m-1} |\mathcal{R}_i(w)|$
(`main.tex:189`). -/
def resonanceParamCount {m : ℕ} (w : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, (resonanceExponents w i).card

/-- Definitional formula for `resonanceParamCount`. -/
theorem resonanceParamCount_def {m : ℕ} (w : Fin m → ℕ) :
    resonanceParamCount w = ∑ i : Fin m, (resonanceExponents w i).card := by rfl

/-- When some coordinate $j_0$ has unit weight $w_{j_0} = 1$, every other coordinate $i \neq j_0$
admits at least two distinct resonance monomials ($y_i$ and $y_{j_0}^{w_i}$, `main.tex:446-451`). -/
theorem two_le_card_resonanceExponents_of_weight_one {m : ℕ} {w : Fin m → ℕ}
    (hw : ∀ j : Fin m, 1 ≤ w j) {j₀ i : Fin m} (hj₀ : w j₀ = 1) (hij : i ≠ j₀) :
    2 ≤ (resonanceExponents w i).card := by
  let e₀ : Fin m → ℕ := Pi.single j₀ (w i)
  have he₀_mem : e₀ ∈ resonanceExponents w i := by
    rw [mem_resonanceExponents_iff hw, weightedDegree_apply, Finset.sum_eq_single j₀]
    · simp [e₀, hj₀]
    · intro k _ hk; simp [e₀, Pi.single_eq_of_ne hk]
    · intro h; exact False.elim (h (Finset.mem_univ j₀))
  have hne : diagExponent i ≠ e₀ := by
    intro heq
    have hval := congrFun heq i
    simp [diagExponent, e₀, Pi.single_eq_of_ne hij] at hval
  exact Finset.one_lt_card.mpr ⟨diagExponent i, diagExponent_mem_resonanceExponents hw i,
    e₀, he₀_mem, hne⟩

/-- Image of coordinate $X_i$ under a resonance transformation with parameter table $a$:
$f_a(X_i) = \sum_{e \in \mathcal{R}_i(w)} a_{i, e} Y^e$ (`main.tex:176, 425`). -/
noncomputable def resonancePoly {R : Type*} [CommSemiring R] {m : ℕ} (w : Fin m → ℕ)
    (a : Fin m → (Fin m → ℕ) → R) (i : Fin m) : MvPolynomial (Fin m) R :=
  ∑ e ∈ resonanceExponents w i, C (a i e) * monomialOfTuple R e

/-- Definitional unfolding of `resonancePoly`. -/
theorem resonancePoly_def {R : Type*} [CommSemiring R] {m : ℕ} (w : Fin m → ℕ)
    (a : Fin m → (Fin m → ℕ) → R) (i : Fin m) :
    resonancePoly w a i = ∑ e ∈ resonanceExponents w i, C (a i e) * monomialOfTuple R e := by rfl

/-- Resonance polynomial algebra endomorphism $f_a : R[X] \toₐ[R] R[Y]$ sending
$X_i \mapsto \mathrm{resonancePoly}(w, a, i)$ (`main.tex:176, 197, 425`). -/
noncomputable def resonanceAlgHom {R : Type*} [CommSemiring R] {m : ℕ} (w : Fin m → ℕ)
    (a : Fin m → (Fin m → ℕ) → R) : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m) R :=
  aeval (resonancePoly w a)

/-- Action of `resonanceAlgHom` on coordinate generators `X i`. -/
@[simp, grind =] theorem resonanceAlgHom_X {R : Type*} [CommSemiring R] {m : ℕ} (w : Fin m → ℕ)
    (a : Fin m → (Fin m → ℕ) → R) (i : Fin m) :
    resonanceAlgHom w a (X i) = resonancePoly w a i :=
  aeval_X (resonancePoly w a) i

private lemma isWeightedHomogeneous_prod_finset {R ι σ : Type*} [CommSemiring R]
    (w : σ → ℕ) (s : Finset ι) (f : ι → MvPolynomial σ R) (deg : ι → ℕ)
    (hf : ∀ x ∈ s, (f x).IsWeightedHomogeneous w (deg x)) :
    (∏ x ∈ s, f x).IsWeightedHomogeneous w (∑ x ∈ s, deg x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isWeightedHomogeneous_one R w
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Substitution `aeval f` along weighted homogeneous polynomials $f_i$ of weight $w_i$ preserves
`IsWeightedHomogeneous w d`. -/
theorem isWeightedHomogeneous_aeval {R σ τ : Type*} [CommSemiring R] {w : σ → ℕ} {w' : τ → ℕ}
    {f : σ → MvPolynomial τ R} (hf : ∀ i : σ, (f i).IsWeightedHomogeneous w' (w i)) {d : ℕ}
    {W : MvPolynomial σ R} (hW : W.IsWeightedHomogeneous w d) :
    (aeval f W).IsWeightedHomogeneous w' d := by
  classical
  rw [W.as_sum, map_sum]
  refine Submodule.sum_mem (weightedHomogeneousSubmodule R w' d) fun s hs ↦ ?_
  have hc : W.coeff s ≠ 0 := mem_support_iff.mp hs
  have hwt : Finsupp.weight w s = d := hW hc
  rw [aeval_monomial, algebraMap_eq, ← smul_eq_C_mul, Finsupp.prod]
  have hprod : (∏ i ∈ s.support, f i ^ s i).IsWeightedHomogeneous w'
      (∑ i ∈ s.support, s i * w i) :=
    isWeightedHomogeneous_prod_finset w' s.support (fun i ↦ f i ^ s i) (fun i ↦ s i * w i)
      (fun i _ ↦ by simpa [smul_eq_mul] using (hf i).pow (s i))
  have hsum : (∑ i ∈ s.support, s i * w i) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using hwt
  rw [hsum] at hprod
  exact Submodule.smul_mem _ _ hprod

/-- Every `resonancePoly w a i` is $w$-weighted homogeneous of degree $w_i$. -/
theorem isWeightedHomogeneous_resonancePoly {R : Type*} [CommSemiring R] {m : ℕ} {w : Fin m → ℕ}
    (hw : ∀ j : Fin m, 1 ≤ w j) (a : Fin m → (Fin m → ℕ) → R) (i : Fin m) :
    (resonancePoly w a i).IsWeightedHomogeneous w (w i) := by
  rw [resonancePoly_def]
  refine Submodule.sum_mem (weightedHomogeneousSubmodule R w (w i)) fun e he ↦ ?_
  have hdeg : weightedDegree w e = w i := (mem_resonanceExponents_iff hw).mp he
  rw [← hdeg, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ (a i e) (isWeightedHomogeneous_monomialOfTuple R w e)

/-- `resonanceAlgHom` preserves $w$-weighted homogeneity of every degree $d$. -/
theorem isWeightedHomogeneous_resonanceAlgHom {R : Type*} [CommSemiring R] {m d : ℕ}
    {w : Fin m → ℕ} (hw : ∀ j : Fin m, 1 ≤ w j) (a : Fin m → (Fin m → ℕ) → R)
    {W : MvPolynomial (Fin m) R} (hW : W.IsWeightedHomogeneous w d) :
    (resonanceAlgHom w a W).IsWeightedHomogeneous w d :=
  isWeightedHomogeneous_aeval (isWeightedHomogeneous_resonancePoly hw a) hW

/-- When the coordinate weights $w_j \ge 1$ are pairwise distinct (`Function.Injective w`), every
active variable $j$ (`e j ≠ 0`) in a non-diagonal resonance $e \in \mathcal{R}_i(w) \setminus
\{\delta_i\}$ has strictly smaller weight $w_j < w_i$. -/
theorem weight_lt_of_mem_nonDiagResonanceExponents {m : ℕ} {w : Fin m → ℕ}
    (hw : ∀ j : Fin m, 1 ≤ w j) (hinj : Function.Injective w) {i j : Fin m} {e : Fin m → ℕ}
    (he : e ∈ nonDiagResonanceExponents w i) (hej : e j ≠ 0) : w j < w i := by
  obtain ⟨hne, hmem⟩ := (mem_nonDiagResonanceExponents_iff w i e).mp he
  have hdeg : weightedDegree w e = w i := (mem_resonanceExponents_iff hw).mp hmem
  by_contra hge
  push Not at hge
  have h1 : 1 ≤ e j := Nat.one_le_iff_ne_zero.mpr hej
  have hle : e j * w j ≤ w i := by
    rw [← hdeg, weightedDegree_apply]
    exact Finset.single_le_sum (f := fun k ↦ e k * w k) (fun k _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
  have hej1 : e j = 1 := by nlinarith [hw j]
  have hw_eq : w j = w i := by nlinarith
  have hji : j = i := hinj hw_eq
  subst hji
  have herase : ∑ k ∈ Finset.univ.erase j, e k * w k = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ e k * w k) (Finset.mem_univ j)
    rw [weightedDegree_apply] at hdeg
    nlinarith
  have he_eq : e = diagExponent j := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [hej1]
    · have hk0 := Finset.sum_eq_zero_iff.mp herase k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
      have hwk : w k ≠ 0 := Nat.pos_iff_ne_zero.mp (hw k)
      simp [diagExponent, Pi.single_eq_of_ne hkj, (Nat.mul_eq_zero.mp hk0).resolve_right hwk]
  exact hne he_eq

private noncomputable def resonanceInvPoly {R : Type*} [CommRing R] {m : ℕ} (w : Fin m → ℕ)
    (hw : ∀ j : Fin m, 1 ≤ w j) (hinj : Function.Injective w) (a : Fin m → (Fin m → ℕ) → R)
    (hu : ∀ i : Fin m, IsUnit (a i (diagExponent i))) (i : Fin m) : MvPolynomial (Fin m) R :=
  C (↑(hu i).unit⁻¹ : R) *
    (X i - ∑ e ∈ (nonDiagResonanceExponents w i).attach, C (a i e.1) *
      ∏ j ∈ (Finset.univ : Finset (Fin m)).attach,
        if hj : e.1 j.1 = 0 then 1
        else (resonanceInvPoly w hw hinj a hu j.1) ^ (e.1 j.1))
termination_by w i
decreasing_by exact weight_lt_of_mem_nonDiagResonanceExponents hw hinj e.2 hj

private lemma resonanceInvPoly_unfold {R : Type*} [CommRing R] {m : ℕ} (w : Fin m → ℕ)
    (hw : ∀ j : Fin m, 1 ≤ w j) (hinj : Function.Injective w) (a : Fin m → (Fin m → ℕ) → R)
    (hu : ∀ i : Fin m, IsUnit (a i (diagExponent i))) (i : Fin m) :
    resonanceInvPoly w hw hinj a hu i =
      C (↑(hu i).unit⁻¹ : R) *
        (X i - ∑ e ∈ nonDiagResonanceExponents w i, C (a i e) *
          ∏ j : Fin m, (resonanceInvPoly w hw hinj a hu j) ^ (e j)) := by
  conv_lhs => unfold resonanceInvPoly
  congr 1; congr 1
  have h1 : (∑ e ∈ (nonDiagResonanceExponents w i).attach, C (a i e.1) *
        ∏ j ∈ (Finset.univ : Finset (Fin m)).attach,
          if hj : e.1 j.1 = 0 then (1 : MvPolynomial (Fin m) R)
          else (resonanceInvPoly w hw hinj a hu j.1) ^ (e.1 j.1)) =
      ∑ e ∈ (nonDiagResonanceExponents w i).attach, C (a i e.1) *
        ∏ j : Fin m, (resonanceInvPoly w hw hinj a hu j) ^ (e.1 j) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1
    refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans
      (Finset.prod_attach (Finset.univ : Finset (Fin m))
        (fun j ↦ (resonanceInvPoly w hw hinj a hu j) ^ (e.1 j)))
    split_ifs with hj
    · simp [hj]
    · rfl
  exact h1.trans (Finset.sum_attach (nonDiagResonanceExponents w i)
    (fun e ↦ C (a i e) * ∏ j : Fin m, (resonanceInvPoly w hw hinj a hu j) ^ (e j)))

private lemma aeval_resonanceInvPoly_resonancePoly {R : Type*} [CommRing R] {m : ℕ}
    (w : Fin m → ℕ) (hw : ∀ j : Fin m, 1 ≤ w j) (hinj : Function.Injective w)
    (a : Fin m → (Fin m → ℕ) → R) (hu : ∀ i : Fin m, IsUnit (a i (diagExponent i))) (i : Fin m) :
    aeval (resonanceInvPoly w hw hinj a hu) (resonancePoly w a i) = X i := by
  rw [resonancePoly_def, ← Finset.add_sum_erase _ _ (diagExponent_mem_resonanceExponents hw i),
    monomialOfTuple_diagExponent]
  change aeval (resonanceInvPoly w hw hinj a hu)
    (C (a i (diagExponent i)) * X i +
      ∑ e ∈ nonDiagResonanceExponents w i, C (a i e) * monomialOfTuple R e) = X i
  simp only [map_add, map_mul, aeval_C, algebraMap_eq, aeval_X, map_sum, aeval_monomialOfTuple]
  rw [resonanceInvPoly_unfold w hw hinj a hu i, ← mul_assoc, ← map_mul,
    IsUnit.mul_val_inv (hu i), map_one, one_mul, sub_add_cancel]

private lemma aeval_resonancePoly_resonanceInvPoly {R : Type*} [CommRing R] {m : ℕ}
    (w : Fin m → ℕ) (hw : ∀ j : Fin m, 1 ≤ w j) (hinj : Function.Injective w)
    (a : Fin m → (Fin m → ℕ) → R) (hu : ∀ i : Fin m, IsUnit (a i (diagExponent i))) :
    ∀ i : Fin m, aeval (resonancePoly w a) (resonanceInvPoly w hw hinj a hu i) = X i := by
  intro i
  induction hwi : w i using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [resonanceInvPoly_unfold]
    simp only [map_mul, aeval_C, algebraMap_eq, map_sub, aeval_X, map_sum, map_prod, map_pow]
    have hsum : (∑ e ∈ nonDiagResonanceExponents w i, C (a i e) *
          ∏ j : Fin m, aeval (resonancePoly w a) (resonanceInvPoly w hw hinj a hu j) ^ e j) =
        ∑ e ∈ nonDiagResonanceExponents w i, C (a i e) * monomialOfTuple R e := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      congr 1; rw [monomialOfTuple_eq_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hej : e j = 0
      · simp [hej]
      · have hlt : w j < k := hwi ▸ weight_lt_of_mem_nonDiagResonanceExponents hw hinj he hej
        rw [ih (w j) hlt j rfl]
    rw [hsum, resonancePoly_def,
      ← Finset.add_sum_erase _ _ (diagExponent_mem_resonanceExponents hw i),
      monomialOfTuple_diagExponent]
    change C (↑(hu i).unit⁻¹ : R) *
      ((C (a i (diagExponent i)) * X i +
        ∑ e ∈ nonDiagResonanceExponents w i, C (a i e) * monomialOfTuple R e) -
        ∑ e ∈ nonDiagResonanceExponents w i, C (a i e) * monomialOfTuple R e) = X i
    rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, IsUnit.val_inv_mul (hu i), map_one, one_mul]

private lemma isWeightedHomogeneous_resonanceInvPoly {R : Type*} [CommRing R] {m : ℕ}
    (w : Fin m → ℕ) (hw : ∀ j : Fin m, 1 ≤ w j) (hinj : Function.Injective w)
    (a : Fin m → (Fin m → ℕ) → R) (hu : ∀ i : Fin m, IsUnit (a i (diagExponent i))) :
    ∀ i : Fin m, (resonanceInvPoly w hw hinj a hu i).IsWeightedHomogeneous w (w i) := by
  intro i
  induction hwi : w i using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [← mem_weightedHomogeneousSubmodule, resonanceInvPoly_unfold, ← smul_eq_C_mul]
    refine Submodule.smul_mem (weightedHomogeneousSubmodule R w k) _ ?_
    refine sub_mem (hwi ▸ isWeightedHomogeneous_X R w i) ?_
    refine Submodule.sum_mem _ fun e he ↦ ?_
    rw [← smul_eq_C_mul]
    refine Submodule.smul_mem _ _ ?_
    have hdeg : ∑ j : Fin m, e j * w j = k := by
      rw [← weightedDegree_apply, ← hwi]
      exact (mem_resonanceExponents_iff hw).mp ((mem_nonDiagResonanceExponents_iff w i e).mp he).2
    have hprod := isWeightedHomogeneous_prod_finset w Finset.univ
      (fun j ↦ (resonanceInvPoly w hw hinj a hu j) ^ (e j)) (fun j ↦ e j * w j)
      (fun j _ ↦ by
        by_cases hej : e j = 0
        · simpa [hej] using isWeightedHomogeneous_one R w
        · have hlt : w j < k := hwi ▸ weight_lt_of_mem_nonDiagResonanceExponents hw hinj he hej
          simpa [smul_eq_mul] using (ih (w j) hlt j rfl).pow (e j))
    rw [hdeg] at hprod
    exact hprod

/-- When the positive weights $w_j \ge 1$ are pairwise distinct and all diagonal coefficients
$a_{i, \delta_i}$ are units in $R$, `resonanceAlgHom w a` is a graded $R$-algebra equivalence. -/
noncomputable def resonanceAlgEquivOfDistinctWeights {R : Type*} [CommRing R] {m : ℕ}
    {w : Fin m → ℕ} (hw : ∀ j : Fin m, 1 ≤ w j) (hinj : Function.Injective w)
    (a : Fin m → (Fin m → ℕ) → R) (hu : ∀ i : Fin m, IsUnit (a i (diagExponent i))) :
    MvPolynomial (Fin m) R ≃ₐ[R] MvPolynomial (Fin m) R :=
  AlgEquiv.ofAlgHom (resonanceAlgHom w a) (aeval (resonanceInvPoly w hw hinj a hu))
    (algHom_ext fun i ↦ by
      simpa [resonanceAlgHom] using aeval_resonancePoly_resonanceInvPoly w hw hinj a hu i)
    (algHom_ext fun i ↦ by
      simpa [resonanceAlgHom] using aeval_resonanceInvPoly_resonancePoly w hw hinj a hu i)

/-- Forward map of `resonanceAlgEquivOfDistinctWeights` agrees with `resonanceAlgHom`. -/
@[simp, grind =] theorem resonanceAlgEquivOfDistinctWeights_apply {R : Type*} [CommRing R] {m : ℕ}
    {w : Fin m → ℕ} (hw : ∀ j : Fin m, 1 ≤ w j) (hinj : Function.Injective w)
    (a : Fin m → (Fin m → ℕ) → R) (hu : ∀ i : Fin m, IsUnit (a i (diagExponent i)))
    (P : MvPolynomial (Fin m) R) :
    resonanceAlgEquivOfDistinctWeights hw hinj a hu P = resonanceAlgHom w a P := by rfl

/-- Inverse of `resonanceAlgEquivOfDistinctWeights` preserves `IsWeightedHomogeneous w d`. -/
theorem isWeightedHomogeneous_resonanceAlgEquivOfDistinctWeights_symm {R : Type*} [CommRing R]
    {m d : ℕ} {w : Fin m → ℕ} (hw : ∀ j : Fin m, 1 ≤ w j) (hinj : Function.Injective w)
    (a : Fin m → (Fin m → ℕ) → R) (hu : ∀ i : Fin m, IsUnit (a i (diagExponent i)))
    {P : MvPolynomial (Fin m) R} (hP : P.IsWeightedHomogeneous w d) :
    ((resonanceAlgEquivOfDistinctWeights hw hinj a hu).symm P).IsWeightedHomogeneous w d :=
  isWeightedHomogeneous_aeval (isWeightedHomogeneous_resonanceInvPoly w hw hinj a hu) hP

end MonomialsAndResonances

section KeyEquation

/-- Degree-$d$ Jacobian resonance generator $J_{n,i}(y)\partial_i W_2^0(y)$ (`main.tex:443`). -/
noncomputable def jacobianResonanceGen {R : Type*} [CommRing R] {m : ℕ}
    (W₂₀ : MvPolynomial (Fin m) R) (i : Fin m) (e : Fin m → ℕ) : MvPolynomial (Fin m) R :=
  monomialOfTuple R e * pderiv i W₂₀

/-- Definitional unfolding of `jacobianResonanceGen`. -/
theorem jacobianResonanceGen_def {R : Type*} [CommRing R] {m : ℕ}
    (W₂₀ : MvPolynomial (Fin m) R) (i : Fin m) (e : Fin m → ℕ) :
    jacobianResonanceGen W₂₀ i e = monomialOfTuple R e * pderiv i W₂₀ := by rfl

/-- Every `jacobianResonanceGen W₂₀ i e` lies in `MvPolynomial.jacobianIdeal W₂₀`. -/
theorem jacobianResonanceGen_mem_jacobianIdeal {R : Type*} [CommRing R] {m : ℕ}
    (W₂₀ : MvPolynomial (Fin m) R) (i : Fin m) (e : Fin m → ℕ) :
    jacobianResonanceGen W₂₀ i e ∈ jacobianIdeal W₂₀ :=
  Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ _ i)

/-- Weak Key equation (`main.tex:415-421`): under the resonance transformation
$f_a$, $W_1^0(f_a(y))$ agrees with the deformed polynomial $W_2(y)$ modulo the Jacobian ideal of
$W_2^0(y)$. -/
def SatisfiesWeakKeyEquation {R : Type*} [CommRing R] {m : ℕ} (w : Fin m → ℕ)
    (a : Fin m → (Fin m → ℕ) → R) (W₁₀ W₂₀ W₂ : MvPolynomial (Fin m) R) : Prop :=
  resonanceAlgHom w a W₁₀ - W₂ ∈ jacobianIdeal W₂₀

/-- Characterization of `SatisfiesWeakKeyEquation`. -/
@[simp, grind =] theorem satisfiesWeakKeyEquation_iff {R : Type*} [CommRing R] {m : ℕ}
    (w : Fin m → ℕ) (a : Fin m → (Fin m → ℕ) → R) (W₁₀ W₂₀ W₂ : MvPolynomial (Fin m) R) :
    SatisfiesWeakKeyEquation w a W₁₀ W₂₀ W₂ ↔
      resonanceAlgHom w a W₁₀ - W₂ ∈ jacobianIdeal W₂₀ := Iff.rfl

/-- Equivalence of `SatisfiesWeakKeyEquation` with equality in `MvPolynomial.MilnorAlgebra W₂₀`
(the chiral ring of $W_2^0$). -/
theorem satisfiesWeakKeyEquation_iff_mkMilnor_eq {R : Type*} [CommRing R] {m : ℕ}
    (w : Fin m → ℕ) (a : Fin m → (Fin m → ℕ) → R) (W₁₀ W₂₀ W₂ : MvPolynomial (Fin m) R) :
    SatisfiesWeakKeyEquation w a W₁₀ W₂₀ W₂ ↔
      mkMilnor W₂₀ (resonanceAlgHom w a W₁₀) = mkMilnor W₂₀ W₂ :=
  (RingTheory.mkMilnor_eq_iff (f := W₂₀)).symm

end KeyEquation

end Papers.arxiv_2306_06667
