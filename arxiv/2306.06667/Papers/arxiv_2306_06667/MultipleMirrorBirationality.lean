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
public import PaperLib.RingTheory.Invariant.Reynolds
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Papers.arxiv_2306_06667.Defs
public import Papers.arxiv_2306_06667.Orbifold
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
public import TauCeti.RingTheory.Invariant.Basic

import PaperLib.Algebra.AffineMonoid.Normal.GroupAlgebra
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Irreducible
import TauCeti.Algebra.Module.CharacterModule.Range
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.GroupAction.InvariantOpen
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral

/-!
# Birationality of Berglund--Hübsch--Krawitz Multiple Mirrors

Formalization of Section 3 of Belavin and Gepner (`arXiv:2306.06667v1`, `main.tex:333-401`),
together with explicit Section 3 errata counterexamples evaluated on Section 5's Chain--Loop pair:

1. **Rational mirror monomial matrix**: $Q = (M_2^{\mathsf{T}})^{-1} M_1^{\mathsf{T}} =
   (M_1 M_2^{-1})^{\mathsf{T}}$, exponent-matching identities, coordinate product preservation
   $Q^{\mathsf{T}}\mathbf{1} = \mathbf{1}$ ($\prod_j y_j = \prod_j x_j$) for shared rational
   weights, and dual weight scaling $Q k(1) = (d(1)/d(2)) k(2)$, plus disproofs of the paper's
   untransposed formula $M_1 M_2^{-1}$ (`main.tex:381`) and unscaled integer weight claim
   (`main.tex:394`).
2. **Krawitz dual diagonal groups**: `krawitzDiagHom`, invariance of `invertiblePoly`,
   admissible phase groups, `krawitzDualGroup`, `IsAdmissibleOrbifoldGroup`, and Pontryagin
   biduality.
3. **Torus-chart invariant ring isomorphism and birationality**: identification of the
   $\tilde{G}_r$-invariant torus-chart coordinate rings via `AddMonoidAlgebra`, Reynolds averaging
   in characteristic zero, torus-chart density under `Irreducible (invertiblePoly K A)`, and
   unconditional `Scheme.Birational` equivalence of the BHK multiple mirror orbifolds.

## Source correspondence

- `main.tex` (`arXiv:2306.06667v1`, Section 3, lines 333--401, and
  Section 5, lines 459--467).

## Formalization Notes

- `main.tex:381`: the paper states $Q = M(1) M(2)^{-1}$ for $y_i = \prod_j x_j^{Q_{ij}}$, omitting
  the transpose; the exponent identity at `main.tex:383-384` requires
  $Q = (M_1 M_2^{-1})^{\mathsf{T}}$ (`erratum_mirrorMatrix_missing_transpose`).
- `main.tex:394`: for cleared integer dual weights $k(1), k(2)$ with $d(1) \neq d(2)$, scaling
  $x_i \mapsto \lambda^{k_i(1)} x_i$ induces $y_i \mapsto \lambda^{(d(1)/d(2)) k_i(2)} y_i$, not
  $\lambda^{k_i(2)} y_i$ (`erratum_unscaled_dual_weight`, giving $128/101 \neq 1$).
-/

public section

namespace Papers.arxiv_2306_06667

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry MvPolynomial
open scoped Matrix

section MirrorMonomialMatrix

/-- Rational mirror monomial exponent matrix
$Q = (M_2^{\mathsf{T}})^{-1} M_1^{\mathsf{T}} = (M_1 M_2^{-1})^{\mathsf{T}}$ for two invertible
exponent matrices $M_1, M_2$ (`main.tex:380-385`). -/
noncomputable def mirrorMonomialMatrix {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℕ) :
    Matrix (Fin n) (Fin n) ℚ :=
  ((M₂ᵀ).map (Nat.cast : ℕ → ℚ))⁻¹ * ((M₁ᵀ).map (Nat.cast : ℕ → ℚ))

/-- Definitional formula for `mirrorMonomialMatrix`. -/
theorem mirrorMonomialMatrix_def {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℕ) :
    mirrorMonomialMatrix M₁ M₂ =
      ((M₂ᵀ).map (Nat.cast : ℕ → ℚ))⁻¹ * ((M₁ᵀ).map (Nat.cast : ℕ → ℚ)) := by
  rfl

/-- Transpose presentation $Q = (M_1 M_2^{-1})^{\mathsf{T}}$ (`main.tex:381` repaired). -/
theorem mirrorMonomialMatrix_eq_transpose_mul_inv {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℕ) :
    mirrorMonomialMatrix M₁ M₂ =
      ((M₁.map (Nat.cast : ℕ → ℚ)) * (M₂.map (Nat.cast : ℕ → ℚ))⁻¹)ᵀ := by
  have hm₁ : (M₁ᵀ).map (Nat.cast : ℕ → ℚ) = (M₁.map (Nat.cast : ℕ → ℚ))ᵀ := rfl
  have hm₂ : (M₂ᵀ).map (Nat.cast : ℕ → ℚ) = (M₂.map (Nat.cast : ℕ → ℚ))ᵀ := rfl
  rw [mirrorMonomialMatrix_def, hm₁, hm₂, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]

/-- Matrix exponent matching identity $M_2^{\mathsf{T}} Q = M_1^{\mathsf{T}}$ for non-singular
$M_2$. -/
theorem transpose_mul_mirrorMonomialMatrix {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ}
    (hM₂ : M₂.IsNonsingularExponent) :
    ((M₂ᵀ).map (Nat.cast : ℕ → ℚ)) * mirrorMonomialMatrix M₁ M₂ =
      (M₁ᵀ).map (Nat.cast : ℕ → ℚ) := by
  have hM₂T : M₂ᵀ.IsNonsingularExponent := (Matrix.isNonsingularExponent_transpose_iff M₂).mpr hM₂
  have hu : IsUnit ((M₂ᵀ).map (Nat.cast : ℕ → ℚ)).det :=
    ((Matrix.isNonsingularExponent_iff_rat_det_ne_zero M₂ᵀ).mp hM₂T).isUnit
  rw [mirrorMonomialMatrix_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]

/-- Coordinate form of `main.tex:383-384`: $\sum_r M_{ri}(2) Q_{rj} = M_{ji}(1)$. -/
theorem sum_mul_mirrorMonomialMatrix {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ}
    (hM₂ : M₂.IsNonsingularExponent) (i j : Fin n) :
    ∑ r : Fin n, (M₂ r i : ℚ) * mirrorMonomialMatrix M₁ M₂ r j = (M₁ j i : ℚ) := by
  have h := congrFun (congrFun (transpose_mul_mirrorMonomialMatrix (M₁ := M₁) hM₂) i) j
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using h

/-- Column sums of $Q$ equal $1$ when $M_1, M_2$ share the same rational weights
($Q^{\mathsf{T}} \mathbf{1} = \mathbf{1}$, `main.tex:398`). -/
theorem transpose_mirrorMonomialMatrix_mulVec_one {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ}
    (hM₁ : M₁.IsNonsingularExponent) (_hM₂ : M₂.IsNonsingularExponent)
    (hq : M₁.rationalWeight = M₂.rationalWeight) :
    (mirrorMonomialMatrix M₁ M₂)ᵀ *ᵥ (1 : Fin n → ℚ) = 1 := by
  rw [mirrorMonomialMatrix_eq_transpose_mul_inv, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec,
    ← Matrix.rationalWeight_def M₂, ← hq]
  ext i
  simpa [Matrix.mulVec, dotProduct] using hM₁.sum_mul_rationalWeight i

/-- Coordinate form of `main.tex:398`: $\sum_i Q_{ij} = 1$ for every $j$. -/
theorem sum_mirrorMonomialMatrix_eq_one {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ}
    (hM₁ : M₁.IsNonsingularExponent) (hM₂ : M₂.IsNonsingularExponent)
    (hq : M₁.rationalWeight = M₂.rationalWeight) (j : Fin n) :
    ∑ i : Fin n, mirrorMonomialMatrix M₁ M₂ i j = 1 := by
  have h := congrFun (transpose_mirrorMonomialMatrix_mulVec_one hM₁ hM₂ hq) j
  simpa [Matrix.mulVec, dotProduct] using h

/-- Dual rational weight transformation $Q q_{M_1^{\mathsf{T}}} = q_{M_2^{\mathsf{T}}}$
(`main.tex:393-394` in normalized rational weights). -/
theorem mirrorMonomialMatrix_mulVec_dualRationalWeight {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ}
    (hM₁ : M₁.IsNonsingularExponent) (_hM₂ : M₂.IsNonsingularExponent) :
    mirrorMonomialMatrix M₁ M₂ *ᵥ M₁.dualRationalWeight = M₂.dualRationalWeight := by
  have hM₁T : M₁ᵀ.IsNonsingularExponent := (Matrix.isNonsingularExponent_transpose_iff M₁).mpr hM₁
  have hu₁ : IsUnit ((M₁ᵀ).map (Nat.cast : ℕ → ℚ)).det :=
    ((Matrix.isNonsingularExponent_iff_rat_det_ne_zero M₁ᵀ).mp hM₁T).isUnit
  rw [mirrorMonomialMatrix_def, Matrix.dualRationalWeight_def, Matrix.dualRationalWeight_def,
    Matrix.rationalWeight_def, Matrix.rationalWeight_def, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu₁, Matrix.mul_one]

/-- Dual cleared integer weight transformation $Q k(1) = \frac{d(1)}{d(2)} k(2)$
(`main.tex:393-394` repaired). -/
theorem mirrorMonomialMatrix_mulVec_clearedWeight_transpose {n : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ} (hM₁T : M₁ᵀ.HasPositiveRationalWeights)
    (hM₂T : M₂ᵀ.HasPositiveRationalWeights) :
    mirrorMonomialMatrix M₁ M₂ *ᵥ (Nat.cast ∘ (M₁ᵀ).clearedWeight) =
      (((M₁ᵀ).clearedWeightDegree : ℚ) / ((M₂ᵀ).clearedWeightDegree : ℚ)) •
        (Nat.cast ∘ (M₂ᵀ).clearedWeight) := by
  have hp₁ := (Matrix.hasPositiveRationalWeights_iff M₁ᵀ).mp hM₁T
  have hp₂ := (Matrix.hasPositiveRationalWeights_iff M₂ᵀ).mp hM₂T
  have h1 : (Nat.cast ∘ (M₁ᵀ).clearedWeight : Fin n → ℚ) =
      ((M₁ᵀ).clearedWeightDegree : ℚ) • M₁.dualRationalWeight := by
    ext j
    simp [Matrix.dualRationalWeight_def, Matrix.clearedWeight_cast_eq (hp₁.2 j).le]
  have h2 : (Nat.cast ∘ (M₂ᵀ).clearedWeight : Fin n → ℚ) =
      ((M₂ᵀ).clearedWeightDegree : ℚ) • M₂.dualRationalWeight := by
    ext j
    simp [Matrix.dualRationalWeight_def, Matrix.clearedWeight_cast_eq (hp₂.2 j).le]
  have hd₂ : ((M₂ᵀ).clearedWeightDegree : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Matrix.clearedWeightDegree_pos M₂ᵀ).ne'
  rw [h1, h2, Matrix.mulVec_smul,
    mirrorMonomialMatrix_mulVec_dualRationalWeight
      ((Matrix.isNonsingularExponent_transpose_iff M₁).mp hp₁.1)
      ((Matrix.isNonsingularExponent_transpose_iff M₂).mp hp₂.1),
    smul_smul, div_mul_cancel₀ _ hd₂]

private lemma prod_zpow_eq_zpow_sum {G ι : Type*} [CommGroup G] (s : Finset ι)
    (f : ι → ℤ) (a : G) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add]

/-- Cleared Laurent-monomial evaluation of $\tilde{W}_1^0(x) = \tilde{W}_2^0(y)$ and
$\prod_j y_j = \prod_j x_j$ along $y_r = \prod_k z_k^{(\mathrm{adj}(M_2^{\mathsf{T}})
M_1^{\mathsf{T}})_{rk}}$ and $x_j = z_j^{\det(M_2)}$ (`main.tex:377, 383-384, 398`). -/
theorem eval_invertiblePoly_and_prod_clearedMirror {K : Type*} [Field K] {n : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ} (hM₁ : M₁.IsNonsingularExponent)
    (hM₂ : M₂.IsNonsingularExponent) (hq : M₁.rationalWeight = M₂.rationalWeight)
    (z : Fin n → Kˣ) :
    let D : ℤ := ((M₂ᵀ).map (Nat.cast : ℕ → ℤ)).det
    let E : Matrix (Fin n) (Fin n) ℤ :=
      ((M₂ᵀ).map (Nat.cast : ℕ → ℤ)).adjugate * ((M₁ᵀ).map (Nat.cast : ℕ → ℤ))
    let x : Fin n → Kˣ := fun j ↦ z j ^ D
    let y : Fin n → Kˣ := fun r ↦ ∏ k : Fin n, z k ^ E r k
    eval (fun j ↦ (x j : K)) (invertiblePoly K M₁ᵀ) =
        eval (fun r ↦ (y r : K)) (invertiblePoly K M₂ᵀ) ∧
      ∏ j : Fin n, y j = ∏ j : Fin n, x j := by
  intro D E x y
  have hED : (((M₂ᵀ).map (Nat.cast : ℕ → ℤ)) * E) = D • ((M₁ᵀ).map (Nat.cast : ℕ → ℤ)) := by
    simp only [E, D, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · simp only [eval_invertiblePoly]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hL : (∏ j : Fin n, ((x j : Kˣ) : K) ^ M₁ᵀ i j) =
        ((∏ k : Fin n, z k ^ (D * (M₁ᵀ i k : ℤ)) : Kˣ) : K) := by
      rw [Units.coe_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp [x, zpow_mul]
    have hR : (∏ r : Fin n, ((y r : Kˣ) : K) ^ M₂ᵀ i r) =
        ((∏ k : Fin n, z k ^ (∑ r : Fin n, (M₂ᵀ i r : ℤ) * E r k) : Kˣ) : K) := by
      have hy : (∏ r : Fin n, ((y r : Kˣ) : K) ^ M₂ᵀ i r) =
          ((∏ r : Fin n, y r ^ (M₂ᵀ i r : ℤ) : Kˣ) : K) := by
        rw [Units.coe_prod]
        refine Finset.prod_congr rfl fun r _ ↦ by simp
      rw [hy]
      congr 1
      have hswap : (∏ r : Fin n, y r ^ (M₂ᵀ i r : ℤ)) =
          ∏ r : Fin n, ∏ k : Fin n, z k ^ ((M₂ᵀ i r : ℤ) * E r k) := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        simp only [y, ← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [← zpow_mul, mul_comm]
      rw [hswap, Finset.prod_comm]
      refine Finset.prod_congr rfl fun k _ ↦ prod_zpow_eq_zpow_sum _ _ _
    rw [hL, hR]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hij := congrFun (congrFun hED i) k
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at hij
    rw [hij]
  · have hsum : ∀ k : Fin n, ∑ r : Fin n, E r k = D := fun k ↦ by
      have hE_rat : (E.map (Int.cast : ℤ → ℚ)) = D • mirrorMonomialMatrix M₁ M₂ := by
        have hM₂T : M₂ᵀ.IsNonsingularExponent :=
          (Matrix.isNonsingularExponent_transpose_iff M₂).mpr hM₂
        have hu : IsUnit ((M₂ᵀ).map (Nat.cast : ℕ → ℚ)).det :=
          ((Matrix.isNonsingularExponent_iff_rat_det_ne_zero M₂ᵀ).mp hM₂T).isUnit
        have hmul : ((M₂ᵀ).map (Nat.cast : ℕ → ℚ)) * (E.map (Int.cast : ℤ → ℚ)) =
            ((M₂ᵀ).map (Nat.cast : ℕ → ℚ)) * (D • mirrorMonomialMatrix M₁ M₂) := by
          ext i j
          have h1 := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hED i) j)
          have h2 := congrFun (congrFun (transpose_mul_mirrorMonomialMatrix (M₁ := M₁) hM₂) i) j
          simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
            Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h1 ⊢
          simp only [Matrix.mul_apply, Matrix.map_apply] at h2
          rw [h1, ← h2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        have hinv := congrArg (((M₂ᵀ).map (Nat.cast : ℕ → ℚ))⁻¹ * ·) hmul
        simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu] using hinv
      have hcol := congrArg ((D : ℚ) * ·) (sum_mirrorMonomialMatrix_eq_one hM₁ hM₂ hq k)
      rw [Finset.mul_sum, mul_one] at hcol
      have hcast : ((∑ r : Fin n, E r k : ℤ) : ℚ) = (D : ℚ) := by
        push_cast
        refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hcol
        simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hE_rat r) k
      exact_mod_cast hcast
    simp_rw [y]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [prod_zpow_eq_zpow_sum, hsum k]

/-- Chain exponent matrix $M_1$ of Section 5 (`main.tex:462`) for
$W_1^0(x) = x_1^4 x_2 + x_2^4 x_3 + x_3^2 x_4 + x_4^4 x_5 + x_5^{109}$. -/
def chainMatrix1 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![4, 1, 0, 0, 0;
     0, 4, 1, 0, 0;
     0, 0, 2, 1, 0;
     0, 0, 0, 4, 1;
     0, 0, 0, 0, 109]

/-- Loop exponent matrix $M_2$ of Section 5 (`main.tex:466`) for
$W_2^0(x) = x_1^4 x_2 + x_2^4 x_3 + x_3^2 x_4 + x_4^4 x_5 + x_5^{86} x_1$. -/
def loopMatrix1 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![4, 1, 0, 0, 0;
     0, 4, 1, 0, 0;
     0, 0, 2, 1, 0;
     0, 0, 0, 4, 1;
     1, 0, 0, 0, 86]

/-- Definitional formula for `chainMatrix1`. -/
theorem chainMatrix1_def :
    chainMatrix1 =
      !![4, 1, 0, 0, 0;
         0, 4, 1, 0, 0;
         0, 0, 2, 1, 0;
         0, 0, 0, 4, 1;
         0, 0, 0, 0, 109] := by rfl

/-- Definitional formula for `loopMatrix1`. -/
theorem loopMatrix1_def :
    loopMatrix1 =
      !![4, 1, 0, 0, 0;
         0, 4, 1, 0, 0;
         0, 0, 2, 1, 0;
         0, 0, 0, 4, 1;
         1, 0, 0, 0, 86] := by rfl

private lemma chainMatrix1_isNonsingular : chainMatrix1.IsNonsingularExponent := by
  rw [Matrix.isNonsingularExponent_iff_rat_det_ne_zero]
  intro hdet
  obtain ⟨v, hne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  have h3 := congrFun hv 3
  have h4 := congrFun hv 4
  norm_num [chainMatrix1, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at h0 h1 h2 h3 h4
  exact hne (funext fun i ↦ by fin_cases i <;> dsimp <;> linarith)

private lemma loopMatrix1_isNonsingular : loopMatrix1.IsNonsingularExponent := by
  rw [Matrix.isNonsingularExponent_iff_rat_det_ne_zero]
  intro hdet
  obtain ⟨v, hne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  have h3 := congrFun hv 3
  have h4 := congrFun hv 4
  norm_num [loopMatrix1, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at h0 h1 h2 h3 h4
  exact hne (funext fun i ↦ by fin_cases i <;> dsimp <;> linarith)

/-- Rational weights of `chainMatrix1` are $(23, 17, 41, 27, 1) / 109$. -/
theorem chainMatrix1_rationalWeight :
    chainMatrix1.rationalWeight = ![23 / 109, 17 / 109, 41 / 109, 27 / 109, 1 / 109] := by
  refine (chainMatrix1_isNonsingular.eq_rationalWeight_of_sum_mul_eq_one
    (q := ![23 / 109, 17 / 109, 41 / 109, 27 / 109, 1 / 109]) fun i ↦ ?_).symm
  fin_cases i <;> norm_num [chainMatrix1, Fin.sum_univ_five]

/-- Rational weights of `loopMatrix1` coincide with those of `chainMatrix1`. -/
theorem loopMatrix1_rationalWeight :
    loopMatrix1.rationalWeight = ![23 / 109, 17 / 109, 41 / 109, 27 / 109, 1 / 109] := by
  refine (loopMatrix1_isNonsingular.eq_rationalWeight_of_sum_mul_eq_one
    (q := ![23 / 109, 17 / 109, 41 / 109, 27 / 109, 1 / 109]) fun i ↦ ?_).symm
  fin_cases i <;> norm_num [loopMatrix1, Fin.sum_univ_five]

/-- `chainMatrix1` and `loopMatrix1` share the same weighted projective space
$\mathbb{P}_{23, 17, 41, 27, 1}$ and are both strict Calabi--Yau. -/
theorem chainMatrix1_and_loopMatrix1_calabiYau :
    chainMatrix1.IsStrictCalabiYauExponent ∧ loopMatrix1.IsStrictCalabiYauExponent ∧
      chainMatrix1.HasPositiveRationalWeights ∧ loopMatrix1.HasPositiveRationalWeights ∧
      chainMatrix1.rationalWeight = loopMatrix1.rationalWeight := by
  rw [Matrix.isStrictCalabiYauExponent_iff, Matrix.isStrictCalabiYauExponent_iff,
    Matrix.hasPositiveRationalWeights_iff, Matrix.hasPositiveRationalWeights_iff]
  refine ⟨⟨chainMatrix1_isNonsingular, ?_⟩, ⟨loopMatrix1_isNonsingular, ?_⟩,
    ⟨chainMatrix1_isNonsingular, ?_⟩, ⟨loopMatrix1_isNonsingular, ?_⟩,
    chainMatrix1_rationalWeight.trans loopMatrix1_rationalWeight.symm⟩
  · rw [chainMatrix1_rationalWeight, Fin.sum_univ_five]; norm_num
  · rw [loopMatrix1_rationalWeight, Fin.sum_univ_five]; norm_num
  · intro j; rw [chainMatrix1_rationalWeight]; fin_cases j <;> norm_num
  · intro j; rw [loopMatrix1_rationalWeight]; fin_cases j <;> norm_num

private lemma rat_den_of_div {a b : ℕ} (hb : 0 < b) (hcop : a.Coprime b) :
    ((a : ℚ) / (b : ℚ)).den = b := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hmul : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hnd : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
    field_simp [hqden, hb0] at hnd
    linarith
  have hint : q.num * (b : ℤ) = (a : ℤ) * (q.den : ℤ) := by exact_mod_cast hmul
  have hnat : q.num.natAbs * b = a * q.den := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul] using this
  refine Nat.dvd_antisymm ?_ ?_
  · exact q.reduced.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩
  · exact hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩

private lemma lcm_univ_fin5 (f : Fin 5 → ℕ) :
    (Finset.univ : Finset (Fin 5)).lcm f =
      Nat.lcm (f 0) (Nat.lcm (f 1) (Nat.lcm (f 2) (Nat.lcm (f 3) (f 4)))) := by
  rw [show (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} by decide]
  simp [Finset.lcm_insert, Finset.lcm_singleton, lcm_eq_nat_lcm]

/-- Cleared integer dual weights and degree for `chainMatrix1ᵀ`: $k(1) = (32, 24, 52, 19, 1)$,
$d(1) = 128$. -/
theorem chainMatrix1_transpose_clearedWeight :
    chainMatrix1ᵀ.HasPositiveRationalWeights ∧
      (chainMatrix1ᵀ).clearedWeightDegree = 128 ∧
      (chainMatrix1ᵀ).clearedWeight = ![32, 24, 52, 19, 1] := by
  have hns : chainMatrix1ᵀ.IsNonsingularExponent :=
    (Matrix.isNonsingularExponent_transpose_iff _).mpr chainMatrix1_isNonsingular
  have hq : chainMatrix1ᵀ.rationalWeight = ![1 / 4, 3 / 16, 13 / 32, 19 / 128, 1 / 128] := by
    refine (hns.eq_rationalWeight_of_sum_mul_eq_one
      (q := ![1 / 4, 3 / 16, 13 / 32, 19 / 128, 1 / 128]) fun i ↦ ?_).symm
    fin_cases i <;> norm_num [chainMatrix1, Fin.sum_univ_five]
  have hd0 : (chainMatrix1ᵀ.rationalWeight 0).den = 4 := by
    rw [hq]; convert rat_den_of_div (a := 1) (b := 4) (by decide) (by decide); norm_num
  have hd1 : (chainMatrix1ᵀ.rationalWeight 1).den = 16 := by
    rw [hq]; convert rat_den_of_div (a := 3) (b := 16) (by decide) (by decide); norm_num
  have hd2 : (chainMatrix1ᵀ.rationalWeight 2).den = 32 := by
    rw [hq]; convert rat_den_of_div (a := 13) (b := 32) (by decide) (by decide); norm_num
  have hd3 : (chainMatrix1ᵀ.rationalWeight 3).den = 128 := by
    rw [hq]; convert rat_den_of_div (a := 19) (b := 128) (by decide) (by decide); norm_num
  have hd4 : (chainMatrix1ᵀ.rationalWeight 4).den = 128 := by
    rw [hq]; convert rat_den_of_div (a := 1) (b := 128) (by decide) (by decide); norm_num
  have hd : (chainMatrix1ᵀ).clearedWeightDegree = 128 := by
    rw [Matrix.clearedWeightDegree_def, lcm_univ_fin5, hd0, hd1, hd2, hd3, hd4]
    decide
  rw [Matrix.hasPositiveRationalWeights_iff]
  refine ⟨⟨hns, fun j ↦ by rw [hq]; fin_cases j <;> norm_num⟩, hd, ?_⟩
  ext j
  rw [Matrix.clearedWeight_def, hd, hq]
  fin_cases j <;> norm_num

/-- Cleared integer dual weights and degree for `loopMatrix1ᵀ`: $k(2) = (25, 19, 41, 15, 1)$,
$d(2) = 101$. -/
theorem loopMatrix1_transpose_clearedWeight :
    loopMatrix1ᵀ.HasPositiveRationalWeights ∧
      (loopMatrix1ᵀ).clearedWeightDegree = 101 ∧
      (loopMatrix1ᵀ).clearedWeight = ![25, 19, 41, 15, 1] := by
  have hns : loopMatrix1ᵀ.IsNonsingularExponent :=
    (Matrix.isNonsingularExponent_transpose_iff _).mpr loopMatrix1_isNonsingular
  have hq : loopMatrix1ᵀ.rationalWeight = ![25 / 101, 19 / 101, 41 / 101, 15 / 101, 1 / 101] := by
    refine (hns.eq_rationalWeight_of_sum_mul_eq_one
      (q := ![25 / 101, 19 / 101, 41 / 101, 15 / 101, 1 / 101]) fun i ↦ ?_).symm
    fin_cases i <;> norm_num [loopMatrix1, Fin.sum_univ_five]
  have hd0 : (loopMatrix1ᵀ.rationalWeight 0).den = 101 := by
    rw [hq]; convert rat_den_of_div (a := 25) (b := 101) (by decide) (by decide); norm_num
  have hd1 : (loopMatrix1ᵀ.rationalWeight 1).den = 101 := by
    rw [hq]; convert rat_den_of_div (a := 19) (b := 101) (by decide) (by decide); norm_num
  have hd2 : (loopMatrix1ᵀ.rationalWeight 2).den = 101 := by
    rw [hq]; convert rat_den_of_div (a := 41) (b := 101) (by decide) (by decide); norm_num
  have hd3 : (loopMatrix1ᵀ.rationalWeight 3).den = 101 := by
    rw [hq]; convert rat_den_of_div (a := 15) (b := 101) (by decide) (by decide); norm_num
  have hd4 : (loopMatrix1ᵀ.rationalWeight 4).den = 101 := by
    rw [hq]; convert rat_den_of_div (a := 1) (b := 101) (by decide) (by decide); norm_num
  have hd : (loopMatrix1ᵀ).clearedWeightDegree = 101 := by
    rw [Matrix.clearedWeightDegree_def, lcm_univ_fin5, hd0, hd1, hd2, hd3, hd4]
    decide
  rw [Matrix.hasPositiveRationalWeights_iff]
  refine ⟨⟨hns, fun j ↦ by rw [hq]; fin_cases j <;> norm_num⟩, hd, ?_⟩
  ext j
  rw [Matrix.clearedWeight_def, hd, hq]
  fin_cases j <;> norm_num

/-- **Section 3 Erratum 1 (`main.tex:381`)**: the untransposed matrix $Q_{\mathrm{paper}} =
M_1 M_2^{-1}$ fails $M_2^{\mathsf{T}} Q_{\mathrm{paper}} = M_1^{\mathsf{T}}$ on `(chainMatrix1,
loopMatrix1)`. -/
theorem erratum_mirrorMatrix_missing_transpose :
    ((loopMatrix1ᵀ).map (Nat.cast : ℕ → ℚ)) *
        ((chainMatrix1.map (Nat.cast : ℕ → ℚ)) * (loopMatrix1.map (Nat.cast : ℕ → ℚ))⁻¹) ≠
      (chainMatrix1ᵀ).map (Nat.cast : ℕ → ℚ) := by
  intro heq
  have hu : IsUnit (loopMatrix1.map (Nat.cast : ℕ → ℚ)).det :=
    ((Matrix.isNonsingularExponent_iff_rat_det_ne_zero loopMatrix1).mp
      loopMatrix1_isNonsingular).isUnit
  have hmul := congrArg (· * loopMatrix1.map (Nat.cast : ℕ → ℚ)) heq
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one] at hmul
  have h04 := congrFun (congrFun hmul 0) 4
  norm_num [chainMatrix1, loopMatrix1, Matrix.mul_apply, Fin.sum_univ_five] at h04

/-- **Section 3 Erratum 2 (`main.tex:394`)**: on `(chainMatrix1, loopMatrix1)`, transforming
cleared integer dual weights $k(1) = (32, 24, 52, 19, 1)$ ($d(1) = 128$) by $Q$ yields
$128/101 \neq 1 = k(2)_4$ in the fifth coordinate ($d(2) = 101$). -/
theorem erratum_unscaled_dual_weight :
    (mirrorMonomialMatrix chainMatrix1 loopMatrix1 *ᵥ
        (Nat.cast ∘ (chainMatrix1ᵀ).clearedWeight)) 4 = 128 / 101 ∧
      (mirrorMonomialMatrix chainMatrix1 loopMatrix1 *ᵥ
        (Nat.cast ∘ (chainMatrix1ᵀ).clearedWeight)) 4 ≠ ((loopMatrix1ᵀ).clearedWeight 4 : ℚ) := by
  obtain ⟨hpos₁, hd₁, _⟩ := chainMatrix1_transpose_clearedWeight
  obtain ⟨hpos₂, hd₂, hk₂⟩ := loopMatrix1_transpose_clearedWeight
  have hscaled := mirrorMonomialMatrix_mulVec_clearedWeight_transpose hpos₁ hpos₂
  have h4 := congrFun hscaled 4
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hd₁, hd₂, hk₂,
    Matrix.cons_val_four] at h4
  norm_num at h4
  exact ⟨h4, by rw [h4, hk₂]; norm_num⟩

end MirrorMonomialMatrix

section KrawitzDualGroups

/-- Krawitz diagonal homomorphism $G_A \to^* (K^\times)^n$ induced by a circle character
$\varepsilon : \mathbb{Q}/\mathbb{Z} \to K^\times$ and the phase characters
$\chi_{A, j} : G_A \to+ \mathbb{Q}/\mathbb{Z}$. -/
noncomputable def krawitzDiagHom {K : Type*} [CommMonoid K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) :
    Multiplicative (Matrix.expSymmetryGroup A) →* (Fin n → Kˣ) where
  toFun g j := ε (Matrix.expPhaseChar A j g.toAdd)
  map_one' := funext fun j ↦ by simp
  map_mul' g₁ g₂ := funext fun j ↦ by simp [AddChar.map_add_eq_mul]

@[simp, grind =] theorem krawitzDiagHom_apply {K : Type*} [CommMonoid K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) (ε : AddChar (AddCircle (1 : ℚ)) Kˣ)
    (g : Multiplicative (Matrix.expSymmetryGroup A)) (j : Fin n) :
    krawitzDiagHom A ε g j = ε (Matrix.expPhaseChar A j g.toAdd) := by rfl

/-- Bundled coordinate phase character map $G_A \to+ (\mathbb{Q}/\mathbb{Z})^n$. -/
noncomputable def expPhaseVecHom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    Matrix.expSymmetryGroup A →+ (Fin n → AddCircle (1 : ℚ)) where
  toFun g j := Matrix.expPhaseChar A j g
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

@[simp, grind =] theorem expPhaseVecHom_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (g : Matrix.expSymmetryGroup A) (j : Fin n) :
    expPhaseVecHom A g j = Matrix.expPhaseChar A j g := by rfl

/-- For non-singular $A$, the phase character map $G_A \to+ (\mathbb{Q}/\mathbb{Z})^n$ is
injective. -/
theorem expPhaseVecHom_injective {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : A.IsNonsingularExponent) : Function.Injective (expPhaseVecHom A) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  obtain ⟨v, rfl⟩ := Matrix.expSymmetryMk_surjective A g
  have hrat : ∀ j : Fin n, ∃ u : ℤ, (u : ℚ) = Matrix.rationalPhase A v j := fun j ↦ by
    have hj := congrFun hg j
    rw [expPhaseVecHom_apply, Matrix.expPhaseChar_mk, Pi.zero_apply,
      AddCircle.coe_eq_zero_iff] at hj
    obtain ⟨u, hu⟩ := hj
    exact ⟨u, by simpa using hu⟩
  choose u hu using hrat
  rw [Matrix.expSymmetryMk_eq_zero_iff]
  refine ⟨u, funext fun i ↦ ?_⟩
  have hunit := ((Matrix.isNonsingularExponent_iff_rat_det_ne_zero A).mp hA).isUnit
  have hmul : ((A.map (Nat.cast : ℕ → ℚ)) *ᵥ Matrix.rationalPhase A v) i = (v i : ℚ) := by
    rw [Matrix.rationalPhase_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec, Function.comp_apply]
  have hcast : (((A.map (Nat.cast : ℕ → ℤ)).mulVecLin u i : ℤ) : ℚ) = (v i : ℚ) := by
    rw [← hmul]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum,
      Int.cast_mul, Int.cast_natCast]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hu j]
  exact_mod_cast hcast

/-- Every element of $G_A$ preserves `invertiblePoly K A` via `krawitzDiagHom`. -/
theorem diagPolyAlgEquiv_krawitzDiagHom (K : Type*) [CommSemiring K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : A.IsNonsingularExponent)
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ)
    (g : Multiplicative (Matrix.expSymmetryGroup A)) :
    diagPolyAlgEquiv (krawitzDiagHom A ε g) (invertiblePoly K A) = invertiblePoly K A := by
  have hinv : invertiblePoly K A = ∑ i : Fin n, monomialOfTuple K (A i) := by
    rw [invertiblePoly_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [monomialOfTuple_eq_prod]
  rw [hinv, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diagPolyAlgEquiv_monomialOfTuple]
  have hprod : (∏ j : Fin n, ((krawitzDiagHom A ε g j : Kˣ) : K) ^ A i j) = 1 := by
    have hu : (∏ j : Fin n, krawitzDiagHom A ε g j ^ A i j) = 1 := by
      have hsum : (∏ j : Fin n, krawitzDiagHom A ε g j ^ A i j) =
          ε (∑ j : Fin n, A i j • Matrix.expPhaseChar A j g.toAdd) := by
        calc
          (∏ j : Fin n, krawitzDiagHom A ε g j ^ A i j)
              = ∏ j : Fin n, ε.toMonoidHom
                  (Multiplicative.ofAdd (A i j • Matrix.expPhaseChar A j g.toAdd)) := by
                refine Finset.prod_congr rfl fun j _ ↦ ?_
                rw [krawitzDiagHom_apply, ← AddChar.map_nsmul_eq_pow]; rfl
          _ = ε (∑ j : Fin n, A i j • Matrix.expPhaseChar A j g.toAdd) := by
                rw [← map_prod ε.toMonoidHom, AddChar.toMonoidHom_apply]
                congr 1
      rw [hsum, hA.sum_mul_expPhaseChar i g.toAdd, AddChar.map_zero_eq_one]
    have hval := congrArg (Units.val : Kˣ → K) hu
    simpa [Units.coe_prod] using hval
  rw [hprod, map_one, one_mul]

/-- Value of `krawitzDiagHom A ε` on the Gorenstein grading element $j_A = [\mathbf{1}]$. -/
theorem krawitzDiagHom_gorensteinGradingElem {K : Type*} [CommMonoid K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : A.HasPositiveRationalWeights)
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) :
    krawitzDiagHom A ε (Multiplicative.ofAdd (Matrix.gorensteinGradingElem A)) =
      gorensteinDiagElem
        (ε (QuotientAddGroup.mk ((A.clearedWeightDegree : ℚ)⁻¹))) A.clearedWeight := by
  have hp := ((Matrix.hasPositiveRationalWeights_iff A).mp hA).2
  funext j
  rw [krawitzDiagHom_apply, toAdd_ofAdd, Matrix.expPhaseChar_gorensteinGradingElem,
    gorensteinDiagElem_apply, ← AddChar.map_nsmul_eq_pow, ← QuotientAddGroup.mk_nsmul,
    nsmul_eq_mul, ← div_eq_mul_inv]
  have hd : (A.clearedWeightDegree : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Matrix.clearedWeightDegree_pos A).ne'
  rw [Matrix.clearedWeight_cast_eq (hp j).le, mul_div_cancel_left₀ _ hd]

/-- Determinant of `krawitzDiagHom A ε g`. -/
theorem diagDet_krawitzDiagHom {K : Type*} [CommMonoid K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) (ε : AddChar (AddCircle (1 : ℚ)) Kˣ)
    (g : Multiplicative (Matrix.expSymmetryGroup A)) :
    diagDet (krawitzDiagHom A ε g) = ε (∑ j : Fin n, Matrix.expPhaseChar A j g.toAdd) := by
  rw [diagDet_apply]
  have hprod : (∏ i : Fin n, krawitzDiagHom A ε g i) =
      ∏ i : Fin n, ε.toMonoidHom (Multiplicative.ofAdd (Matrix.expPhaseChar A i g.toAdd)) := rfl
  rw [hprod, ← map_prod ε.toMonoidHom, AddChar.toMonoidHom_apply]
  congr 1

/-- Linear pairing bridge between $\sum_j u_j \chi_{A^{\mathsf{T}}, j}(\gamma)$ and
`Matrix.krawitzPairing A [u] γ`. -/
theorem sum_zsmul_expPhaseChar_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (u : Fin n → ℤ)
    (γ : Matrix.expSymmetryGroup Aᵀ) :
    ∑ j : Fin n, u j • Matrix.expPhaseChar Aᵀ j γ =
      Matrix.krawitzPairing A (Matrix.expSymmetryMk A u) γ := by
  obtain ⟨w, rfl⟩ := Matrix.expSymmetryMk_surjective Aᵀ γ
  simp only [Matrix.expPhaseChar_mk, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul,
    ← QuotientAddGroup.mk_sum, Matrix.krawitzPairing_mk]
  congr 1
  simp only [Matrix.rationalPhase_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hm : (Aᵀ).map (Nat.cast : ℕ → ℚ) = (A.map (Nat.cast : ℕ → ℚ))ᵀ := rfl
  rw [hm, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
  ring

/-- Specializing $u = \mathbf{1}$ gives $\sum_j \chi_{A^{\mathsf{T}}, j}(\gamma) =
\langle j_A, \gamma \rangle_A$. -/
theorem sum_expPhaseChar_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (γ : Matrix.expSymmetryGroup Aᵀ) :
    ∑ j : Fin n, Matrix.expPhaseChar Aᵀ j γ =
      Matrix.krawitzPairing A (Matrix.gorensteinGradingElem A) γ := by
  simpa [Matrix.gorensteinGradingElem_def] using sum_zsmul_expPhaseChar_transpose A 1 γ

/-- Admissibility of an additive phase subgroup $G \le (\mathbb{Q}/\mathbb{Z})^n$ for an
exponent matrix $M$: $G \le \mathrm{im}(\chi_M)$, $\mathrm{SL}$-condition $\sum_j \theta_j = 0$,
and $j_M \in G$. -/
def IsAdmissiblePhaseGroup {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (G : AddSubgroup (Fin n → AddCircle (1 : ℚ))) : Prop :=
  (∀ θ ∈ G, θ ∈ (expPhaseVecHom M).range) ∧
    (∀ θ ∈ G, ∑ j : Fin n, θ j = 0) ∧
    (fun j : Fin n ↦ (QuotientAddGroup.mk (M.rationalWeight j) : AddCircle (1 : ℚ))) ∈ G

@[simp, grind =] theorem isAdmissiblePhaseGroup_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (G : AddSubgroup (Fin n → AddCircle (1 : ℚ))) :
    IsAdmissiblePhaseGroup M G ↔
      (∀ θ ∈ G, θ ∈ (expPhaseVecHom M).range) ∧
        (∀ θ ∈ G, ∑ j : Fin n, θ j = 0) ∧
        (fun j : Fin n ↦ (QuotientAddGroup.mk (M.rationalWeight j) : AddCircle (1 : ℚ))) ∈ G :=
  Iff.rfl

/-- Krawitz dual subgroup $\tilde{G} \le G_{M^{\mathsf{T}}}$ orthogonal to $G \le G_M$ under
`Matrix.krawitzPairing`. -/
def krawitzDualGroup {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (G : AddSubgroup (Fin n → AddCircle (1 : ℚ))) :
    AddSubgroup (Matrix.expSymmetryGroup Mᵀ) where
  carrier := { γ | ∀ g : Matrix.expSymmetryGroup M, expPhaseVecHom M g ∈ G →
    Matrix.krawitzPairing M g γ = 0 }
  zero_mem' _ _ := map_zero _
  add_mem' h₁ h₂ g hg := by rw [map_add, h₁ g hg, h₂ g hg, add_zero]
  neg_mem' h g hg := by rw [map_neg, h g hg, neg_zero]

@[simp, grind =] theorem mem_krawitzDualGroup_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (G : AddSubgroup (Fin n → AddCircle (1 : ℚ))) (γ : Matrix.expSymmetryGroup Mᵀ) :
    γ ∈ krawitzDualGroup M G ↔
      ∀ g : Matrix.expSymmetryGroup M, expPhaseVecHom M g ∈ G → Matrix.krawitzPairing M g γ = 0 :=
  Iff.rfl

/-- Finiteness of `Multiplicative (krawitzDualGroup M G)` for non-singular $M$. -/
theorem finite_krawitzDualGroup {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M.IsNonsingularExponent) (G : AddSubgroup (Fin n → AddCircle (1 : ℚ))) :
    Finite (Multiplicative (krawitzDualGroup M G)) := by
  have hfin : Finite (Matrix.expSymmetryGroup Mᵀ) :=
    ((Matrix.isNonsingularExponent_transpose_iff M).mpr hM).finite_expSymmetryGroup
  exact Finite.of_equiv (krawitzDualGroup M G) Multiplicative.ofAdd

/-- Diagonal symmetry homomorphism $\tilde{G} \to^* (K^\times)^n$ on the Krawitz dual group. -/
noncomputable def krawitzDualDiagHom {K : Type*} [CommMonoid K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℕ) (G : AddSubgroup (Fin n → AddCircle (1 : ℚ)))
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) :
    Multiplicative (krawitzDualGroup M G) →* (Fin n → Kˣ) :=
  (krawitzDiagHom Mᵀ ε).comp (AddMonoidHom.toMultiplicative (krawitzDualGroup M G).subtype)

@[simp, grind =] theorem krawitzDualDiagHom_apply {K : Type*} [CommMonoid K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℕ) (G : AddSubgroup (Fin n → AddCircle (1 : ℚ)))
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) (γ : Multiplicative (krawitzDualGroup M G))
    (j : Fin n) :
    krawitzDualDiagHom M G ε γ j = ε (Matrix.expPhaseChar Mᵀ j γ.toAdd.1) := by rfl

/-- Admissibility (`IsAdmissibleOrbifoldGroup`) of `krawitzDualGroup M G` on the dual polynomial
`invertiblePoly K Mᵀ`. -/
theorem isAdmissibleOrbifoldGroup_krawitzDualGroup (K : Type*) [CommSemiring K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℕ} (hMT : Mᵀ.HasPositiveRationalWeights)
    (G : AddSubgroup (Fin n → AddCircle (1 : ℚ))) (hG : IsAdmissiblePhaseGroup M G)
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) :
    IsAdmissibleOrbifoldGroup (invertiblePoly K Mᵀ)
      (ε (QuotientAddGroup.mk (((Mᵀ).clearedWeightDegree : ℚ)⁻¹)))
      (Mᵀ).clearedWeight (krawitzDualDiagHom M G ε) := by
  rw [isAdmissibleOrbifoldGroup_iff]
  refine ⟨fun γ ↦ ?_, ?_⟩
  · rw [isSpecialDiagSymmetry_iff]
    refine ⟨diagPolyAlgEquiv_krawitzDiagHom K hMT.isNonsingularExponent ε _, ?_⟩
    change diagDet (krawitzDiagHom Mᵀ ε (Multiplicative.ofAdd γ.toAdd.1)) = 1
    rw [diagDet_krawitzDiagHom, toAdd_ofAdd, sum_expPhaseChar_transpose]
    have hj : expPhaseVecHom M (Matrix.gorensteinGradingElem M) ∈ G := by
      convert hG.2.2 using 1
      ext j
      simp
    rw [γ.toAdd.2 (Matrix.gorensteinGradingElem M) hj, AddChar.map_zero_eq_one]
  · have hj_mem : Matrix.gorensteinGradingElem Mᵀ ∈ krawitzDualGroup M G := by
      rw [mem_krawitzDualGroup_iff]
      intro g hg
      obtain ⟨v, rfl⟩ := Matrix.expSymmetryMk_surjective M g
      rw [Matrix.gorensteinGradingElem_def, Matrix.krawitzPairing_mk]
      have hsum : (∑ k : Fin n, ((1 : Fin n → ℤ) k : ℚ) * Matrix.rationalPhase M v k) =
          ∑ k : Fin n, Matrix.rationalPhase M v k := by simp
      rw [hsum, QuotientAddGroup.mk_sum]
      simpa [expPhaseVecHom_apply, Matrix.expPhaseChar_mk] using hG.2.1 _ hg
    refine ⟨Multiplicative.ofAdd ⟨Matrix.gorensteinGradingElem Mᵀ, hj_mem⟩, ?_⟩
    exact krawitzDiagHom_gorensteinGradingElem hMT ε

/-- Pontryagin biduality on `krawitzDualGroup`: $g \in G_M$ pairs trivially with all of
$\tilde{G}$ iff its phase vector belongs to $G$. -/
theorem forall_krawitzPairing_eq_zero_iff_mem {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M.IsNonsingularExponent) (G : AddSubgroup (Fin n → AddCircle (1 : ℚ)))
    (g : Matrix.expSymmetryGroup M) :
    (∀ γ ∈ krawitzDualGroup M G, Matrix.krawitzPairing M g γ = 0) ↔
      expPhaseVecHom M g ∈ G := by
  refine ⟨fun h ↦ ?_, fun hg γ hγ ↦ hγ g hg⟩
  let H : AddSubgroup (Matrix.expSymmetryGroup M) := G.comap (expPhaseVecHom M)
  have hgH : g ∈ H := by
    have hrange : g ∈ H.subtype.range := by
      rw [AddMonoidHom.mem_range_iff_forall_characterModule]
      intro ψ hψ
      have hγ_mem : (Matrix.krawitzDualEquiv hM).symm ψ ∈ krawitzDualGroup M G := by
        rw [mem_krawitzDualGroup_iff]
        intro x hx
        exact (Matrix.krawitzPairing_krawitzDualEquiv_symm hM ψ x).trans (hψ ⟨x, hx⟩)
      have hval := h ((Matrix.krawitzDualEquiv hM).symm ψ) hγ_mem
      exact (Matrix.krawitzPairing_krawitzDualEquiv_symm hM ψ g).symm.trans hval
    obtain ⟨⟨y, hy⟩, hy_eq⟩ := hrange
    exact hy_eq ▸ hy
  exact hgH

/-- Minimal Gorenstein subgroup $G_0 = \langle j_w \rangle$ is admissible for any strict
Calabi--Yau matrix $M$. -/
theorem isAdmissiblePhaseGroup_gorensteinSubgroup {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M.IsStrictCalabiYauExponent) :
    IsAdmissiblePhaseGroup M
      (AddSubgroup.zmultiples (fun j : Fin n ↦
        (QuotientAddGroup.mk (M.rationalWeight j) : AddCircle (1 : ℚ)))) := by
  set θ₀ : Fin n → AddCircle (1 : ℚ) := fun j ↦ QuotientAddGroup.mk (M.rationalWeight j)
  have hθ₀ : expPhaseVecHom M (Matrix.gorensteinGradingElem M) = θ₀ := by
    ext j; simp [θ₀]
  have hsum_q := ((Matrix.isStrictCalabiYauExponent_iff M).mp hM).2
  refine ⟨?_, ?_, AddSubgroup.mem_zmultiples θ₀⟩
  · intro θ hθ
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hθ
    exact ⟨k • Matrix.gorensteinGradingElem M, by rw [map_zsmul, hθ₀]⟩
  · intro θ hθ
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hθ
    have hsum0 : ∑ j : Fin n, θ₀ j = 0 := by
      change ∑ j : Fin n, QuotientAddGroup.mk (M.rationalWeight j) = 0
      rw [← QuotientAddGroup.mk_sum, hsum_q, AddCircle.coe_eq_zero_iff]
      exact ⟨1, by simp⟩
    simp [Finset.sum_zsmul, hsum0]

end KrawitzDualGroups

universe u

section TorusChartInvariantIso

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Degree-zero Laurent exponent sublattice $\{u \in \mathbb{Z}^n : \sum_j u_j w_j = 0\}$. -/
def degZeroLattice {n : ℕ} (w : Fin n → ℕ) : AddSubgroup (Fin n → ℤ) where
  carrier := { u : Fin n → ℤ | ∑ j : Fin n, u j * (w j : ℤ) = 0 }
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change ∑ j : Fin n, (u j + v j) * (w j : ℤ) = 0
    simp only [add_mul, Finset.sum_add_distrib]
    change ∑ j : Fin n, u j * (w j : ℤ) = 0 at hu
    change ∑ j : Fin n, v j * (w j : ℤ) = 0 at hv
    rw [hu, hv, zero_add]
  neg_mem' {u} hu := by
    change ∑ j : Fin n, (-u j) * (w j : ℤ) = 0
    simp only [neg_mul, Finset.sum_neg_distrib]
    change ∑ j : Fin n, u j * (w j : ℤ) = 0 at hu
    rw [hu, neg_zero]

@[simp, grind =] theorem mem_degZeroLattice_iff {n : ℕ} (w : Fin n → ℕ) (u : Fin n → ℤ) :
    u ∈ degZeroLattice w ↔ ∑ j : Fin n, u j * (w j : ℤ) = 0 :=
  Iff.rfl

/-- $G$-invariant degree-zero Laurent exponent lattice for $X_{\tilde{W}^0} / \tilde{G}$:
$u \in \mathbb{Z}^n$ of $(M^{\mathsf{T}})$-weight $0$ whose $M$-phase vector lies in $G$. -/
def mirrorInvariantLattice {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (G : AddSubgroup (Fin n → AddCircle (1 : ℚ))) : AddSubgroup (Fin n → ℤ) where
  carrier := { u : Fin n → ℤ |
    u ∈ degZeroLattice (Mᵀ).clearedWeight ∧ expPhaseVecHom M (Matrix.expSymmetryMk M u) ∈ G }
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' {u v} hu hv :=
    ⟨add_mem hu.1 hv.1, by rw [map_add, map_add]; exact add_mem hu.2 hv.2⟩
  neg_mem' {u} hu :=
    ⟨neg_mem hu.1, by rw [map_neg, map_neg]; exact neg_mem hu.2⟩

@[simp, grind =] theorem mem_mirrorInvariantLattice_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (G : AddSubgroup (Fin n → AddCircle (1 : ℚ))) (u : Fin n → ℤ) :
    u ∈ mirrorInvariantLattice M G ↔
      u ∈ degZeroLattice (Mᵀ).clearedWeight ∧ expPhaseVecHom M (Matrix.expSymmetryMk M u) ∈ G :=
  Iff.rfl

private lemma exists_int_mulVec_of_admissible {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ}
    (hM₁ : M₁.IsNonsingularExponent) (hM₂ : M₂.IsNonsingularExponent)
    {G : AddSubgroup (Fin n → AddCircle (1 : ℚ))} (hG₁ : IsAdmissiblePhaseGroup M₁ G)
    {u : Fin n → ℤ} (hu : expPhaseVecHom M₂ (Matrix.expSymmetryMk M₂ u) ∈ G) :
    ∃ v : Fin n → ℤ,
      ((M₁.map (Nat.cast : ℕ → ℚ)) * (M₂.map (Nat.cast : ℕ → ℚ))⁻¹) *ᵥ (Int.cast ∘ u) =
        (Int.cast ∘ v) := by
  obtain ⟨g₁, hg₁⟩ := hG₁.1 _ hu
  obtain ⟨v₀, rfl⟩ := Matrix.expSymmetryMk_surjective M₁ g₁
  have hdiff : ∀ j : Fin n,
      ∃ z : ℤ, (z : ℚ) = Matrix.rationalPhase M₁ v₀ j - Matrix.rationalPhase M₂ u j := by
    intro j
    have hj := congrFun hg₁ j
    rw [expPhaseVecHom_apply, expPhaseVecHom_apply, Matrix.expPhaseChar_mk,
      Matrix.expPhaseChar_mk, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hj
    obtain ⟨z, hz⟩ := hj
    refine ⟨-z, ?_⟩
    have hq : -Matrix.rationalPhase M₁ v₀ j + Matrix.rationalPhase M₂ u j = (z : ℚ) := by
      simpa [zsmul_eq_mul] using hz.symm
    rw [Int.cast_neg, ← hq]
    ring
  choose z hz using hdiff
  refine ⟨v₀ - (M₁.map (Nat.cast : ℕ → ℤ)) *ᵥ z, funext fun i ↦ ?_⟩
  have hu₁ : IsUnit (M₁.map (Nat.cast : ℕ → ℚ)).det :=
    ((Matrix.isNonsingularExponent_iff_rat_det_ne_zero M₁).mp hM₁).isUnit
  have hu₂ : IsUnit (M₂.map (Nat.cast : ℕ → ℚ)).det :=
    ((Matrix.isNonsingularExponent_iff_rat_det_ne_zero M₂).mp hM₂).isUnit
  have hmul : (M₁.map (Nat.cast : ℕ → ℚ)) *ᵥ
      (Matrix.rationalPhase M₁ v₀ - Matrix.rationalPhase M₂ u) =
      (M₁.map (Nat.cast : ℕ → ℚ)) *ᵥ (Int.cast ∘ z) := by
    congr 1; ext j; exact (hz j).symm
  rw [Matrix.mulVec_sub, Matrix.rationalPhase_def, Matrix.rationalPhase_def,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu₁, Matrix.one_mulVec,
    Matrix.mulVec_mulVec] at hmul
  have hval := congrFun hmul i
  simp only [Pi.sub_apply, Function.comp_apply, Int.cast_sub, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hval ⊢
  linarith

private lemma mem_mirrorInvariantLattice_of_mulVec {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ}
    (hM₁ : M₁.IsNonsingularExponent) (_hM₂ : M₂.IsNonsingularExponent)
    (hM₁T : M₁ᵀ.HasPositiveRationalWeights) (hM₂T : M₂ᵀ.HasPositiveRationalWeights)
    {G : AddSubgroup (Fin n → AddCircle (1 : ℚ))} {u v : Fin n → ℤ}
    (hu : u ∈ mirrorInvariantLattice M₂ G)
    (hv : ((M₁.map (Nat.cast : ℕ → ℚ)) * (M₂.map (Nat.cast : ℕ → ℚ))⁻¹) *ᵥ (Int.cast ∘ u) =
      (Int.cast ∘ v)) :
    v ∈ mirrorInvariantLattice M₁ G := by
  rw [mem_mirrorInvariantLattice_iff, mem_degZeroLattice_iff] at hu ⊢
  have hu₁ : IsUnit (M₁.map (Nat.cast : ℕ → ℚ)).det :=
    ((Matrix.isNonsingularExponent_iff_rat_det_ne_zero M₁).mp hM₁).isUnit
  refine ⟨?_, ?_⟩
  · have hq₁ : (∑ j : Fin n, (v j : ℚ) * ((M₁ᵀ).clearedWeight j : ℚ)) = 0 := by
      have hdot : (Nat.cast ∘ (M₁ᵀ).clearedWeight : Fin n → ℚ) ⬝ᵥ (Int.cast ∘ v) =
          ((mirrorMonomialMatrix M₁ M₂) *ᵥ (Nat.cast ∘ (M₁ᵀ).clearedWeight)) ⬝ᵥ
            (Int.cast ∘ u) := by
        rw [← hv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          ← mirrorMonomialMatrix_eq_transpose_mul_inv]
      rw [mirrorMonomialMatrix_mulVec_clearedWeight_transpose hM₁T hM₂T, smul_dotProduct,
        smul_eq_mul] at hdot
      have hu0 : (Nat.cast ∘ (M₂ᵀ).clearedWeight : Fin n → ℚ) ⬝ᵥ (Int.cast ∘ u) = 0 := by
        have hcast : ((∑ j : Fin n, u j * ((M₂ᵀ).clearedWeight j : ℤ) : ℤ) : ℚ) = 0 := by
          rw [hu.1, Int.cast_zero]
        simpa [dotProduct, mul_comm] using hcast
      have hsum : (∑ j : Fin n, (v j : ℚ) * ((M₁ᵀ).clearedWeight j : ℚ)) =
          ((Nat.cast ∘ (M₁ᵀ).clearedWeight : Fin n → ℚ) ⬝ᵥ (Int.cast ∘ v)) := by
        simp [dotProduct, mul_comm]
      rw [hsum, hdot, hu0, mul_zero]
    exact_mod_cast hq₁
  · have hr : Matrix.rationalPhase M₁ v = Matrix.rationalPhase M₂ u := by
      rw [Matrix.rationalPhase_def, Matrix.rationalPhase_def, ← hv, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₁, Matrix.one_mul]
    have hph : expPhaseVecHom M₁ (Matrix.expSymmetryMk M₁ v) =
        expPhaseVecHom M₂ (Matrix.expSymmetryMk M₂ u) := by
      ext j
      simp only [expPhaseVecHom_apply, Matrix.expPhaseChar_mk, hr]
    rw [hph]
    exact hu.2

private noncomputable def mirrorLatticeVec {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ}
    (hM₁ : M₁.IsNonsingularExponent) (hM₂ : M₂.IsNonsingularExponent)
    {G : AddSubgroup (Fin n → AddCircle (1 : ℚ))} (hG₁ : IsAdmissiblePhaseGroup M₁ G)
    {u : Fin n → ℤ} (hu : expPhaseVecHom M₂ (Matrix.expSymmetryMk M₂ u) ∈ G) : Fin n → ℤ :=
  Classical.choose (exists_int_mulVec_of_admissible hM₁ hM₂ hG₁ hu)

private lemma mirrorLatticeVec_spec {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ}
    (hM₁ : M₁.IsNonsingularExponent) (hM₂ : M₂.IsNonsingularExponent)
    {G : AddSubgroup (Fin n → AddCircle (1 : ℚ))} (hG₁ : IsAdmissiblePhaseGroup M₁ G)
    {u : Fin n → ℤ} (hu : expPhaseVecHom M₂ (Matrix.expSymmetryMk M₂ u) ∈ G) :
    ((M₁.map (Nat.cast : ℕ → ℚ)) * (M₂.map (Nat.cast : ℕ → ℚ))⁻¹) *ᵥ (Int.cast ∘ u) =
      (Int.cast ∘ mirrorLatticeVec hM₁ hM₂ hG₁ hu) :=
  Classical.choose_spec (exists_int_mulVec_of_admissible hM₁ hM₂ hG₁ hu)

private noncomputable def mirrorLatticeMap {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ}
    (hM₁ : M₁.IsNonsingularExponent) (hM₂ : M₂.IsNonsingularExponent)
    (hM₁T : M₁ᵀ.HasPositiveRationalWeights) (hM₂T : M₂ᵀ.HasPositiveRationalWeights)
    {G : AddSubgroup (Fin n → AddCircle (1 : ℚ))} (hG₁ : IsAdmissiblePhaseGroup M₁ G) :
    mirrorInvariantLattice M₂ G →+ mirrorInvariantLattice M₁ G where
  toFun u := ⟨mirrorLatticeVec hM₁ hM₂ hG₁ u.2.2,
    mem_mirrorInvariantLattice_of_mulVec hM₁ hM₂ hM₁T hM₂T u.2
      (mirrorLatticeVec_spec hM₁ hM₂ hG₁ u.2.2)⟩
  map_zero' := by
    ext j
    have hspec := mirrorLatticeVec_spec hM₁ hM₂ hG₁ (0 : mirrorInvariantLattice M₂ G).2.2
    have h0 : ((M₁.map (Nat.cast : ℕ → ℚ)) * (M₂.map (Nat.cast : ℕ → ℚ))⁻¹) *ᵥ
        (Int.cast ∘ (0 : mirrorInvariantLattice M₂ G).1) = (0 : Fin n → ℚ) := by
      have hz : (Int.cast ∘ (0 : mirrorInvariantLattice M₂ G).1 : Fin n → ℚ) = 0 := by
        ext k; simp
      rw [hz, Matrix.mulVec_zero]
    exact by simpa using congrFun (hspec.symm.trans h0) j
  map_add' u₁ u₂ := by
    ext j
    have hs := mirrorLatticeVec_spec hM₁ hM₂ hG₁ (u₁ + u₂).2.2
    have h1 := mirrorLatticeVec_spec hM₁ hM₂ hG₁ u₁.2.2
    have h2 := mirrorLatticeVec_spec hM₁ hM₂ hG₁ u₂.2.2
    have hlin : (Int.cast ∘ (u₁ + u₂).1 : Fin n → ℚ) =
        (Int.cast ∘ u₁.1 : Fin n → ℚ) + (Int.cast ∘ u₂.1 : Fin n → ℚ) := by ext k; simp
    have hadd : (Int.cast ∘ mirrorLatticeVec hM₁ hM₂ hG₁ (u₁ + u₂).2.2 : Fin n → ℚ) =
        (Int.cast ∘ (mirrorLatticeVec hM₁ hM₂ hG₁ u₁.2.2 +
          mirrorLatticeVec hM₁ hM₂ hG₁ u₂.2.2)) := by
      calc
        (Int.cast ∘ mirrorLatticeVec hM₁ hM₂ hG₁ (u₁ + u₂).2.2 : Fin n → ℚ)
            = ((M₁.map Nat.cast) * (M₂.map Nat.cast)⁻¹) *ᵥ (Int.cast ∘ (u₁ + u₂).1) := hs.symm
        _ = ((M₁.map Nat.cast) * (M₂.map Nat.cast)⁻¹) *ᵥ (Int.cast ∘ u₁.1) +
              ((M₁.map Nat.cast) * (M₂.map Nat.cast)⁻¹) *ᵥ (Int.cast ∘ u₂.1) := by
              rw [hlin, Matrix.mulVec_add]
        _ = Int.cast ∘ mirrorLatticeVec hM₁ hM₂ hG₁ u₁.2.2 +
              Int.cast ∘ mirrorLatticeVec hM₁ hM₂ hG₁ u₂.2.2 := by rw [h1, h2]
        _ = Int.cast ∘ (mirrorLatticeVec hM₁ hM₂ hG₁ u₁.2.2 +
              mirrorLatticeVec hM₁ hM₂ hG₁ u₂.2.2) := by ext k; simp
    exact Int.cast_injective (congrFun hadd j)

private lemma mirrorLatticeMap_apply_rat {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ}
    (hM₁ : M₁.IsNonsingularExponent) (hM₂ : M₂.IsNonsingularExponent)
    (hM₁T : M₁ᵀ.HasPositiveRationalWeights) (hM₂T : M₂ᵀ.HasPositiveRationalWeights)
    {G : AddSubgroup (Fin n → AddCircle (1 : ℚ))} (hG₁ : IsAdmissiblePhaseGroup M₁ G)
    (u : mirrorInvariantLattice M₂ G) :
    (Int.cast ∘ (mirrorLatticeMap hM₁ hM₂ hM₁T hM₂T hG₁ u).1 : Fin n → ℚ) =
      ((M₁.map (Nat.cast : ℕ → ℚ)) * (M₂.map (Nat.cast : ℕ → ℚ))⁻¹) *ᵥ (Int.cast ∘ u.1) :=
  (mirrorLatticeVec_spec hM₁ hM₂ hG₁ u.2.2).symm

/-- Lattice isomorphism $\Lambda_2^{\tilde{G}_2} \simeq+ \Lambda_1^{\tilde{G}_1}$ given by
$u \mapsto (M_1 M_2^{-1}) u$ (`main.tex:380-400`). -/
noncomputable def mirrorLatticeEquiv {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ}
    (hM₁ : M₁.IsNonsingularExponent) (hM₂ : M₂.IsNonsingularExponent)
    (hM₁T : M₁ᵀ.HasPositiveRationalWeights) (hM₂T : M₂ᵀ.HasPositiveRationalWeights)
    {G : AddSubgroup (Fin n → AddCircle (1 : ℚ))}
    (hG₁ : IsAdmissiblePhaseGroup M₁ G) (hG₂ : IsAdmissiblePhaseGroup M₂ G) :
    mirrorInvariantLattice M₂ G ≃+ mirrorInvariantLattice M₁ G :=
  have hu₁ : IsUnit (M₁.map (Nat.cast : ℕ → ℚ)).det :=
    ((Matrix.isNonsingularExponent_iff_rat_det_ne_zero M₁).mp hM₁).isUnit
  have hu₂ : IsUnit (M₂.map (Nat.cast : ℕ → ℚ)).det :=
    ((Matrix.isNonsingularExponent_iff_rat_det_ne_zero M₂).mp hM₂).isUnit
  { toFun := mirrorLatticeMap hM₁ hM₂ hM₁T hM₂T hG₁
    invFun := mirrorLatticeMap hM₂ hM₁ hM₂T hM₁T hG₂
    left_inv := fun u ↦ by
      ext j
      have hrat : (Int.cast ∘ (mirrorLatticeMap hM₂ hM₁ hM₂T hM₁T hG₂
          (mirrorLatticeMap hM₁ hM₂ hM₁T hM₂T hG₁ u)).1 : Fin n → ℚ) =
          (Int.cast ∘ u.1 : Fin n → ℚ) := by
        rw [mirrorLatticeMap_apply_rat, mirrorLatticeMap_apply_rat, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, ← Matrix.mul_assoc (M₁.map Nat.cast)⁻¹ (M₁.map Nat.cast),
          Matrix.nonsing_inv_mul _ hu₁, Matrix.one_mul, Matrix.mul_nonsing_inv _ hu₂,
          Matrix.one_mulVec]
      exact Int.cast_injective (congrFun hrat j)
    right_inv := fun v ↦ by
      ext j
      have hrat : (Int.cast ∘ (mirrorLatticeMap hM₁ hM₂ hM₁T hM₂T hG₁
          (mirrorLatticeMap hM₂ hM₁ hM₂T hM₁T hG₂ v)).1 : Fin n → ℚ) =
          (Int.cast ∘ v.1 : Fin n → ℚ) := by
        rw [mirrorLatticeMap_apply_rat, mirrorLatticeMap_apply_rat, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, ← Matrix.mul_assoc (M₂.map Nat.cast)⁻¹ (M₂.map Nat.cast),
          Matrix.nonsing_inv_mul _ hu₂, Matrix.one_mul, Matrix.mul_nonsing_inv _ hu₁,
          Matrix.one_mulVec]
      exact Int.cast_injective (congrFun hrat j)
    map_add' := map_add (mirrorLatticeMap hM₁ hM₂ hM₁T hM₂T hG₁) }

/-- Rational matrix formula for `mirrorLatticeEquiv`. -/
theorem mirrorLatticeEquiv_apply_rat {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ}
    (hM₁ : M₁.IsNonsingularExponent) (hM₂ : M₂.IsNonsingularExponent)
    (hM₁T : M₁ᵀ.HasPositiveRationalWeights) (hM₂T : M₂ᵀ.HasPositiveRationalWeights)
    {G : AddSubgroup (Fin n → AddCircle (1 : ℚ))}
    (hG₁ : IsAdmissiblePhaseGroup M₁ G) (hG₂ : IsAdmissiblePhaseGroup M₂ G)
    (u : mirrorInvariantLattice M₂ G) :
    (Int.cast ∘ (mirrorLatticeEquiv hM₁ hM₂ hM₁T hM₂T hG₁ hG₂ u).1 : Fin n → ℚ) =
      ((M₁.map (Nat.cast : ℕ → ℚ)) * (M₂.map (Nat.cast : ℕ → ℚ))⁻¹) *ᵥ (Int.cast ∘ u.1) :=
  mirrorLatticeMap_apply_rat hM₁ hM₂ hM₁T hM₂T hG₁ u

/-- Each shifted dual exponent row `(Mᵀ)_i - 1` lies in `mirrorInvariantLattice M G`. -/
theorem row_sub_one_mem_mirrorInvariantLattice {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M.IsStrictCalabiYauExponent) (hMT : Mᵀ.HasPositiveRationalWeights)
    {G : AddSubgroup (Fin n → AddCircle (1 : ℚ))} (hG : IsAdmissiblePhaseGroup M G) (i : Fin n) :
    (fun j : Fin n ↦ (Mᵀ i j : ℤ) - 1) ∈ mirrorInvariantLattice M G := by
  have hcy := (isCalabiYauWeights_clearedWeight_iff Mᵀ hMT).mpr
    ((Matrix.isStrictCalabiYauExponent_transpose_iff M).mpr hM)
  rw [mem_mirrorInvariantLattice_iff, mem_degZeroLattice_iff]
  refine ⟨?_, ?_⟩
  · have hdeg := hMT.sum_mul_clearedWeight i
    have hsum_w := ((isCalabiYauWeights_iff (Mᵀ).clearedWeight (Mᵀ).clearedWeightDegree).mp hcy).2
    have hcast1 : (∑ j : Fin n, (Mᵀ i j : ℤ) * ((Mᵀ).clearedWeight j : ℤ)) =
        ((Mᵀ).clearedWeightDegree : ℤ) := by exact_mod_cast hdeg
    have hcast2 : (∑ j : Fin n, ((Mᵀ).clearedWeight j : ℤ)) =
        ((Mᵀ).clearedWeightDegree : ℤ) := by exact_mod_cast hsum_w
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hcast1, hcast2, sub_self]
  · have hrow : (fun j : Fin n ↦ (Mᵀ i j : ℤ)) =
        (M.map (Nat.cast : ℕ → ℤ)).mulVecLin (Pi.single i 1) := by
      ext j
      simp [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply, Matrix.transpose_apply]
    have hsub : (fun j : Fin n ↦ (Mᵀ i j : ℤ) - 1) =
        (M.map (Nat.cast : ℕ → ℤ)).mulVecLin (Pi.single i 1) - 1 := by
      rw [← hrow]; rfl
    rw [hsub, map_sub, (Matrix.expSymmetryMk_eq_zero_iff M _).mpr ⟨Pi.single i 1, rfl⟩,
      zero_sub, map_neg, ← Matrix.gorensteinGradingElem_def]
    refine neg_mem ?_
    convert hG.2.2 using 1
    ext j
    simp

/-- `mirrorLatticeEquiv` carries `(M₂ᵀ)_i - 1` directly to `(M₁ᵀ)_i - 1`. -/
theorem mirrorLatticeEquiv_row_sub_one {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ}
    (hM₁ : M₁.IsStrictCalabiYauExponent) (hM₂ : M₂.IsStrictCalabiYauExponent)
    (hM₁T : M₁ᵀ.HasPositiveRationalWeights) (hM₂T : M₂ᵀ.HasPositiveRationalWeights)
    (hq : M₁.rationalWeight = M₂.rationalWeight)
    {G : AddSubgroup (Fin n → AddCircle (1 : ℚ))}
    (hG₁ : IsAdmissiblePhaseGroup M₁ G) (hG₂ : IsAdmissiblePhaseGroup M₂ G) (i : Fin n) :
    (mirrorLatticeEquiv ((Matrix.isStrictCalabiYauExponent_iff M₁).mp hM₁).1
      ((Matrix.isStrictCalabiYauExponent_iff M₂).mp hM₂).1 hM₁T hM₂T hG₁ hG₂
      ⟨fun j ↦ (M₂ᵀ i j : ℤ) - 1, row_sub_one_mem_mirrorInvariantLattice hM₂ hM₂T hG₂ i⟩).1 =
      fun j ↦ (M₁ᵀ i j : ℤ) - 1 := by
  have hns₁ := ((Matrix.isStrictCalabiYauExponent_iff M₁).mp hM₁).1
  have hns₂ := ((Matrix.isStrictCalabiYauExponent_iff M₂).mp hM₂).1
  have hu₂ : IsUnit (M₂.map (Nat.cast : ℕ → ℚ)).det :=
    ((Matrix.isNonsingularExponent_iff_rat_det_ne_zero M₂).mp hns₂).isUnit
  have hrat := mirrorLatticeEquiv_apply_rat hns₁ hns₂ hM₁T hM₂T hG₁ hG₂
    ⟨fun j ↦ (M₂ᵀ i j : ℤ) - 1, row_sub_one_mem_mirrorInvariantLattice hM₂ hM₂T hG₂ i⟩
  have hsplit : (Int.cast ∘ (fun j : Fin n ↦ (M₂ᵀ i j : ℤ) - 1) : Fin n → ℚ) =
      (M₂.map (Nat.cast : ℕ → ℚ)) *ᵥ (Pi.single i 1) - (1 : Fin n → ℚ) := by
    ext j
    simp [Matrix.map_apply, Matrix.transpose_apply]
  have h1 : (M₁.map (Nat.cast : ℕ → ℚ) * (M₂.map (Nat.cast : ℕ → ℚ))⁻¹) *ᵥ (1 : Fin n → ℚ) =
      (1 : Fin n → ℚ) := by
    have hqT := transpose_mirrorMonomialMatrix_mulVec_one hns₁ hns₂ hq
    rwa [mirrorMonomialMatrix_eq_transpose_mul_inv, Matrix.transpose_transpose] at hqT
  have hcol : (M₁.map (Nat.cast : ℕ → ℚ) * (M₂.map (Nat.cast : ℕ → ℚ))⁻¹) *ᵥ
      ((M₂.map (Nat.cast : ℕ → ℚ)) *ᵥ (Pi.single i 1)) =
      (M₁.map (Nat.cast : ℕ → ℚ)) *ᵥ (Pi.single i 1) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₂, Matrix.mul_one]
  rw [hsplit, Matrix.mulVec_sub, hcol, h1] at hrat
  ext j
  have hj := congrFun hrat j
  simp only [Function.comp_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Pi.one_apply, Matrix.transpose_apply] at hj
  exact_mod_cast hj

private noncomputable def laurentEmbedding (K : Type u) [CommSemiring K] {n : ℕ} :
    MvPolynomial (ULift.{u} (Fin n)) K →ₐ[K] AddMonoidAlgebra K (Fin n → ℤ) :=
  aeval fun i : ULift.{u} (Fin n) ↦ AddMonoidAlgebra.single (Pi.single i.down (1 : ℤ)) (1 : K)

private lemma addMonoidAlgebra_single_one_pow {K M : Type*} [CommSemiring K] [AddCommMonoid M]
    (u : M) (k : ℕ) :
    (AddMonoidAlgebra.single u (1 : K)) ^ k = AddMonoidAlgebra.single (k • u) (1 : K) := by
  induction k with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]

private lemma addMonoidAlgebra_prod_single_one {K M ι : Type*} [CommSemiring K] [AddCommMonoid M]
    (s : Finset ι) (f : ι → M) :
    ∏ i ∈ s, AddMonoidAlgebra.single (f i) (1 : K) =
      AddMonoidAlgebra.single (∑ i ∈ s, f i) (1 : K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single,
      one_mul]

private lemma laurentEmbedding_monomialOfTuple (K : Type u) [CommSemiring K] {n : ℕ}
    (e : Fin n → ℕ) :
    laurentEmbedding K (uliftPolyAlgEquiv K n (monomialOfTuple K e)) =
      AddMonoidAlgebra.single (fun j : Fin n ↦ (e j : ℤ)) (1 : K) := by
  rw [monomialOfTuple_eq_prod, map_prod, map_prod]
  have hprod : (∏ j : Fin n, laurentEmbedding K
        (uliftPolyAlgEquiv K n ((X j : MvPolynomial (Fin n) K) ^ e j))) =
      ∏ j : Fin n, AddMonoidAlgebra.single (Pi.single j (e j : ℤ)) (1 : K) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, uliftPolyAlgEquiv_X, map_pow, laurentEmbedding, aeval_X,
      addMonoidAlgebra_single_one_pow]
    congr 1
    ext k
    simp [Pi.single_apply]
  rw [hprod, addMonoidAlgebra_prod_single_one]
  congr 1
  ext k
  simp [Pi.single_apply]

private lemma isUnit_laurentEmbedding_coordProd (K : Type u) [CommSemiring K] {n : ℕ} :
    IsUnit (laurentEmbedding K (uliftPolyAlgEquiv K n (monomialOfTuple K fun _ : Fin n ↦ 1))) := by
  rw [laurentEmbedding_monomialOfTuple]
  refine isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-1) (1 : K), ?_⟩
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  have h0 : (fun j : Fin n ↦ ((1 : ℕ) : ℤ)) + (-1 : Fin n → ℤ) = 0 := by
    ext j; simp
  rw [h0, AddMonoidAlgebra.one_def]

private def degZeroShift {n : ℕ} (u : Fin n → ℤ) : ℕ :=
  Finset.univ.sup fun j : Fin n ↦ (-u j).toNat

private def degZeroPosExp {n : ℕ} (u : Fin n → ℤ) : Fin n → ℕ :=
  fun j ↦ (u j + (degZeroShift u : ℤ)).toNat

private lemma degZeroPosExp_cast {n : ℕ} (u : Fin n → ℤ) (j : Fin n) :
    (degZeroPosExp u j : ℤ) = u j + (degZeroShift u : ℤ) := by
  have hle : (-u j).toNat ≤ degZeroShift u :=
    Finset.le_sup (f := fun k : Fin n ↦ (-u k).toNat) (Finset.mem_univ j)
  dsimp [degZeroPosExp]
  omega

/-- Coordinate product $\prod_i X_i$ belongs to the $\sum_i w_i$-graded piece. -/
lemma coordProd_ulift_mem_grade (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ) :
    uliftPolyAlgEquiv K n (monomialOfTuple K fun _ : Fin n ↦ 1) ∈
      weightedGradingSubmodule K w (∑ i : Fin n, w i) := by
  rw [mem_weightedHomogeneousSubmodule, isWeightedHomogeneous_uliftPolyAlgEquiv_iff]
  have hd : weightedDegree w (fun _ : Fin n ↦ 1) = ∑ i : Fin n, w i := by simp
  rw [← hd]
  exact isWeightedHomogeneous_monomialOfTuple K w (fun _ : Fin n ↦ 1)

/-- Monomial shifted by degree $m \sum_i w_i$ from $u \in \Lambda_w^0$ belongs to the
$m \sum_i w_i$-graded piece. -/
lemma monomialOfTuple_mem_grade_of_cast (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ)
    {u : Fin n → ℤ} (hu : u ∈ degZeroLattice w) (m : ℕ) (e : Fin n → ℕ)
    (he : ∀ j : Fin n, (e j : ℤ) = u j + (m : ℤ)) :
    uliftPolyAlgEquiv K n (monomialOfTuple K e) ∈
      weightedGradingSubmodule K w (m • ∑ i : Fin n, w i) := by
  rw [mem_weightedHomogeneousSubmodule, isWeightedHomogeneous_uliftPolyAlgEquiv_iff]
  have hdeg : ∑ j : Fin n, e j * w j = m • ∑ j : Fin n, w j := by
    have h0 := (mem_degZeroLattice_iff w u).mp hu
    have hz : ((∑ j : Fin n, e j * w j : ℕ) : ℤ) = ((m • ∑ j : Fin n, w j : ℕ) : ℤ) := by
      rw [smul_eq_mul]
      push_cast
      simp_rw [he, add_mul, Finset.sum_add_distrib, h0, zero_add, ← Finset.mul_sum]
    exact_mod_cast hz
  rw [← hdeg]
  exact isWeightedHomogeneous_monomialOfTuple K w e

private lemma away_mk_monomial_eq_of_cast (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ)
    {u : Fin n → ℤ} (m₁ m₂ : ℕ) (e₁ e₂ : Fin n → ℕ)
    (he₁ : ∀ j, (e₁ j : ℤ) = u j + m₁) (he₂ : ∀ j, (e₂ j : ℤ) = u j + m₂)
    (hm₁ : uliftPolyAlgEquiv K n (monomialOfTuple K e₁) ∈
      weightedGradingSubmodule K w (m₁ • ∑ i : Fin n, w i))
    (hm₂ : uliftPolyAlgEquiv K n (monomialOfTuple K e₂) ∈
      weightedGradingSubmodule K w (m₂ • ∑ i : Fin n, w i)) :
    HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w)
        (coordProd_ulift_mem_grade K w) m₁
        (uliftPolyAlgEquiv K n (monomialOfTuple K e₁)) hm₁ =
      HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w)
        (coordProd_ulift_mem_grade K w) m₂
        (uliftPolyAlgEquiv K n (monomialOfTuple K e₂)) hm₂ := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul]
  have hpow : ∀ m : ℕ, (uliftPolyAlgEquiv K n (monomialOfTuple K fun _ : Fin n ↦ 1)) ^ m =
      uliftPolyAlgEquiv K n (monomialOfTuple K fun _ : Fin n ↦ m) := fun m ↦ by
    rw [← map_pow]
    congr 1
    simp only [monomialOfTuple_eq_prod, Finset.prod_pow, ← pow_mul, one_mul]
  change (uliftPolyAlgEquiv K n (monomialOfTuple K fun _ : Fin n ↦ 1)) ^ m₂ *
      uliftPolyAlgEquiv K n (monomialOfTuple K e₁) =
    (uliftPolyAlgEquiv K n (monomialOfTuple K fun _ : Fin n ↦ 1)) ^ m₁ *
      uliftPolyAlgEquiv K n (monomialOfTuple K e₂)
  rw [hpow m₂, hpow m₁, ← map_mul, ← map_mul, ← monomialOfTuple_add, ← monomialOfTuple_add]
  congr 2
  ext j
  simp only [Pi.add_apply]
  have hj1 : ((m₂ + e₁ j : ℕ) : ℤ) = u j + (m₁ : ℤ) + (m₂ : ℤ) := by push_cast; linarith [he₁ j]
  have hj2 : ((m₁ + e₂ j : ℕ) : ℤ) = u j + (m₂ : ℤ) + (m₁ : ℤ) := by push_cast; linarith [he₂ j]
  exact Int.natCast_inj.mp (by linarith [hj1, hj2])

private noncomputable def awayLaurentInv (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ) :
    AddMonoidAlgebra K (degZeroLattice w) →ₐ[K]
      HomogeneousLocalization.Away (weightedGradingSubmodule K w)
        (uliftPolyAlgEquiv K n (monomialOfTuple K fun _ : Fin n ↦ 1)) :=
  AddMonoidAlgebra.lift K _ (degZeroLattice w)
    { toFun u := HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w)
        (coordProd_ulift_mem_grade K w) (degZeroShift u.toAdd.1)
        (uliftPolyAlgEquiv K n (monomialOfTuple K (degZeroPosExp u.toAdd.1)))
        (monomialOfTuple_mem_grade_of_cast K w u.toAdd.2 _ _ (degZeroPosExp_cast u.toAdd.1))
      map_one' := by
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
        have hm0 : degZeroShift (0 : Fin n → ℤ) = 0 := by simp [degZeroShift]
        have he0 : degZeroPosExp (0 : Fin n → ℤ) = 0 := by
          ext j; simp [degZeroPosExp, hm0]
        simp only [toAdd_one, ZeroMemClass.coe_zero, hm0, he0, monomialOfTuple_zero, map_one,
          pow_zero]
        exact Localization.mk_one
      map_mul' u₁ u₂ := by
        let m₁ := degZeroShift u₁.toAdd.1
        let m₂ := degZeroShift u₂.toAdd.1
        let e₁ := degZeroPosExp u₁.toAdd.1
        let e₂ := degZeroPosExp u₂.toAdd.1
        have hm₁ := monomialOfTuple_mem_grade_of_cast K w u₁.toAdd.2 m₁ e₁
          (degZeroPosExp_cast u₁.toAdd.1)
        have hm₂ := monomialOfTuple_mem_grade_of_cast K w u₂.toAdd.2 m₂ e₂
          (degZeroPosExp_cast u₂.toAdd.1)
        have hmul : HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w)
              (coordProd_ulift_mem_grade K w) m₁
              (uliftPolyAlgEquiv K n (monomialOfTuple K e₁)) hm₁ *
            HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w)
              (coordProd_ulift_mem_grade K w) m₂
              (uliftPolyAlgEquiv K n (monomialOfTuple K e₂)) hm₂ =
            HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w)
              (coordProd_ulift_mem_grade K w) (m₁ + m₂)
              (uliftPolyAlgEquiv K n (monomialOfTuple K (e₁ + e₂)))
              (by
                rw [add_smul, monomialOfTuple_add, map_mul]
                exact SetLike.mul_mem_graded hm₁ hm₂) := by
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
            HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
            Localization.mk_mul, monomialOfTuple_add, map_mul]
          congr 2; ext1; simp [pow_add]
        rw [hmul]
        refine away_mk_monomial_eq_of_cast K w (u := (u₁.toAdd + u₂.toAdd).1) _ _ _ _
          (degZeroPosExp_cast _) ?_ _ _
        intro j
        have h1 := degZeroPosExp_cast u₁.toAdd.1 j
        have h2 := degZeroPosExp_cast u₂.toAdd.1 j
        change ((e₁ j + e₂ j : ℕ) : ℤ) = u₁.toAdd.1 j + u₂.toAdd.1 j + ((m₁ + m₂ : ℕ) : ℤ)
        push_cast
        linarith }

private noncomputable def awayLaurentFwd (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ) :
    HomogeneousLocalization.Away (weightedGradingSubmodule K w)
        (uliftPolyAlgEquiv K n (monomialOfTuple K fun _ : Fin n ↦ 1)) →+*
      AddMonoidAlgebra K (Fin n → ℤ) :=
  HomogeneousLocalization.Away.lift (weightedGradingSubmodule K w)
    (laurentEmbedding K).toRingHom (isUnit_laurentEmbedding_coordProd K)

private lemma awayLaurentFwd_awayLaurentInv (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ)
    (x : AddMonoidAlgebra K (degZeroLattice w)) :
    awayLaurentFwd K w (awayLaurentInv K w x) =
      AddMonoidAlgebra.mapDomainRingHom K (degZeroLattice w).subtype x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single u c =>
    have hc : AddMonoidAlgebra.single u c = c • AddMonoidAlgebra.single u (1 : K) := by
      simp [AddMonoidAlgebra.smul_single]
    rw [hc, map_smul, awayLaurentInv, AddMonoidAlgebra.lift_single, one_smul]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    have hsmul : c • HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w)
          (coordProd_ulift_mem_grade K w) (degZeroShift u.1)
          (uliftPolyAlgEquiv K n (monomialOfTuple K (degZeroPosExp u.1)))
          (monomialOfTuple_mem_grade_of_cast K w u.2 _ _ (degZeroPosExp_cast u.1)) =
        algebraMap (weightedGradingSubmodule K w 0) _ (algebraMap K _ c) *
          HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w)
            (coordProd_ulift_mem_grade K w) (degZeroShift u.1)
            (uliftPolyAlgEquiv K n (monomialOfTuple K (degZeroPosExp u.1)))
            (monomialOfTuple_mem_grade_of_cast K w u.2 _ _ (degZeroPosExp_cast u.1)) := by
      rw [Algebra.smul_def, HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]
      rfl
    rw [hsmul, map_mul, awayLaurentFwd, HomogeneousLocalization.Away.lift_algebraMap,
      HomogeneousLocalization.Away.lift_mk (hfd := coordProd_ulift_mem_grade K w)]
    have halg : (laurentEmbedding K).toRingHom
        ((algebraMap K (weightedGradingSubmodule K w 0) c : weightedGradingSubmodule K w 0) :
          MvPolynomial (ULift.{u} (Fin n)) K) = AddMonoidAlgebra.single 0 c := by
      change laurentEmbedding K (C c) = _
      rw [← algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have hnum : (laurentEmbedding K).toRingHom
        (uliftPolyAlgEquiv K n (monomialOfTuple K (degZeroPosExp u.1))) =
        AddMonoidAlgebra.single (fun j ↦ (degZeroPosExp u.1 j : ℤ)) 1 :=
      laurentEmbedding_monomialOfTuple K _
    have hinv : (↑((isUnit_laurentEmbedding_coordProd K (n := n)).unit ^ degZeroShift u.1)⁻¹ :
          AddMonoidAlgebra K (Fin n → ℤ)) =
        AddMonoidAlgebra.single (-((degZeroShift u.1 : ℤ) • 1)) (1 : K) := by
      let hu := isUnit_laurentEmbedding_coordProd K (n := n)
      apply (hu.pow (degZeroShift u.1)).mul_left_cancel
      have h1 : ((hu.unit ^ degZeroShift u.1 : (AddMonoidAlgebra K (Fin n → ℤ))ˣ) :
          AddMonoidAlgebra K (Fin n → ℤ)) =
          AddMonoidAlgebra.single ((degZeroShift u.1 : ℤ) • 1) (1 : K) := by
        rw [Units.val_pow_eq_pow_val, hu.unit_spec, laurentEmbedding_monomialOfTuple,
          addMonoidAlgebra_single_one_pow]
        have he1 : degZeroShift u.1 • (fun j : Fin n ↦ ((1 : ℕ) : ℤ)) =
            (degZeroShift u.1 : ℤ) • (1 : Fin n → ℤ) := by
          ext j; simp
        rw [he1]
      have hlhs : laurentEmbedding K (uliftPolyAlgEquiv K n (monomialOfTuple K fun _ ↦ 1)) ^
          degZeroShift u.1 *
          (↑(hu.unit ^ degZeroShift u.1)⁻¹ : AddMonoidAlgebra K (Fin n → ℤ)) = 1 := by
        calc
          laurentEmbedding K (uliftPolyAlgEquiv K n (monomialOfTuple K fun _ ↦ 1)) ^
              degZeroShift u.1 *
              (↑(hu.unit ^ degZeroShift u.1)⁻¹ : AddMonoidAlgebra K (Fin n → ℤ))
              = (hu.unit : AddMonoidAlgebra K (Fin n → ℤ)) ^ degZeroShift u.1 *
                  (↑(hu.unit ^ degZeroShift u.1)⁻¹ : AddMonoidAlgebra K (Fin n → ℤ)) := by
                  rw [hu.unit_spec]
          _ = ((hu.unit ^ degZeroShift u.1 * (hu.unit ^ degZeroShift u.1)⁻¹ :
                (AddMonoidAlgebra K (Fin n → ℤ))ˣ) : AddMonoidAlgebra K (Fin n → ℤ)) := by
                rw [Units.val_mul, Units.val_pow_eq_pow_val]
          _ = 1 := by rw [mul_inv_cancel, Units.val_one]
      have hrhs : laurentEmbedding K (uliftPolyAlgEquiv K n (monomialOfTuple K fun _ ↦ 1)) ^
          degZeroShift u.1 *
          AddMonoidAlgebra.single (-((degZeroShift u.1 : ℤ) • 1)) (1 : K) = 1 := by
        calc
          laurentEmbedding K (uliftPolyAlgEquiv K n (monomialOfTuple K fun _ ↦ 1)) ^
              degZeroShift u.1 * AddMonoidAlgebra.single (-((degZeroShift u.1 : ℤ) • 1)) (1 : K)
              = (hu.unit : AddMonoidAlgebra K (Fin n → ℤ)) ^ degZeroShift u.1 *
                  AddMonoidAlgebra.single (-((degZeroShift u.1 : ℤ) • 1)) (1 : K) := by
                  rw [hu.unit_spec]
          _ = ((hu.unit ^ degZeroShift u.1 : (AddMonoidAlgebra K (Fin n → ℤ))ˣ) :
                AddMonoidAlgebra K (Fin n → ℤ)) *
                AddMonoidAlgebra.single (-((degZeroShift u.1 : ℤ) • 1)) (1 : K) := by
                rw [Units.val_pow_eq_pow_val]
          _ = 1 := by
                rw [h1, AddMonoidAlgebra.single_mul_single, one_mul, add_neg_cancel,
                  AddMonoidAlgebra.one_def]
      exact hlhs.trans hrhs.symm
    rw [halg, hnum, hinv, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, mul_one, mul_one, zero_add]
    have hexp : (fun j : Fin n ↦ (degZeroPosExp u.1 j : ℤ)) +
        (-((degZeroShift u.1 : ℤ) • 1)) = u.1 := by
      ext j
      simp [degZeroPosExp_cast]
    rw [hexp]
    simp [AddMonoidAlgebra.mapDomainRingHom, AddMonoidAlgebra.mapDomain_single]

private lemma awayLaurentInv_surjective (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ) :
    Function.Surjective (awayLaurentInv K w) := by
  intro z
  let hP := coordProd_ulift_mem_grade K w
  obtain ⟨m, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (weightedGradingSubmodule K w) hP z
  have ha_hom : a.IsWeightedHomogeneous (fun i : ULift.{u} (Fin n) ↦ w i.down)
      (m • ∑ i : Fin n, w i) :=
    (mem_weightedHomogeneousSubmodule K _ _ a).mp ha
  have hmem : ∀ s ∈ a.support,
      (fun j : Fin n ↦ (s (ULift.up j) : ℤ) - m) ∈ degZeroLattice w := fun s hs ↦ by
    rw [mem_degZeroLattice_iff]
    have hwt := ha_hom (mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum,
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, zero_smul])] at hwt
    have hnat : ∑ j : Fin n, s (ULift.up j) * w j = m * ∑ j : Fin n, w j := by
      have h1 : (∑ i : ULift.{u} (Fin n), s i • w i.down) = ∑ j : Fin n, s (ULift.up j) * w j :=
        Fintype.sum_equiv Equiv.ulift _ _ fun i ↦ by simp [smul_eq_mul]
      rw [← h1]
      simpa [smul_eq_mul] using hwt
    have hz : ((∑ j : Fin n, s (ULift.up j) * w j : ℕ) : ℤ) =
        ((m * ∑ j : Fin n, w j : ℕ) : ℤ) := congrArg Nat.cast hnat
    push_cast at hz
    simp_rw [sub_mul, Finset.sum_sub_distrib, hz, ← Finset.mul_sum, sub_self]
  refine ⟨∑ s ∈ a.support.attach,
      AddMonoidAlgebra.single ⟨fun j ↦ (s.1 (ULift.up j) : ℤ) - m, hmem s.1 s.2⟩ (a.coeff s.1),
    ?_⟩
  rw [map_sum]
  have hmono : ∀ s : ULift.{u} (Fin n) →₀ ℕ,
      uliftPolyAlgEquiv K n (monomialOfTuple K fun j ↦ s (ULift.up j)) = monomial s 1 := fun s ↦ by
    rw [monomialOfTuple_eq_prod, map_prod]
    simp_rw [map_pow, uliftPolyAlgEquiv_X]
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
      (fun _ _ ↦ pow_zero _)]
    exact (Fintype.prod_equiv Equiv.ulift _ _ fun _ ↦ rfl).symm
  have ha_sum : a = ∑ s ∈ a.support.attach, a.coeff s.1 •
      uliftPolyAlgEquiv K n (monomialOfTuple K fun j ↦ s.1 (ULift.up j)) := by
    conv_lhs => rw [a.as_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hmono s.1, smul_monomial, smul_eq_mul, mul_one]
  have hmk_sum : HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w) hP m a ha =
      ∑ s ∈ a.support.attach, a.coeff s.1 •
        HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w) hP m
          (uliftPolyAlgEquiv K n (monomialOfTuple K fun j ↦ s.1 (ULift.up j)))
          (monomialOfTuple_mem_grade_of_cast K w (hmem s.1 s.2) m _ fun j ↦ by omega) := by
    let hlin := HomogeneousLocalization.Away.mkLinearMap (𝒜 := weightedGradingSubmodule K w)
      (R := K) hP m
    have ha_sub : (⟨a, ha⟩ : weightedGradingSubmodule K w (m • ∑ i : Fin n, w i)) =
        ∑ s ∈ a.support.attach, a.coeff s.1 •
          ⟨uliftPolyAlgEquiv K n (monomialOfTuple K fun j ↦ s.1 (ULift.up j)),
            monomialOfTuple_mem_grade_of_cast K w (hmem s.1 s.2) m _ fun j ↦ by omega⟩ := by
      ext1; rw [Submodule.coe_sum]; simpa only [Submodule.coe_smul_of_tower] using ha_sum
    have hmap := congrArg hlin ha_sub
    rw [map_sum] at hmap
    simpa only [hlin, map_smul, HomogeneousLocalization.Away.mkLinearMap_apply] using hmap
  rw [hmk_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let u : degZeroLattice w := ⟨fun j ↦ (s.1 (ULift.up j) : ℤ) - m, hmem s.1 s.2⟩
  have hsc : AddMonoidAlgebra.single u (a.coeff s.1) =
      a.coeff s.1 • AddMonoidAlgebra.single u (1 : K) := by
    simp [AddMonoidAlgebra.smul_single]
  change (awayLaurentInv K w) (AddMonoidAlgebra.single u (a.coeff s.1)) = _
  rw [hsc, map_smul, awayLaurentInv, AddMonoidAlgebra.lift_single, one_smul]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  congr 1
  exact away_mk_monomial_eq_of_cast K w _ _ _ _ (degZeroPosExp_cast _)
    (fun j ↦ by dsimp [u]; omega) _ _

/-- Coordinate-ring equivalence between the degree-zero Laurent polynomial algebra
$K[\Lambda_w^0]$ and the principal homogeneous localization
`HomogeneousLocalization.Away (weightedGradingSubmodule K w) (∏ i, X_i)` (`main.tex:375-401`). -/
noncomputable def awayLaurentRingEquiv (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ) :
    AddMonoidAlgebra K (degZeroLattice w) ≃+*
      HomogeneousLocalization.Away (weightedGradingSubmodule K w)
        (uliftPolyAlgEquiv K n (monomialOfTuple K fun _ : Fin n ↦ 1)) :=
  RingEquiv.ofBijective (awayLaurentInv K w).toRingHom
    ⟨fun x y hxy ↦ by
      have h := congrArg (awayLaurentFwd K w) hxy
      change awayLaurentFwd K w (awayLaurentInv K w x) =
        awayLaurentFwd K w (awayLaurentInv K w y) at h
      rw [awayLaurentFwd_awayLaurentInv, awayLaurentFwd_awayLaurentInv] at h
      exact AddMonoidAlgebra.mapDomain_injective Subtype.val_injective h,
    awayLaurentInv_surjective K w⟩

/-- Explicit evaluation of `awayLaurentRingEquiv K w` on a basis Laurent monomial
$c \cdot y^u$ when $u_j = e_j - m$ (`e : Fin n → ℕ`). -/
theorem awayLaurentRingEquiv_single_of_cast (K : Type u) [Field K] {n : ℕ} (w : Fin n → ℕ)
    (u : degZeroLattice w) (c : K) (m : ℕ) (e : Fin n → ℕ)
    (he : ∀ j : Fin n, (e j : ℤ) = u.1 j + m) :
    awayLaurentRingEquiv K w (AddMonoidAlgebra.single u c) =
      c • HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w)
        (coordProd_ulift_mem_grade K w) m
        (uliftPolyAlgEquiv K n (monomialOfTuple K e))
        (monomialOfTuple_mem_grade_of_cast K w u.2 m e he) := by
  have hsc : AddMonoidAlgebra.single u c = c • AddMonoidAlgebra.single u (1 : K) := by
    simp [AddMonoidAlgebra.smul_single]
  change awayLaurentInv K w (AddMonoidAlgebra.single u c) = _
  rw [hsc, map_smul, awayLaurentInv, AddMonoidAlgebra.lift_single, one_smul]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  congr 1
  exact away_mk_monomial_eq_of_cast K w _ _ _ _ (degZeroPosExp_cast u.1) he _ _

end TorusChartInvariantIso

end Papers.arxiv_2306_06667
