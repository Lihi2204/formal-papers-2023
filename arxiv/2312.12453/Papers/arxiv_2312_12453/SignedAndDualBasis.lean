module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Dario Stein, "Overdrawing Urns
   using Categories of Signed Probabilities", arXiv:2312.12453,
   https://arxiv.org/abs/2312.12453, DOI: https://doi.org/10.4204/EPTCS.397.11. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.DualMultinomial.DualBasis
public import PaperLib.Analysis.MvPolynomial.DualMultinomial.HilbertSpace
public import PaperLib.Probability.Distributions.SignedDistribution.Basic
public import PaperLib.Probability.Distributions.SignedDistribution.Simplex
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2312_12453.Multisets

/-!
# Signed Distributions and Dual Multinomial Bases

Formalizes Sections 5 (`SignDstSec`) and 6 (`DualBasisSec`) of Bart Jacobs and Dario Stein,
*Overdrawing Urns using Categories of Signed Probabilities* (`arXiv:2312.12453`, EPTCS 397, 2023,
pp. 172–189).

Section 5 introduces discrete signed probability distributions `S(X)` (canonically represented via
`ProbabilityTheory.SignedDist ℝ X`) and continuous signed densities on `Δ^n` (via
`ProbabilityTheory.IsSignedSimplexDensity (Fin n)`), exhibits the concrete signed distribution
`1/2 |0⟩ - 1/4 |1⟩ + 3/4 |2⟩`, establishes affinity `S(1) ≃ 1`, and contrasts the failure of
strong affinity for `S` against `D`.

Section 6 develops the Hilbert space `HP n K` of degree-`K` homogeneous polynomial functions on
`Δ^n` (`MvPolynomial.SimplexHomogPoly (Fin n) K`), constructs the multinomial basis `(M_φ)` of
dimension `choose(n + K - 1, K)` and its biorthogonal dual basis `(D_φ)`, establishes the matrix
equation `D · FS · C = (2K + n - 1)! · I` and explicit dual expansion coefficients, and proves that
each `D_φ` is a signed density on `Δ^n` and that `∑_φ D_φ = (K + n - 1)! / K!` on `Δ^n`.

## Main declarations

* Section 5 (`SignDstSec`): `Papers.arxiv_2312_12453.Sgn`,
  `Papers.arxiv_2312_12453.IsSignedDensity`, `Papers.arxiv_2312_12453.signedDistExample`,
  `Papers.arxiv_2312_12453.signedDistFinOneEquiv`,
  `Papers.arxiv_2312_12453.signedDist_not_stronglyAffine`,
  `Papers.arxiv_2312_12453.dst_stronglyAffine`.
* Section 6 (`DualBasisSec`): `Papers.arxiv_2312_12453.HP`,
  `Papers.arxiv_2312_12453.monomialVec`, `Papers.arxiv_2312_12453.multinomialVec`,
  `Papers.arxiv_2312_12453.multinomialBasis`, `Papers.arxiv_2312_12453.finrank_HP`,
  `Papers.arxiv_2312_12453.dualMultinomialVec`, `Papers.arxiv_2312_12453.dualMultinomialPoly`,
  `Papers.arxiv_2312_12453.inner_multinomialVec_dualMultinomialVec`,
  `Papers.arxiv_2312_12453.eq_dualMultinomialVec_of_inner_eq`,
  `Papers.arxiv_2312_12453.dualMultinomialBasis`, `Papers.arxiv_2312_12453.factSumMat`,
  `Papers.arxiv_2312_12453.diagCoeffMat`, `Papers.arxiv_2312_12453.dualCoeffMat`,
  `Papers.arxiv_2312_12453.diagCoeffMat_mul_factSumMat_mul_dualCoeffMat`,
  `Papers.arxiv_2312_12453.dualMultinomialVec_eq_sum_monomialVec`,
  `Papers.arxiv_2312_12453.dualMultinomialVec_eq_sum_multinomialVec`,
  `Papers.arxiv_2312_12453.simplexIntegral_dualMultinomialPoly`,
  `Papers.arxiv_2312_12453.isSignedDensity_dualMultinomialPoly`,
  `Papers.arxiv_2312_12453.sum_dualMultinomialPoly`,
  `Papers.arxiv_2312_12453.sum_dualMultinomialPoly_eval`.

## Source correspondence

From `act_main.tex` (`arXiv:2312.12453`):
* Section 5, Definition: `Sgn`,
  `IsSignedDensity`, `signedDistExample`, `signedDistFinOneEquiv`,
  `signedDist_not_stronglyAffine`, `dst_stronglyAffine`.
* Section 6, Definition: `HP`, `monomialVec`, `multinomialVec`, `eval_monomialVec`,
  `eval_multinomialVec`, `inner_HP_eq_simplexIntegral`, `linearIndependent_multinomialVec`,
  `span_multinomialVec`, `multinomialBasis`, `finrank_HP`.
* Definition: `dualMultinomialVec`,
  `dualMultinomialPoly`, `inner_multinomialVec_dualMultinomialVec`,
  `eq_dualMultinomialVec_of_inner_eq`, `dualMultinomialBasis`.
* Equations: `factSumMat`, `factSumMat_posDef`,
  `isUnit_factSumMat_det`, `diagCoeffMat`, `dualCoeffMat`, `inner_multinomialVec_eq`,
  `deltaSolution_eq`, `diagCoeffMat_mul_factSumMat_mul_dualCoeffMat`,
  `dualMultinomialVec_eq_sum_monomialVec`, `dualMultinomialVec_eq_sum_multinomialVec`.
* Proposition: `simplexIntegral_dualMultinomialPoly`,
  `isSignedDensity_dualMultinomialPoly`.
* Proposition: `constOneVec`, `inner_multinomialVec_constOneVec`,
  `sum_dualMultinomialVec`, `sum_dualMultinomialPoly`, `sum_dualMultinomialPoly_eval`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity Finset MeasureTheory MvPolynomial ProbabilityTheory
open scoped BigOperators Nat RealInnerProductSpace InnerProductSpace Matrix

namespace Papers.arxiv_2312_12453

/-! ### Section 5: Signed distributions (`SignDstSec`) -/

section SignedDistributions

/-- Discrete signed probability distributions `S(X)` (`DiscSignedDstDef` item 1), canonically
represented by `ProbabilityTheory.SignedDist ℝ X`. -/
abbrev Sgn (X : Type*) : Type _ :=
  SignedDist ℝ X

/-- Continuous signed probability densities on `Δ^n` (`DiscSignedDstDef` item 2): functions
integrable against `simplexRefMeasure (Fin n)` with total simplex integral `1`. -/
def IsSignedDensity (n : ℕ) [NeZero n] (f : (Fin n → ℝ) → ℝ) : Prop :=
  IsSignedSimplexDensity (Fin n) f

@[simp]
theorem isSignedDensity_iff (n : ℕ) [NeZero n] (f : (Fin n → ℝ) → ℝ) :
    IsSignedDensity n f ↔
      Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦ f p) (simplexRefMeasure (Fin n)) ∧
        simplexIntegral (Fin n) f = 1 :=
  isSignedSimplexDensity_iff (Fin n) f

/-- Concrete signed discrete probability distribution `1/2 |0⟩ - 1/4 |1⟩ + 3/4 |2⟩ ∈ S(Fin 3)`
from Section 5 (`SignDstSec`). -/
def signedDistExample : SignedDist ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 2, -1 / 4, 3 / 4]
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num

@[simp]
theorem signedDistExample_zero : signedDistExample 0 = 1 / 2 := by
  change (Finsupp.equivFunOnFinite.symm (![1 / 2, -1 / 4, 3 / 4] : Fin 3 → ℝ)) 0 = 1 / 2
  simp

@[simp]
theorem signedDistExample_one : signedDistExample 1 = -1 / 4 := by
  change (Finsupp.equivFunOnFinite.symm (![1 / 2, -1 / 4, 3 / 4] : Fin 3 → ℝ)) 1 = -1 / 4
  simp

@[simp]
theorem signedDistExample_two : signedDistExample 2 = 3 / 4 := by
  change (Finsupp.equivFunOnFinite.symm (![1 / 2, -1 / 4, 3 / 4] : Fin 3 → ℝ)) 2 = 3 / 4
  simp

theorem signedDistExample_one_neg : signedDistExample 1 < 0 := by
  rw [signedDistExample_one]
  norm_num

/-- Affinity of the discrete signed distribution monad: `S(1) ≃ 1` (`SignDstSec`). -/
def signedDistFinOneEquiv : SignedDist ℝ (Fin 1) ≃ Fin 1 where
  toFun _ := 0
  invFun _ := SignedDist.single 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

@[simp]
theorem signedDistFinOneEquiv_symm_zero :
    signedDistFinOneEquiv.symm 0 = SignedDist.single 0 :=
  Subsingleton.elim _ _

/-- Failure of strong affinity for `S` (`SignDstSec`): there exists a signed distribution on
`Bool × Bool` with deterministic first marginal `1|true⟩` that is not supported on
`{true} × Bool`. -/
theorem signedDist_not_stronglyAffine :
    ∃ σ : SignedDist ℝ (Bool × Bool),
      σ.map Prod.fst = SignedDist.single true ∧
      σ ≠ (σ.map Prod.snd).map (fun y ↦ (true, y)) := by
  obtain ⟨σ, hfst, _, hne⟩ := SignedDist.not_stronglyAffine ℝ
  exact ⟨σ, hfst, hne⟩

/-- Contrast with `signedDist_not_stronglyAffine`: ordinary discrete probability distributions
`D(X × Y)` satisfy strong affinity (`SignDstSec`). -/
theorem dst_stronglyAffine {X Y : Type*} (ω : StdSimplex ℝ (X × Y)) {x₀ : X}
    (h : ω.map Prod.fst = StdSimplex.single x₀) :
    ω = (ω.map Prod.snd).map fun y ↦ (x₀, y) :=
  StdSimplex.eq_map_pair_of_map_fst_eq_single ω h

end SignedDistributions

/-! ### Section 6: Polynomial Hilbert space `HP n K` and multinomial basis (`PolFunSpaceDef`) -/

section PolynomialHilbertSpace

/-- The real Hilbert space `HP n K` of degree-`K` homogeneous polynomial functions on `Δ^n`
(`PolFunSpaceDef`), canonically realized as `MvPolynomial.SimplexHomogPoly (Fin n) K`. -/
abbrev HP (n K : ℕ) : Type :=
  SimplexHomogPoly (Fin n) K

/-- The monomial basis vector `x^φ ∈ HP n K` for `φ ∈ M[K](Fin n)`. -/
def monomialVec {n K : ℕ} (m : MltK (Fin n) K) : HP n K :=
  SimplexHomogPoly.ofMonomial (Fin n) (fun i ↦ m.1 i)
    (by rw [← mltSize_eq_sum_fintype, m.2])

/-- The multinomial basis vector `(φ) · x^φ ∈ HP n K` for `φ ∈ M[K](Fin n)`. -/
def multinomialVec {n K : ℕ} (m : MltK (Fin n) K) : HP n K :=
  SimplexHomogPoly.ofMultinomial (Fin n) (fun i ↦ m.1 i)
    (by rw [← mltSize_eq_sum_fintype, m.2])

@[simp]
theorem monomialVec_poly {n K : ℕ} (m : MltK (Fin n) K) :
    (monomialVec m).1.1 = monomialPoly (Fin n) (fun i ↦ m.1 i) :=
  SimplexHomogPoly.toSubmodule_ofMonomial (fun i ↦ m.1 i) _

@[simp]
theorem multinomialVec_poly {n K : ℕ} (m : MltK (Fin n) K) :
    (multinomialVec m).1.1 = multinomialPoly (Fin n) (fun i ↦ m.1 i) :=
  SimplexHomogPoly.toSubmodule_ofMultinomial (fun i ↦ m.1 i) _

private lemma ofMonomial_mltKEquiv {n K : ℕ} (m : MltK (Fin n) K) :
    SimplexHomogPoly.ofMonomial (Fin n) (mltKEquivPiAntidiag (Fin n) K m).toFun
      (mltKEquivPiAntidiag (Fin n) K m).sum_eq = monomialVec m := by
  ext1
  apply Subtype.ext
  rw [SimplexHomogPoly.toSubmodule_ofMonomial, monomialVec_poly]
  congr 1
  funext i
  exact mltKEquivPiAntidiag_apply K m i

private lemma ofMultinomial_mltKEquiv {n K : ℕ} (m : MltK (Fin n) K) :
    SimplexHomogPoly.ofMultinomial (Fin n) (mltKEquivPiAntidiag (Fin n) K m).toFun
      (mltKEquivPiAntidiag (Fin n) K m).sum_eq = multinomialVec m := by
  ext1
  apply Subtype.ext
  rw [SimplexHomogPoly.toSubmodule_ofMultinomial, multinomialVec_poly]
  congr 1
  funext i
  exact mltKEquivPiAntidiag_apply K m i

theorem multinomialVec_eq_smul_monomialVec {n K : ℕ} (m : MltK (Fin n) K) :
    multinomialVec m = (mltCoeff m.1 : ℝ) • monomialVec m := by
  ext1
  apply Subtype.ext
  simp [multinomialVec_poly, monomialVec_poly, multinomialPoly_def,
    mltCoeff_cast_eq_multinomialCoeff, smul_eq_C_mul]

theorem eval_monomialVec {n K : ℕ} (m : MltK (Fin n) K) (r : Fin n → ℝ) :
    MvPolynomial.eval r (monomialVec m).1.1 = ∏ i : Fin n, r i ^ m.1 i := by
  rw [monomialVec_poly, eval_monomialPoly]

theorem eval_multinomialVec {n K : ℕ} (m : MltK (Fin n) K) (r : Fin n → ℝ) :
    MvPolynomial.eval r (multinomialVec m).1.1 = (mltCoeff m.1 : ℝ) * ∏ i : Fin n, r i ^ m.1 i := by
  rw [multinomialVec_poly, eval_multinomialPoly, ← mltCoeff_cast_eq_multinomialCoeff]

theorem sum_multinomialVec_poly (n K : ℕ) :
    ∑ m : MltK (Fin n) K, (multinomialVec m).1.1 = (∑ i : Fin n, MvPolynomial.X i) ^ K := by
  rw [← sum_multinomialPoly_eq_sum_X_pow (ι := Fin n) K]
  refine Finset.sum_bij (fun (m : MltK (Fin n) K) _ ↦ fun i ↦ m.1 i) ?_ ?_ ?_ ?_
  · intro m _
    exact Finset.mem_piAntidiag.mpr
      ⟨by rw [← mltSize_eq_sum_fintype, m.2], fun _ _ ↦ Finset.mem_univ _⟩
  · intro m₁ _ m₂ _ h
    apply Subtype.ext
    ext i
    exact congrFun h i
  · intro k hk
    refine ⟨(mltKEquivPiAntidiag (Fin n) K).symm ⟨k, (Finset.mem_piAntidiag.mp hk).1⟩,
      Finset.mem_univ _, ?_⟩
    ext i
    simp
  · intro m _
    exact multinomialVec_poly m

theorem sum_multinomialVec_eval_eq_one (n K : ℕ) {r : Fin n → ℝ} (hr : ∑ i, r i = 1) :
    ∑ m : MltK (Fin n) K, MvPolynomial.eval r (multinomialVec m).1.1 = 1 := by
  rw [← eval_sum, sum_multinomialVec_poly, map_pow, eval_sum]
  simp only [eval_X]
  rw [hr, one_pow]

/-- Inner product formula (`InnerProdEqn`): `⟪f, g⟫ = ∫_{Δ^n} f(r) g(r) dr`. -/
theorem inner_HP_eq_simplexIntegral {n K : ℕ} [NeZero n] (f g : HP n K) :
    ⟪f, g⟫_ℝ =
      simplexIntegral (Fin n) (fun r ↦ MvPolynomial.eval r f.1.1 * MvPolynomial.eval r g.1.1) :=
  SimplexHomogPoly.inner_def f g

/-- The multinomial vectors `(M_φ)_{φ ∈ M[K](Fin n)}` are linearly independent in `HP n K`
(`PolFunSpaceDef`). -/
theorem linearIndependent_multinomialVec (n : ℕ) [NeZero n] (K : ℕ) :
    LinearIndependent ℝ (multinomialVec (n := n) (K := K)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha u
  have h0 :
      ⟪∑ m : MltK (Fin n) K, a m • multinomialVec m,
        SimplexHomogPoly.ofDualMultinomial (Fin n) K
          (mltKEquivPiAntidiag (Fin n) K u)⟫_ℝ = 0 := by
    rw [ha, inner_zero_left]
  rw [sum_inner] at h0
  simp_rw [real_inner_smul_left] at h0
  have hterm : ∀ m : MltK (Fin n) K,
      a m * ⟪multinomialVec m,
        SimplexHomogPoly.ofDualMultinomial (Fin n) K
          (mltKEquivPiAntidiag (Fin n) K u)⟫_ℝ =
        if m = u then a u else 0 := fun m ↦ by
    rw [← ofMultinomial_mltKEquiv m, inner_ofMultinomial_ofDualMultinomial (Fin n) K]
    by_cases hmu : m = u
    · subst hmu
      simp
    · have hne : mltKEquivPiAntidiag (Fin n) K m ≠ mltKEquivPiAntidiag (Fin n) K u :=
        fun heq ↦ hmu ((mltKEquivPiAntidiag (Fin n) K).injective heq)
      simp [hmu, hne]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_ite_eq' Finset.univ u] at h0
  simpa using h0

/-- The multinomial vectors `(M_φ)_{φ ∈ M[K](Fin n)}` span `HP n K` (`PolFunSpaceDef`). -/
theorem span_multinomialVec (n K : ℕ) :
    Submodule.span ℝ (Set.range (multinomialVec (n := n) (K := K))) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hmon : f = ∑ m : MltK (Fin n) K,
      f.1.1.coeff (expFinsupp (fun i ↦ m.1 i)) • monomialVec m := by
    ext1
    apply Subtype.ext
    rw [SimplexHomogPoly.toSubmodule_finsetSum]
    conv_lhs => rw [sum_piAntidiag_monomialPoly_eq f.1]
    symm
    refine Finset.sum_bij (fun (m : MltK (Fin n) K) _ ↦ fun i ↦ m.1 i) ?_ ?_ ?_ ?_
    · intro m _
      exact Finset.mem_piAntidiag.mpr
        ⟨by rw [← mltSize_eq_sum_fintype, m.2], fun _ _ ↦ Finset.mem_univ _⟩
    · intro m₁ _ m₂ _ h
      apply Subtype.ext
      ext i
      exact congrFun h i
    · intro k hk
      refine ⟨(mltKEquivPiAntidiag (Fin n) K).symm ⟨k, (Finset.mem_piAntidiag.mp hk).1⟩,
        Finset.mem_univ _, ?_⟩
      ext i
      simp
    · intro m _
      simp [SimplexHomogPoly.toSubmodule_smul, SetLike.val_smul, monomialVec_poly, smul_eq_C_mul]
  rw [hmon]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  have hmul : monomialVec m = (mltCoeff m.1 : ℝ)⁻¹ • multinomialVec m := by
    rw [multinomialVec_eq_smul_monomialVec, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (mltCoeff_pos m.1).ne'), one_smul]
  rw [hmul, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-- The multinomial basis `(M_φ)_{φ ∈ M[K](Fin n)}` of `HP n K` (`PolFunSpaceDef`). -/
def multinomialBasis (n K : ℕ) [NeZero n] : Module.Basis (MltK (Fin n) K) ℝ (HP n K) :=
  Module.Basis.mk (linearIndependent_multinomialVec n K) (span_multinomialVec n K).ge

@[simp]
theorem multinomialBasis_apply (n K : ℕ) [NeZero n] (m : MltK (Fin n) K) :
    multinomialBasis n K m = multinomialVec m := by
  simp [multinomialBasis]

/-- Dimension formula `dim(HP n K) = choose(n + K - 1, K)` (`PolFunSpaceDef`). -/
theorem finrank_HP (n K : ℕ) [NeZero n] :
    Module.finrank ℝ (HP n K) = (n + K - 1).choose K := by
  rw [Module.finrank_eq_card_basis (multinomialBasis n K), card_mltK (Fin n) K, Fintype.card_fin]

end PolynomialHilbertSpace

/-! ### Dual multinomial basis (`MHPDualDef`, `MHPDualInprodEqn`) -/

section DualMultinomialBasis

/-- The dual multinomial vector `D_φ ∈ HP n K` (`MHPDualDef`). -/
def dualMultinomialVec {n K : ℕ} (m : MltK (Fin n) K) : HP n K :=
  SimplexHomogPoly.ofDualMultinomial (Fin n) K (mltKEquivPiAntidiag (Fin n) K m)

/-- The underlying homogeneous polynomial of the dual multinomial `D_φ` (`MHPDualDef`). -/
def dualMultinomialPoly {n K : ℕ} (m : MltK (Fin n) K) : MvPolynomial (Fin n) ℝ :=
  (dualMultinomialVec m).1.1

theorem dualMultinomialPoly_def {n K : ℕ} (m : MltK (Fin n) K) :
    dualMultinomialPoly m = (dualMultinomialVec m).1.1 := (rfl)

theorem dualMultinomialPoly_eq {n K : ℕ} (m : MltK (Fin n) K) :
    dualMultinomialPoly m =
      MvPolynomial.dualMultinomialPoly (Fin n) K (mltKEquivPiAntidiag (Fin n) K m) :=
  SimplexHomogPoly.toSubmodule_ofDualMultinomial (Fin n) K (mltKEquivPiAntidiag (Fin n) K m)

/-- Biorthogonality (`MHPDualInprodEqn`): `⟪M_φ, D_ψ⟫ = δ_{φ, ψ}`. -/
theorem inner_multinomialVec_dualMultinomialVec {n K : ℕ} [NeZero n]
    (u v : MltK (Fin n) K) :
    ⟪multinomialVec u, dualMultinomialVec v⟫_ℝ = if u = v then 1 else 0 := by
  rw [← ofMultinomial_mltKEquiv u, dualMultinomialVec,
    inner_ofMultinomial_ofDualMultinomial (Fin n) K]
  by_cases huv : u = v
  · subst huv
    simp
  · have hne : mltKEquivPiAntidiag (Fin n) K u ≠ mltKEquivPiAntidiag (Fin n) K v :=
      fun heq ↦ huv ((mltKEquivPiAntidiag (Fin n) K).injective heq)
    simp [huv, hne]

/-- Uniqueness of the dual multinomial vector (`MHPDualDef`). -/
theorem eq_dualMultinomialVec_of_inner_eq {n K : ℕ} [NeZero n] (v : MltK (Fin n) K)
    (d : HP n K)
    (hd : ∀ u : MltK (Fin n) K, ⟪multinomialVec u, d⟫_ℝ = if u = v then 1 else 0) :
    d = dualMultinomialVec v := by
  apply eq_ofDualMultinomial_of_inner_eq (Fin n) K (mltKEquivPiAntidiag (Fin n) K v)
  intro k
  let u : MltK (Fin n) K := (mltKEquivPiAntidiag (Fin n) K).symm k
  have hku : mltKEquivPiAntidiag (Fin n) K u = k := Equiv.apply_symm_apply _ k
  have hmult : SimplexHomogPoly.ofMultinomial (Fin n) k.toFun k.sum_eq = multinomialVec u := by
    ext1
    apply Subtype.ext
    simp only [SimplexHomogPoly.toSubmodule_ofMultinomial, multinomialVec_poly]
    congr 1
    funext i
    simp [u]
  rw [hmult, hd u]
  by_cases huv : u = v
  · subst huv
    rw [hku]
    simp
  · have hne : k ≠ mltKEquivPiAntidiag (Fin n) K v := by
      intro h
      rw [← hku] at h
      exact huv ((mltKEquivPiAntidiag (Fin n) K).injective h)
    simp [huv, hne]

/-- Every element `f ∈ HP n K` expands in the dual basis with coefficients `⟪M_φ, f⟫`. -/
theorem eq_sum_inner_multinomialVec_smul_dualMultinomialVec {n K : ℕ} [NeZero n] (f : HP n K) :
    f = ∑ v : MltK (Fin n) K, ⟪multinomialVec v, f⟫_ℝ • dualMultinomialVec v := by
  let g : HP n K := f - ∑ v : MltK (Fin n) K, ⟪multinomialVec v, f⟫_ℝ • dualMultinomialVec v
  have hgs : ∀ u : MltK (Fin n) K, ⟪multinomialVec u, g⟫_ℝ = 0 := by
    intro u
    dsimp only [g]
    rw [inner_sub_right, inner_sum]
    simp_rw [real_inner_smul_right, inner_multinomialVec_dualMultinomialVec]
    have hsum : ∑ v : MltK (Fin n) K,
        ⟪multinomialVec v, f⟫_ℝ * (if u = v then (1 : ℝ) else 0) =
        ⟪multinomialVec u, f⟫_ℝ := by
      simp
    rw [hsum, sub_self]
  have hrep : g = ∑ u : MltK (Fin n) K, (multinomialBasis n K).repr g u • multinomialVec u := by
    have h := (multinomialBasis n K).sum_repr g
    simpa only [multinomialBasis_apply] using h.symm
  have hgg : ⟪g, g⟫_ℝ = 0 := by
    nth_rw 1 [hrep]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [real_inner_smul_left, hgs u, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hgg)

theorem linearIndependent_dualMultinomialVec (n : ℕ) [NeZero n] (K : ℕ) :
    LinearIndependent ℝ (dualMultinomialVec (n := n) (K := K)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha u
  have h0 : ⟪multinomialVec u, ∑ v : MltK (Fin n) K, a v • dualMultinomialVec v⟫_ℝ = 0 := by
    rw [ha, inner_zero_right]
  rw [inner_sum] at h0
  simp_rw [real_inner_smul_right, inner_multinomialVec_dualMultinomialVec] at h0
  simpa [eq_comm] using h0

theorem span_dualMultinomialVec (n : ℕ) [NeZero n] (K : ℕ) :
    Submodule.span ℝ (Set.range (dualMultinomialVec (n := n) (K := K))) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [eq_sum_inner_multinomialVec_smul_dualMultinomialVec f]
  exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

/-- The dual multinomial basis `(D_φ)_{φ ∈ M[K](Fin n)}` of `HP n K` (`MHPDualDef`). -/
def dualMultinomialBasis (n K : ℕ) [NeZero n] : Module.Basis (MltK (Fin n) K) ℝ (HP n K) :=
  Module.Basis.mk (linearIndependent_dualMultinomialVec n K) (span_dualMultinomialVec n K).ge

@[simp]
theorem dualMultinomialBasis_apply (n K : ℕ) [NeZero n] (m : MltK (Fin n) K) :
    dualMultinomialBasis n K m = dualMultinomialVec m := by
  simp [dualMultinomialBasis]

end DualMultinomialBasis

/-! ### Matrices `FS`, `D`, `C` and dual-basis coefficients (`DualBasisEqn`,
`DualBasisCoefficientEqn`) -/

section DualBasisMatrices

/-- The factorial-of-sums matrix `FS_{φ, ψ} = (φ + ψ)!` on `M[K](Fin n)` (`DualBasisSec`). -/
def factSumMat (n K : ℕ) : Matrix (MltK (Fin n) K) (MltK (Fin n) K) ℝ :=
  Matrix.of fun u v ↦ (mltFact (u.1 + v.1) : ℝ)

@[simp]
theorem factSumMat_apply (n K : ℕ) (u v : MltK (Fin n) K) :
    factSumMat n K u v = (mltFact (u.1 + v.1) : ℝ) :=
  (rfl)

theorem factSumMat_eq_submatrix (n K : ℕ) :
    factSumMat n K =
      (factSumMatrix (Fin n) K).submatrix
        (mltKEquivPiAntidiag (Fin n) K) (mltKEquivPiAntidiag (Fin n) K) := by
  ext u v
  simp [factSumMat_apply, factSumMatrix_apply, mltFact_eq_prod_fintype, Nat.cast_prod]

theorem factSumMat_isSymm (n K : ℕ) : (factSumMat n K).IsSymm := by
  ext u v
  simp [add_comm]

/-- `factSumMat n K` is symmetric positive definite (`DualBasisSec`). -/
theorem factSumMat_posDef (n : ℕ) [NeZero n] (K : ℕ) : (factSumMat n K).PosDef := by
  rw [factSumMat_eq_submatrix]
  exact (factSumMatrix_posDef (Fin n) K).submatrix (mltKEquivPiAntidiag (Fin n) K).injective

/-- `factSumMat n K` is invertible (unit determinant) for every `n > 0` (`DualBasisSec`). -/
theorem isUnit_factSumMat_det (n : ℕ) [NeZero n] (K : ℕ) : IsUnit (factSumMat n K).det :=
  (factSumMat_posDef n K).det_pos.ne'.isUnit

theorem factSumMat_inv_apply {n : ℕ} [NeZero n] (K : ℕ) (u v : MltK (Fin n) K) :
    (factSumMat n K)⁻¹ u v =
      (factSumMatrix (Fin n) K)⁻¹
        (mltKEquivPiAntidiag (Fin n) K u) (mltKEquivPiAntidiag (Fin n) K v) := by
  let e := mltKEquivPiAntidiag (Fin n) K
  let B : Matrix (MltK (Fin n) K) (MltK (Fin n) K) ℝ :=
    (factSumMatrix (Fin n) K)⁻¹.submatrix e e
  have hmul : factSumMat n K * B = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ c : MltK (Fin n) K, factSumMat n K a c * B c b =
        ∑ k : PiAntidiagIdx (Fin n) K,
          factSumMatrix (Fin n) K (e a) k * (factSumMatrix (Fin n) K)⁻¹ k (e b) := by
      refine Fintype.sum_equiv e _ _ fun c ↦ ?_
      rw [factSumMat_eq_submatrix]
      simp [B, e]
    rw [hsum]
    have hinv := congrArg (fun M : Matrix _ _ ℝ ↦ M (e a) (e b))
      (Matrix.mul_nonsing_inv (factSumMatrix (Fin n) K)
        (isUnit_factSumMatrix_det (Fin n) K))
    rw [Matrix.mul_apply, Matrix.one_apply] at hinv
    rw [hinv]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab, e.injective.ne hab]
  have hEq : (factSumMat n K)⁻¹ = B := Matrix.inv_eq_right_inv hmul
  exact congrArg (fun M : Matrix _ _ ℝ ↦ M u v) hEq

/-- The diagonal matrix `D_{φ, ψ} = (φ) · δ_{φ, ψ}` of multiset coefficients (`DualBasisSec`). -/
def diagCoeffMat (n K : ℕ) : Matrix (MltK (Fin n) K) (MltK (Fin n) K) ℝ :=
  Matrix.diagonal fun u : MltK (Fin n) K ↦ (mltCoeff u.1 : ℝ)

@[simp]
theorem diagCoeffMat_apply (n K : ℕ) (u v : MltK (Fin n) K) :
    diagCoeffMat n K u v = if u = v then (mltCoeff u.1 : ℝ) else 0 :=
  Matrix.diagonal_apply _ u v

/-- Explicit dual-basis coefficient matrix `C_{φ, ψ} = ((2K + n - 1)! / (ψ)) · (FS⁻¹)_{φ, ψ}`
(`DualBasisCoefficientEqn`). -/
def dualCoeffMat (n K : ℕ) : Matrix (MltK (Fin n) K) (MltK (Fin n) K) ℝ :=
  Matrix.of fun u v ↦ ((2 * K + n - 1)! : ℝ) / (mltCoeff v.1 : ℝ) * (factSumMat n K)⁻¹ u v

@[simp]
theorem dualCoeffMat_apply (n K : ℕ) (u v : MltK (Fin n) K) :
    dualCoeffMat n K u v =
      ((2 * K + n - 1)! : ℝ) / (mltCoeff v.1 : ℝ) * (factSumMat n K)⁻¹ u v :=
  (rfl)

theorem dualCoeffMat_eq_dualMultinomialCoeff (n K : ℕ) [NeZero n] (u v : MltK (Fin n) K) :
    dualCoeffMat n K u v =
      dualMultinomialCoeff (Fin n) K
        (mltKEquivPiAntidiag (Fin n) K u) (mltKEquivPiAntidiag (Fin n) K v) := by
  rw [dualCoeffMat_apply, dualMultinomialCoeff_def, Fintype.card_fin, factSumMat_inv_apply,
    mltCoeff_cast_eq_multinomialCoeff]
  congr 2
  congr 1
  funext i
  exact (mltKEquivPiAntidiag_apply K v i).symm

/-- Gram inner product of multinomial basis vectors (`DualBasisSec`, L1500–1512):
`⟪M_φ, M_χ⟫ = (φ) · (χ) · (φ + χ)! / (2K + n - 1)!`. -/
theorem inner_multinomialVec_eq {n K : ℕ} [NeZero n] (u v : MltK (Fin n) K) :
    ⟪multinomialVec u, multinomialVec v⟫_ℝ =
      (mltCoeff u.1 : ℝ) * (mltCoeff v.1 : ℝ) *
        ((mltFact (u.1 + v.1) : ℝ) / ((2 * K + n - 1)! : ℝ)) := by
  rw [← ofMultinomial_mltKEquiv u, ← ofMultinomial_mltKEquiv v,
    inner_ofMultinomial (Fin n) K, Fintype.card_fin]
  have hfs : factSumMatrix (Fin n) K
      (mltKEquivPiAntidiag (Fin n) K u) (mltKEquivPiAntidiag (Fin n) K v) =
      (mltFact (u.1 + v.1) : ℝ) := by
    simpa [factSumMat_apply] using
      (congrArg (fun M : Matrix _ _ ℝ ↦ M u v) (factSumMat_eq_submatrix n K)).symm
  have hu :
      multinomialCoeff (Fin n) (mltKEquivPiAntidiag (Fin n) K u).toFun = (mltCoeff u.1 : ℝ) := by
    rw [mltCoeff_cast_eq_multinomialCoeff]
    congr 1
    funext i
    exact mltKEquivPiAntidiag_apply K u i
  have hv :
      multinomialCoeff (Fin n) (mltKEquivPiAntidiag (Fin n) K v).toFun = (mltCoeff v.1 : ℝ) := by
    rw [mltCoeff_cast_eq_multinomialCoeff]
    congr 1
    funext i
    exact mltKEquivPiAntidiag_apply K v i
  rw [hfs, hu, hv]
  ring

/-- Matrix equation `D · FS · C = (2K + n - 1)! · I` (`DeltaSolutionEqn`, L1538–1545). -/
theorem diagCoeffMat_mul_factSumMat_mul_dualCoeffMat (n K : ℕ) [NeZero n] :
    diagCoeffMat n K * factSumMat n K * dualCoeffMat n K =
      ((2 * K + n - 1)! : ℝ) • (1 : Matrix (MltK (Fin n) K) (MltK (Fin n) K) ℝ) := by
  rw [Matrix.mul_assoc]
  have hFC : factSumMat n K * dualCoeffMat n K =
      Matrix.diagonal fun v : MltK (Fin n) K ↦
        ((2 * K + n - 1)! : ℝ) / (mltCoeff v.1 : ℝ) := by
    ext u v
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have hmul_sum : ∑ w : MltK (Fin n) K, factSumMat n K u w * dualCoeffMat n K w v =
        (((2 * K + n - 1)! : ℝ) / (mltCoeff v.1 : ℝ)) *
          ∑ w : MltK (Fin n) K, factSumMat n K u w * (factSumMat n K)⁻¹ w v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [dualCoeffMat_apply]
      ring
    rw [hmul_sum]
    have hinv := congrArg (fun M : Matrix _ _ ℝ ↦ M u v)
      (Matrix.mul_nonsing_inv (factSumMat n K) (isUnit_factSumMat_det n K))
    rw [Matrix.mul_apply, Matrix.one_apply] at hinv
    rw [hinv]
    by_cases huv : u = v
    · subst huv
      simp
    · simp [huv]
  rw [hFC, diagCoeffMat, Matrix.diagonal_mul_diagonal]
  ext u v
  rw [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, mul_one]
    have hu : (mltCoeff u.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mltCoeff_pos u.1).ne'
    exact mul_div_cancel₀ _ hu
  · simp [huv]

/-- Bilinear biorthogonality equation (`DeltaSolutionEqn`):
`∑_χ c_{χ, ψ} · (⟪M_φ, M_χ⟫ / (χ)) = δ_{φ, ψ}`. -/
theorem deltaSolution_eq {n K : ℕ} [NeZero n] (u v : MltK (Fin n) K) :
    ∑ w : MltK (Fin n) K,
        dualCoeffMat n K w v * (⟪multinomialVec u, multinomialVec w⟫_ℝ / (mltCoeff w.1 : ℝ)) =
      if u = v then 1 else 0 := by
  have hmat := congrArg (fun M : Matrix _ _ ℝ ↦ M u v)
    (diagCoeffMat_mul_factSumMat_mul_dualCoeffMat n K)
  have hfac_ne : (((2 * K + n - 1)! : ℕ) : ℝ) ≠ 0 := by positivity
  have hterm : ∀ w : MltK (Fin n) K,
      dualCoeffMat n K w v * (⟪multinomialVec u, multinomialVec w⟫_ℝ / (mltCoeff w.1 : ℝ)) =
        (diagCoeffMat n K * factSumMat n K) u w * dualCoeffMat n K w v /
          ((2 * K + n - 1)! : ℝ) := fun w ↦ by
    rw [inner_multinomialVec_eq, diagCoeffMat, Matrix.diagonal_mul]
    simp only [factSumMat_apply]
    have hw_ne : (mltCoeff w.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mltCoeff_pos w.1).ne'
    field_simp [hw_ne, hfac_ne]
  rw [Finset.sum_congr rfl fun w _ ↦ hterm w, ← Finset.sum_div, ← Matrix.mul_apply, hmat,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    simp [div_self hfac_ne]
  · simp [huv]

/-- Expansion of `D_ψ` in the monomial basis (`DualBasisEqn` & `DualBasisCoefficientEqn`):
`D_ψ = ∑_χ c_{χ, ψ} · x^χ`. -/
theorem dualMultinomialVec_eq_sum_monomialVec {n K : ℕ} [NeZero n] (v : MltK (Fin n) K) :
    dualMultinomialVec v = ∑ u : MltK (Fin n) K, dualCoeffMat n K u v • monomialVec u := by
  rw [dualMultinomialVec, SimplexHomogPoly.ofDualMultinomial_eq_sum]
  symm
  refine Fintype.sum_equiv (mltKEquivPiAntidiag (Fin n) K) _ _ fun u ↦ ?_
  rw [dualCoeffMat_eq_dualMultinomialCoeff, ofMonomial_mltKEquiv]

/-- Expansion of `D_ψ` in the multinomial basis (`DualBasisEqn`):
`D_ψ = ∑_χ (c_{χ, ψ} / (χ)) · M_χ`. -/
theorem dualMultinomialVec_eq_sum_multinomialVec {n K : ℕ} [NeZero n] (v : MltK (Fin n) K) :
    dualMultinomialVec v =
      ∑ u : MltK (Fin n) K, (dualCoeffMat n K u v / (mltCoeff u.1 : ℝ)) • multinomialVec u := by
  rw [dualMultinomialVec_eq_sum_monomialVec]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [multinomialVec_eq_smul_monomialVec, smul_smul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (mltCoeff_pos u.1).ne')]

end DualBasisMatrices

/-! ### Propositions `DualBaseSgnDstProp` and `DualBaseSumProp` -/

section DualBasisProperties

/-- Proposition `DualBaseSgnDstProp` (L1571–1624): each dual multinomial `D_ψ` integrates to `1`
over the standard simplex `Δ^n`. -/
theorem simplexIntegral_dualMultinomialPoly {n : ℕ} [NeZero n] (K : ℕ) (v : MltK (Fin n) K) :
    simplexIntegral (Fin n) (fun r ↦ MvPolynomial.eval r (dualMultinomialPoly v)) = 1 := by
  have hae : (fun p : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval p (dualMultinomialPoly v))
      =ᵐ[simplexRefMeasure (Fin n)] fun p ↦
        ∑ u : MltK (Fin n) K,
          MvPolynomial.eval p (multinomialVec u).1.1 *
            MvPolynomial.eval p (dualMultinomialPoly v) := by
    filter_upwards [ae_openSimplex_simplexRefMeasure (Fin n)] with p ⟨_, hp1⟩
    rw [← Finset.sum_mul, sum_multinomialVec_eval_eq_one n K hp1, one_mul]
  have hint : ∀ u : MltK (Fin n) K,
      Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦
        MvPolynomial.eval p (multinomialVec u).1.1 *
          MvPolynomial.eval p (dualMultinomialPoly v)) (simplexRefMeasure (Fin n)) := fun u ↦
    (SimplexHomogPoly.integrable_eval_simplexRefMeasure
      ((multinomialVec u).1.1 * dualMultinomialPoly v)).congr
      (Filter.Eventually.of_forall fun p ↦ by simp)
  rw [simplexIntegral_def, integral_congr_ae hae, integral_finsetSum _ fun u _ ↦ hint u]
  have hterm : ∀ u : MltK (Fin n) K,
      ∫ p : EuclideanSpace ℝ (Fin n),
        MvPolynomial.eval p (multinomialVec u).1.1 *
          MvPolynomial.eval p (dualMultinomialPoly v) ∂simplexRefMeasure (Fin n) =
        if u = v then 1 else 0 := fun u ↦ by
    rw [dualMultinomialPoly_def, ← simplexIntegral_def (f := fun r ↦
      MvPolynomial.eval r (multinomialVec u).1.1 * MvPolynomial.eval r (dualMultinomialVec v).1.1),
      ← inner_HP_eq_simplexIntegral (multinomialVec u) (dualMultinomialVec v)]
    exact inner_multinomialVec_dualMultinomialVec u v
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u,
    Finset.sum_ite_eq' Finset.univ v (fun _ ↦ (1 : ℝ)), ite_eq_left (Finset.mem_univ v)]

/-- Proposition `DualBaseSgnDstProp`: each dual multinomial `D_ψ` is a continuous signed
probability density on `Δ^n`. -/
theorem isSignedDensity_dualMultinomialPoly {n : ℕ} [NeZero n] (K : ℕ) (v : MltK (Fin n) K) :
    IsSignedDensity n (fun r ↦ MvPolynomial.eval r (dualMultinomialPoly v)) :=
  (isSignedDensity_iff n _).mpr
    ⟨SimplexHomogPoly.integrable_eval_simplexRefMeasure (dualMultinomialPoly v),
      simplexIntegral_dualMultinomialPoly K v⟩

/-- The constant-one function `1 : Δ^n → ℝ` inside `HP n K`, given as the partition of unity
`∑_{φ ∈ M[K](Fin n)} M_φ`. -/
def constOneVec (n K : ℕ) : HP n K :=
  ∑ u : MltK (Fin n) K, multinomialVec u

theorem constOneVec_poly (n K : ℕ) :
    (constOneVec n K).1.1 = (∑ i : Fin n, MvPolynomial.X i) ^ K := by
  rw [constOneVec, SimplexHomogPoly.toSubmodule_finsetSum]
  exact sum_multinomialVec_poly n K

theorem eval_constOneVec (n K : ℕ) {r : Fin n → ℝ} (hr : ∑ i, r i = 1) :
    MvPolynomial.eval r (constOneVec n K).1.1 = 1 := by
  rw [constOneVec_poly, map_pow, eval_sum]
  simp only [eval_X]
  rw [hr, one_pow]

/-- Key inner-product calculation in `DualBaseSumProp` (L1658–1681):
`⟪M_ψ, 1⟫ = K! / (K + n - 1)!` for every `ψ ∈ M[K](Fin n)`. -/
theorem inner_multinomialVec_constOneVec {n K : ℕ} [NeZero n] (u : MltK (Fin n) K) :
    ⟪multinomialVec u, constOneVec n K⟫_ℝ = (K ! : ℝ) / ((K + n - 1)! : ℝ) := by
  rw [inner_HP_eq_simplexIntegral, simplexIntegral_def]
  have hae : (fun p : EuclideanSpace ℝ (Fin n) ↦
      MvPolynomial.eval p (multinomialVec u).1.1 * MvPolynomial.eval p (constOneVec n K).1.1)
      =ᵐ[simplexRefMeasure (Fin n)] fun p ↦ MvPolynomial.eval p (multinomialVec u).1.1 := by
    filter_upwards [ae_openSimplex_simplexRefMeasure (Fin n)] with p ⟨_, hp1⟩
    rw [eval_constOneVec n K hp1, mul_one]
  rw [integral_congr_ae hae]
  simp_rw [eval_multinomialVec]
  rw [integral_const_mul, ← simplexIntegral_def (f := fun r ↦ ∏ i : Fin n, r i ^ u.1 i),
    simplexIntegral_pow, Fintype.card_fin, ← mltSize_eq_sum_fintype, u.2,
    mltCoeff_cast_eq_div, u.2, mltFact_eq_prod_fintype, Nat.cast_prod]
  have h1 : (∏ i : Fin n, ((u.1 i)! : ℝ)) ≠ 0 := by positivity
  have h2 : (((K + n - 1)! : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]

/-- Vector form of Proposition `DualBaseSumProp`:
`∑_{φ ∈ M[K](Fin n)} D_φ = ((K + n - 1)! / K!) • 1`. -/
theorem sum_dualMultinomialVec (n K : ℕ) [NeZero n] :
    ∑ u : MltK (Fin n) K, dualMultinomialVec u =
      (((K + n - 1)! : ℝ) / (K ! : ℝ)) • constOneVec n K := by
  have h1 := eq_sum_inner_multinomialVec_smul_dualMultinomialVec (constOneVec n K)
  simp_rw [inner_multinomialVec_constOneVec] at h1
  rw [← Finset.smul_sum] at h1
  have hc : ((K ! : ℝ) / ((K + n - 1)! : ℝ)) ≠ 0 := by positivity
  have h2 := congrArg ((((K + n - 1)! : ℝ) / (K ! : ℝ)) • ·) h1
  rw [smul_smul] at h2
  have hmul : (((K + n - 1)! : ℝ) / (K ! : ℝ)) * ((K ! : ℝ) / ((K + n - 1)! : ℝ)) = 1 := by
    have hK : (K ! : ℝ) ≠ 0 := by positivity
    have hKn : (((K + n - 1)! : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hK, hKn]
  rw [hmul, one_smul] at h2
  exact h2.symm

/-- Proposition `DualBaseSumProp` (L1634–1696) as an identity of homogeneous polynomials:
`∑_{φ ∈ M[K](Fin n)} D_φ = ((K + n - 1)! / K!) • (∑ i, X_i)^K`. -/
theorem sum_dualMultinomialPoly (n K : ℕ) [NeZero n] :
    ∑ u : MltK (Fin n) K, dualMultinomialPoly u =
      (((K + n - 1)! : ℝ) / (K ! : ℝ)) • (∑ i : Fin n, MvPolynomial.X i) ^ K := by
  have h := congrArg (fun f : HP n K ↦ f.1.1) (sum_dualMultinomialVec n K)
  rw [SimplexHomogPoly.toSubmodule_finsetSum, SimplexHomogPoly.toSubmodule_smul,
    SetLike.val_smul, constOneVec_poly] at h
  exact h

/-- Proposition `DualBaseSumProp` (L1634–1696) evaluated pointwise on the simplex `Δ^n`:
`∑_{φ ∈ M[K](Fin n)} D_φ(r) = (K + n - 1)! / K!` whenever `∑ i, r i = 1`. -/
theorem sum_dualMultinomialPoly_eval (n K : ℕ) [NeZero n] {r : Fin n → ℝ} (hr : ∑ i, r i = 1) :
    ∑ u : MltK (Fin n) K, MvPolynomial.eval r (dualMultinomialPoly u) =
      ((K + n - 1)! : ℝ) / (K ! : ℝ) := by
  rw [← eval_sum, sum_dualMultinomialPoly n K, smul_eval, map_pow, eval_sum]
  simp only [eval_X]
  rw [hr, one_pow, mul_one]

end DualBasisProperties

end Papers.arxiv_2312_12453
