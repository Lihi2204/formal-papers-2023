module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achim Ilchmann, Jonas Kirchhoff, Manuel
   Schaller, "Port-Hamiltonian descriptor systems are relative generically controllable and
   stabilizable", arXiv:2302.05156, https://arxiv.org/abs/2302.05156v1, DOI:
   https://doi.org/10.1007/s00498-024-00392-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.RCLike.Lemmas
public import Papers.arxiv_2302_05156.GenericityDefs
public import Papers.arxiv_2302_05156.SystemDefs
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Minors, Sylvester Resultants, and Coordinate-Free Real Polynomial Maps

Rank-minor characterizations, multivariate polynomial expansions of matrix minors, Sylvester
resultant and padded Sylvester determinant root criteria, and coordinate-free real polynomial maps
(`IsRealPolyMap`) for `arXiv:2302.05156v1` (Ilchmann, Kirchhoff, and Schaller).

## Main declarations

* `Papers.arxiv_2302_05156.le_rank_iff_exists_matrixMinor_ne_zero`,
  `rank_lt_iff_forall_matrixMinor_eq_zero`, `rank_eq_min_iff_exists_matrixMinor_ne_zero`,
  `le_rank_map_ratFunc_iff_exists_matrixMinor_ne_zero`, `rank_daePencilRatFunc_eq_min_iff`:
  matrix and pencil rank bounds via order-`d` minors (`lem:important_property`).
* `Papers.arxiv_2302_05156.genericMatrix`, `matrixMinor_genericMatrix_ne_zero`,
  `polyMatrixOfCoeffs`, `exists_mvPolynomial_coeff_matrixMinor`: minors as multivariate polynomials
  (`lem:minors_are_polynomials`, `eq:formula_minors`, `eq:particular_minors`).
* `Papers.arxiv_2302_05156.sylvester_swap_det_eq_resultant`,
  `resultant_eq_zero_iff_not_isCoprime`, `resultant_eq_zero_iff_exists_complex_root`,
  `sylvester_det_eq_zero_iff`, `sylvester_det_eq_zero_iff_of_coeff_ne_zero`: Sylvester resultant
  and padded Sylvester criteria (`Def:Resultant`, `eq:properties_p_polynomials`).
* `Papers.arxiv_2302_05156.IsRealPolyMap`: coordinate-free real polynomial maps bridging to
  `IsAlgebraicSetVS` and `IsZariskiOpenVS`.

## Source correspondence

* Section 3 (`def:minor`, `lem:important_property`, `lem:minors_are_polynomials`,
  `eq:formula_minors`, `eq:particular_minors`, `Def:Resultant`, `eq:Sylvester_operator`,
  `eq:properties_p_polynomials`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_05156

open Matrix Polynomial

/-! ### Matrix Rank, Minors, and DAE Pencils (`lem:important_property`) -/

private lemma exists_orderEmb_perm_of_embedding {d ℓ : ℕ} (r : Fin d ↪ Fin ℓ) :
    ∃ (σ : Fin d ↪o Fin ℓ) (e : Equiv.Perm (Fin d)), ∀ i : Fin d, r i = σ (e i) := by
  let s : Finset (Fin ℓ) := Finset.univ.map r
  let σ : Fin d ↪o Fin ℓ := s.orderEmbOfFin (by simp [s])
  have hrange : Set.range r = Set.range σ := by ext x; simp [σ, s, Finset.range_orderEmbOfFin]
  let es : Set.range r ≃ Set.range σ :=
    ⟨fun x ↦ ⟨x.1, hrange ▸ x.2⟩, fun y ↦ ⟨y.1, hrange.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨σ, (Equiv.ofInjective r r.injective).trans
    (es.trans (Equiv.ofInjective σ σ.injective).symm), fun i ↦ ?_⟩
  exact (Equiv.apply_ofInjective_symm σ.injective (es (Equiv.ofInjective r r.injective i))).symm

section FieldMinors
variable {𝔽 : Type*} [Field 𝔽] {ℓ n d : ℕ}

/-- A matrix `M` over a field has rank at least `d` iff some order-`d` minor is nonzero
(`lem:important_property`). -/
theorem le_rank_iff_exists_matrixMinor_ne_zero (M : Matrix (Fin ℓ) (Fin n) 𝔽) :
    d ≤ M.rank ↔ ∃ (σ : Fin d ↪o Fin ℓ) (π : Fin d ↪o Fin n), matrixMinor σ π M ≠ 0 := by
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨fun ⟨r, c, hdet⟩ ↦ ?_, fun ⟨σ, π, hne⟩ ↦ ⟨σ.toEmbedding, π.toEmbedding, ?_⟩⟩
  · obtain ⟨σ, e₁, he₁⟩ := exists_orderEmb_perm_of_embedding r
    obtain ⟨π, e₂, he₂⟩ := exists_orderEmb_perm_of_embedding c
    refine ⟨σ, π, fun hzero ↦ hdet ?_⟩
    rw [matrixMinor_def] at hzero
    have hsub : M.submatrix r c = ((M.submatrix σ π).submatrix e₁ id).submatrix id e₂ := by
      ext i j; simp [he₁, he₂]
    rw [hsub, Matrix.det_permute', Matrix.det_permute, hzero, mul_zero, mul_zero]
  · change (M.submatrix σ π).det ≠ 0; rwa [← matrixMinor_def]

/-- A matrix `M` over a field has rank `< d` iff all order-`d` minors vanish
(`lem:important_property`). -/
theorem rank_lt_iff_forall_matrixMinor_eq_zero (M : Matrix (Fin ℓ) (Fin n) 𝔽) :
    M.rank < d ↔ ∀ (σ : Fin d ↪o Fin ℓ) (π : Fin d ↪o Fin n), matrixMinor σ π M = 0 := by
  rw [← not_le, le_rank_iff_exists_matrixMinor_ne_zero]; push Not; rfl

/-- An `ℓ × n` matrix `M` over a field has full rank `min ℓ n` iff some maximal minor is nonzero. -/
theorem rank_eq_min_iff_exists_matrixMinor_ne_zero (M : Matrix (Fin ℓ) (Fin n) 𝔽) :
    M.rank = min ℓ n ↔
      ∃ (σ : Fin (min ℓ n) ↪o Fin ℓ) (π : Fin (min ℓ n) ↪o Fin n), matrixMinor σ π M ≠ 0 := by
  have hle : M.rank ≤ min ℓ n :=
    le_min (by simpa using M.rank_le_card_height) (by simpa using M.rank_le_card_width)
  rw [← le_rank_iff_exists_matrixMinor_ne_zero]
  exact ⟨fun h ↦ h ▸ le_rfl, fun h ↦ le_antisymm hle h⟩

end FieldMinors

/-- A polynomial matrix `P ∈ 𝕜[X]^{ℓ × n}` has rank `≥ d` over `RatFunc 𝕜` iff some order-`d`
polynomial minor is nonzero (`lem:important_property` for `R = 𝕜[X]`). -/
theorem le_rank_map_ratFunc_iff_exists_matrixMinor_ne_zero {𝕜 : Type*} [Field 𝕜] {ℓ n d : ℕ}
    (P : Matrix (Fin ℓ) (Fin n) 𝕜[X]) :
    d ≤ (P.map (algebraMap 𝕜[X] (RatFunc 𝕜))).rank ↔
      ∃ (σ : Fin d ↪o Fin ℓ) (π : Fin d ↪o Fin n), matrixMinor σ π P ≠ 0 := by
  rw [le_rank_iff_exists_matrixMinor_ne_zero]
  simp only [matrixMinor_map,
    map_ne_zero_iff (algebraMap 𝕜[X] (RatFunc 𝕜)) (FaithfulSMul.algebraMap_injective _ _)]

/-- `daePencilRatFunc E A B` has full rank `min ℓ (n + m)` iff some maximal polynomial minor of
`daePencilPoly E A B` is nonzero. -/
theorem rank_daePencilRatFunc_eq_min_iff {𝕜 : Type*} [Field 𝕜] {ℓ n m : ℕ}
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    (daePencilRatFunc E A B).rank = min ℓ (n + m) ↔
      ∃ (σ : Fin (min ℓ (n + m)) ↪o Fin ℓ) (π : Fin (min ℓ (n + m)) ↪o Fin (n + m)),
        matrixMinor σ π (daePencilPoly E A B) ≠ 0 := by
  rw [daePencilRatFunc_def, rank_eq_min_iff_exists_matrixMinor_ne_zero]
  simp only [matrixMinor_map,
    map_ne_zero_iff (algebraMap 𝕜[X] (RatFunc 𝕜)) (FaithfulSMul.algebraMap_injective _ _)]

@[simp]
lemma map_C_mul_daePencilPoly {𝕜 : Type*} [CommRing 𝕜] {ℓ' ℓ n m : ℕ}
    (P : Matrix (Fin ℓ') (Fin ℓ) 𝕜)
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    P.map Polynomial.C * daePencilPoly E A B = daePencilPoly (P * E) (P * A) (P * B) := by
  rw [daePencilPoly_def, daePencilPoly_def, mul_blockCols2, Matrix.mul_sub, Matrix.mul_smul,
    ← Matrix.map_mul (f := Polynomial.C), ← Matrix.map_mul (f := Polynomial.C),
    ← Matrix.map_mul (f := Polynomial.C)]

section RCLikePencils
variable {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}

/-- Entrywise complex evaluation of `daePencilPoly E A B` at `z ∈ ℂ` gives
`daePencilComplex E A B z`. -/
theorem daePencilPoly_map_eval₂
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) (z : ℂ) :
    (daePencilPoly E A B).map (Polynomial.eval₂ (rclikeToComplex 𝕜).toRingHom z) =
      daePencilComplex E A B z := by
  rw [daePencilPoly_def, daePencilComplex_def, blockCols2_map]
  congr 1 <;> ext i j <;> simp [mul_comm z]

/-- Every minor of `daePencilComplex E A B z` equals the polynomial minor of `daePencilPoly E A B`
evaluated at `z ∈ ℂ`. -/
theorem matrixMinor_daePencilComplex {d : ℕ} (σ : Fin d ↪o Fin ℓ) (π : Fin d ↪o Fin (n + m))
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) (z : ℂ) :
    matrixMinor σ π (daePencilComplex E A B z) =
      Polynomial.eval₂ (rclikeToComplex 𝕜).toRingHom z
        (matrixMinor σ π (daePencilPoly E A B)) := by
  rw [← daePencilPoly_map_eval₂ E A B z]
  exact matrixMinor_map (Polynomial.eval₂RingHom (rclikeToComplex 𝕜).toRingHom z)
    σ π (daePencilPoly E A B)

@[simp]
lemma map_rclikeToComplex_mul_daePencilComplex {ℓ' : ℕ} (P : Matrix (Fin ℓ') (Fin ℓ) 𝕜)
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) (z : ℂ) :
    P.map (rclikeToComplex 𝕜) * daePencilComplex E A B z =
      daePencilComplex (P * E) (P * A) (P * B) z := by
  rw [daePencilComplex_def, daePencilComplex_def, mul_blockCols2, Matrix.mul_sub, Matrix.mul_smul]
  simp only [← Matrix.map_mul (f := rclikeToComplex 𝕜)]

end RCLikePencils

/-! ### Minors as Multivariate Polynomials (`lem:minors_are_polynomials`) -/

/-- Generic `ℓ × n` matrix of distinct indeterminates `X (i, j)` over `R`. -/
noncomputable def genericMatrix (R : Type*) [CommRing R] (ℓ n : ℕ) :
    Matrix (Fin ℓ) (Fin n) (MvPolynomial (Fin ℓ × Fin n) R) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

@[simp]
lemma genericMatrix_apply (R : Type*) [CommRing R] (ℓ n : ℕ) (i : Fin ℓ) (j : Fin n) :
    genericMatrix R ℓ n i j = MvPolynomial.X (i, j) := by rfl

section MvMinors
variable {R : Type*} [CommRing R]

/-- Leibniz determinant expansion of an order-`d` minor `matrixMinor σ π M₀`. -/
theorem matrixMinor_eq_sum_perm {d ℓ n : ℕ}
    (σ : Fin d ↪o Fin ℓ) (π : Fin d ↪o Fin n) (M₀ : Matrix (Fin ℓ) (Fin n) R) :
    matrixMinor σ π M₀ =
      ∑ τ : Equiv.Perm (Fin d), Equiv.Perm.sign τ • ∏ j : Fin d, M₀ (σ (τ j)) (π j) := by
  rw [matrixMinor_def, Matrix.det_apply]; rfl

/-- Evaluating a minor of a matrix of multivariate polynomials commutes with entrywise evaluation.
-/
theorem eval_matrixMinor_mvPolynomial {ι : Type*} {d ℓ n : ℕ}
    (σ : Fin d ↪o Fin ℓ) (π : Fin d ↪o Fin n)
    (M₀ : Matrix (Fin ℓ) (Fin n) (MvPolynomial ι R)) (x : ι → R) :
    MvPolynomial.eval x (matrixMinor σ π M₀) = matrixMinor σ π (M₀.map (MvPolynomial.eval x)) :=
  (matrixMinor_map (MvPolynomial.eval x) σ π M₀).symm

/-- Evaluating `matrixMinor σ π (genericMatrix R ℓ n)` at the entries of `A` yields
`matrixMinor σ π A`. -/
theorem eval_matrixMinor_genericMatrix {d ℓ n : ℕ}
    (σ : Fin d ↪o Fin ℓ) (π : Fin d ↪o Fin n) (A : Matrix (Fin ℓ) (Fin n) R) :
    MvPolynomial.eval (fun p : Fin ℓ × Fin n ↦ A p.1 p.2)
        (matrixMinor σ π (genericMatrix R ℓ n)) = matrixMinor σ π A := by
  rw [eval_matrixMinor_mvPolynomial]; congr 1; ext i j; simp

/-- Every order-`d` minor of `genericMatrix R ℓ n` over a nontrivial commutative ring is nonzero. -/
theorem matrixMinor_genericMatrix_ne_zero [Nontrivial R] {d ℓ n : ℕ}
    (σ : Fin d ↪o Fin ℓ) (π : Fin d ↪o Fin n) :
    matrixMinor σ π (genericMatrix R ℓ n) ≠ 0 := by
  classical
  let A : Matrix (Fin ℓ) (Fin n) R :=
    Matrix.of fun a b ↦ if ∃ k : Fin d, σ k = a ∧ π k = b then 1 else 0
  have hsub : A.submatrix σ π = 1 := by
    ext i j; by_cases hij : i = j <;>
      simp [A, σ.injective.eq_iff, π.injective.eq_iff, Matrix.one_apply, hij]
  intro hzero; have heval := eval_matrixMinor_genericMatrix σ π A
  rw [hzero, map_zero, matrixMinor_def, hsub, Matrix.det_one] at heval
  exact zero_ne_one heval

/-- Matrix polynomial `∑_{i = 0}^g P_i X^i ∈ R[X]^{ℓ × n}` associated with `P`. -/
noncomputable def polyMatrixOfCoeffs {g ℓ n : ℕ}
    (P : Fin (g + 1) → Matrix (Fin ℓ) (Fin n) R) : Matrix (Fin ℓ) (Fin n) R[X] :=
  ∑ i : Fin (g + 1), (Polynomial.X : R[X]) ^ (i : ℕ) • (P i).map Polynomial.C

@[simp]
lemma polyMatrixOfCoeffs_apply {g ℓ n : ℕ}
    (P : Fin (g + 1) → Matrix (Fin ℓ) (Fin n) R) (a : Fin ℓ) (b : Fin n) :
    polyMatrixOfCoeffs P a b =
      ∑ i : Fin (g + 1), Polynomial.C (P i a b) * Polynomial.X ^ (i : ℕ) := by
  simp only [polyMatrixOfCoeffs, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, mul_comm (Polynomial.X ^ _)]

private lemma poly_sum_coeff {S ι : Type*} [Semiring S] (s : Finset ι) (f : ι → S[X]) (r : ℕ) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by simp

/-- Multivariate polynomial expansion of an order-`d` minor of a degree-`g` matrix polynomial
(`lem:minors_are_polynomials`, `eq:formula_minors`, `eq:particular_minors`). -/
theorem exists_mvPolynomial_coeff_matrixMinor {d g ℓ n : ℕ}
    (σ : Fin d ↪o Fin ℓ) (π : Fin d ↪o Fin n) :
    ∃ M : Fin (d * g + 1) → MvPolynomial (Fin (g + 1) × Fin ℓ × Fin n) R,
      ∀ P : Fin (g + 1) → Matrix (Fin ℓ) (Fin n) R,
        let evalPt : Fin (g + 1) × Fin ℓ × Fin n → R := fun idx ↦ P idx.1 idx.2.1 idx.2.2
        matrixMinor σ π (polyMatrixOfCoeffs P) = ∑ i : Fin (d * g + 1),
            Polynomial.C (MvPolynomial.eval evalPt (M i)) * Polynomial.X ^ (i : ℕ) ∧
          MvPolynomial.eval evalPt (M 0) = matrixMinor σ π (P 0) ∧
          MvPolynomial.eval evalPt (M (Fin.last (d * g))) = matrixMinor σ π (P (Fin.last g)) := by
  let Pgen : Fin (g + 1) → Matrix (Fin ℓ) (Fin n) (MvPolynomial (Fin (g + 1) × Fin ℓ × Fin n) R) :=
    fun k ↦ Matrix.of fun a b ↦ MvPolynomial.X (k, a, b)
  let Q := matrixMinor σ π (polyMatrixOfCoeffs Pgen)
  refine ⟨fun i ↦ Q.coeff (i : ℕ), fun P ↦ ?_⟩
  intro evalPt; let φ := MvPolynomial.eval evalPt
  have hmap : (polyMatrixOfCoeffs Pgen).map (Polynomial.mapRingHom φ) = polyMatrixOfCoeffs P := by
    ext a b; simp [Pgen, evalPt, φ, Polynomial.map_sum]
  have hQ (r : ℕ) : φ (Q.coeff r) = (matrixMinor σ π (polyMatrixOfCoeffs P)).coeff r := by
    have h := matrixMinor_map (Polynomial.mapRingHom φ) σ π (polyMatrixOfCoeffs Pgen)
    rw [hmap] at h
    simpa [Q, Polynomial.coeff_map] using congrArg (fun p : R[X] ↦ p.coeff r) h.symm
  have hdeg (a : Fin ℓ) (b : Fin n) : (polyMatrixOfCoeffs P a b).natDegree ≤ g :=
    natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ by
      rw [polyMatrixOfCoeffs_apply, poly_sum_coeff]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [coeff_C_mul_X_pow]; simp [show r ≠ (k : ℕ) by omega]
  have htop (a : Fin ℓ) (b : Fin n) : (polyMatrixOfCoeffs P a b).coeff g = P (Fin.last g) a b := by
    rw [polyMatrixOfCoeffs_apply, poly_sum_coeff, Finset.sum_eq_single (Fin.last g)]
    · simp
    · intro k _ hk; rw [coeff_C_mul_X_pow]; simp [show g ≠ (k : ℕ) from fun h ↦ hk (Fin.ext h.symm)]
    · simp
  have hmdeg (r : ℕ) (hr : d * g < r) : (matrixMinor σ π (polyMatrixOfCoeffs P)).coeff r = 0 := by
    rw [matrixMinor_eq_sum_perm, poly_sum_coeff]; refine Finset.sum_eq_zero fun τ _ ↦ ?_
    have hpdeg : (∏ j : Fin d, polyMatrixOfCoeffs P (σ (τ j)) (π j)).natDegree ≤ d * g :=
      (natDegree_prod_le (s := Finset.univ) (f := fun j ↦ polyMatrixOfCoeffs P (σ (τ j)) (π j))
        ).trans (by simpa [-polyMatrixOfCoeffs_apply] using
          Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hdeg (σ (τ j)) (π j))
    have h0 := coeff_eq_zero_of_natDegree_lt (hpdeg.trans_lt hr)
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;>
      simp [-polyMatrixOfCoeffs_apply, h, h0]
  refine ⟨?_, ?_, ?_⟩
  · ext r; rw [poly_sum_coeff]
    by_cases hr : r ≤ d * g
    · rw [Finset.sum_eq_single ⟨r, Nat.lt_succ_of_le hr⟩]
      · simp only [coeff_C_mul_X_pow, ↓reduceIte, ← hQ r]; rfl
      · intro k _ hk; rw [coeff_C_mul_X_pow]
        simp [show r ≠ (k : ℕ) from fun h ↦ hk (Fin.ext h.symm)]
      · simp
    · rw [hmdeg r (by omega)]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [coeff_C_mul_X_pow]; simp [show r ≠ (k : ℕ) by omega]
  · change φ (Q.coeff (0 : Fin (d * g + 1))) = _
    rw [Fin.val_zero, hQ 0, coeff_zero_eq_eval_zero]
    change evalRingHom (0 : R) (matrixMinor σ π (polyMatrixOfCoeffs P)) = _
    rw [← matrixMinor_map (evalRingHom (0 : R))]; congr 1; ext a b
    change evalRingHom (0 : R) (polyMatrixOfCoeffs P a b) = P 0 a b
    rw [polyMatrixOfCoeffs_apply, map_sum, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [zero_pow (show (k : ℕ) ≠ 0 from fun h ↦ hk (Fin.ext h))]
    · simp
  · change φ (Q.coeff (Fin.last (d * g))) = _
    rw [Fin.val_last, hQ (d * g), matrixMinor_eq_sum_perm, matrixMinor_eq_sum_perm, poly_sum_coeff]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hprod := coeff_prod_of_natDegree_le (s := Finset.univ)
      (fun j : Fin d ↦ polyMatrixOfCoeffs P (σ (τ j)) (π j)) g (fun j _ ↦ hdeg _ _)
    simp only [Finset.card_univ, Fintype.card_fin, htop] at hprod
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;>
      simp [-polyMatrixOfCoeffs_apply, h, hprod]

end MvMinors

/-! ### Sylvester Matrix and Resultant (`Def:Resultant` & Padded Sylvester Determinant) -/

/-- Determinant identity connecting `Polynomial.sylvester q p q.natDegree p.natDegree` of
`Def:Resultant` to `Polynomial.resultant p q`. -/
theorem sylvester_swap_det_eq_resultant {R : Type*} [CommRing R] (p q : R[X]) :
    (Polynomial.sylvester q p q.natDegree p.natDegree).det =
      (-1) ^ (q.natDegree * p.natDegree) * Polynomial.resultant p q :=
  Polynomial.resultant_comm q p q.natDegree p.natDegree

private lemma sylvester_swap_det_eq_zero_iff {R : Type*} [CommRing R] (p q : R[X]) (d₁ d₂ : ℕ) :
    (Polynomial.sylvester q p d₂ d₁).det = 0 ↔ (Polynomial.sylvester p q d₁ d₂).det = 0 := by
  change Polynomial.resultant q p d₂ d₁ = 0 ↔ Polynomial.resultant p q d₁ d₂ = 0
  rw [Polynomial.resultant_comm]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_zero]⟩
  have h0 : (-1 : R) ^ (d₂ * d₁) * ((-1 : R) ^ (d₂ * d₁) * resultant p q d₁ d₂) = 0 := by
    rw [h, mul_zero]
  rwa [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at h0

/-- Over a field, `resultant p q = 0 ↔ ¬ IsCoprime p q` when `p ≠ 0 ∨ q ≠ 0` (`Def:Resultant`). -/
theorem resultant_eq_zero_iff_not_isCoprime {𝔽 : Type*} [Field 𝔽] {p q : 𝔽[X]}
    (hpq : p ≠ 0 ∨ q ≠ 0) : Polynomial.resultant p q = 0 ↔ ¬ IsCoprime p q := by
  rw [Polynomial.resultant_eq_zero_iff]; exact and_iff_right hpq

section RCLikeResultant
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Two polynomials over `[RCLike 𝕜]` fail to be coprime iff they share a root in `ℂ`. -/
theorem not_isCoprime_iff_exists_complex_root (p q : 𝕜[X]) :
    ¬ IsCoprime p q ↔ ∃ z : ℂ, Polynomial.eval₂ (rclikeToComplex 𝕜).toRingHom z p = 0 ∧
      Polynomial.eval₂ (rclikeToComplex 𝕜).toRingHom z q = 0 := by
  let φ : 𝕜 →+* ℂ := (rclikeToComplex 𝕜).toRingHom
  rw [← isCoprime_map (f := φ), isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ (p.map φ) (q.map φ)]
  push Not; simp [φ, Polynomial.aeval_def, Polynomial.eval₂_map]

/-- Sylvester resultant root criterion (`Def:Resultant`): for `p, q ∈ 𝕜[X]` over `[RCLike 𝕜]`
with `p ≠ 0 ∨ q ≠ 0`, `Polynomial.resultant p q = 0` iff `p` and `q` share a root in `ℂ`. -/
theorem resultant_eq_zero_iff_exists_complex_root {p q : 𝕜[X]} (hpq : p ≠ 0 ∨ q ≠ 0) :
    Polynomial.resultant p q = 0 ↔ ∃ z : ℂ,
      Polynomial.eval₂ (rclikeToComplex 𝕜).toRingHom z p = 0 ∧
        Polynomial.eval₂ (rclikeToComplex 𝕜).toRingHom z q = 0 := by
  rw [resultant_eq_zero_iff_not_isCoprime hpq, not_isCoprime_iff_exists_complex_root]

private lemma sylvester_det_eq_zero_iff_of_coeff_left_ne_zero {p q : 𝕜[X]} {d₁ d₂ : ℕ}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) (hd : 0 < d₁ + d₂) (hlead : p.coeff d₁ ≠ 0) :
    (Polynomial.sylvester p q d₁ d₂).det = 0 ↔ ∃ z : ℂ,
      Polynomial.eval₂ (rclikeToComplex 𝕜).toRingHom z p = 0 ∧
        Polynomial.eval₂ (rclikeToComplex 𝕜).toRingHom z q = 0 := by
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hlead
  have hp_deg : p.natDegree = d₁ := le_antisymm hp (Polynomial.le_natDegree_of_ne_zero hlead)
  change Polynomial.resultant p q d₁ d₂ = 0 ↔ _
  by_cases hq_ne : q = 0
  · subst hq_ne; rw [Polynomial.resultant_zero_right]
    by_cases hd₁ : d₁ = 0
    · subst hd₁; obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hp_deg
      simp only [Polynomial.coeff_C_zero] at hlead ⊢
      simpa [pow_ne_zero d₂ hlead] using (by simp [hlead] : ¬ ∃ _ : ℂ, rclikeToComplex 𝕜 c = 0)
    · have hdeg_pos : 0 < (p.map (rclikeToComplex 𝕜).toRingHom).degree :=
        Polynomial.natDegree_pos_iff_degree_pos.mp <| by
          rw [Polynomial.natDegree_map_eq_of_injective (rclikeToComplex_injective 𝕜), hp_deg]; omega
      obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos
      rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hz
      exact iff_of_true (by simp [zero_pow hd₁]) ⟨z, hz, by simp⟩
  · rw [← hp_deg, (Nat.add_sub_cancel' hq).symm,
      Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl, mul_eq_zero,
      or_iff_right (pow_ne_zero _ (hp_deg ▸ hlead))]
    exact resultant_eq_zero_iff_exists_complex_root (Or.inl hp_ne)

/-- Padded-degree Sylvester determinant characterization (`eq:properties_p_polynomials`): for
`p.natDegree ≤ d₁`, `q.natDegree ≤ d₂`, and `0 < d₁ + d₂`, `det (sylvester p q d₁ d₂) = 0` iff
either `p.coeff d₁ = q.coeff d₂ = 0` or `p, q` share a common root in `ℂ`. -/
theorem sylvester_det_eq_zero_iff {p q : 𝕜[X]} {d₁ d₂ : ℕ}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) (hd : 0 < d₁ + d₂) :
    (Polynomial.sylvester p q d₁ d₂).det = 0 ↔ (p.coeff d₁ = 0 ∧ q.coeff d₂ = 0) ∨
      ∃ z : ℂ, Polynomial.eval₂ (rclikeToComplex 𝕜).toRingHom z p = 0 ∧
        Polynomial.eval₂ (rclikeToComplex 𝕜).toRingHom z q = 0 := by
  by_cases hp_lead : p.coeff d₁ ≠ 0
  · simp [hp_lead, sylvester_det_eq_zero_iff_of_coeff_left_ne_zero hp hq hd hp_lead]
  · push Not at hp_lead
    by_cases hq_lead : q.coeff d₂ ≠ 0
    · rw [← sylvester_swap_det_eq_zero_iff,
        sylvester_det_eq_zero_iff_of_coeff_left_ne_zero hq hp (by omega) hq_lead]
      simp [hp_lead, hq_lead, and_comm]
    · push Not at hq_lead
      suffices hdet : Polynomial.resultant p q d₁ d₂ = 0 by
        simpa [Polynomial.resultant, hp_lead, hq_lead] using hdet
      rcases eq_or_ne d₁ 0 with rfl | hd₁
      · simp [Polynomial.resultant_zero_left_deg, hp_lead, zero_pow (show d₂ ≠ 0 by omega)]
      · rcases eq_or_ne d₂ 0 with rfl | hd₂
        · simp [Polynomial.resultant_zero_right_deg, hq_lead, zero_pow hd₁]
        · have hlt {f : 𝕜[X]} {m : ℕ} (hm : 0 < m) (hf : f.natDegree ≤ m) (hc : f.coeff m = 0) :
              f.natDegree < m := lt_of_le_of_ne hf fun heq ↦ by
            rcases eq_or_ne f 0 with rfl | hf0
            · exact hm.ne (by simpa using heq)
            · exact hf0 (Polynomial.leadingCoeff_eq_zero.mp
                (by rw [← Polynomial.coeff_natDegree, heq, hc]))
          exact Polynomial.resultant_eq_zero_of_lt_lt p q d₁ d₂
            (hlt (Nat.pos_of_ne_zero hd₁) hp hp_lead) (hlt (Nat.pos_of_ne_zero hd₂) hq hq_lead)

/-- When `p.coeff d₁ ≠ 0 ∨ q.coeff d₂ ≠ 0` and `0 < d₁ + d₂`, the padded Sylvester determinant
vanishes iff `p` and `q` share a common complex root. -/
theorem sylvester_det_eq_zero_iff_of_coeff_ne_zero {p q : 𝕜[X]} {d₁ d₂ : ℕ}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) (hd : 0 < d₁ + d₂)
    (hlead : p.coeff d₁ ≠ 0 ∨ q.coeff d₂ ≠ 0) :
    (Polynomial.sylvester p q d₁ d₂).det = 0 ↔ ∃ z : ℂ,
      Polynomial.eval₂ (rclikeToComplex 𝕜).toRingHom z p = 0 ∧
        Polynomial.eval₂ (rclikeToComplex 𝕜).toRingHom z q = 0 := by
  rw [sylvester_det_eq_zero_iff hp hq hd]; rcases hlead with h1 | h2 <;> [simp [h1]; simp [h2]]

/-- Swapped-argument version of `sylvester_det_eq_zero_iff_of_coeff_ne_zero` matching
`eq:Sylvester_operator`. -/
theorem sylvester_swap_det_eq_zero_iff_of_coeff_ne_zero {p q : 𝕜[X]} {d₁ d₂ : ℕ}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) (hd : 0 < d₁ + d₂)
    (hlead : p.coeff d₁ ≠ 0 ∨ q.coeff d₂ ≠ 0) :
    (Polynomial.sylvester q p d₂ d₁).det = 0 ↔ ∃ z : ℂ,
      Polynomial.eval₂ (rclikeToComplex 𝕜).toRingHom z p = 0 ∧
        Polynomial.eval₂ (rclikeToComplex 𝕜).toRingHom z q = 0 := by
  rw [sylvester_swap_det_eq_zero_iff]
  exact sylvester_det_eq_zero_iff_of_coeff_ne_zero hp hq hd hlead

end RCLikeResultant

/-! ### Coordinate-Free Real Polynomial Maps (`IsRealPolyMap`) -/

/-- A map `f : E → F` between finite-dimensional real vector spaces is a coordinate-free real
polynomial map if its coordinate expression in `Module.finBasis` coordinates (equivalently, in
every pair of finite real coordinate isomorphisms `φ : E ≃ₗ[ℝ] (Fin n → ℝ)` and
`ψ : F ≃ₗ[ℝ] (Fin m → ℝ)`, see `isRealPolyMap_def`) has each output coordinate given by a real
multivariate polynomial in the input coordinates. -/
def IsRealPolyMap {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] (f : E → F) : Prop :=
  ∃ p : Fin (Module.finrank ℝ F) → MvPolynomial (Fin (Module.finrank ℝ E)) ℝ,
    ∀ x : E, (Module.finBasis ℝ F).equivFun (f x) =
      fun j ↦ MvPolynomial.eval ((Module.finBasis ℝ E).equivFun x) (p j)

/-- Coordinate-free characterization of `IsRealPolyMap`: polynomiality in `Module.finBasis`
coordinates is equivalent to polynomiality in every pair of finite real coordinate isomorphisms. -/
theorem isRealPolyMap_def {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] (f : E → F) :
    IsRealPolyMap f = ∀ (n m : ℕ) (φ : E ≃ₗ[ℝ] (Fin n → ℝ))
      (ψ : F ≃ₗ[ℝ] (Fin m → ℝ)), ∃ p : Fin m → MvPolynomial (Fin n) ℝ,
        ∀ x : E, ψ (f x) = fun j ↦ MvPolynomial.eval (φ x) (p j) := by
  apply propext
  refine ⟨fun ⟨p₀, hp₀⟩ n m φ ψ ↦ ?_,
    fun h ↦ h (Module.finrank ℝ E) (Module.finrank ℝ F)
      (Module.finBasis ℝ E).equivFun (Module.finBasis ℝ F).equivFun⟩
  let φ₀ : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFun
  let ψ₀ : F ≃ₗ[ℝ] (Fin (Module.finrank ℝ F) → ℝ) := (Module.finBasis ℝ F).equivFun
  let A : (Fin n → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    φ₀.toLinearMap.comp φ.symm.toLinearMap
  let B : (Fin (Module.finrank ℝ F) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    ψ.toLinearMap.comp ψ₀.symm.toLinearMap
  let u : Fin (Module.finrank ℝ E) → MvPolynomial (Fin n) ℝ :=
    fun k ↦ ∑ i : Fin n, MvPolynomial.C (A (Pi.single i 1) k) * MvPolynomial.X i
  have hu (x : E) : (fun k ↦ MvPolynomial.eval (φ x) (u k)) = φ₀ x := by
    ext k; have hx : A (φ x) = φ₀ x := by simp [A]
    rw [← hx, congrArg A (pi_eq_sum_univ' (φ x)), map_sum, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  let q : Fin (Module.finrank ℝ F) → MvPolynomial (Fin n) ℝ :=
    fun r ↦ MvPolynomial.eval₂ MvPolynomial.C u (p₀ r)
  have hq (x : E) (r : Fin (Module.finrank ℝ F)) : MvPolynomial.eval (φ x) (q r) = ψ₀ (f x) r := by
    rw [congrFun (hp₀ x) r, MvPolynomial.eval_eval₂]
    have hid : (MvPolynomial.eval (φ x)).comp MvPolynomial.C = RingHom.id ℝ := by ext c; simp
    simp [hid, hu x, φ₀]
  refine ⟨fun j ↦ ∑ r : Fin (Module.finrank ℝ F), MvPolynomial.C (B (Pi.single r 1) j) * q r,
    fun x ↦ ?_⟩
  ext j; have hx : B (ψ₀ (f x)) = ψ (f x) := by simp [B]
  rw [← hx, congrArg B (pi_eq_sum_univ' (ψ₀ (f x))), map_sum, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [hq x r, mul_comm]

section RealPolyClosure
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Composition of real polynomial maps between finite-dimensional spaces is polynomial. -/
theorem IsRealPolyMap.comp {F G : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] {g : F → G} {f : E → F}
    (hg : IsRealPolyMap g) (hf : IsRealPolyMap f) : IsRealPolyMap (fun x ↦ g (f x)) := by
  rw [isRealPolyMap_def] at hf hg ⊢; intro n m φ ψ
  let χ : F ≃ₗ[ℝ] (Fin (Module.finrank ℝ F) → ℝ) := (Module.finBasis ℝ F).equivFun
  obtain ⟨p, hp⟩ := hf n (Module.finrank ℝ F) φ χ; obtain ⟨q, hq⟩ := hg (Module.finrank ℝ F) m χ ψ
  refine ⟨fun j ↦ MvPolynomial.eval₂ MvPolynomial.C p (q j), fun x ↦ ?_⟩
  ext j; rw [congrFun (hq (f x)) j, hp x, MvPolynomial.eval_eval₂]
  have hid : (MvPolynomial.eval (φ x)).comp MvPolynomial.C = RingHom.id ℝ := by ext r; simp
  simp [hid]

/-- Every `ℝ`-linear map between finite-dimensional real vector spaces is a real polynomial map. -/
theorem IsRealPolyMap.of_linearMap {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) : IsRealPolyMap L := by
  rw [isRealPolyMap_def]; intro n m φ ψ
  let M : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := ψ.toLinearMap.comp (L.comp φ.symm.toLinearMap)
  refine ⟨fun j ↦ ∑ i : Fin n, MvPolynomial.C (M (Pi.single i 1) j) * MvPolynomial.X i, fun x ↦ ?_⟩
  ext j; have hx : M (φ x) = ψ (L x) := by simp [M]
  rw [← hx, congrArg M (pi_eq_sum_univ' (φ x)), map_sum, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- The identity map on a finite-dimensional real vector space is a real polynomial map. -/
theorem IsRealPolyMap.id : IsRealPolyMap (fun x : E ↦ x) := IsRealPolyMap.of_linearMap LinearMap.id

section CodomainF
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

/-- Every constant map between real vector spaces is a real polynomial map. -/
theorem IsRealPolyMap.const (c : F) : IsRealPolyMap (fun _ : E ↦ c) := by
  rw [isRealPolyMap_def]
  exact fun _ _ _ ψ ↦ ⟨fun j ↦ MvPolynomial.C (ψ c j), fun _ ↦ by ext j; simp⟩

/-- Pointwise sum of real polynomial maps is a real polynomial map. -/
theorem IsRealPolyMap.add {f g : E → F} (hf : IsRealPolyMap f) (hg : IsRealPolyMap g) :
    IsRealPolyMap (fun x ↦ f x + g x) := by
  rw [isRealPolyMap_def] at hf hg ⊢
  intro n m φ ψ; obtain ⟨p, hp⟩ := hf n m φ ψ; obtain ⟨q, hq⟩ := hg n m φ ψ
  exact ⟨fun j ↦ p j + q j, fun x ↦ by ext j; simp [congrFun (hp x) j, congrFun (hq x) j]⟩

/-- Pointwise negation of a real polynomial map is a real polynomial map. -/
theorem IsRealPolyMap.neg {f : E → F} (hf : IsRealPolyMap f) : IsRealPolyMap (fun x ↦ -f x) := by
  rw [isRealPolyMap_def] at hf ⊢
  intro n m φ ψ; obtain ⟨p, hp⟩ := hf n m φ ψ
  exact ⟨fun j ↦ -p j, fun x ↦ by ext j; simp [congrFun (hp x) j]⟩

/-- Pointwise difference of real polynomial maps is a real polynomial map. -/
theorem IsRealPolyMap.sub {f g : E → F} (hf : IsRealPolyMap f) (hg : IsRealPolyMap g) :
    IsRealPolyMap (fun x ↦ f x - g x) := by simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Pointwise finite sum of real polynomial maps is a real polynomial map. -/
theorem IsRealPolyMap.sum {ι : Type*} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, IsRealPolyMap (f i)) : IsRealPolyMap (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsRealPolyMap.const 0
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Real scalar multiplication by a real-valued polynomial map preserves `IsRealPolyMap`. -/
theorem IsRealPolyMap.smul_real {c : E → ℝ} {f : E → F}
    (hc : IsRealPolyMap c) (hf : IsRealPolyMap f) : IsRealPolyMap (fun x ↦ c x • f x) := by
  rw [isRealPolyMap_def] at hc hf ⊢; intro n m φ ψ
  obtain ⟨p₀, hp₀⟩ := hc n 1 φ (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  obtain ⟨p, hp⟩ := hf n m φ ψ
  exact ⟨fun j ↦ p₀ 0 * p j, fun x ↦ by
    ext j; simp [show c x = MvPolynomial.eval (φ x) (p₀ 0) from congrFun (hp₀ x) 0,
      congrFun (hp x) j]⟩

end CodomainF

/-- Pointwise multiplication of real-valued polynomial maps is a real polynomial map. -/
theorem IsRealPolyMap.mul_real {f g : E → ℝ} (hf : IsRealPolyMap f) (hg : IsRealPolyMap g) :
    IsRealPolyMap (fun x ↦ f x * g x) := hf.smul_real hg

section FinDimProd
variable {F₁ F₂ : Type*} [AddCommGroup F₁] [Module ℝ F₁] [FiniteDimensional ℝ F₁]
  [AddCommGroup F₂] [Module ℝ F₂] [FiniteDimensional ℝ F₂]

/-- First projection of a product of real vector spaces preserves `IsRealPolyMap`. -/
theorem IsRealPolyMap.fst {f : E → F₁ × F₂} (hf : IsRealPolyMap f) :
    IsRealPolyMap (fun x ↦ (f x).1) := (IsRealPolyMap.of_linearMap (LinearMap.fst ℝ F₁ F₂)).comp hf

/-- Second projection of a product of real vector spaces preserves `IsRealPolyMap`. -/
theorem IsRealPolyMap.snd {f : E → F₁ × F₂} (hf : IsRealPolyMap f) :
    IsRealPolyMap (fun x ↦ (f x).2) := (IsRealPolyMap.of_linearMap (LinearMap.snd ℝ F₁ F₂)).comp hf

/-- Pairing of real polynomial maps into finite-dimensional spaces is a real polynomial map. -/
theorem IsRealPolyMap.prodMk {f : E → F₁} {g : E → F₂}
    (hf : IsRealPolyMap f) (hg : IsRealPolyMap g) : IsRealPolyMap (fun x ↦ (f x, g x)) := by
  have heq : (fun x ↦ (f x, g x)) =
      fun x ↦ LinearMap.inl ℝ F₁ F₂ (f x) + LinearMap.inr ℝ F₁ F₂ (g x) := by ext x <;> simp
  rw [heq]
  exact ((IsRealPolyMap.of_linearMap (LinearMap.inl ℝ F₁ F₂)).comp hf).add
    ((IsRealPolyMap.of_linearMap (LinearMap.inr ℝ F₁ F₂)).comp hg)

private lemma IsRealPolyMap.bilinear {G : Type*} [AddCommGroup G] [Module ℝ G]
    [FiniteDimensional ℝ G] (B : F₁ →ₗ[ℝ] F₂ →ₗ[ℝ] G) {f : E → F₁} {g : E → F₂}
    (hf : IsRealPolyMap f) (hg : IsRealPolyMap g) : IsRealPolyMap (fun x ↦ B (f x) (g x)) := by
  let b₁ := Module.finBasis ℝ F₁; let b₂ := Module.finBasis ℝ F₂
  have heq : (fun x ↦ B (f x) (g x)) = fun x ↦ ∑ i, ∑ j,
      (b₁.equivFun (f x) i * b₂.equivFun (g x) j) • B (b₁ i) (b₂ j) := by
    ext x; conv_lhs => rw [← b₁.sum_equivFun (f x), ← b₂.sum_equivFun (g x)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
  rw [heq]
  refine IsRealPolyMap.sum Finset.univ fun i _ ↦ IsRealPolyMap.sum Finset.univ fun j _ ↦ ?_
  have hc₁ := (IsRealPolyMap.of_linearMap ((LinearMap.proj i).comp b₁.equivFun.toLinearMap)).comp hf
  have hc₂ := (IsRealPolyMap.of_linearMap ((LinearMap.proj j).comp b₂.equivFun.toLinearMap)).comp hg
  exact (hc₁.mul_real hc₂).smul_real (IsRealPolyMap.const _)

end FinDimProd

/-- Finite tuple of real polynomial maps into finite-dimensional spaces is a real polynomial map. -/
theorem IsRealPolyMap.pi {ι : Type*} [Finite ι] {F : ι → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)] [∀ i, FiniteDimensional ℝ (F i)]
    {f : ∀ i, E → F i} (hf : ∀ i, IsRealPolyMap (f i)) : IsRealPolyMap (fun x i ↦ f i x) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have heq : (fun x i ↦ f i x) = fun x ↦ ∑ i : ι, LinearMap.single ℝ F i (f i x) := by
    ext x j; simp [Finset.sum_apply]
  rw [heq]
  exact IsRealPolyMap.sum Finset.univ fun i _ ↦
    (IsRealPolyMap.of_linearMap (LinearMap.single ℝ F i)).comp (hf i)

section RCLikeClosure
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Scalar multiplication over `[RCLike 𝕜]` preserves `IsRealPolyMap` into finite-dimensional
spaces. -/
theorem IsRealPolyMap.smul {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] [FiniteDimensional ℝ F] {c : E → 𝕜} {f : E → F}
    (hc : IsRealPolyMap c) (hf : IsRealPolyMap f) : IsRealPolyMap (fun x ↦ c x • f x) := by
  refine IsRealPolyMap.bilinear ⟨⟨fun a ↦ ⟨⟨fun v ↦ a • v, smul_add a⟩, fun r v ↦ ?_⟩,
    fun a b ↦ ?_⟩, fun r a ↦ ?_⟩ hc hf
  · rw [RingHom.id_apply, smul_comm]
  · ext v; exact add_smul a b v
  · ext v; exact smul_assoc r a v

/-- Pointwise multiplication in `[RCLike 𝕜]` preserves `IsRealPolyMap`. -/
theorem IsRealPolyMap.mul {f g : E → 𝕜} (hf : IsRealPolyMap f) (hg : IsRealPolyMap g) :
    IsRealPolyMap (fun x ↦ f x * g x) := IsRealPolyMap.bilinear (LinearMap.mul ℝ 𝕜) hf hg

private lemma IsRealPolyMap.finsetProd {ι : Type*} (s : Finset ι) {f : ι → E → 𝕜}
    (hf : ∀ i ∈ s, IsRealPolyMap (f i)) : IsRealPolyMap (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsRealPolyMap.const 1
  | insert a s has ih =>
    simp only [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Conjugation `star` in `[RCLike 𝕜]` preserves `IsRealPolyMap`. -/
theorem IsRealPolyMap.star {f : E → 𝕜} (hf : IsRealPolyMap f) :
    IsRealPolyMap (fun x ↦ Star.star (f x)) :=
  (IsRealPolyMap.of_linearMap (@RCLike.conjCLE 𝕜 _).toLinearMap).comp hf

/-- Assembling a matrix over `[RCLike 𝕜]` from entrywise real polynomial maps is polynomial. -/
theorem IsRealPolyMap.matrixOf {ι κ : Type*} [Finite ι] [Finite κ] {f : ι → κ → E → 𝕜}
    (hf : ∀ i j, IsRealPolyMap (f i j)) : IsRealPolyMap (fun x ↦ Matrix.of fun i j ↦ f i j x) :=
  IsRealPolyMap.pi fun i ↦ IsRealPolyMap.pi fun j ↦ hf i j

/-- Extracting entry `(i, j)` of a matrix-valued real polynomial map is polynomial. -/
theorem IsRealPolyMap.matrixApply {ι κ : Type*} [Finite ι] [Finite κ] {M : E → Matrix ι κ 𝕜}
    (hM : IsRealPolyMap M) (i : ι) (j : κ) : IsRealPolyMap (fun x ↦ M x i j) :=
  (IsRealPolyMap.of_linearMap ⟨⟨fun A ↦ A i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩).comp hM

/-- Matrix multiplication over `[RCLike 𝕜]` preserves `IsRealPolyMap`. -/
theorem IsRealPolyMap.matrixMul {ι κ μ : Type*} [Finite ι] [Fintype κ] [Finite μ]
    {M : E → Matrix ι κ 𝕜} {N : E → Matrix κ μ 𝕜} (hM : IsRealPolyMap M) (hN : IsRealPolyMap N) :
    IsRealPolyMap (fun x ↦ M x * N x) :=
  IsRealPolyMap.matrixOf fun i j ↦
    IsRealPolyMap.sum Finset.univ fun k _ ↦ (hM.matrixApply i k).mul (hN.matrixApply k j)

/-- Matrix conjugate transpose `Mᴴ` over `[RCLike 𝕜]` preserves `IsRealPolyMap`. -/
theorem IsRealPolyMap.matrixConjTranspose {ι κ : Type*} [Finite ι] [Finite κ]
    {M : E → Matrix ι κ 𝕜} (hM : IsRealPolyMap M) : IsRealPolyMap (fun x ↦ (M x)ᴴ) :=
  IsRealPolyMap.matrixOf fun i j ↦ (hM.matrixApply j i).star

/-- Horizontal 2-block concatenation `blockCols2` preserves `IsRealPolyMap`. -/
theorem IsRealPolyMap.blockCols2 {ℓ n₁ n₂ : ℕ}
    {M₁ : E → Matrix (Fin ℓ) (Fin n₁) 𝕜} {M₂ : E → Matrix (Fin ℓ) (Fin n₂) 𝕜}
    (hM₁ : IsRealPolyMap M₁) (hM₂ : IsRealPolyMap M₂) :
    IsRealPolyMap (fun x ↦ Papers.arxiv_2302_05156.blockCols2 (M₁ x) (M₂ x)) :=
  IsRealPolyMap.matrixOf fun i j ↦ by
    obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;>
      [simpa using hM₁.matrixApply i j₁; simpa using hM₂.matrixApply i j₂]

/-- Horizontal 3-block concatenation `blockCols3` preserves `IsRealPolyMap`. -/
theorem IsRealPolyMap.blockCols3 {ℓ n₁ n₂ n₃ : ℕ} {M₁ : E → Matrix (Fin ℓ) (Fin n₁) 𝕜}
    {M₂ : E → Matrix (Fin ℓ) (Fin n₂) 𝕜} {M₃ : E → Matrix (Fin ℓ) (Fin n₃) 𝕜}
    (hM₁ : IsRealPolyMap M₁) (hM₂ : IsRealPolyMap M₂) (hM₃ : IsRealPolyMap M₃) :
    IsRealPolyMap (fun x ↦ Papers.arxiv_2302_05156.blockCols3 (M₁ x) (M₂ x) (M₃ x)) := by
  simp only [blockCols3_def]; exact (hM₁.blockCols2 hM₂).blockCols2 hM₃

/-- Determinant of a square matrix over `[RCLike 𝕜]` preserves `IsRealPolyMap`. -/
theorem IsRealPolyMap.matrixDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : E → Matrix ι ι 𝕜} (hM : IsRealPolyMap M) : IsRealPolyMap (fun x ↦ (M x).det) := by
  have heq : (fun x ↦ (M x).det) =
      fun x ↦ ∑ τ : Equiv.Perm ι, ((Equiv.Perm.sign τ : ℤ) : ℝ) • ∏ j : ι, M x (τ j) j := by
    ext x; rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  rw [heq]; exact IsRealPolyMap.sum Finset.univ fun τ _ ↦ (IsRealPolyMap.const _).smul_real
    (IsRealPolyMap.finsetProd Finset.univ fun j _ ↦ hM.matrixApply (τ j) j)

/-- Order-`d` minor `matrixMinor σ π (M x)` over `[RCLike 𝕜]` preserves `IsRealPolyMap`. -/
theorem IsRealPolyMap.matrixMinor {d ℓ n : ℕ} (σ : Fin d ↪o Fin ℓ) (π : Fin d ↪o Fin n)
    {M : E → Matrix (Fin ℓ) (Fin n) 𝕜} (hM : IsRealPolyMap M) :
    IsRealPolyMap (fun x ↦ Papers.arxiv_2302_05156.matrixMinor σ π (M x)) := by
  simp only [matrixMinor_def]
  exact (IsRealPolyMap.matrixOf fun i j ↦ hM.matrixApply (σ i) (π j)).matrixDet

/-- Coefficient `r` of `Polynomial.C (f x)` is a real polynomial map. -/
theorem IsRealPolyMap.polyCoeff_C {f : E → 𝕜} (hf : IsRealPolyMap f) (r : ℕ) :
    IsRealPolyMap (fun x ↦ (Polynomial.C (f x)).coeff r) := by
  rcases r with _ | r <;> [simpa using hf; simpa using IsRealPolyMap.const 0]

private lemma IsRealPolyMap.polyCoeff_finsetProd {ι : Type*} (s : Finset ι) {p : ι → E → 𝕜[X]}
    (hp : ∀ i ∈ s, ∀ k : ℕ, IsRealPolyMap (fun x ↦ (p i x).coeff k)) :
    ∀ r : ℕ, IsRealPolyMap (fun x ↦ (∏ i ∈ s, p i x).coeff r) := by
  classical
  induction s using Finset.induction with
  | empty => intro r; simp only [Finset.prod_empty]; exact IsRealPolyMap.const _
  | insert a s has ih =>
    intro r; simp only [Finset.prod_insert has, Polynomial.coeff_mul]
    exact IsRealPolyMap.sum (Finset.antidiagonal r) fun kl _ ↦
      (hp a (Finset.mem_insert_self a s) kl.1).mul
        (ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)) kl.2)

/-- Every coefficient `(matrixMinor σ π (M x)).coeff r` is polynomial when entry coefficients are.
-/
theorem IsRealPolyMap.polyCoeff_matrixMinor {d ℓ n : ℕ} (σ : Fin d ↪o Fin ℓ) (π : Fin d ↪o Fin n)
    {M : E → Matrix (Fin ℓ) (Fin n) 𝕜[X]}
    (hM : ∀ (i : Fin ℓ) (j : Fin n) (k : ℕ), IsRealPolyMap (fun x ↦ (M x i j).coeff k)) (r : ℕ) :
    IsRealPolyMap (fun x ↦ (Papers.arxiv_2302_05156.matrixMinor σ π (M x)).coeff r) := by
  have heq : (fun x ↦ (Papers.arxiv_2302_05156.matrixMinor σ π (M x)).coeff r) =
      fun x ↦ ∑ τ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign τ : ℤ) : ℝ) • (∏ j : Fin d, M x (σ (τ j)) (π j)).coeff r := by
    ext x; rw [matrixMinor_eq_sum_perm, poly_sum_coeff]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  rw [heq]; exact IsRealPolyMap.sum Finset.univ fun τ _ ↦ (IsRealPolyMap.const _).smul_real
    (IsRealPolyMap.polyCoeff_finsetProd Finset.univ (fun j _ k ↦ hM (σ (τ j)) (π j) k) r)

/-- Entrywise polynomial coefficients of `daePencilPoly (fE x) (fA x) (fB x)` are polynomial. -/
theorem IsRealPolyMap.polyCoeff_daePencilPoly {ℓ n m : ℕ}
    {fE fA : E → Matrix (Fin ℓ) (Fin n) 𝕜} {fB : E → Matrix (Fin ℓ) (Fin m) 𝕜}
    (hE : IsRealPolyMap fE) (hA : IsRealPolyMap fA) (hB : IsRealPolyMap fB)
    (i : Fin ℓ) (j : Fin (n + m)) (r : ℕ) :
    IsRealPolyMap (fun x ↦ (daePencilPoly (fE x) (fA x) (fB x) i j).coeff r) := by
  simp only [daePencilPoly_def]; obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j
  · simp only [finSumFinEquiv_apply_left, blockCols2_apply_castAdd, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Polynomial.coeff_sub]
    refine IsRealPolyMap.sub ?_ ((hA.matrixApply i j₁).polyCoeff_C r)
    rcases r with _ | _ | r <;> [simpa using .const 0;
      simpa [Polynomial.coeff_X_mul] using hE.matrixApply i j₁;
      simpa [Polynomial.coeff_X_mul] using .const 0]
  · simp only [finSumFinEquiv_apply_right, blockCols2_apply_natAdd, Matrix.map_apply]
    exact (hB.matrixApply i j₂).polyCoeff_C r

/-- `(Polynomial.sylvester (p x) (q x) d₁ d₂).det` is polynomial when all coefficients are. -/
theorem IsRealPolyMap.sylvesterDet {p q : E → 𝕜[X]}
    (hp : ∀ r : ℕ, IsRealPolyMap (fun x ↦ (p x).coeff r))
    (hq : ∀ r : ℕ, IsRealPolyMap (fun x ↦ (q x).coeff r)) (d₁ d₂ : ℕ) :
    IsRealPolyMap (fun x ↦ (Polynomial.sylvester (p x) (q x) d₁ d₂).det) := by
  refine (IsRealPolyMap.matrixOf fun i j ↦ ?_).matrixDet
  induction j using Fin.addCases with
  | left j₁ => simp only [Fin.addCases_left]; split_ifs <;> [exact hq _; exact .const 0]
  | right j₂ => simp only [Fin.addCases_right]; split_ifs <;> [exact hp _; exact .const 0]

end RCLikeClosure
end RealPolyClosure

/-- Coordinate independence: a map between finite-dimensional real vector spaces is a real
polynomial map iff its coordinate expression in any fixed pair of coordinate isomorphisms `φ, ψ`
is given by real multivariate polynomials. -/
theorem isRealPolyMap_iff_of_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    {n m : ℕ} (φ : E ≃ₗ[ℝ] (Fin n → ℝ)) (ψ : F ≃ₗ[ℝ] (Fin m → ℝ)) {f : E → F} :
    IsRealPolyMap f ↔ ∃ p : Fin m → MvPolynomial (Fin n) ℝ,
      ∀ x : E, ψ (f x) = fun j ↦ MvPolynomial.eval (φ x) (p j) := by
  refine ⟨fun h ↦ (isRealPolyMap_def f ▸ h) n m φ ψ, fun ⟨p, hp⟩ ↦ ?_⟩
  have hcomp : f = fun x ↦ ψ.symm (fun j ↦ MvPolynomial.eval (φ x) (p j)) := by
    funext x; apply ψ.injective; rw [ψ.apply_symm_apply, hp x]
  rw [hcomp]
  have hcoord (i : Fin n) : IsRealPolyMap (fun x : E ↦ φ x i) :=
    IsRealPolyMap.of_linearMap ((LinearMap.proj i).comp φ.toLinearMap)
  have heval (q : MvPolynomial (Fin n) ℝ) :
      IsRealPolyMap (fun x : E ↦ MvPolynomial.eval (φ x) q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simpa using IsRealPolyMap.const a
    | add q₁ q₂ ih₁ ih₂ => simpa only [map_add] using ih₁.add ih₂
    | mul_X q₁ i ih => simpa only [map_mul, MvPolynomial.eval_X] using ih.mul_real (hcoord i)
  exact (IsRealPolyMap.of_linearMap ψ.symm.toLinearMap).comp (IsRealPolyMap.pi fun j ↦ heval (p j))

-- Non-vacuity and sharpness witnesses for `IsRealPolyMap`.
example : IsRealPolyMap (fun x : ℝ ↦ x * x) := IsRealPolyMap.id.mul_real IsRealPolyMap.id

example : ¬ IsRealPolyMap (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) := by
  intro hf
  rw [isRealPolyMap_def] at hf
  let e : ℝ ≃ₗ[ℝ] (Fin 1 → ℝ) := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  obtain ⟨p, hp⟩ := hf 1 1 e e
  let q : ℝ[X] := MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) (p 0)
  have hq (x : ℝ) : q.eval x = if x = 0 then 1 else 0 := by
    have h1 : (if x = 0 then (1 : ℝ) else 0) = MvPolynomial.eval (e x) (p 0) := by
      simpa [e] using congrFun (hp x) 0
    rw [h1]; simp only [q]
    induction p 0 using MvPolynomial.induction_on with
    | C a => simp
    | add r₁ r₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X r i ih =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; simp [e, ih]
  have hq0 : q = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ :=
      (Set.infinite_univ.sdiff (Set.toFinite ({(0 : ℝ)} ∪ (q.roots.toFinset : Set ℝ)))).nonempty
    have hx0 : x ≠ 0 := fun h ↦ hx.2 (Or.inl h)
    have hxr : x ∉ q.roots.toFinset := fun h ↦ hx.2 (Or.inr h)
    have hroot : q.IsRoot x := by simp [Polynomial.IsRoot, hq x, hx0]
    exact hxr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot))
  have h0 := hq 0
  simp [hq0] at h0

/-! ### Bridge to `IsAlgebraicSetVS` and `IsZariskiOpenVS` -/

section ZariskiBridge
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Zero locus `{x : E | f x = 0}` of a real polynomial map is an algebraic set. -/
theorem IsRealPolyMap.isAlgebraicSetVS_eq_zero {F : Type*}
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] {f : E → F} (hf : IsRealPolyMap f) :
    IsAlgebraicSetVS { x : E | f x = 0 } := by
  let φ : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFun
  let ψ : F ≃ₗ[ℝ] (Fin (Module.finrank ℝ F) → ℝ) := (Module.finBasis ℝ F).equivFun
  obtain ⟨p, hp⟩ := hf
  refine isAlgebraicSetVS_iff.mpr ⟨_, φ, isAlgebraicSet_iff.mpr ⟨_, p, ?_⟩⟩
  ext y; simp only [Set.mem_image, Set.mem_iInter]
  refine ⟨fun ⟨x, hx0, hxy⟩ j ↦ ?_, fun hy ↦ ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩⟩
  · subst hxy; have hx : f x = 0 := hx0
    have hψ : ψ (f x) j = 0 := by simp [hx]
    rwa [congrFun (hp x) j] at hψ
  · change f (φ.symm y) = 0; apply ψ.injective
    rw [map_zero, hp (φ.symm y), φ.apply_symm_apply]; ext j; exact hy j

/-- Nonvanishing locus `{x : E | f x ≠ 0}` of a real polynomial map is Zariski-open. -/
theorem IsRealPolyMap.isZariskiOpenVS_ne_zero {F : Type*}
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] {f : E → F} (hf : IsRealPolyMap f) :
    IsZariskiOpenVS { x : E | f x ≠ 0 } := by
  rw [isZariskiOpenVS_iff, show ({ x : E | f x ≠ 0 } : Set E)ᶜ = { x : E | f x = 0 } by ext; simp]
  exact hf.isAlgebraicSetVS_eq_zero

/-- Finite union `{x : E | ∃ i : ι, f i x ≠ 0}` of nonvanishing loci is Zariski-open. -/
theorem IsRealPolyMap.isZariskiOpenVS_exists_ne_zero {F ι : Type*} [Finite ι]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    {f : ι → E → F} (hf : ∀ i : ι, IsRealPolyMap (f i)) :
    IsZariskiOpenVS { x : E | ∃ i : ι, f i x ≠ 0 } := by
  rw [isZariskiOpenVS_iff, show ({ x : E | ∃ i : ι, f i x ≠ 0 } : Set E)ᶜ =
    { x : E | (fun i : ι ↦ f i x) = 0 } by ext; simp [funext_iff]]
  exact (IsRealPolyMap.pi hf).isAlgebraicSetVS_eq_zero

/-- Rank lower bound locus `{x : E | d ≤ (M x).rank}` of a matrix polynomial map is Zariski-open. -/
theorem IsRealPolyMap.isZariskiOpenVS_le_rank {𝕜 : Type*} [RCLike 𝕜] {ℓ n : ℕ}
    {M : E → Matrix (Fin ℓ) (Fin n) 𝕜} (hM : IsRealPolyMap M) (d : ℕ) :
    IsZariskiOpenVS { x : E | d ≤ (M x).rank } := by
  rw [show { x : E | d ≤ (M x).rank } = { x : E | ∃ p : (Fin d ↪o Fin ℓ) × (Fin d ↪o Fin n),
    Papers.arxiv_2302_05156.matrixMinor p.1 p.2 (M x) ≠ 0 } by
      ext; simp [le_rank_iff_exists_matrixMinor_ne_zero, Prod.exists]]
  exact IsRealPolyMap.isZariskiOpenVS_exists_ne_zero fun p ↦ hM.matrixMinor p.1 p.2

/-- Full-rank locus `{x : E | (M x).rank = min ℓ n}` of a matrix polynomial map is Zariski-open. -/
theorem IsRealPolyMap.isZariskiOpenVS_rank_eq_min {𝕜 : Type*} [RCLike 𝕜] {ℓ n : ℕ}
    {M : E → Matrix (Fin ℓ) (Fin n) 𝕜} (hM : IsRealPolyMap M) :
    IsZariskiOpenVS { x : E | (M x).rank = min ℓ n } := by
  rw [show { x : E | (M x).rank = min ℓ n } = { x : E | min ℓ n ≤ (M x).rank } by
    ext; simp [rank_eq_min_iff_exists_matrixMinor_ne_zero, le_rank_iff_exists_matrixMinor_ne_zero]]
  exact hM.isZariskiOpenVS_le_rank (min ℓ n)

end ZariskiBridge

end Papers.arxiv_2302_05156
