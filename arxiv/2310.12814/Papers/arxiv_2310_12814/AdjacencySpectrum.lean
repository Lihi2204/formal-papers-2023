module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Sonar, Satyam Guragain, Ravi
   Srivastava, "On Spectrum of Neighbourhood Corona Product of Signed Graphs", arXiv:2310.12814v1,
   https://arxiv.org/abs/2310.12814v1, DOI: https://doi.org/10.1007/978-981-97-6798-4_7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12814.Basic

/-!
# Adjacency Spectrum of Neighbourhood Corona Products of Signed Graphs

This module formalizes the signed adjacency (`A`-spectrum) coronal, characteristic polynomial,
spectral decomposition, and cospectrality results for the neighbourhood corona product
`Γ₁ * Γ₂` from Bishal Sonar, Satyam Guragain, and Ravi Srivastava, *On Spectrum of
Neighbourhood Corona Product of Signed Graphs* (`arXiv:2310.12814v1`, Section 2.2.1):

1. **Net-regular, co-regular, and star-graph adjacency coronals**: closed-form `RatFunc F`
   coronals for `k`-net-regular signed graphs with constant marking, `(r, k)`-co-regular signed
   graphs with canonical marking, and signed stars `K_{1,n}` with canonical marking.
2. **Adjacency characteristic polynomial of `Γ₁ * Γ₂`**: the unconditional `RatFunc F`
   Schur-complement identity and its specialization under mark consistency
   `IsMarkConsistent G₁ σ₁ μ₁` (both for arbitrary splitting `α` and for `eigenvalues₀` over `ℝ`).
3. **Co-regular second factor specialization**: exact characteristic polynomial factorization and
   `matrixSpectrum` multiset decomposition via `adjCoRegularEigenRootPlus` and
   `adjCoRegularEigenRootMinus`, including the guarantee `1 ≤ p` for the multiplicity `p` of `k`.
4. **Star-graph second factor specialization**: exact characteristic polynomial factorization and
   `matrixSpectrum` multiset decomposition via `starAdjCubic`, together with real-splitting and
   exact root-count (`3`) results for each cubic factor.
5. **Adjacency cospectrality families**: preservation of `AreACospectral` under left
   neighbourhood corona products (assuming `IsMarkConsistent` on the left factors) and right
   neighbourhood corona products (assuming equal `A`-coronals, unconditionally in the first
   factor).

## Main declarations

* `Papers.arxiv_2310_12814.coronal_signedAdjMatrix_of_isNetRegular_const`,
  `Papers.arxiv_2310_12814.coronal_signedAdjMatrix_of_isCoRegular_canonical`,
  `Papers.arxiv_2310_12814.coronal_signedAdjMatrix_starGraph_canonical`
* `Papers.arxiv_2310_12814.algebraMap_charpoly_signedAdjMatrix_nbhdCorona_unconditional`,
  `Papers.arxiv_2310_12814.algebraMap_charpoly_signedAdjMatrix_nbhdCorona_of_charpoly_eq`,
  `Papers.arxiv_2310_12814.algebraMap_charpoly_signedAdjMatrix_nbhdCorona`
* `Papers.arxiv_2310_12814.adjCoRegularEigenRootPlus`,
  `Papers.arxiv_2310_12814.adjCoRegularEigenRootMinus`,
  `Papers.arxiv_2310_12814.one_le_card_filter_eigenvalues₀_eq_of_isNetRegular`,
  `Papers.arxiv_2310_12814.charpoly_signedAdjMatrix_nbhdCorona_of_isCoRegular`,
  `Papers.arxiv_2310_12814.matrixSpectrum_signedAdjMatrix_nbhdCorona_of_isCoRegular`
* `Papers.arxiv_2310_12814.starAdjCubic`,
  `Papers.arxiv_2310_12814.charpoly_signedAdjMatrix_nbhdCorona_starGraph`,
  `Papers.arxiv_2310_12814.matrixSpectrum_signedAdjMatrix_nbhdCorona_starGraph`,
  `Papers.arxiv_2310_12814.card_roots_starAdjCubic_eq_three`
* `Papers.arxiv_2310_12814.areACospectral_nbhdCorona_left`,
  `Papers.arxiv_2310_12814.areACospectral_nbhdCorona_right`

## Source correspondence

Corresponds to Section 2.2.1 (`A`-spectra of signed graphs) of `arXiv:2310.12814v1`:
the net-regular and star adjacency coronal formulas, the Schur-complement factorization for
`A(Γ₁ * Γ₂)`, the co-regular and star specializations, and `A`-cospectrality preservation.
-/

@[expose] public section

open Finset Function
open scoped Matrix Polynomial Kronecker

namespace Papers.arxiv_2310_12814

/-! ### 1. Signed Adjacency Coronals -/

section AdjCoronals

/-- The signed `A`-coronal of a `k`-net-regular signed graph with constant vertex marking
`μ u = c` equals `|V| / (X - k)` in `RatFunc F`. -/
theorem coronal_signedAdjMatrix_of_isNetRegular_const {V F : Type*} [Fintype V] [DecidableEq V]
    [Field F] {G : SimpleGraph V} [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {k : ℤ}
    (hnet : SimpleGraph.IsNetRegular σ k) {μ : V → ℤˣ} {c : ℤˣ} (hμ : ∀ u, μ u = c) :
    (G.signedAdjMatrix σ F).coronal (fun u ↦ ((μ u : ℤ) : F)) =
      (Fintype.card V : RatFunc F) / (RatFunc.X - RatFunc.C (k : F)) :=
  SimpleGraph.coronal_signedAdjMatrix_of_isNetRegular hnet fun u ↦ by rw [hμ u]

/-- The signed `A`-coronal of an `(r, k)`-co-regular signed graph at its canonical marking equals
`|V| / (X - k)` in `RatFunc F`. -/
theorem coronal_signedAdjMatrix_of_isCoRegular_canonical {V F : Type*} [Fintype V] [DecidableEq V]
    [Field F] {G : SimpleGraph V} [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {r : ℕ} {k : ℤ}
    (hco : SimpleGraph.IsCoRegular σ r k) :
    (G.signedAdjMatrix σ F).coronal (fun u ↦ ((SimpleGraph.canonicalMark σ u : ℤ) : F)) =
      (Fintype.card V : RatFunc F) / (RatFunc.X - RatFunc.C (k : F)) :=
  SimpleGraph.coronal_signedAdjMatrix_of_isCoRegular hco

/-- The signed `A`-coronal of a signed star `K_{1,n}` (`|V| = n + 1`, center `v₁`) at its
canonical marking equals `((n + 1) X + 2 n μ(v₁)) / (X ^ 2 - n)` in `RatFunc F`. -/
theorem coronal_signedAdjMatrix_starGraph_canonical {V F : Type*} [Fintype V] [DecidableEq V]
    [Field F] {n : ℕ} (hcard : Fintype.card V = n + 1) (v₁ : V)
    (σ : (SimpleGraph.starGraph v₁).EdgeLabeling ℤˣ) :
    ((SimpleGraph.starGraph v₁).signedAdjMatrix σ F).coronal
        (fun u ↦ ((SimpleGraph.canonicalMark σ u : ℤ) : F)) =
      ((n + 1 : RatFunc F) * RatFunc.X +
        2 * (n : RatFunc F) * RatFunc.C ((SimpleGraph.canonicalMark σ v₁ : ℤ) : F)) /
        (RatFunc.X ^ 2 - (n : RatFunc F)) :=
  SimpleGraph.coronal_signedAdjMatrix_starGraph_canonicalMark hcard v₁ σ

end AdjCoronals

/-! ### 2. Adjacency Characteristic Polynomial of `Γ₁ * Γ₂` -/

section NbhdCoronaCharpoly

private lemma charpoly_eq_prod_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    M.charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (hM.eigenvalues₀ i)) := by
  have h1 : M.charpoly = (M.charpoly.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    simpa [M.charpoly_monic.leadingCoeff] using hM.splits_charpoly.eq_prod_roots
  rw [h1, hM.roots_charpoly_eq_eigenvalues₀, Multiset.map_map]
  rfl

/-- Unconditional Schur-complement formula over `RatFunc F` for the signed adjacency
characteristic polynomial of `nbhdCoronaGraph G₁ G₂`. -/
theorem algebraMap_charpoly_signedAdjMatrix_nbhdCorona_unconditional
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    (F : Type*) [Field F] :
    algebraMap F[X] (RatFunc F)
      (((nbhdCoronaGraph G₁ G₂).signedAdjMatrix
        (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) F).charpoly) =
      (algebraMap F[X] (RatFunc F) (G₂.signedAdjMatrix σ₂ F).charpoly) ^ Fintype.card V₁ *
        ((RatFunc.X : RatFunc F) • (1 : Matrix V₁ V₁ (RatFunc F)) -
          (G₁.signedAdjMatrix σ₁ F).map (RatFunc.C (K := F)) -
          (G₂.signedAdjMatrix σ₂ F).coronal (fun v ↦ ((μ₂ v : ℤ) : F)) •
            ((SimpleGraph.signDiagMatrix μ₁ F * G₁.adjMatrix F) *
              (G₁.adjMatrix F * SimpleGraph.signDiagMatrix μ₁ F)).map
              (RatFunc.C (K := F))).det := by
  rw [signedAdjMatrix_nbhdCorona]
  have hz : G₂.signedAdjMatrix σ₂ F ⊗ₖ (1 : Matrix V₁ V₁ F) =
      (G₂.signedAdjMatrix σ₂ F + (0 : F) • (1 : Matrix V₂ V₂ F)) ⊗ₖ (1 : Matrix V₁ V₁ F) := by
    simp
  rw [hz, algebraMap_charpoly_fromBlocks_kron_add_smul_one, shiftRatFunc_zero_apply,
    shiftRatFunc_zero_apply]

/-- Adjacency characteristic polynomial formula in `RatFunc F` for `nbhdCoronaGraph G₁ G₂` under
mark consistency `IsMarkConsistent G₁ σ₁ μ₁` whenever `(G₁.signedAdjMatrix σ₁ F).charpoly`
splits over `α : Fin (Fintype.card V₁) → F`. -/
theorem algebraMap_charpoly_signedAdjMatrix_nbhdCorona_of_charpoly_eq
    {V₁ V₂ F : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Field F]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ} {μ₂ : V₂ → ℤˣ}
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) (α : Fin (Fintype.card V₁) → F)
    (hchar : (G₁.signedAdjMatrix σ₁ F).charpoly =
      ∏ i : Fin (Fintype.card V₁), (Polynomial.X - Polynomial.C (α i))) :
    algebraMap F[X] (RatFunc F)
      (((nbhdCoronaGraph G₁ G₂).signedAdjMatrix
        (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) F).charpoly) =
      (algebraMap F[X] (RatFunc F) (G₂.signedAdjMatrix σ₂ F).charpoly) ^ Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁),
          (RatFunc.X - RatFunc.C (α i) -
            (G₂.signedAdjMatrix σ₂ F).coronal (fun v ↦ ((μ₂ v : ℤ) : F)) *
              RatFunc.C (α i) ^ 2) := by
  rw [algebraMap_charpoly_signedAdjMatrix_nbhdCorona_unconditional, hμ₁.offDiag_mul F]
  have hsq : ((G₁.signedAdjMatrix σ₁ F) ^ 2).map (RatFunc.C (K := F)) =
      ((G₁.signedAdjMatrix σ₁ F).map (RatFunc.C (K := F))) ^ 2 := by
    rw [sq, sq, Matrix.map_mul]
  rw [hsq]
  have hmat :
      (RatFunc.X : RatFunc F) • (1 : Matrix V₁ V₁ (RatFunc F)) -
          (G₁.signedAdjMatrix σ₁ F).map (RatFunc.C (K := F)) -
          (G₂.signedAdjMatrix σ₂ F).coronal (fun v ↦ ((μ₂ v : ℤ) : F)) •
            ((G₁.signedAdjMatrix σ₁ F).map (RatFunc.C (K := F))) ^ 2 =
        (RatFunc.X : RatFunc F) • (1 : Matrix V₁ V₁ (RatFunc F)) +
          (-1 : RatFunc F) • (G₁.signedAdjMatrix σ₁ F).map (RatFunc.C (K := F)) +
          (-(G₂.signedAdjMatrix σ₂ F).coronal (fun v ↦ ((μ₂ v : ℤ) : F))) •
            ((G₁.signedAdjMatrix σ₁ F).map (RatFunc.C (K := F))) ^ 2 := by
    simp [sub_eq_add_neg, neg_smul, add_assoc]
  rw [hmat, Matrix.det_quad_poly_ratFunc_of_charpoly_eq (G₁.signedAdjMatrix σ₁ F) α hchar]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring

/-- Adjacency characteristic polynomial formula in `RatFunc ℝ` for `nbhdCoronaGraph G₁ G₂` under
mark consistency `IsMarkConsistent G₁ σ₁ μ₁`, expressed via the real Hermitian eigenvalues
`α = (G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀`. -/
theorem algebraMap_charpoly_signedAdjMatrix_nbhdCorona
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ} {μ₂ : V₂ → ℤˣ}
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) :
    algebraMap ℝ[X] (RatFunc ℝ)
      (((nbhdCoronaGraph G₁ G₂).signedAdjMatrix
        (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) ℝ).charpoly) =
      (algebraMap ℝ[X] (RatFunc ℝ) (G₂.signedAdjMatrix σ₂ ℝ).charpoly) ^ Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁),
          (RatFunc.X -
            RatFunc.C ((G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀ i) -
            (G₂.signedAdjMatrix σ₂ ℝ).coronal (fun v ↦ ((μ₂ v : ℤ) : ℝ)) *
              RatFunc.C ((G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀ i) ^ 2) :=
  algebraMap_charpoly_signedAdjMatrix_nbhdCorona_of_charpoly_eq hμ₁ _
    (charpoly_eq_prod_eigenvalues₀ (G₁.isHermitian_signedAdjMatrix σ₁ ℝ))

end NbhdCoronaCharpoly

/-! ### 3. Co-Regular Second Factor Specialization -/

section CoRegularSpecialization

/-- Larger root `(α + k + √((α - k)² + 4 n₂ α²)) / 2` of the quadratic factor
`(x - α)(x - k) - n₂ α² = 0` arising when the second factor is `(r, k)`-co-regular on `n₂`
vertices. -/
noncomputable def adjCoRegularEigenRootPlus (k : ℤ) (n₂ : ℕ) (α : ℝ) : ℝ :=
  (α + k + Real.sqrt ((α - k) ^ 2 + 4 * n₂ * α ^ 2)) / 2

/-- Definitional expansion of `adjCoRegularEigenRootPlus`. -/
theorem adjCoRegularEigenRootPlus_def (k : ℤ) (n₂ : ℕ) (α : ℝ) :
    adjCoRegularEigenRootPlus k n₂ α =
      (α + k + Real.sqrt ((α - k) ^ 2 + 4 * n₂ * α ^ 2)) / 2 :=
  rfl

/-- Smaller root `(α + k - √((α - k)² + 4 n₂ α²)) / 2` of the quadratic factor
`(x - α)(x - k) - n₂ α² = 0` arising when the second factor is `(r, k)`-co-regular on `n₂`
vertices. -/
noncomputable def adjCoRegularEigenRootMinus (k : ℤ) (n₂ : ℕ) (α : ℝ) : ℝ :=
  (α + k - Real.sqrt ((α - k) ^ 2 + 4 * n₂ * α ^ 2)) / 2

/-- Definitional expansion of `adjCoRegularEigenRootMinus`. -/
theorem adjCoRegularEigenRootMinus_def (k : ℤ) (n₂ : ℕ) (α : ℝ) :
    adjCoRegularEigenRootMinus k n₂ α =
      (α + k - Real.sqrt ((α - k) ^ 2 + 4 * n₂ * α ^ 2)) / 2 :=
  rfl

/-- Sum of `adjCoRegularEigenRootPlus` and `adjCoRegularEigenRootMinus`. -/
theorem adjCoRegularEigenRootPlus_add_adjCoRegularEigenRootMinus (k : ℤ) (n₂ : ℕ) (α : ℝ) :
    adjCoRegularEigenRootPlus k n₂ α + adjCoRegularEigenRootMinus k n₂ α = α + k := by
  rw [adjCoRegularEigenRootPlus_def, adjCoRegularEigenRootMinus_def]
  ring

/-- Product of `adjCoRegularEigenRootPlus` and `adjCoRegularEigenRootMinus`. -/
theorem adjCoRegularEigenRootPlus_mul_adjCoRegularEigenRootMinus (k : ℤ) (n₂ : ℕ) (α : ℝ) :
    adjCoRegularEigenRootPlus k n₂ α * adjCoRegularEigenRootMinus k n₂ α =
      α * k - n₂ * α ^ 2 := by
  have hnonneg : 0 ≤ (α - k) ^ 2 + 4 * (n₂ : ℝ) * α ^ 2 := by positivity
  have hsq : Real.sqrt ((α - k) ^ 2 + 4 * (n₂ : ℝ) * α ^ 2) ^ 2 =
      (α - k) ^ 2 + 4 * (n₂ : ℝ) * α ^ 2 := Real.sq_sqrt hnonneg
  rw [adjCoRegularEigenRootPlus_def, adjCoRegularEigenRootMinus_def]
  linear_combination -hsq / 4

/-- Polynomial factorization `(X - r₊)(X - r₋) = (X - α)(X - k) - n₂ α²` in `ℝ[X]`. -/
theorem X_sub_adjCoRegularEigenRootPlus_mul_X_sub_adjCoRegularEigenRootMinus
    (k : ℤ) (n₂ : ℕ) (α : ℝ) :
    (Polynomial.X - Polynomial.C (adjCoRegularEigenRootPlus k n₂ α)) *
        (Polynomial.X - Polynomial.C (adjCoRegularEigenRootMinus k n₂ α)) =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (k : ℝ)) -
        Polynomial.C ((n₂ : ℝ) * α ^ 2) := by
  have hsum := adjCoRegularEigenRootPlus_add_adjCoRegularEigenRootMinus k n₂ α
  have hmul := adjCoRegularEigenRootPlus_mul_adjCoRegularEigenRootMinus k n₂ α
  have hCsum : Polynomial.C (adjCoRegularEigenRootPlus k n₂ α) +
      Polynomial.C (adjCoRegularEigenRootMinus k n₂ α) =
      Polynomial.C α + Polynomial.C (k : ℝ) := by
    rw [← Polynomial.C_add, hsum, Polynomial.C_add]
  have hCmul : Polynomial.C (adjCoRegularEigenRootPlus k n₂ α) *
      Polynomial.C (adjCoRegularEigenRootMinus k n₂ α) =
      Polynomial.C α * Polynomial.C (k : ℝ) - Polynomial.C ((n₂ : ℝ) * α ^ 2) := by
    rw [← Polynomial.C_mul, hmul, Polynomial.C_sub, Polynomial.C_mul]
  linear_combination -Polynomial.X * hCsum + hCmul

/-- In a nonempty `k`-net-regular signed graph, `k` occurs as an adjacency eigenvalue with
multiplicity at least `1` (witnessed by the all-ones eigenvector). -/
theorem one_le_card_filter_eigenvalues₀_eq_of_isNetRegular {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {k : ℤ}
    (hnet : SimpleGraph.IsNetRegular σ k) :
    1 ≤ ((Finset.univ : Finset (Fin (Fintype.card V))).filter
      fun j ↦ (G.isHermitian_signedAdjMatrix σ ℝ).eigenvalues₀ j = (k : ℝ)).card := by
  let M := G.signedAdjMatrix σ ℝ
  let hM := G.isHermitian_signedAdjMatrix σ ℝ
  have hv : (1 : V → ℝ) ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    intro h0
    have h1 := congrFun h0 v₀
    simp at h1
  have hmul : (Matrix.scalar V (k : ℝ) - M) *ᵥ (1 : V → ℝ) = 0 := by
    ext v
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
      Pi.one_apply, mul_one, M, hnet.signedAdjMatrix_mulVec_one ℝ, Pi.smul_apply, smul_eq_mul,
      sub_self, Pi.zero_apply]
  have hdet : (Matrix.scalar V (k : ℝ) - M).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨1, hv, hmul⟩
  have hroot : M.charpoly.IsRoot (k : ℝ) := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, hdet]
  obtain ⟨j, hj⟩ := (mem_matrixSpectrum_iff hM (k : ℝ)).mp
    ((mem_matrixSpectrum_iff_isRoot M (k : ℝ)).mpr hroot)
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

private lemma ratFunc_X_sub_C_ne_zero {F : Type*} [Field F] (a : F) :
    (RatFunc.X : RatFunc F) - RatFunc.C a ≠ 0 :=
  fun h0 ↦ Polynomial.X_sub_C_ne_zero a
    (RatFunc.algebraMap_injective F (by simpa [RatFunc.algebraMap_eq_C] using h0))

private lemma roots_prod_X_sub_C_image {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).roots = s.val.map f := by
  refine (Polynomial.roots_prod (fun i ↦ Polynomial.X - Polynomial.C (f i)) s
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (f i))).trans ?_
  simp_rw [Polynomial.roots_X_sub_C, Multiset.bind_singleton]

/-- Characteristic polynomial factorization of `A(G₁ * G₂)` when `G₁` is mark-consistent and
`(G₂, σ₂)` is nonempty `(r, k)`-co-regular with constant vertex marking `μ₂ u = c`. -/
theorem charpoly_signedAdjMatrix_nbhdCorona_of_isCoRegular
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ} {μ₂ : V₂ → ℤˣ}
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) {r : ℕ} {k : ℤ} (hco₂ : SimpleGraph.IsCoRegular σ₂ r k)
    {c : ℤˣ} (hμ₂ : ∀ u, μ₂ u = c) :
    let α := (G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀
    let β := (G₂.isHermitian_signedAdjMatrix σ₂ ℝ).eigenvalues₀
    let p := ((Finset.univ : Finset (Fin (Fintype.card V₂))).filter fun j ↦ β j = (k : ℝ)).card
    ((nbhdCoronaGraph G₁ G₂).signedAdjMatrix (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) ℝ).charpoly =
      (Polynomial.X - Polynomial.C (k : ℝ)) ^ (Fintype.card V₁ * (p - 1)) *
        (∏ j ∈ Finset.univ.filter (fun j ↦ β j ≠ (k : ℝ)),
          (Polynomial.X - Polynomial.C (β j))) ^ Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁),
          (Polynomial.X - Polynomial.C (adjCoRegularEigenRootPlus k (Fintype.card V₂) (α i))) *
            (Polynomial.X -
              Polynomial.C (adjCoRegularEigenRootMinus k (Fintype.card V₂) (α i))) := by
  dsimp only
  apply RatFunc.algebraMap_injective ℝ
  set α := (G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀
  set β := (G₂.isHermitian_signedAdjMatrix σ₂ ℝ).eigenvalues₀
  let s_eq := Finset.univ.filter (fun j : Fin (Fintype.card V₂) ↦ β j = (k : ℝ))
  let s_ne := Finset.univ.filter (fun j : Fin (Fintype.card V₂) ↦ β j ≠ (k : ℝ))
  let p := s_eq.card
  have hp : 1 ≤ p := one_le_card_filter_eigenvalues₀_eq_of_isNetRegular hco₂.isNetRegular
  have hchar₂ : (G₂.signedAdjMatrix σ₂ ℝ).charpoly =
      (Polynomial.X - Polynomial.C (k : ℝ)) ^ p *
        ∏ j ∈ s_ne, (Polynomial.X - Polynomial.C (β j)) := by
    rw [charpoly_eq_prod_eigenvalues₀ (G₂.isHermitian_signedAdjMatrix σ₂ ℝ),
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ β j = (k : ℝ))]
    congr 1
    rw [Finset.prod_congr rfl fun j hj ↦ by
        rw [show (G₂.isHermitian_signedAdjMatrix σ₂ ℝ).eigenvalues₀ j = (k : ℝ) from
          (Finset.mem_filter.mp hj).2],
      Finset.prod_const]
  have hpow : (Fintype.card V₁) * p = Fintype.card V₁ * (p - 1) + Fintype.card V₁ := by
    calc Fintype.card V₁ * p = Fintype.card V₁ * (p - 1 + 1) := by rw [Nat.sub_add_cancel hp]
      _ = Fintype.card V₁ * (p - 1) + Fintype.card V₁ := by ring
  have hden : (RatFunc.X : RatFunc ℝ) - RatFunc.C (k : ℝ) ≠ 0 :=
    ratFunc_X_sub_C_ne_zero (k : ℝ)
  rw [algebraMap_charpoly_signedAdjMatrix_nbhdCorona hμ₁,
    coronal_signedAdjMatrix_of_isNetRegular_const hco₂.isNetRegular hμ₂, hchar₂,
    map_mul, mul_pow, map_pow, ← pow_mul, mul_comm p (Fintype.card V₁), hpow, pow_add]
  have hprod_k :
      (algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C (k : ℝ))) ^ Fintype.card V₁ =
        ∏ _i : Fin (Fintype.card V₁), ((RatFunc.X : RatFunc ℝ) - RatFunc.C (k : ℝ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_sub,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [hprod_k]
  have hrearr :
      ((algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C (k : ℝ))) ^
          (Fintype.card V₁ * (p - 1)) *
        (∏ _i : Fin (Fintype.card V₁), ((RatFunc.X : RatFunc ℝ) - RatFunc.C (k : ℝ))) *
        (algebraMap ℝ[X] (RatFunc ℝ)
          (∏ j ∈ s_ne, (Polynomial.X - Polynomial.C (β j)))) ^ Fintype.card V₁) *
        ∏ i : Fin (Fintype.card V₁),
          (RatFunc.X - RatFunc.C (α i) -
            (Fintype.card V₂ : RatFunc ℝ) / (RatFunc.X - RatFunc.C (k : ℝ)) *
              RatFunc.C (α i) ^ 2) =
      (algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C (k : ℝ))) ^
          (Fintype.card V₁ * (p - 1)) *
        (algebraMap ℝ[X] (RatFunc ℝ)
          (∏ j ∈ s_ne, (Polynomial.X - Polynomial.C (β j)))) ^ Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁),
          (((RatFunc.X : RatFunc ℝ) - RatFunc.C (k : ℝ)) *
            (RatFunc.X - RatFunc.C (α i) -
              (Fintype.card V₂ : RatFunc ℝ) / (RatFunc.X - RatFunc.C (k : ℝ)) *
                RatFunc.C (α i) ^ 2)) := by
    rw [Finset.prod_mul_distrib]
    ring
  rw [hrearr]
  simp only [map_mul, map_pow, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← map_mul, X_sub_adjCoRegularEigenRootPlus_mul_X_sub_adjCoRegularEigenRootMinus]
  simp only [map_sub, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_natCast]
  field_simp [hden]

/-- Canonical-marking specialization of `charpoly_signedAdjMatrix_nbhdCorona_of_isCoRegular`. -/
theorem charpoly_signedAdjMatrix_nbhdCorona_of_isCoRegular_canonical
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ}
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) {r : ℕ} {k : ℤ} (hco₂ : SimpleGraph.IsCoRegular σ₂ r k) :
    let α := (G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀
    let β := (G₂.isHermitian_signedAdjMatrix σ₂ ℝ).eigenvalues₀
    let p := ((Finset.univ : Finset (Fin (Fintype.card V₂))).filter fun j ↦ β j = (k : ℝ)).card
    ((nbhdCoronaGraph G₁ G₂).signedAdjMatrix
        (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ (SimpleGraph.canonicalMark σ₂)) ℝ).charpoly =
      (Polynomial.X - Polynomial.C (k : ℝ)) ^ (Fintype.card V₁ * (p - 1)) *
        (∏ j ∈ Finset.univ.filter (fun j ↦ β j ≠ (k : ℝ)),
          (Polynomial.X - Polynomial.C (β j))) ^ Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁),
          (Polynomial.X - Polynomial.C (adjCoRegularEigenRootPlus k (Fintype.card V₂) (α i))) *
            (Polynomial.X -
              Polynomial.C (adjCoRegularEigenRootMinus k (Fintype.card V₂) (α i))) := by
  obtain ⟨v₀⟩ := ‹Nonempty V₂›
  exact charpoly_signedAdjMatrix_nbhdCorona_of_isCoRegular hμ₁ hco₂
    (fun u ↦ hco₂.canonicalMark_eq u v₀)

/-- Exact adjacency spectrum multiset of `nbhdCoronaGraph G₁ G₂` when `G₁` is mark-consistent and
`(G₂, σ₂)` is nonempty `(r, k)`-co-regular with constant vertex marking `μ₂ u = c`. -/
theorem matrixSpectrum_signedAdjMatrix_nbhdCorona_of_isCoRegular
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ} {μ₂ : V₂ → ℤˣ}
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) {r : ℕ} {k : ℤ} (hco₂ : SimpleGraph.IsCoRegular σ₂ r k)
    {c : ℤˣ} (hμ₂ : ∀ u, μ₂ u = c) :
    let α := (G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀
    let β := (G₂.isHermitian_signedAdjMatrix σ₂ ℝ).eigenvalues₀
    let p := ((Finset.univ : Finset (Fin (Fintype.card V₂))).filter fun j ↦ β j = (k : ℝ)).card
    matrixSpectrum
        ((nbhdCoronaGraph G₁ G₂).signedAdjMatrix (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) ℝ) =
      Multiset.replicate (Fintype.card V₁ * (p - 1)) (k : ℝ) +
        Fintype.card V₁ • ((Finset.univ.filter (fun j ↦ β j ≠ (k : ℝ))).val.map β) +
        (Finset.univ.val.map (fun i ↦ adjCoRegularEigenRootPlus k (Fintype.card V₂) (α i)) +
          Finset.univ.val.map
            (fun i ↦ adjCoRegularEigenRootMinus k (Fintype.card V₂) (α i))) := by
  dsimp only
  set α := (G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀
  set β := (G₂.isHermitian_signedAdjMatrix σ₂ ℝ).eigenvalues₀
  let p := ((Finset.univ : Finset (Fin (Fintype.card V₂))).filter fun j ↦ β j = (k : ℝ)).card
  let P₁ : ℝ[X] := (Polynomial.X - Polynomial.C (k : ℝ)) ^ (Fintype.card V₁ * (p - 1))
  let P₂ : ℝ[X] := (∏ j ∈ Finset.univ.filter (fun j ↦ β j ≠ (k : ℝ)),
    (Polynomial.X - Polynomial.C (β j))) ^ Fintype.card V₁
  let P₃ : ℝ[X] := ∏ i : Fin (Fintype.card V₁),
    (Polynomial.X - Polynomial.C (adjCoRegularEigenRootPlus k (Fintype.card V₂) (α i))) *
      (Polynomial.X - Polynomial.C (adjCoRegularEigenRootMinus k (Fintype.card V₂) (α i)))
  have hP₁ : P₁ ≠ 0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hP₂ : P₂ ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _)
  have hP₃ : P₃ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  rw [matrixSpectrum_def,
    charpoly_signedAdjMatrix_nbhdCorona_of_isCoRegular hμ₁ hco₂ hμ₂]
  change (P₁ * P₂ * P₃).roots = _
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hP₁ hP₂) hP₃),
    Polynomial.roots_mul (mul_ne_zero hP₁ hP₂)]
  congr 1
  · congr 1
    · rw [show P₁ = (Polynomial.X - Polynomial.C (k : ℝ)) ^ (Fintype.card V₁ * (p - 1)) from rfl,
        Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
    · simp only [P₂, Polynomial.roots_pow, roots_prod_X_sub_C_image]
  · simp only [P₃, Finset.prod_mul_distrib]
    rw [Polynomial.roots_mul
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)),
      roots_prod_X_sub_C_image, roots_prod_X_sub_C_image]

/-- Canonical-marking specialization of `matrixSpectrum_signedAdjMatrix_nbhdCorona_of_isCoRegular`.
-/
theorem matrixSpectrum_signedAdjMatrix_nbhdCorona_of_isCoRegular_canonical
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ}
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) {r : ℕ} {k : ℤ} (hco₂ : SimpleGraph.IsCoRegular σ₂ r k) :
    let α := (G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀
    let β := (G₂.isHermitian_signedAdjMatrix σ₂ ℝ).eigenvalues₀
    let p := ((Finset.univ : Finset (Fin (Fintype.card V₂))).filter fun j ↦ β j = (k : ℝ)).card
    matrixSpectrum
        ((nbhdCoronaGraph G₁ G₂).signedAdjMatrix
          (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ (SimpleGraph.canonicalMark σ₂)) ℝ) =
      Multiset.replicate (Fintype.card V₁ * (p - 1)) (k : ℝ) +
        Fintype.card V₁ • ((Finset.univ.filter (fun j ↦ β j ≠ (k : ℝ))).val.map β) +
        (Finset.univ.val.map (fun i ↦ adjCoRegularEigenRootPlus k (Fintype.card V₂) (α i)) +
          Finset.univ.val.map
            (fun i ↦ adjCoRegularEigenRootMinus k (Fintype.card V₂) (α i))) := by
  obtain ⟨v₀⟩ := ‹Nonempty V₂›
  exact matrixSpectrum_signedAdjMatrix_nbhdCorona_of_isCoRegular hμ₁ hco₂
    (fun u ↦ hco₂.canonicalMark_eq u v₀)

end CoRegularSpecialization

/-! ### 4. Star-Graph Second Factor Specialization -/

section StarSpecialization

/-- Cubic polynomial `X³ - α X² - ((n + 1) α² + n) X + n α (1 - 2 α m)` in `ℝ[X]` governing the
non-trivial adjacency eigenvalues of `G₁ * K_{1,n}`. -/
noncomputable def starAdjCubic (n : ℕ) (α : ℝ) (m : ℤˣ) : ℝ[X] :=
  Polynomial.X ^ 3 - Polynomial.C α * Polynomial.X ^ 2 -
    Polynomial.C (((n + 1 : ℝ) * α ^ 2 + n)) * Polynomial.X +
    Polynomial.C ((n : ℝ) * α * (1 - 2 * α * ((m : ℤ) : ℝ)))

/-- Definitional expansion of `starAdjCubic`. -/
theorem starAdjCubic_def (n : ℕ) (α : ℝ) (m : ℤˣ) :
    starAdjCubic n α m =
      Polynomial.X ^ 3 - Polynomial.C α * Polynomial.X ^ 2 -
        Polynomial.C (((n + 1 : ℝ) * α ^ 2 + n)) * Polynomial.X +
        Polynomial.C ((n : ℝ) * α * (1 - 2 * α * ((m : ℤ) : ℝ))) :=
  rfl

/-- Expansion of `starAdjCubic n α m` as `(X² - n)(X - α) - α²((n + 1) X + 2 n m)`. -/
theorem starAdjCubic_eq (n : ℕ) (α : ℝ) (m : ℤˣ) :
    starAdjCubic n α m =
      (Polynomial.X ^ 2 - (n : ℝ[X])) * (Polynomial.X - Polynomial.C α) -
        Polynomial.C (α ^ 2) *
          (((n : ℝ[X]) + 1) * Polynomial.X + 2 * (n : ℝ[X]) * Polynomial.C ((m : ℤ) : ℝ)) := by
  rw [starAdjCubic_def]
  simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow,
    Polynomial.C_1, map_natCast, Polynomial.C_ofNat]
  ring

private lemma starAdjCubic_tail_natDegree_lt (n : ℕ) (α : ℝ) (m : ℤˣ) :
    (-Polynomial.C α * Polynomial.X ^ 2 -
        Polynomial.C (((n + 1 : ℝ) * α ^ 2 + n)) * Polynomial.X +
        Polynomial.C ((n : ℝ) * α * (1 - 2 * α * ((m : ℤ) : ℝ)))).natDegree < 3 := by
  have h1 : (-Polynomial.C α * Polynomial.X ^ 2).natDegree ≤ 2 := by
    calc (-Polynomial.C α * Polynomial.X ^ 2).natDegree
        ≤ (-Polynomial.C α).natDegree + (Polynomial.X ^ 2 : ℝ[X]).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + 2 := by simp
      _ = 2 := by norm_num
  have h2 : (Polynomial.C (((n + 1 : ℝ) * α ^ 2 + n)) * Polynomial.X).natDegree ≤ 1 := by
    calc (Polynomial.C (((n + 1 : ℝ) * α ^ 2 + n)) * Polynomial.X).natDegree
        ≤ (Polynomial.C (((n + 1 : ℝ) * α ^ 2 + n))).natDegree +
            (Polynomial.X : ℝ[X]).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + 1 := by
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
      _ = 1 := by norm_num
  have h3 : (Polynomial.C ((n : ℝ) * α * (1 - 2 * α * ((m : ℤ) : ℝ)))).natDegree ≤ 0 := by
    rw [Polynomial.natDegree_C]
  have h12 : (-Polynomial.C α * Polynomial.X ^ 2 -
      Polynomial.C (((n + 1 : ℝ) * α ^ 2 + n)) * Polynomial.X).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le h1 (by omega))
  have h123 : (-Polynomial.C α * Polynomial.X ^ 2 -
      Polynomial.C (((n + 1 : ℝ) * α ^ 2 + n)) * Polynomial.X +
      Polynomial.C ((n : ℝ) * α * (1 - 2 * α * ((m : ℤ) : ℝ)))).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le h12 (h3.trans (by omega)))
  omega

/-- Every `starAdjCubic n α m` is monic. -/
theorem starAdjCubic_monic (n : ℕ) (α : ℝ) (m : ℤˣ) : (starAdjCubic n α m).Monic := by
  rw [starAdjCubic_def,
    show Polynomial.X ^ 3 - Polynomial.C α * Polynomial.X ^ 2 -
        Polynomial.C (((n + 1 : ℝ) * α ^ 2 + n)) * Polynomial.X +
        Polynomial.C ((n : ℝ) * α * (1 - 2 * α * ((m : ℤ) : ℝ))) =
      Polynomial.X ^ 3 +
        (-Polynomial.C α * Polynomial.X ^ 2 -
          Polynomial.C (((n + 1 : ℝ) * α ^ 2 + n)) * Polynomial.X +
          Polynomial.C ((n : ℝ) * α * (1 - 2 * α * ((m : ℤ) : ℝ)))) by ring]
  refine (Polynomial.monic_X_pow 3).add_of_left ?_
  calc (-Polynomial.C α * Polynomial.X ^ 2 -
          Polynomial.C (((n + 1 : ℝ) * α ^ 2 + n)) * Polynomial.X +
          Polynomial.C ((n : ℝ) * α * (1 - 2 * α * ((m : ℤ) : ℝ)))).degree
      ≤ ((-Polynomial.C α * Polynomial.X ^ 2 -
            Polynomial.C (((n + 1 : ℝ) * α ^ 2 + n)) * Polynomial.X +
            Polynomial.C ((n : ℝ) * α * (1 - 2 * α * ((m : ℤ) : ℝ)))).natDegree : WithBot ℕ) :=
        Polynomial.degree_le_natDegree
    _ < (3 : ℕ) := Nat.cast_lt.mpr (starAdjCubic_tail_natDegree_lt n α m)
    _ = (Polynomial.X ^ 3 : ℝ[X]).degree := by rw [Polynomial.degree_X_pow]

/-- Every `starAdjCubic n α m` has degree `3`. -/
theorem starAdjCubic_natDegree (n : ℕ) (α : ℝ) (m : ℤˣ) : (starAdjCubic n α m).natDegree = 3 := by
  rw [starAdjCubic_def,
    show Polynomial.X ^ 3 - Polynomial.C α * Polynomial.X ^ 2 -
        Polynomial.C (((n + 1 : ℝ) * α ^ 2 + n)) * Polynomial.X +
        Polynomial.C ((n : ℝ) * α * (1 - 2 * α * ((m : ℤ) : ℝ))) =
      Polynomial.X ^ 3 +
        (-Polynomial.C α * Polynomial.X ^ 2 -
          Polynomial.C (((n + 1 : ℝ) * α ^ 2 + n)) * Polynomial.X +
          Polynomial.C ((n : ℝ) * α * (1 - 2 * α * ((m : ℤ) : ℝ)))) by ring,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simpa [Polynomial.natDegree_X_pow] using starAdjCubic_tail_natDegree_lt n α m

/-- Every `starAdjCubic n α m` is nonzero. -/
theorem starAdjCubic_ne_zero (n : ℕ) (α : ℝ) (m : ℤˣ) : starAdjCubic n α m ≠ 0 :=
  (starAdjCubic_monic n α m).ne_zero

private lemma ratFunc_X_sq_sub_nat_ne_zero {F : Type*} [Field F] (n : ℕ) :
    (RatFunc.X : RatFunc F) ^ 2 - (n : RatFunc F) ≠ 0 := by
  intro h0
  have hpoly : Polynomial.X ^ 2 - Polynomial.C (n : F) = 0 :=
    RatFunc.algebraMap_injective F (by simpa [RatFunc.algebraMap_eq_C] using h0)
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C (n : F)).natDegree = 2 := by
    rw [Polynomial.natDegree_X_pow_sub_C]
  rw [hpoly, Polynomial.natDegree_zero] at hdeg
  omega

/-- Characteristic polynomial factorization of `A(G₁ * K_{1,n})` for a mark-consistent `G₁`
and a signed star `K_{1,n}` (`1 ≤ n`, `|V₂| = n + 1`, center `v₁`) equipped with its canonical
marking. -/
theorem charpoly_signedAdjMatrix_nbhdCorona_starGraph
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ} (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁)
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card V₂ = n + 1) (v₁ : V₂)
    (σ₂ : (SimpleGraph.starGraph v₁).EdgeLabeling ℤˣ)
    [DecidableRel (nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).Adj] :
    ((nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).signedAdjMatrix
        (nbhdCoronaSig G₁ (SimpleGraph.starGraph v₁) σ₁ σ₂ μ₁
          (SimpleGraph.canonicalMark σ₂)) ℝ).charpoly =
      Polynomial.X ^ (Fintype.card V₁ * (n - 1)) *
        ∏ i : Fin (Fintype.card V₁),
          starAdjCubic n ((G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀ i)
            (SimpleGraph.canonicalMark σ₂ v₁) := by
  apply RatFunc.algebraMap_injective ℝ
  let α := (G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀
  have hden : (RatFunc.X : RatFunc ℝ) ^ 2 - (n : RatFunc ℝ) ≠ 0 :=
    ratFunc_X_sq_sub_nat_ne_zero n
  rw [algebraMap_charpoly_signedAdjMatrix_nbhdCorona hμ₁,
    SimpleGraph.charpoly_signedAdjMatrix_starGraph hn hcard v₁ σ₂ ℝ,
    coronal_signedAdjMatrix_starGraph_canonical hcard v₁ σ₂,
    map_mul, mul_pow, map_pow, ← pow_mul, mul_comm (n - 1) (Fintype.card V₁)]
  have hprod_den :
      (algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X ^ 2 - (n : ℝ[X]))) ^ Fintype.card V₁ =
        ∏ _i : Fin (Fintype.card V₁), ((RatFunc.X : RatFunc ℝ) ^ 2 - (n : RatFunc ℝ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_sub, map_pow,
      RatFunc.algebraMap_X, map_natCast]
  rw [hprod_den, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [map_mul, map_pow, map_prod, RatFunc.algebraMap_X]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [starAdjCubic_eq]
  simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, map_natCast,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  field_simp [hden]

/-- Exact adjacency spectrum multiset of `nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)` under
mark consistency on `G₁` and canonical marking on the star `K_{1,n}` (`1 ≤ n`). -/
theorem matrixSpectrum_signedAdjMatrix_nbhdCorona_starGraph
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ} (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁)
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card V₂ = n + 1) (v₁ : V₂)
    (σ₂ : (SimpleGraph.starGraph v₁).EdgeLabeling ℤˣ)
    [DecidableRel (nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).Adj] :
    matrixSpectrum
        ((nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).signedAdjMatrix
          (nbhdCoronaSig G₁ (SimpleGraph.starGraph v₁) σ₁ σ₂ μ₁
            (SimpleGraph.canonicalMark σ₂)) ℝ) =
      Multiset.replicate (Fintype.card V₁ * (n - 1)) 0 +
        Finset.univ.val.bind fun i ↦
          (starAdjCubic n ((G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀ i)
            (SimpleGraph.canonicalMark σ₂ v₁)).roots := by
  have hX : (Polynomial.X : ℝ[X]) ^ (Fintype.card V₁ * (n - 1)) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  have hprod : (∏ i : Fin (Fintype.card V₁),
      starAdjCubic n ((G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀ i)
        (SimpleGraph.canonicalMark σ₂ v₁)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ starAdjCubic_ne_zero _ _ _
  rw [matrixSpectrum_def, charpoly_signedAdjMatrix_nbhdCorona_starGraph hμ₁ hn hcard v₁ σ₂,
    Polynomial.roots_mul (mul_ne_zero hX hprod), Polynomial.roots_X_pow,
    Multiset.nsmul_singleton, Polynomial.roots_prod _ _ hprod]

/-- Each cubic factor `starAdjCubic n (α i) (canonicalMark σ₂ v₁)` divides the Hermitian
characteristic polynomial of `nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)` and therefore splits
over `ℝ`. -/
theorem splits_starAdjCubic_of_nbhdCorona
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ} (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁)
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card V₂ = n + 1) (v₁ : V₂)
    (σ₂ : (SimpleGraph.starGraph v₁).EdgeLabeling ℤˣ)
    (i : Fin (Fintype.card V₁)) :
    (starAdjCubic n ((G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀ i)
      (SimpleGraph.canonicalMark σ₂ v₁)).Splits := by
  have hchar := charpoly_signedAdjMatrix_nbhdCorona_starGraph hμ₁ hn hcard v₁ σ₂
  have hsplit := ((nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).isHermitian_signedAdjMatrix
    (nbhdCoronaSig G₁ (SimpleGraph.starGraph v₁) σ₁ σ₂ μ₁ (SimpleGraph.canonicalMark σ₂))
    ℝ).splits_charpoly
  have hne : ((nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).signedAdjMatrix
      (nbhdCoronaSig G₁ (SimpleGraph.starGraph v₁) σ₁ σ₂ μ₁
        (SimpleGraph.canonicalMark σ₂)) ℝ).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hdvd : starAdjCubic n ((G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀ i)
      (SimpleGraph.canonicalMark σ₂ v₁) ∣
      ((nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).signedAdjMatrix
        (nbhdCoronaSig G₁ (SimpleGraph.starGraph v₁) σ₁ σ₂ μ₁
          (SimpleGraph.canonicalMark σ₂)) ℝ).charpoly := by
    rw [hchar]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  exact hsplit.of_dvd hne hdvd

/-- Each cubic factor `starAdjCubic n (α i) (canonicalMark σ₂ v₁)` has exact real root count `3`.
-/
theorem card_roots_starAdjCubic_eq_three
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ} (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁)
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card V₂ = n + 1) (v₁ : V₂)
    (σ₂ : (SimpleGraph.starGraph v₁).EdgeLabeling ℤˣ)
    (i : Fin (Fintype.card V₁)) :
    (starAdjCubic n ((G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀ i)
      (SimpleGraph.canonicalMark σ₂ v₁)).roots.card = 3 := by
  rw [← (splits_starAdjCubic_of_nbhdCorona hμ₁ hn hcard v₁ σ₂ i).natDegree_eq_card_roots,
    starAdjCubic_natDegree]

/-- The cubic eigenvalue blocks in `matrixSpectrum_signedAdjMatrix_nbhdCorona_starGraph` contribute
exactly `3 * Fintype.card V₁` eigenvalues counted with multiplicity. -/
theorem card_bind_roots_starAdjCubic_eq
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ} (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁)
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card V₂ = n + 1) (v₁ : V₂)
    (σ₂ : (SimpleGraph.starGraph v₁).EdgeLabeling ℤˣ) :
    (Finset.univ.val.bind fun i ↦
      (starAdjCubic n ((G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀ i)
        (SimpleGraph.canonicalMark σ₂ v₁)).roots).card = 3 * Fintype.card V₁ := by
  have hmap : Multiset.map (Multiset.card ∘ fun i : Fin (Fintype.card V₁) ↦
      (starAdjCubic n ((G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀ i)
        (SimpleGraph.canonicalMark σ₂ v₁)).roots) Finset.univ.val =
      Multiset.map (fun _ : Fin (Fintype.card V₁) ↦ 3) Finset.univ.val :=
    Multiset.map_congr rfl fun i _ ↦ card_roots_starAdjCubic_eq_three hμ₁ hn hcard v₁ σ₂ i
  rw [Multiset.card_bind, hmap, Multiset.map_const', Finset.card_val, Finset.card_univ,
    Fintype.card_fin, Multiset.sum_replicate, smul_eq_mul, mul_comm]

end StarSpecialization

/-! ### 5. Adjacency Cospectrality Families -/

section ACospectrality

/-- If `(G₁, σ₁)` and `(G₁', σ₁')` are `A`-cospectral and admit consistent vertex markings
`μ₁` and `μ₁'`, then `(G₁ * G, nbhdCoronaSig ...)` and `(G₁' * G, nbhdCoronaSig ...)` are
`A`-cospectral for any signed graph `(G, σ, μ)`. -/
theorem areACospectral_nbhdCorona_left
    {V₁ V₁' V : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₁'] [DecidableEq V₁']
    [Fintype V] [DecidableEq V]
    {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'} {G : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₁'.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G).Adj] [DecidableRel (nbhdCoronaGraph G₁' G).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₁' : G₁'.EdgeLabeling ℤˣ} {σ : G.EdgeLabeling ℤˣ}
    {μ₁ : V₁ → ℤˣ} {μ₁' : V₁' → ℤˣ} {μ : V → ℤˣ}
    (hcos : AreACospectral σ₁ σ₁')
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) (hμ₁' : IsMarkConsistent G₁' σ₁' μ₁') :
    AreACospectral (nbhdCoronaSig G₁ G σ₁ σ μ₁ μ) (nbhdCoronaSig G₁' G σ₁' σ μ₁' μ) := by
  classical
  have hcard : Fintype.card V₁ = Fintype.card V₁' := hcos.card_eq
  let e : Fin (Fintype.card V₁) ≃ Fin (Fintype.card V₁') := (Fin.castOrderIso hcard).toEquiv
  let α := (G₁.isHermitian_signedAdjMatrix σ₁ ℝ).eigenvalues₀
  have hchar₁' : (G₁'.signedAdjMatrix σ₁' ℝ).charpoly =
      ∏ j : Fin (Fintype.card V₁'), (Polynomial.X - Polynomial.C (α (e.symm j))) := by
    rw [areACospectral_def] at hcos
    rw [← hcos, charpoly_eq_prod_eigenvalues₀ (G₁.isHermitian_signedAdjMatrix σ₁ ℝ)]
    exact Fintype.prod_equiv e (fun i ↦ Polynomial.X - Polynomial.C (α i))
      (fun j ↦ Polynomial.X - Polynomial.C (α (e.symm j)))
      fun i ↦ by rw [Equiv.symm_apply_apply]
  rw [areACospectral_def]
  apply RatFunc.algebraMap_injective ℝ
  rw [algebraMap_charpoly_signedAdjMatrix_nbhdCorona hμ₁,
    algebraMap_charpoly_signedAdjMatrix_nbhdCorona_of_charpoly_eq hμ₁' (α ∘ e.symm) hchar₁']
  congr 1
  · rw [hcard]
  · exact Fintype.prod_equiv e _ _ fun i ↦ by dsimp [α]; rw [Equiv.symm_apply_apply]

/-- If `(G₁, σ₁)` and `(G₂, σ₂)` are `A`-cospectral and have equal signed `A`-coronals with
respect to `μ₁` and `μ₂`, then `(G * G₁, nbhdCoronaSig ...)` and `(G * G₂, nbhdCoronaSig ...)`
are `A`-cospectral unconditionally for any signed graph `(G, σ, μ)`. -/
theorem areACospectral_nbhdCorona_right
    {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G G₁).Adj] [DecidableRel (nbhdCoronaGraph G G₂).Adj]
    {σ : G.EdgeLabeling ℤˣ} {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ}
    {μ : V → ℤˣ} {μ₁ : V₁ → ℤˣ} {μ₂ : V₂ → ℤˣ}
    (hcos : AreACospectral σ₁ σ₂)
    (hcor : (G₁.signedAdjMatrix σ₁ ℝ).coronal (fun v ↦ ((μ₁ v : ℤ) : ℝ)) =
      (G₂.signedAdjMatrix σ₂ ℝ).coronal (fun v ↦ ((μ₂ v : ℤ) : ℝ))) :
    AreACospectral (nbhdCoronaSig G G₁ σ σ₁ μ μ₁) (nbhdCoronaSig G G₂ σ σ₂ μ μ₂) := by
  classical
  rw [areACospectral_def] at hcos ⊢
  rw [signedAdjMatrix_nbhdCorona, signedAdjMatrix_nbhdCorona]
  have hz₁ : G₁.signedAdjMatrix σ₁ ℝ ⊗ₖ (1 : Matrix V V ℝ) =
      (G₁.signedAdjMatrix σ₁ ℝ + (0 : ℝ) • (1 : Matrix V₁ V₁ ℝ)) ⊗ₖ (1 : Matrix V V ℝ) := by
    simp
  have hz₂ : G₂.signedAdjMatrix σ₂ ℝ ⊗ₖ (1 : Matrix V V ℝ) =
      (G₂.signedAdjMatrix σ₂ ℝ + (0 : ℝ) • (1 : Matrix V₂ V₂ ℝ)) ⊗ₖ (1 : Matrix V V ℝ) := by
    simp
  rw [hz₁, hz₂]
  exact charpoly_fromBlocks_kron_add_smul_one_eq_of_charpoly_eq_of_coronal_eq _ _ _ 0 hcos hcor

end ACospectrality

end Papers.arxiv_2310_12814
