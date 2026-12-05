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

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Signless Laplacian (`Q`) and Laplacian (`L`) Spectra of Neighbourhood Corona Products

This module formalizes the signless Laplacian (`Q`) and Laplacian (`L`) coronal formulas,
characteristic polynomial factorizations, spectrum decompositions for co-regular and signed star
attachments, and cospectrality constructions for the neighbourhood corona product `Γ₁ * Γ₂` of
signed graphs: co-regular and star `Q`/`L` coronals, general-field and real Schur
factorizations under `IsRegularOfDegree` and `IsMarkConsistent`, co-regular branch eigenvalues
`qlCoRegularEigenRootPlus`/`Minus`, signed star cubic factors `starQLCubic` and their splitting,
and left/right `Q`- and `L`-cospectrality preservation.

## Main declarations

* `coronal_signedSignlessLapMatrix_of_isCoRegular_canonical`,
  `coronal_signedSignlessLapMatrix_of_isCoRegular_const`,
  `coronal_signedLapMatrix_of_isCoRegular_canonical`,
  `coronal_signedLapMatrix_of_isCoRegular_const`,
  `coronal_signedSignlessLapMatrix_starGraph_canonical`,
  `coronal_signedLapMatrix_starGraph_canonical`
* `algebraMap_charpoly_signedSignlessLapMatrix_nbhdCorona_field`,
  `algebraMap_charpoly_signedLapMatrix_nbhdCorona_field`,
  `algebraMap_charpoly_signedSignlessLapMatrix_nbhdCorona`,
  `algebraMap_charpoly_signedLapMatrix_nbhdCorona`
* `qlCoRegularEigenRootPlus`, `qlCoRegularEigenRootMinus`,
  `charpoly_signedSignlessLapMatrix_nbhdCorona_of_isCoRegular_canonical`,
  `matrixSpectrum_signedSignlessLapMatrix_nbhdCorona_of_isCoRegular_canonical`,
  `charpoly_signedLapMatrix_nbhdCorona_of_isCoRegular_canonical`,
  `matrixSpectrum_signedLapMatrix_nbhdCorona_of_isCoRegular_canonical`
* `starQLCubic`, `starQLCubic_eq_factored`,
  `charpoly_signedSignlessLapMatrix_nbhdCorona_starGraph`,
  `matrixSpectrum_signedSignlessLapMatrix_nbhdCorona_starGraph`,
  `charpoly_signedLapMatrix_nbhdCorona_starGraph`,
  `matrixSpectrum_signedLapMatrix_nbhdCorona_starGraph`
* `areQCospectral_nbhdCorona_left`, `areQCospectral_nbhdCorona_right`,
  `areLCospectral_nbhdCorona_left`, `areLCospectral_nbhdCorona_right`

## Source correspondence

Corresponds to the `Q`-spectra and `L`-spectra subsections of Section 2 of Bishal Sonar,
Satyam Guragain, and Ravi Srivastava, *On Spectrum of Neighbourhood Corona Product of Signed
Graphs* (`arXiv:2310.12814v1`).

## Formalization Notes

* Star `L`-coronal repaired to `- 2 n μ(v₁)` (vs `+ 2 n μ(v₁)`), flipping the `starQLCubic`
  constant term for `L`.
* `Q`/`L` corona `charpoly`, star `Q`/`L`, and left cospectrality statements repaired with
  `IsMarkConsistent G₁ σ₁ μ₁` and `G₁.IsRegularOfDegree r₁`.
* Co-regular `Q`/`L` pole repaired to `r₁ + r₂ ± k₂` (vs `2 r₂ + k₂`), with `p` counting
  `r₂ - k₂` for `L`; star `Q`/`L` cubics repaired to use `n₂ = n + 1` in the `n₂ r₁` shift.
-/

@[expose] public section

open Finset Function
open scoped Matrix Polynomial Kronecker

namespace Papers.arxiv_2310_12814

/-! ### 1. Co-Regular and Star-Graph `Q`- and `L`-Coronals -/

section CoRegularAndStarCoronals

private lemma coronal_const_of_mulVec_one {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    {M : Matrix V V F} {lam : F} (hM : M *ᵥ (1 : V → F) = lam • (1 : V → F))
    {c : ℤˣ} {μ : V → F} (hμ : ∀ u, μ u = ((c : ℤ) : F)) :
    M.coronal μ = (Fintype.card V : RatFunc F) / (RatFunc.X - RatFunc.C lam) := by
  have heig : M *ᵥ μ = lam • μ := by
    rw [show μ = ((c : ℤ) : F) • (1 : V → F) from funext fun u ↦ by simp [hμ u],
      Matrix.mulVec_smul, hM, smul_comm]
  have hdot : μ ⬝ᵥ μ = (Fintype.card V : F) := by
    rw [dotProduct]
    calc ∑ u : V, μ u * μ u = ∑ _u : V, (1 : F) := Finset.sum_congr rfl fun u _ ↦ by
          rw [hμ u]; rcases Int.units_eq_one_or c with rfl | rfl <;> norm_num
      _ = (Fintype.card V : F) := by simp
  rw [Matrix.coronal_eq_div_of_mulVec heig, hdot, map_natCast]

/-- The signed signless Laplacian coronal of an `(r, k)`-co-regular signed graph at the canonical
marking equals `|V| / (X - (r + k))`. -/
theorem coronal_signedSignlessLapMatrix_of_isCoRegular_canonical {V F : Type*} [Fintype V]
    [DecidableEq V] [Field F] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : G.EdgeLabeling ℤˣ} {r : ℕ} {k : ℤ} (h : SimpleGraph.IsCoRegular σ r k) :
    (G.signedSignlessLapMatrix σ F).coronal
        (fun u ↦ ((SimpleGraph.canonicalMark σ u : ℤ) : F)) =
      (Fintype.card V : RatFunc F) / (RatFunc.X - RatFunc.C ((r : F) + (k : F))) :=
  SimpleGraph.coronal_signedSignlessLapMatrix_of_isCoRegular h

/-- The signed signless Laplacian coronal of an `(r, k)`-co-regular signed graph at any constant
`±1` marking equals `|V| / (X - (r + k))`. -/
theorem coronal_signedSignlessLapMatrix_of_isCoRegular_const {V F : Type*} [Fintype V]
    [DecidableEq V] [Field F] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : G.EdgeLabeling ℤˣ} {r : ℕ} {k : ℤ} (h : SimpleGraph.IsCoRegular σ r k)
    {c : ℤˣ} {μ : V → F} (hμ : ∀ u, μ u = ((c : ℤ) : F)) :
    (G.signedSignlessLapMatrix σ F).coronal μ =
      (Fintype.card V : RatFunc F) / (RatFunc.X - RatFunc.C ((r : F) + (k : F))) :=
  coronal_const_of_mulVec_one (h.signedSignlessLapMatrix_mulVec_one F) hμ

/-- The signed Laplacian coronal of an `(r, k)`-co-regular signed graph at the canonical marking
equals `|V| / (X - (r - k))`. -/
theorem coronal_signedLapMatrix_of_isCoRegular_canonical {V F : Type*} [Fintype V]
    [DecidableEq V] [Field F] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : G.EdgeLabeling ℤˣ} {r : ℕ} {k : ℤ} (h : SimpleGraph.IsCoRegular σ r k) :
    (G.signedLapMatrix σ F).coronal (fun u ↦ ((SimpleGraph.canonicalMark σ u : ℤ) : F)) =
      (Fintype.card V : RatFunc F) / (RatFunc.X - RatFunc.C ((r : F) - (k : F))) :=
  SimpleGraph.coronal_signedLapMatrix_of_isCoRegular h

/-- The signed Laplacian coronal of an `(r, k)`-co-regular signed graph at any constant `±1`
marking equals `|V| / (X - (r - k))`. -/
theorem coronal_signedLapMatrix_of_isCoRegular_const {V F : Type*} [Fintype V]
    [DecidableEq V] [Field F] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : G.EdgeLabeling ℤˣ} {r : ℕ} {k : ℤ} (h : SimpleGraph.IsCoRegular σ r k)
    {c : ℤˣ} {μ : V → F} (hμ : ∀ u, μ u = ((c : ℤ) : F)) :
    (G.signedLapMatrix σ F).coronal μ =
      (Fintype.card V : RatFunc F) / (RatFunc.X - RatFunc.C ((r : F) - (k : F))) :=
  coronal_const_of_mulVec_one (h.signedLapMatrix_mulVec_one F) hμ

/-- The signed signless Laplacian coronal of a signed star `K_{1, n}` on `n + 1` vertices with
center `v₁` at the canonical marking equals
`((n + 1) X - (n^2 + 1) + 2 n μ(v₁)) / (X (X - (n + 1)))`. -/
theorem coronal_signedSignlessLapMatrix_starGraph_canonical {V F : Type*} [Fintype V]
    [DecidableEq V] [Field F] {n : ℕ} (hcard : Fintype.card V = n + 1)
    (v₁ : V) (σ : (SimpleGraph.starGraph v₁).EdgeLabeling ℤˣ) :
    ((SimpleGraph.starGraph v₁).signedSignlessLapMatrix σ F).coronal
        (fun u ↦ ((SimpleGraph.canonicalMark σ u : ℤ) : F)) =
      ((n + 1 : RatFunc F) * RatFunc.X - ((n : RatFunc F) ^ 2 + 1) +
        2 * (n : RatFunc F) * RatFunc.C ((SimpleGraph.canonicalMark σ v₁ : ℤ) : F)) /
        (RatFunc.X * (RatFunc.X - ((n : RatFunc F) + 1))) :=
  SimpleGraph.coronal_signedSignlessLapMatrix_starGraph_canonicalMark hcard v₁ σ

/-- The signed Laplacian coronal of a signed star `K_{1, n}` on `n + 1` vertices with center `v₁`
at the canonical marking equals `((n + 1) X - (n^2 + 1) - 2 n μ(v₁)) / (X (X - (n + 1)))`. -/
theorem coronal_signedLapMatrix_starGraph_canonical {V F : Type*} [Fintype V] [DecidableEq V]
    [Field F] {n : ℕ} (hcard : Fintype.card V = n + 1)
    (v₁ : V) (σ : (SimpleGraph.starGraph v₁).EdgeLabeling ℤˣ) :
    ((SimpleGraph.starGraph v₁).signedLapMatrix σ F).coronal
        (fun u ↦ ((SimpleGraph.canonicalMark σ u : ℤ) : F)) =
      ((n + 1 : RatFunc F) * RatFunc.X - ((n : RatFunc F) ^ 2 + 1) -
        2 * (n : RatFunc F) * RatFunc.C ((SimpleGraph.canonicalMark σ v₁ : ℤ) : F)) /
        (RatFunc.X * (RatFunc.X - ((n : RatFunc F) + 1))) :=
  SimpleGraph.coronal_signedLapMatrix_starGraph_canonicalMark hcard v₁ σ

end CoRegularAndStarCoronals

/-! ### 2. General-Field and Real `Q`- and `L`-Characteristic Polynomials -/

section SchurCharacteristicPolynomials

private lemma degMatrix_eq_smul_one {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.degMatrix F = (r : F) • (1 : Matrix V V F) := by
  ext u v; by_cases h : u = v <;> simp [SimpleGraph.degMatrix, h, hreg.degree_eq]

private lemma kron_add_degMatrix_eq {V₁ V₂ F : Type*} [Fintype V₁] [DecidableEq V₁]
    [DecidableEq V₂] [Field F] {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁) (M₂ : Matrix V₂ V₂ F) :
    M₂ ⊗ₖ (1 : Matrix V₁ V₁ F) + (1 : Matrix V₂ V₂ F) ⊗ₖ G₁.degMatrix F =
      (M₂ + (r₁ : F) • (1 : Matrix V₂ V₂ F)) ⊗ₖ (1 : Matrix V₁ V₁ F) := by
  rw [degMatrix_eq_smul_one hreg]
  ext ⟨v₁, i₁⟩ ⟨v₂, i₂⟩
  by_cases hv : v₁ = v₂ <;> by_cases hi : i₁ = i₂ <;> simp [hv, hi]

private lemma algebraMap_charpoly_nbhdCorona_quad_det_aux {V₁ V₂ F : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Field F]
    (M_cor : Matrix (V₁ ⊕ (V₂ × V₁)) (V₁ ⊕ (V₂ × V₁)) F)
    (M₁ B₁ C₁ : Matrix V₁ V₁ F) (M₂ : Matrix V₂ V₂ F) (μ₂ : V₂ → F) (r₁ : ℕ)
    (hblock : M_cor =
      Matrix.fromBlocks (((Fintype.card V₂ : F) * (r₁ : F)) • (1 : Matrix V₁ V₁ F) + M₁)
        (kronRowMul μ₂ B₁) (kronColMul μ₂ C₁)
        ((M₂ + (r₁ : F) • (1 : Matrix V₂ V₂ F)) ⊗ₖ (1 : Matrix V₁ V₁ F)))
    (hBC : B₁ * C₁ = (M₁ - (r₁ : F) • (1 : Matrix V₁ V₁ F)) ^ 2) :
    algebraMap F[X] (RatFunc F) M_cor.charpoly =
      (shiftRatFunc (r₁ : F) (algebraMap F[X] (RatFunc F) M₂.charpoly)) ^ Fintype.card V₁ *
        (((RatFunc.X : RatFunc F) - RatFunc.C ((Fintype.card V₂ : F) * (r₁ : F)) -
            shiftRatFunc (r₁ : F) (M₂.coronal μ₂) * RatFunc.C ((r₁ : F) ^ 2)) •
              (1 : Matrix V₁ V₁ (RatFunc F)) +
          (-1 + shiftRatFunc (r₁ : F) (M₂.coronal μ₂) * RatFunc.C (2 * (r₁ : F))) •
            M₁.map (RatFunc.C (K := F)) +
          (-shiftRatFunc (r₁ : F) (M₂.coronal μ₂)) •
            (M₁.map (RatFunc.C (K := F))) ^ 2).det := by
  rw [hblock, algebraMap_charpoly_fromBlocks_kron_add_smul_one]
  congr 1
  rw [hBC]
  have hpow : (M₁ - (r₁ : F) • (1 : Matrix V₁ V₁ F)) ^ 2 =
      M₁ ^ 2 - (2 * (r₁ : F)) • M₁ + ((r₁ : F) ^ 2) • (1 : Matrix V₁ V₁ F) := by
    rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_smul, ← sq, two_mul, add_smul, ← sq]
    abel
  have hsq : (M₁ ^ 2).map (RatFunc.C (K := F)) = (M₁.map (RatFunc.C (K := F))) ^ 2 := by
    rw [sq, sq, Matrix.map_mul]
  have hM₁_sq :
      ((M₁ - (r₁ : F) • (1 : Matrix V₁ V₁ F)) ^ 2).map (RatFunc.C (K := F)) =
        (M₁.map (RatFunc.C (K := F))) ^ 2 -
          RatFunc.C (2 * (r₁ : F)) • M₁.map (RatFunc.C (K := F)) +
          RatFunc.C ((r₁ : F) ^ 2) • (1 : Matrix V₁ V₁ (RatFunc F)) := by
    rw [hpow]
    ext u w
    have hsq_uw := congrFun (congrFun hsq u) w
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at hsq_uw ⊢
    by_cases huw : u = w
    · subst huw; simp only [↓reduceIte, mul_one, map_add, map_sub, map_mul, hsq_uw]
    · simp only [huw, ↓reduceIte, mul_zero, map_zero, map_add, map_sub, map_mul, hsq_uw]
  congr 1
  ext u w
  rw [hM₁_sq]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases huw : u = w
  · subst huw; simp only [↓reduceIte, mul_one, map_add, map_mul, map_natCast, map_pow]; ring
  · simp only [huw, ↓reduceIte, mul_zero, map_zero, map_add, map_mul]; ring

private lemma algebraMap_charpoly_nbhdCorona_of_charpoly_eq_aux {V₁ V₂ F : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Field F]
    (M_cor : Matrix (V₁ ⊕ (V₂ × V₁)) (V₁ ⊕ (V₂ × V₁)) F)
    (M₁ B₁ C₁ : Matrix V₁ V₁ F) (M₂ : Matrix V₂ V₂ F) (μ₂ : V₂ → F) (r₁ : ℕ)
    (α : Fin (Fintype.card V₁) → F)
    (hchar₁ : M₁.charpoly = ∏ i : Fin (Fintype.card V₁), (Polynomial.X - Polynomial.C (α i)))
    (hblock : M_cor =
      Matrix.fromBlocks (((Fintype.card V₂ : F) * (r₁ : F)) • (1 : Matrix V₁ V₁ F) + M₁)
        (kronRowMul μ₂ B₁) (kronColMul μ₂ C₁)
        ((M₂ + (r₁ : F) • (1 : Matrix V₂ V₂ F)) ⊗ₖ (1 : Matrix V₁ V₁ F)))
    (hBC : B₁ * C₁ = (M₁ - (r₁ : F) • (1 : Matrix V₁ V₁ F)) ^ 2) :
    algebraMap F[X] (RatFunc F) M_cor.charpoly =
      (shiftRatFunc (r₁ : F) (algebraMap F[X] (RatFunc F) M₂.charpoly)) ^ Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁),
          ((RatFunc.X : RatFunc F) - RatFunc.C ((Fintype.card V₂ : F) * (r₁ : F)) -
            RatFunc.C (α i) -
            shiftRatFunc (r₁ : F) (M₂.coronal μ₂) * RatFunc.C (α i - (r₁ : F)) ^ 2) := by
  rw [algebraMap_charpoly_nbhdCorona_quad_det_aux M_cor M₁ B₁ C₁ M₂ μ₂ r₁ hblock hBC,
    Matrix.det_quad_poly_ratFunc_of_charpoly_eq M₁ α hchar₁]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_sub, map_pow, map_mul, map_ofNat, map_natCast]; ring

private lemma signlessLap_nbhdCorona_block_eq {V₁ V₂ F : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Field F]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁) :
    (nbhdCoronaGraph G₁ G₂).signedSignlessLapMatrix (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) F =
      Matrix.fromBlocks
        (((Fintype.card V₂ : F) * (r₁ : F)) • (1 : Matrix V₁ V₁ F) +
          G₁.signedSignlessLapMatrix σ₁ F)
        (kronRowMul (fun v ↦ ((μ₂ v : ℤ) : F))
          (SimpleGraph.signDiagMatrix μ₁ F * G₁.adjMatrix F))
        (kronColMul (fun v ↦ ((μ₂ v : ℤ) : F))
          (G₁.adjMatrix F * SimpleGraph.signDiagMatrix μ₁ F))
        ((G₂.signedSignlessLapMatrix σ₂ F + (r₁ : F) • (1 : Matrix V₂ V₂ F)) ⊗ₖ
          (1 : Matrix V₁ V₁ F)) := by
  rw [signedSignlessLapMatrix_nbhdCorona, kron_add_degMatrix_eq hreg,
    degMatrix_eq_smul_one hreg, smul_smul]

private lemma lap_nbhdCorona_block_eq {V₁ V₂ F : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Field F]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁) :
    (nbhdCoronaGraph G₁ G₂).signedLapMatrix (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) F =
      Matrix.fromBlocks
        (((Fintype.card V₂ : F) * (r₁ : F)) • (1 : Matrix V₁ V₁ F) + G₁.signedLapMatrix σ₁ F)
        (kronRowMul (fun v ↦ ((μ₂ v : ℤ) : F))
          (-(SimpleGraph.signDiagMatrix μ₁ F * G₁.adjMatrix F)))
        (kronColMul (fun v ↦ ((μ₂ v : ℤ) : F))
          (-(G₁.adjMatrix F * SimpleGraph.signDiagMatrix μ₁ F)))
        ((G₂.signedLapMatrix σ₂ F + (r₁ : F) • (1 : Matrix V₂ V₂ F)) ⊗ₖ
          (1 : Matrix V₁ V₁ F)) := by
  rw [signedLapMatrix_nbhdCorona, kron_add_degMatrix_eq hreg, degMatrix_eq_smul_one hreg,
    smul_smul]

/-- General-field Schur characteristic polynomial identity for the signed signless Laplacian matrix
of `Γ₁ * Γ₂` when `G₁` is `r₁`-regular, `(G₁, σ₁, μ₁)` is mark-consistent, and
`Q(G₁, σ₁).charpoly` splits over `F` with roots `γ`. -/
theorem algebraMap_charpoly_signedSignlessLapMatrix_nbhdCorona_field {V₁ V₂ F : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Field F]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} (σ₂ : G₂.EdgeLabeling ℤˣ) {μ₁ : V₁ → ℤˣ} (μ₂ : V₂ → ℤˣ)
    {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁) (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁)
    (γ : Fin (Fintype.card V₁) → F)
    (hchar : (G₁.signedSignlessLapMatrix σ₁ F).charpoly =
      ∏ i : Fin (Fintype.card V₁), (Polynomial.X - Polynomial.C (γ i))) :
    algebraMap F[X] (RatFunc F)
        ((nbhdCoronaGraph G₁ G₂).signedSignlessLapMatrix
          (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) F).charpoly =
      (shiftRatFunc (r₁ : F)
          (algebraMap F[X] (RatFunc F) (G₂.signedSignlessLapMatrix σ₂ F).charpoly)) ^
          Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁),
          ((RatFunc.X : RatFunc F) - RatFunc.C ((Fintype.card V₂ : F) * (r₁ : F)) -
            RatFunc.C (γ i) -
            shiftRatFunc (r₁ : F)
                ((G₂.signedSignlessLapMatrix σ₂ F).coronal (fun v ↦ ((μ₂ v : ℤ) : F))) *
              RatFunc.C (γ i - (r₁ : F)) ^ 2) :=
  algebraMap_charpoly_nbhdCorona_of_charpoly_eq_aux _ _ _ _ _ _ r₁ γ hchar
    (signlessLap_nbhdCorona_block_eq G₂ σ₁ σ₂ μ₁ μ₂ hreg)
    (by rw [hμ₁.offDiag_mul F, SimpleGraph.signedSignlessLapMatrix_def,
      degMatrix_eq_smul_one hreg, add_sub_cancel_left])

/-- General-field Schur characteristic polynomial identity for the signed Laplacian matrix of
`Γ₁ * Γ₂` when `G₁` is `r₁`-regular, `(G₁, σ₁, μ₁)` is mark-consistent, and
`L(G₁, σ₁).charpoly` splits over `F` with roots `ν`. -/
theorem algebraMap_charpoly_signedLapMatrix_nbhdCorona_field {V₁ V₂ F : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Field F]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} (σ₂ : G₂.EdgeLabeling ℤˣ) {μ₁ : V₁ → ℤˣ} (μ₂ : V₂ → ℤˣ)
    {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁) (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁)
    (ν : Fin (Fintype.card V₁) → F)
    (hchar : (G₁.signedLapMatrix σ₁ F).charpoly =
      ∏ i : Fin (Fintype.card V₁), (Polynomial.X - Polynomial.C (ν i))) :
    algebraMap F[X] (RatFunc F)
        ((nbhdCoronaGraph G₁ G₂).signedLapMatrix
          (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) F).charpoly =
      (shiftRatFunc (r₁ : F)
          (algebraMap F[X] (RatFunc F) (G₂.signedLapMatrix σ₂ F).charpoly)) ^
          Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁),
          ((RatFunc.X : RatFunc F) - RatFunc.C ((Fintype.card V₂ : F) * (r₁ : F)) -
            RatFunc.C (ν i) -
            shiftRatFunc (r₁ : F)
                ((G₂.signedLapMatrix σ₂ F).coronal (fun v ↦ ((μ₂ v : ℤ) : F))) *
              RatFunc.C ((r₁ : F) - ν i) ^ 2) := by
  rw [algebraMap_charpoly_nbhdCorona_of_charpoly_eq_aux _ _ _ _ _ _ r₁ ν hchar
    (lap_nbhdCorona_block_eq G₂ σ₁ σ₂ μ₁ μ₂ hreg)
    (by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hμ₁.offDiag_mul F,
      SimpleGraph.signedLapMatrix_def, degMatrix_eq_smul_one hreg, sub_sub_cancel_left, neg_sq])]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show RatFunc.C (ν i - (r₁ : F)) = -RatFunc.C ((r₁ : F) - ν i) by
    rw [← map_neg, neg_sub], neg_sq]

private lemma hermitian_charpoly_eq_prod_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    M.charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (hM.eigenvalues₀ i)) := by
  rw [hM.charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl

/-- Over `ℝ`, the `Q`-characteristic polynomial of `Γ₁ * Γ₂` when `G₁` is `r₁`-regular and
`(G₁, σ₁, μ₁)` is mark-consistent. -/
theorem algebraMap_charpoly_signedSignlessLapMatrix_nbhdCorona {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} (σ₂ : G₂.EdgeLabeling ℤˣ) {μ₁ : V₁ → ℤˣ} (μ₂ : V₂ → ℤˣ)
    {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁) (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) :
    let γ := (G₁.isHermitian_signedSignlessLapMatrix σ₁ ℝ).eigenvalues₀
    algebraMap ℝ[X] (RatFunc ℝ)
        ((nbhdCoronaGraph G₁ G₂).signedSignlessLapMatrix
          (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) ℝ).charpoly =
      (shiftRatFunc (r₁ : ℝ)
          (algebraMap ℝ[X] (RatFunc ℝ) (G₂.signedSignlessLapMatrix σ₂ ℝ).charpoly)) ^
          Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁),
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((Fintype.card V₂ : ℝ) * (r₁ : ℝ)) -
            RatFunc.C (γ i) -
            shiftRatFunc (r₁ : ℝ)
                ((G₂.signedSignlessLapMatrix σ₂ ℝ).coronal (fun v ↦ ((μ₂ v : ℤ) : ℝ))) *
              RatFunc.C (γ i - (r₁ : ℝ)) ^ 2) :=
  algebraMap_charpoly_signedSignlessLapMatrix_nbhdCorona_field G₂ σ₂ μ₂ hreg hμ₁ _
    (hermitian_charpoly_eq_prod_eigenvalues₀ (G₁.isHermitian_signedSignlessLapMatrix σ₁ ℝ))

/-- Over `ℝ`, the `L`-characteristic polynomial of `Γ₁ * Γ₂` when `G₁` is `r₁`-regular and
`(G₁, σ₁, μ₁)` is mark-consistent. -/
theorem algebraMap_charpoly_signedLapMatrix_nbhdCorona {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} (σ₂ : G₂.EdgeLabeling ℤˣ) {μ₁ : V₁ → ℤˣ} (μ₂ : V₂ → ℤˣ)
    {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁) (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) :
    let ν := (G₁.isHermitian_signedLapMatrix σ₁ ℝ).eigenvalues₀
    algebraMap ℝ[X] (RatFunc ℝ)
        ((nbhdCoronaGraph G₁ G₂).signedLapMatrix
          (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) ℝ).charpoly =
      (shiftRatFunc (r₁ : ℝ)
          (algebraMap ℝ[X] (RatFunc ℝ) (G₂.signedLapMatrix σ₂ ℝ).charpoly)) ^
          Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁),
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((Fintype.card V₂ : ℝ) * (r₁ : ℝ)) -
            RatFunc.C (ν i) -
            shiftRatFunc (r₁ : ℝ)
                ((G₂.signedLapMatrix σ₂ ℝ).coronal (fun v ↦ ((μ₂ v : ℤ) : ℝ))) *
              RatFunc.C ((r₁ : ℝ) - ν i) ^ 2) :=
  algebraMap_charpoly_signedLapMatrix_nbhdCorona_field G₂ σ₂ μ₂ hreg hμ₁ _
    (hermitian_charpoly_eq_prod_eigenvalues₀ (G₁.isHermitian_signedLapMatrix σ₁ ℝ))

private lemma algebraMap_charpoly_signedLapMatrix_nbhdCorona_sub {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} (σ₂ : G₂.EdgeLabeling ℤˣ) {μ₁ : V₁ → ℤˣ} (μ₂ : V₂ → ℤˣ)
    {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁) (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) :
    let ν := (G₁.isHermitian_signedLapMatrix σ₁ ℝ).eigenvalues₀
    algebraMap ℝ[X] (RatFunc ℝ)
        ((nbhdCoronaGraph G₁ G₂).signedLapMatrix
          (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) ℝ).charpoly =
      (shiftRatFunc (r₁ : ℝ)
          (algebraMap ℝ[X] (RatFunc ℝ) (G₂.signedLapMatrix σ₂ ℝ).charpoly)) ^
          Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁),
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((Fintype.card V₂ : ℝ) * (r₁ : ℝ)) -
            RatFunc.C (ν i) -
            shiftRatFunc (r₁ : ℝ)
                ((G₂.signedLapMatrix σ₂ ℝ).coronal (fun v ↦ ((μ₂ v : ℤ) : ℝ))) *
              RatFunc.C (ν i - (r₁ : ℝ)) ^ 2) := by
  rw [algebraMap_charpoly_signedLapMatrix_nbhdCorona G₂ σ₂ μ₂ hreg hμ₁]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show RatFunc.C ((r₁ : ℝ) - (G₁.isHermitian_signedLapMatrix σ₁ ℝ).eigenvalues₀ i) =
    -RatFunc.C ((G₁.isHermitian_signedLapMatrix σ₁ ℝ).eigenvalues₀ i - (r₁ : ℝ)) by
    rw [← map_neg, neg_sub], neg_sq]

end SchurCharacteristicPolynomials

/-! ### 3. Co-Regular Neighbourhood Corona `Q`- and `L`-Spectra -/

section CoRegularNbhdCoronaSpectra

private lemma ratFunc_X_sub_C_ne_zero {F : Type*} [Field F] (a : F) :
    (RatFunc.X : RatFunc F) - RatFunc.C a ≠ 0 := fun h0 ↦
  Polynomial.X_sub_C_ne_zero a
    (RatFunc.algebraMap_injective F (by simpa [RatFunc.algebraMap_eq_C] using h0))

/-- Upper quadratic branch eigenvalue for the neighbourhood corona of an `r₁`-regular signed
graph with a co-regular signed graph on `n₂` vertices whose coronal pole is `m₂`. -/
noncomputable def qlCoRegularEigenRootPlus (r₁ : ℕ) (m₂ : ℤ) (n₂ : ℕ) (α : ℝ) : ℝ :=
  (((r₁ : ℝ) + (m₂ : ℝ) + (r₁ : ℝ) * (n₂ : ℝ) + α) +
    Real.sqrt (((r₁ : ℝ) + (m₂ : ℝ) - (r₁ : ℝ) * (n₂ : ℝ) - α) ^ 2 +
      4 * (n₂ : ℝ) * (α - (r₁ : ℝ)) ^ 2)) / 2

/-- Definitional expansion of `qlCoRegularEigenRootPlus`. -/
theorem qlCoRegularEigenRootPlus_def (r₁ : ℕ) (m₂ : ℤ) (n₂ : ℕ) (α : ℝ) :
    qlCoRegularEigenRootPlus r₁ m₂ n₂ α =
      (((r₁ : ℝ) + (m₂ : ℝ) + (r₁ : ℝ) * (n₂ : ℝ) + α) +
        Real.sqrt (((r₁ : ℝ) + (m₂ : ℝ) - (r₁ : ℝ) * (n₂ : ℝ) - α) ^ 2 +
          4 * (n₂ : ℝ) * (α - (r₁ : ℝ)) ^ 2)) / 2 :=
  rfl

/-- Lower quadratic branch eigenvalue for the neighbourhood corona of an `r₁`-regular signed
graph with a co-regular signed graph on `n₂` vertices whose coronal pole is `m₂`. -/
noncomputable def qlCoRegularEigenRootMinus (r₁ : ℕ) (m₂ : ℤ) (n₂ : ℕ) (α : ℝ) : ℝ :=
  (((r₁ : ℝ) + (m₂ : ℝ) + (r₁ : ℝ) * (n₂ : ℝ) + α) -
    Real.sqrt (((r₁ : ℝ) + (m₂ : ℝ) - (r₁ : ℝ) * (n₂ : ℝ) - α) ^ 2 +
      4 * (n₂ : ℝ) * (α - (r₁ : ℝ)) ^ 2)) / 2

/-- Definitional expansion of `qlCoRegularEigenRootMinus`. -/
theorem qlCoRegularEigenRootMinus_def (r₁ : ℕ) (m₂ : ℤ) (n₂ : ℕ) (α : ℝ) :
    qlCoRegularEigenRootMinus r₁ m₂ n₂ α =
      (((r₁ : ℝ) + (m₂ : ℝ) + (r₁ : ℝ) * (n₂ : ℝ) + α) -
        Real.sqrt (((r₁ : ℝ) + (m₂ : ℝ) - (r₁ : ℝ) * (n₂ : ℝ) - α) ^ 2 +
          4 * (n₂ : ℝ) * (α - (r₁ : ℝ)) ^ 2)) / 2 :=
  rfl

/-- Quadratic factorization identity for `qlCoRegularEigenRootPlus` and
`qlCoRegularEigenRootMinus`. -/
theorem prod_X_sub_qlCoRegularEigenRoot (r₁ : ℕ) (m₂ : ℤ) (n₂ : ℕ) (α : ℝ) :
    (Polynomial.X - Polynomial.C (qlCoRegularEigenRootPlus r₁ m₂ n₂ α)) *
        (Polynomial.X - Polynomial.C (qlCoRegularEigenRootMinus r₁ m₂ n₂ α)) =
      (Polynomial.X - Polynomial.C ((n₂ : ℝ) * (r₁ : ℝ) + α)) *
          (Polynomial.X - Polynomial.C ((r₁ : ℝ) + (m₂ : ℝ))) -
        Polynomial.C ((n₂ : ℝ) * (α - (r₁ : ℝ)) ^ 2) := by
  let Δ : ℝ := ((r₁ : ℝ) + (m₂ : ℝ) - (r₁ : ℝ) * (n₂ : ℝ) - α) ^ 2 +
    4 * (n₂ : ℝ) * (α - (r₁ : ℝ)) ^ 2
  have hsqrt : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt (by positivity)
  have hsum : qlCoRegularEigenRootPlus r₁ m₂ n₂ α + qlCoRegularEigenRootMinus r₁ m₂ n₂ α =
      (r₁ : ℝ) + (m₂ : ℝ) + (r₁ : ℝ) * (n₂ : ℝ) + α := by
    rw [qlCoRegularEigenRootPlus_def, qlCoRegularEigenRootMinus_def]; ring
  have hmul : qlCoRegularEigenRootPlus r₁ m₂ n₂ α * qlCoRegularEigenRootMinus r₁ m₂ n₂ α =
      ((n₂ : ℝ) * (r₁ : ℝ) + α) * ((r₁ : ℝ) + (m₂ : ℝ)) - (n₂ : ℝ) * (α - (r₁ : ℝ)) ^ 2 := by
    rw [qlCoRegularEigenRootPlus_def, qlCoRegularEigenRootMinus_def]
    change (((r₁ : ℝ) + (m₂ : ℝ) + (r₁ : ℝ) * (n₂ : ℝ) + α + Real.sqrt Δ) / 2) *
        (((r₁ : ℝ) + (m₂ : ℝ) + (r₁ : ℝ) * (n₂ : ℝ) + α - Real.sqrt Δ) / 2) = _
    linear_combination -(1 / 4 : ℝ) * hsqrt
  calc (Polynomial.X - Polynomial.C (qlCoRegularEigenRootPlus r₁ m₂ n₂ α)) *
        (Polynomial.X - Polynomial.C (qlCoRegularEigenRootMinus r₁ m₂ n₂ α))
      = Polynomial.X ^ 2 -
          Polynomial.C (qlCoRegularEigenRootPlus r₁ m₂ n₂ α +
            qlCoRegularEigenRootMinus r₁ m₂ n₂ α) * Polynomial.X +
          Polynomial.C (qlCoRegularEigenRootPlus r₁ m₂ n₂ α *
            qlCoRegularEigenRootMinus r₁ m₂ n₂ α) := by
          simp only [map_add, map_mul]; ring
    _ = (Polynomial.X - Polynomial.C ((n₂ : ℝ) * (r₁ : ℝ) + α)) *
          (Polynomial.X - Polynomial.C ((r₁ : ℝ) + (m₂ : ℝ))) -
        Polynomial.C ((n₂ : ℝ) * (α - (r₁ : ℝ)) ^ 2) := by
          rw [hsum, hmul]; simp only [map_add, map_sub, map_mul]; ring

private lemma one_le_count_matrixSpectrum_of_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {M : Matrix V V ℝ} (m : ℝ) (hM : M *ᵥ (1 : V → ℝ) = m • (1 : V → ℝ)) :
    1 ≤ (matrixSpectrum M).count m := by
  have hker : (m • (1 : Matrix V V ℝ) - M) *ᵥ (1 : V → ℝ) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hM, sub_self]
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h1ne : (1 : V → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h v₀
  have hdet : (m • (1 : Matrix V V ℝ) - M).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨1, h1ne, hker⟩
  have hsc : Matrix.scalar V m = m • (1 : Matrix V V ℝ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hroot : M.charpoly.IsRoot m := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, hsc]; exact hdet
  exact Nat.succ_le_of_lt (Multiset.count_pos.mpr ((mem_matrixSpectrum_iff_isRoot M m).mpr hroot))

/-- For a nonempty `(r₂, k₂)`-co-regular signed graph, `(r₂ : ℝ) + k₂` occurs in its `Q`-spectrum
with multiplicity at least `1`. -/
theorem one_le_count_eigenvalue_signedSignlessLapMatrix_of_isCoRegular {V₂ : Type*} [Fintype V₂]
    [DecidableEq V₂] [Nonempty V₂] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {σ₂ : G₂.EdgeLabeling ℤˣ} {r₂ : ℕ} {k₂ : ℤ} (hco : SimpleGraph.IsCoRegular σ₂ r₂ k₂) :
    1 ≤ (matrixSpectrum (G₂.signedSignlessLapMatrix σ₂ ℝ)).count ((r₂ : ℝ) + (k₂ : ℝ)) :=
  one_le_count_matrixSpectrum_of_mulVec_one ((r₂ : ℝ) + (k₂ : ℝ))
    (hco.signedSignlessLapMatrix_mulVec_one ℝ)

/-- For a nonempty `(r₂, k₂)`-co-regular signed graph, `(r₂ : ℝ) - k₂` occurs in its `L`-spectrum
with multiplicity at least `1`. -/
theorem one_le_count_eigenvalue_signedLapMatrix_of_isCoRegular {V₂ : Type*} [Fintype V₂]
    [DecidableEq V₂] [Nonempty V₂] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {σ₂ : G₂.EdgeLabeling ℤˣ} {r₂ : ℕ} {k₂ : ℤ} (hco : SimpleGraph.IsCoRegular σ₂ r₂ k₂) :
    1 ≤ (matrixSpectrum (G₂.signedLapMatrix σ₂ ℝ)).count ((r₂ : ℝ) - (k₂ : ℝ)) :=
  one_le_count_matrixSpectrum_of_mulVec_one ((r₂ : ℝ) - (k₂ : ℝ))
    (hco.signedLapMatrix_mulVec_one ℝ)

private lemma charpoly_hermitian_eq_prod_matrixSpectrum {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    M.charpoly = ((matrixSpectrum M).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
  rw [matrixSpectrum_def]
  simpa [M.charpoly_monic.leadingCoeff] using hM.splits_charpoly.eq_prod_roots

private lemma multiset_eq_replicate_count_add_filter_ne {α : Type*} [DecidableEq α]
    (s : Multiset α) (m : α) :
    s = Multiset.replicate (s.count m) m + s.filter (· ≠ m) := by
  ext x; by_cases hx : x = m <;> simp [hx, Multiset.mem_replicate]

private lemma prod_filter_X_sub_C_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (m r : ℝ) :
    (((matrixSpectrum M).filter (· ≠ m)).map fun b ↦
        Polynomial.X - Polynomial.C (b + r)).prod =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ hM.eigenvalues₀ j ≠ m),
        (Polynomial.X - Polynomial.C (hM.eigenvalues₀ j + r)) := by
  rw [matrixSpectrum_eq_map_eigenvalues₀ hM, Multiset.filter_map, Multiset.map_map]; rfl

private lemma charpoly_coRegular_nbhdCorona_aux {V₁ V₂ V_tot : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype V_tot] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V_tot] [Nonempty V₂]
    (M_cor : Matrix V_tot V_tot ℝ) (M₁ : Matrix V₁ V₁ ℝ) (M₂ : Matrix V₂ V₂ ℝ)
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) (μ₂ : V₂ → ℝ) (r₁ : ℕ) (m₂ : ℤ)
    (m₂_R pole : ℝ) (hm₂_eq : (m₂ : ℝ) = m₂_R) (hpole : (r₁ : ℝ) + m₂_R = pole)
    (hm₂ : M₂ *ᵥ (1 : V₂ → ℝ) = m₂_R • (1 : V₂ → ℝ))
    (hcor : M₂.coronal μ₂ = (Fintype.card V₂ : RatFunc ℝ) / (RatFunc.X - RatFunc.C m₂_R))
    (hschur : algebraMap ℝ[X] (RatFunc ℝ) M_cor.charpoly =
      (shiftRatFunc (r₁ : ℝ) (algebraMap ℝ[X] (RatFunc ℝ) M₂.charpoly)) ^ Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁),
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((Fintype.card V₂ : ℝ) * (r₁ : ℝ)) -
            RatFunc.C (hM₁.eigenvalues₀ i) -
            shiftRatFunc (r₁ : ℝ) (M₂.coronal μ₂) *
              RatFunc.C (hM₁.eigenvalues₀ i - (r₁ : ℝ)) ^ 2)) :
    let α := hM₁.eigenvalues₀
    let β := hM₂.eigenvalues₀
    let p := (matrixSpectrum M₂).count m₂_R
    M_cor.charpoly =
      (Polynomial.X - Polynomial.C pole) ^ (Fintype.card V₁ * (p - 1)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₂) ↦ β j ≠ m₂_R),
          (Polynomial.X - Polynomial.C (β j + (r₁ : ℝ))) ^ Fintype.card V₁) *
        ∏ i : Fin (Fintype.card V₁),
          ((Polynomial.X - Polynomial.C
              (qlCoRegularEigenRootPlus r₁ m₂ (Fintype.card V₂) (α i))) *
            (Polynomial.X - Polynomial.C
              (qlCoRegularEigenRootMinus r₁ m₂ (Fintype.card V₂) (α i)))) := by
  subst hm₂_eq; subst hpole
  intro α β p
  have hp : 1 ≤ p := one_le_count_matrixSpectrum_of_mulVec_one (m₂ : ℝ) hm₂
  have hms : matrixSpectrum M₂ =
      (m₂ : ℝ) ::ₘ (Multiset.replicate (p - 1) (m₂ : ℝ) +
        (matrixSpectrum M₂).filter (· ≠ (m₂ : ℝ))) := by
    conv_lhs => rw [multiset_eq_replicate_count_add_filter_ne (matrixSpectrum M₂) (m₂ : ℝ)]
    rw [← Multiset.cons_add]; congr 1
    rw [← Multiset.replicate_succ, Nat.sub_add_cancel hp]
  have hM₂_char : M₂.charpoly =
      (Polynomial.X - Polynomial.C (m₂ : ℝ)) * (Polynomial.X - Polynomial.C (m₂ : ℝ)) ^ (p - 1) *
        (((matrixSpectrum M₂).filter (· ≠ (m₂ : ℝ))).map
          fun b ↦ Polynomial.X - Polynomial.C b).prod := by
    conv_lhs => rw [charpoly_hermitian_eq_prod_matrixSpectrum hM₂, hms]
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.prod_replicate]
    ring
  have hcomp_prod (s : Multiset ℝ) :
      ((s.map fun b ↦ Polynomial.X - Polynomial.C b).prod).comp
          (Polynomial.X - Polynomial.C (r₁ : ℝ)) =
        (s.map fun b ↦ Polynomial.X - Polynomial.C (b + (r₁ : ℝ))).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, ih]
      congr 1; simp only [map_add]; ring
  have hlin (x : ℝ) : (RatFunc.X : RatFunc ℝ) - RatFunc.C x =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C x) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hshift_M₂_pow :
      (shiftRatFunc (r₁ : ℝ) (algebraMap ℝ[X] (RatFunc ℝ) M₂.charpoly)) ^ Fintype.card V₁ =
        ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((r₁ : ℝ) + (m₂ : ℝ))) ^ Fintype.card V₁ *
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((r₁ : ℝ) + (m₂ : ℝ))) ^
            (Fintype.card V₁ * (p - 1)) *
          (algebraMap ℝ[X] (RatFunc ℝ)
              (((matrixSpectrum M₂).filter (· ≠ (m₂ : ℝ))).map
                fun b ↦ Polynomial.X - Polynomial.C (b + (r₁ : ℝ))).prod) ^
            Fintype.card V₁ := by
    rw [shiftRatFunc_algebraMap, hM₂_char]
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp, hcomp_prod]
    rw [show Polynomial.X - Polynomial.C (r₁ : ℝ) - Polynomial.C (m₂ : ℝ) =
      Polynomial.X - Polynomial.C ((r₁ : ℝ) + (m₂ : ℝ)) by simp only [map_add]; ring]
    simp only [map_mul, map_pow, mul_pow, ← pow_mul, mul_comm (p - 1), ← hlin]
  have hshift_cor :
      shiftRatFunc (r₁ : ℝ) (M₂.coronal μ₂) =
        (Fintype.card V₂ : RatFunc ℝ) / (RatFunc.X - RatFunc.C ((r₁ : ℝ) + (m₂ : ℝ))) := by
    rw [hcor, shiftRatFunc_div]
    simp only [map_natCast, map_sub, shiftRatFunc_X, shiftRatFunc_C, map_add]
    congr 1; ring
  have hne : (RatFunc.X : RatFunc ℝ) - RatFunc.C ((r₁ : ℝ) + (m₂ : ℝ)) ≠ 0 :=
    ratFunc_X_sub_C_ne_zero _
  have hpow_prod :
      ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((r₁ : ℝ) + (m₂ : ℝ))) ^ Fintype.card V₁ =
        ∏ _i : Fin (Fintype.card V₁),
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((r₁ : ℝ) + (m₂ : ℝ))) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply RatFunc.algebraMap_injective ℝ
  rw [hschur, hshift_M₂_pow, hshift_cor]
  calc (((RatFunc.X : RatFunc ℝ) - RatFunc.C ((r₁ : ℝ) + (m₂ : ℝ))) ^ Fintype.card V₁ *
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((r₁ : ℝ) + (m₂ : ℝ))) ^
            (Fintype.card V₁ * (p - 1)) *
          (algebraMap ℝ[X] (RatFunc ℝ)
              (((matrixSpectrum M₂).filter (· ≠ (m₂ : ℝ))).map
                fun b ↦ Polynomial.X - Polynomial.C (b + (r₁ : ℝ))).prod) ^
            Fintype.card V₁) *
          ∏ i : Fin (Fintype.card V₁),
            ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((Fintype.card V₂ : ℝ) * (r₁ : ℝ)) -
              RatFunc.C (α i) -
              (Fintype.card V₂ : RatFunc ℝ) /
                ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((r₁ : ℝ) + (m₂ : ℝ))) *
                RatFunc.C (α i - (r₁ : ℝ)) ^ 2)
      = ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((r₁ : ℝ) + (m₂ : ℝ))) ^
            (Fintype.card V₁ * (p - 1)) *
          (algebraMap ℝ[X] (RatFunc ℝ)
              (((matrixSpectrum M₂).filter (· ≠ (m₂ : ℝ))).map
                fun b ↦ Polynomial.X - Polynomial.C (b + (r₁ : ℝ))).prod) ^
            Fintype.card V₁ *
          (((RatFunc.X : RatFunc ℝ) - RatFunc.C ((r₁ : ℝ) + (m₂ : ℝ))) ^ Fintype.card V₁ *
            ∏ i : Fin (Fintype.card V₁),
              ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((Fintype.card V₂ : ℝ) * (r₁ : ℝ)) -
                RatFunc.C (α i) -
                (Fintype.card V₂ : RatFunc ℝ) /
                  ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((r₁ : ℝ) + (m₂ : ℝ))) *
                  RatFunc.C (α i - (r₁ : ℝ)) ^ 2)) := by ring
    _ = ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((r₁ : ℝ) + (m₂ : ℝ))) ^
            (Fintype.card V₁ * (p - 1)) *
          (algebraMap ℝ[X] (RatFunc ℝ)
              (((matrixSpectrum M₂).filter (· ≠ (m₂ : ℝ))).map
                fun b ↦ Polynomial.X - Polynomial.C (b + (r₁ : ℝ))).prod) ^
            Fintype.card V₁ *
          ∏ i : Fin (Fintype.card V₁),
            algebraMap ℝ[X] (RatFunc ℝ)
              ((Polynomial.X - Polynomial.C
                  (qlCoRegularEigenRootPlus r₁ m₂ (Fintype.card V₂) (α i))) *
                (Polynomial.X - Polynomial.C
                  (qlCoRegularEigenRootMinus r₁ m₂ (Fintype.card V₂) (α i)))) := by
          rw [hpow_prod, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [prod_X_sub_qlCoRegularEigenRoot, mul_sub, mul_sub, mul_sub, ← mul_assoc,
            mul_div_cancel₀ _ hne]
          simp only [map_sub, map_mul, map_add, map_pow, map_natCast, RatFunc.algebraMap_X,
            RatFunc.algebraMap_C]
          ring
    _ = algebraMap ℝ[X] (RatFunc ℝ)
          ((Polynomial.X - Polynomial.C ((r₁ : ℝ) + (m₂ : ℝ))) ^ (Fintype.card V₁ * (p - 1)) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₂) ↦ β j ≠ (m₂ : ℝ)),
              (Polynomial.X - Polynomial.C (β j + (r₁ : ℝ))) ^ Fintype.card V₁) *
            ∏ i : Fin (Fintype.card V₁),
              ((Polynomial.X - Polynomial.C
                  (qlCoRegularEigenRootPlus r₁ m₂ (Fintype.card V₂) (α i))) *
                (Polynomial.X - Polynomial.C
                  (qlCoRegularEigenRootMinus r₁ m₂ (Fintype.card V₂) (α i))))) := by
          rw [prod_filter_X_sub_C_eigenvalues₀ hM₂ (m₂ : ℝ) (r₁ : ℝ), Finset.prod_pow, hlin]
          simp only [map_mul, map_pow, map_prod]; rfl

private lemma matrixSpectrum_coRegular_nbhdCorona_aux {V₁ V₂ V_tot : Type*} [Fintype V₁]
    [Fintype V₂] [Fintype V_tot] [DecidableEq V_tot]
    {M_cor : Matrix V_tot V_tot ℝ} {α : Fin (Fintype.card V₁) → ℝ}
    {β : Fin (Fintype.card V₂) → ℝ} {r₁ : ℕ} {m₂ : ℤ} {m₂_R pole : ℝ} {p : ℕ}
    (hchar : M_cor.charpoly =
      (Polynomial.X - Polynomial.C pole) ^ (Fintype.card V₁ * (p - 1)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₂) ↦ β j ≠ m₂_R),
          (Polynomial.X - Polynomial.C (β j + (r₁ : ℝ))) ^ Fintype.card V₁) *
        ∏ i : Fin (Fintype.card V₁),
          ((Polynomial.X - Polynomial.C
              (qlCoRegularEigenRootPlus r₁ m₂ (Fintype.card V₂) (α i))) *
            (Polynomial.X - Polynomial.C
              (qlCoRegularEigenRootMinus r₁ m₂ (Fintype.card V₂) (α i))))) :
    matrixSpectrum M_cor =
      Multiset.replicate (Fintype.card V₁ * (p - 1)) pole +
        Fintype.card V₁ •
          ((Finset.univ.filter fun j : Fin (Fintype.card V₂) ↦ β j ≠ m₂_R).val.map
            fun j ↦ β j + (r₁ : ℝ)) +
        (Finset.univ.val.map (fun i ↦ qlCoRegularEigenRootPlus r₁ m₂ (Fintype.card V₂) (α i)) +
          Finset.univ.val.map
            (fun i ↦ qlCoRegularEigenRootMinus r₁ m₂ (Fintype.card V₂) (α i))) := by
  have hp1 : (Polynomial.X - Polynomial.C pole) ^ (Fintype.card V₁ * (p - 1)) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hp2 : (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₂) ↦ β j ≠ m₂_R),
      (Polynomial.X - Polynomial.C (β j + (r₁ : ℝ))) ^ Fintype.card V₁) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hp3a : (∏ i : Fin (Fintype.card V₁),
      (Polynomial.X - Polynomial.C (qlCoRegularEigenRootPlus r₁ m₂ (Fintype.card V₂) (α i)))) ≠
      0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  have hp3b : (∏ i : Fin (Fintype.card V₁),
      (Polynomial.X - Polynomial.C (qlCoRegularEigenRootMinus r₁ m₂ (Fintype.card V₂) (α i)))) ≠
      0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  have hp2base : (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₂) ↦ β j ≠ m₂_R),
      (Polynomial.X - Polynomial.C (β j + (r₁ : ℝ)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [matrixSpectrum_def, hchar, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hp1 hp2)
      (by rw [Finset.prod_mul_distrib]; exact mul_ne_zero hp3a hp3b)),
    Polynomial.roots_mul (mul_ne_zero hp1 hp2), Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton]
  congr 1
  · congr 1
    rw [Finset.prod_pow, Polynomial.roots_pow, Polynomial.roots_prod _ _ hp2base]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  · rw [Finset.prod_mul_distrib, Polynomial.roots_mul (mul_ne_zero hp3a hp3b),
      Polynomial.roots_prod _ _ hp3a, Polynomial.roots_prod _ _ hp3b]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]

/-- Characteristic polynomial factorization for `Q(Γ₁ * Γ₂)` when `G₁` is `r₁`-regular,
`(G₁, σ₁, μ₁)` is mark-consistent, `Γ₂` is a nonempty `(r₂, k₂)`-co-regular signed graph, and
`μ₂` is its canonical marking. -/
theorem charpoly_signedSignlessLapMatrix_nbhdCorona_of_isCoRegular_canonical {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ}
    {r₁ r₂ : ℕ} {k₂ : ℤ} (hreg : G₁.IsRegularOfDegree r₁) (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁)
    (hco : SimpleGraph.IsCoRegular σ₂ r₂ k₂) :
    let α := (G₁.isHermitian_signedSignlessLapMatrix σ₁ ℝ).eigenvalues₀
    let β := (G₂.isHermitian_signedSignlessLapMatrix σ₂ ℝ).eigenvalues₀
    let p := (matrixSpectrum (G₂.signedSignlessLapMatrix σ₂ ℝ)).count ((r₂ : ℝ) + (k₂ : ℝ))
    ((nbhdCoronaGraph G₁ G₂).signedSignlessLapMatrix
        (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ (SimpleGraph.canonicalMark σ₂)) ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((r₁ : ℝ) + (r₂ : ℝ) + (k₂ : ℝ))) ^
          (Fintype.card V₁ * (p - 1)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₂) ↦ β j ≠ (r₂ : ℝ) + (k₂ : ℝ)),
          (Polynomial.X - Polynomial.C (β j + (r₁ : ℝ))) ^ Fintype.card V₁) *
        ∏ i : Fin (Fintype.card V₁),
          ((Polynomial.X - Polynomial.C
              (qlCoRegularEigenRootPlus r₁ ((r₂ : ℤ) + k₂) (Fintype.card V₂) (α i))) *
            (Polynomial.X - Polynomial.C
              (qlCoRegularEigenRootMinus r₁ ((r₂ : ℤ) + k₂) (Fintype.card V₂) (α i)))) :=
  charpoly_coRegular_nbhdCorona_aux _ _ _ (G₁.isHermitian_signedSignlessLapMatrix σ₁ ℝ)
    (G₂.isHermitian_signedSignlessLapMatrix σ₂ ℝ)
    (fun v ↦ ((SimpleGraph.canonicalMark σ₂ v : ℤ) : ℝ)) r₁ ((r₂ : ℤ) + k₂)
    ((r₂ : ℝ) + (k₂ : ℝ)) ((r₁ : ℝ) + (r₂ : ℝ) + (k₂ : ℝ)) (by push_cast; rfl)
    (add_assoc _ _ _).symm (hco.signedSignlessLapMatrix_mulVec_one ℝ)
    (coronal_signedSignlessLapMatrix_of_isCoRegular_canonical (F := ℝ) hco)
    (algebraMap_charpoly_signedSignlessLapMatrix_nbhdCorona G₂ σ₂
      (SimpleGraph.canonicalMark σ₂) hreg hμ₁)

/-- `Q`-spectrum multiset decomposition for `Γ₁ * Γ₂` when `G₁` is `r₁`-regular, `(G₁, σ₁, μ₁)` is
mark-consistent, `Γ₂` is a nonempty `(r₂, k₂)`-co-regular signed graph, and `μ₂` is its canonical
marking. -/
theorem matrixSpectrum_signedSignlessLapMatrix_nbhdCorona_of_isCoRegular_canonical
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ}
    {r₁ r₂ : ℕ} {k₂ : ℤ} (hreg : G₁.IsRegularOfDegree r₁) (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁)
    (hco : SimpleGraph.IsCoRegular σ₂ r₂ k₂) :
    let α := (G₁.isHermitian_signedSignlessLapMatrix σ₁ ℝ).eigenvalues₀
    let β := (G₂.isHermitian_signedSignlessLapMatrix σ₂ ℝ).eigenvalues₀
    let p := (matrixSpectrum (G₂.signedSignlessLapMatrix σ₂ ℝ)).count ((r₂ : ℝ) + (k₂ : ℝ))
    matrixSpectrum ((nbhdCoronaGraph G₁ G₂).signedSignlessLapMatrix
        (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ (SimpleGraph.canonicalMark σ₂)) ℝ) =
      Multiset.replicate (Fintype.card V₁ * (p - 1)) ((r₁ : ℝ) + (r₂ : ℝ) + (k₂ : ℝ)) +
        Fintype.card V₁ •
          ((Finset.univ.filter fun j : Fin (Fintype.card V₂) ↦ β j ≠ (r₂ : ℝ) + (k₂ : ℝ)).val.map
            fun j ↦ β j + (r₁ : ℝ)) +
        (Finset.univ.val.map
            (fun i ↦ qlCoRegularEigenRootPlus r₁ ((r₂ : ℤ) + k₂) (Fintype.card V₂) (α i)) +
          Finset.univ.val.map
            (fun i ↦ qlCoRegularEigenRootMinus r₁ ((r₂ : ℤ) + k₂) (Fintype.card V₂) (α i))) :=
  matrixSpectrum_coRegular_nbhdCorona_aux
    (charpoly_signedSignlessLapMatrix_nbhdCorona_of_isCoRegular_canonical hreg hμ₁ hco)

/-- Characteristic polynomial factorization for `Q(Γ₁ * Γ₂)` when `G₁` is `r₁`-regular,
`(G₁, σ₁, μ₁)` is mark-consistent, `Γ₂` is a nonempty `(r₂, k₂)`-co-regular signed graph, and
`μ₂` is constant `c : ℤˣ`. -/
theorem charpoly_signedSignlessLapMatrix_nbhdCorona_of_isCoRegular_const {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ} {μ₂ : V₂ → ℤˣ}
    {r₁ r₂ : ℕ} {k₂ : ℤ} {c : ℤˣ} (hreg : G₁.IsRegularOfDegree r₁)
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) (hco : SimpleGraph.IsCoRegular σ₂ r₂ k₂)
    (hμ₂ : ∀ v, μ₂ v = c) :
    let α := (G₁.isHermitian_signedSignlessLapMatrix σ₁ ℝ).eigenvalues₀
    let β := (G₂.isHermitian_signedSignlessLapMatrix σ₂ ℝ).eigenvalues₀
    let p := (matrixSpectrum (G₂.signedSignlessLapMatrix σ₂ ℝ)).count ((r₂ : ℝ) + (k₂ : ℝ))
    ((nbhdCoronaGraph G₁ G₂).signedSignlessLapMatrix
        (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((r₁ : ℝ) + (r₂ : ℝ) + (k₂ : ℝ))) ^
          (Fintype.card V₁ * (p - 1)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₂) ↦ β j ≠ (r₂ : ℝ) + (k₂ : ℝ)),
          (Polynomial.X - Polynomial.C (β j + (r₁ : ℝ))) ^ Fintype.card V₁) *
        ∏ i : Fin (Fintype.card V₁),
          ((Polynomial.X - Polynomial.C
              (qlCoRegularEigenRootPlus r₁ ((r₂ : ℤ) + k₂) (Fintype.card V₂) (α i))) *
            (Polynomial.X - Polynomial.C
              (qlCoRegularEigenRootMinus r₁ ((r₂ : ℤ) + k₂) (Fintype.card V₂) (α i)))) :=
  charpoly_coRegular_nbhdCorona_aux _ _ _ (G₁.isHermitian_signedSignlessLapMatrix σ₁ ℝ)
    (G₂.isHermitian_signedSignlessLapMatrix σ₂ ℝ) (fun v ↦ ((μ₂ v : ℤ) : ℝ)) r₁
    ((r₂ : ℤ) + k₂) ((r₂ : ℝ) + (k₂ : ℝ)) ((r₁ : ℝ) + (r₂ : ℝ) + (k₂ : ℝ)) (by push_cast; rfl)
    (add_assoc _ _ _).symm (hco.signedSignlessLapMatrix_mulVec_one ℝ)
    (coronal_signedSignlessLapMatrix_of_isCoRegular_const (F := ℝ) hco (c := c)
      fun v ↦ by simp [hμ₂ v])
    (algebraMap_charpoly_signedSignlessLapMatrix_nbhdCorona G₂ σ₂ μ₂ hreg hμ₁)

/-- `Q`-spectrum multiset decomposition for `Γ₁ * Γ₂` when `G₁` is `r₁`-regular, `(G₁, σ₁, μ₁)` is
mark-consistent, `Γ₂` is a nonempty `(r₂, k₂)`-co-regular signed graph, and `μ₂` is constant. -/
theorem matrixSpectrum_signedSignlessLapMatrix_nbhdCorona_of_isCoRegular_const {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ} {μ₂ : V₂ → ℤˣ}
    {r₁ r₂ : ℕ} {k₂ : ℤ} {c : ℤˣ} (hreg : G₁.IsRegularOfDegree r₁)
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) (hco : SimpleGraph.IsCoRegular σ₂ r₂ k₂)
    (hμ₂ : ∀ v, μ₂ v = c) :
    let α := (G₁.isHermitian_signedSignlessLapMatrix σ₁ ℝ).eigenvalues₀
    let β := (G₂.isHermitian_signedSignlessLapMatrix σ₂ ℝ).eigenvalues₀
    let p := (matrixSpectrum (G₂.signedSignlessLapMatrix σ₂ ℝ)).count ((r₂ : ℝ) + (k₂ : ℝ))
    matrixSpectrum ((nbhdCoronaGraph G₁ G₂).signedSignlessLapMatrix
        (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) ℝ) =
      Multiset.replicate (Fintype.card V₁ * (p - 1)) ((r₁ : ℝ) + (r₂ : ℝ) + (k₂ : ℝ)) +
        Fintype.card V₁ •
          ((Finset.univ.filter fun j : Fin (Fintype.card V₂) ↦ β j ≠ (r₂ : ℝ) + (k₂ : ℝ)).val.map
            fun j ↦ β j + (r₁ : ℝ)) +
        (Finset.univ.val.map
            (fun i ↦ qlCoRegularEigenRootPlus r₁ ((r₂ : ℤ) + k₂) (Fintype.card V₂) (α i)) +
          Finset.univ.val.map
            (fun i ↦ qlCoRegularEigenRootMinus r₁ ((r₂ : ℤ) + k₂) (Fintype.card V₂) (α i))) :=
  matrixSpectrum_coRegular_nbhdCorona_aux
    (charpoly_signedSignlessLapMatrix_nbhdCorona_of_isCoRegular_const hreg hμ₁ hco hμ₂)

/-- Characteristic polynomial factorization for `L(Γ₁ * Γ₂)` when `G₁` is `r₁`-regular,
`(G₁, σ₁, μ₁)` is mark-consistent, `Γ₂` is a nonempty `(r₂, k₂)`-co-regular signed graph, and
`μ₂` is its canonical marking. -/
theorem charpoly_signedLapMatrix_nbhdCorona_of_isCoRegular_canonical {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ}
    {r₁ r₂ : ℕ} {k₂ : ℤ} (hreg : G₁.IsRegularOfDegree r₁) (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁)
    (hco : SimpleGraph.IsCoRegular σ₂ r₂ k₂) :
    let α := (G₁.isHermitian_signedLapMatrix σ₁ ℝ).eigenvalues₀
    let β := (G₂.isHermitian_signedLapMatrix σ₂ ℝ).eigenvalues₀
    let p := (matrixSpectrum (G₂.signedLapMatrix σ₂ ℝ)).count ((r₂ : ℝ) - (k₂ : ℝ))
    ((nbhdCoronaGraph G₁ G₂).signedLapMatrix
        (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ (SimpleGraph.canonicalMark σ₂)) ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((r₁ : ℝ) + (r₂ : ℝ) - (k₂ : ℝ))) ^
          (Fintype.card V₁ * (p - 1)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₂) ↦ β j ≠ (r₂ : ℝ) - (k₂ : ℝ)),
          (Polynomial.X - Polynomial.C (β j + (r₁ : ℝ))) ^ Fintype.card V₁) *
        ∏ i : Fin (Fintype.card V₁),
          ((Polynomial.X - Polynomial.C
              (qlCoRegularEigenRootPlus r₁ ((r₂ : ℤ) - k₂) (Fintype.card V₂) (α i))) *
            (Polynomial.X - Polynomial.C
              (qlCoRegularEigenRootMinus r₁ ((r₂ : ℤ) - k₂) (Fintype.card V₂) (α i)))) :=
  charpoly_coRegular_nbhdCorona_aux _ _ _ (G₁.isHermitian_signedLapMatrix σ₁ ℝ)
    (G₂.isHermitian_signedLapMatrix σ₂ ℝ) (fun v ↦ ((SimpleGraph.canonicalMark σ₂ v : ℤ) : ℝ)) r₁
    ((r₂ : ℤ) - k₂) ((r₂ : ℝ) - (k₂ : ℝ)) ((r₁ : ℝ) + (r₂ : ℝ) - (k₂ : ℝ)) (by push_cast; rfl)
    (add_sub_assoc _ _ _).symm (hco.signedLapMatrix_mulVec_one ℝ)
    (coronal_signedLapMatrix_of_isCoRegular_canonical (F := ℝ) hco)
    (algebraMap_charpoly_signedLapMatrix_nbhdCorona_sub G₂ σ₂
      (SimpleGraph.canonicalMark σ₂) hreg hμ₁)

/-- `L`-spectrum multiset decomposition for `Γ₁ * Γ₂` when `G₁` is `r₁`-regular, `(G₁, σ₁, μ₁)` is
mark-consistent, `Γ₂` is a nonempty `(r₂, k₂)`-co-regular signed graph, and `μ₂` is its canonical
marking. -/
theorem matrixSpectrum_signedLapMatrix_nbhdCorona_of_isCoRegular_canonical {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ}
    {r₁ r₂ : ℕ} {k₂ : ℤ} (hreg : G₁.IsRegularOfDegree r₁) (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁)
    (hco : SimpleGraph.IsCoRegular σ₂ r₂ k₂) :
    let α := (G₁.isHermitian_signedLapMatrix σ₁ ℝ).eigenvalues₀
    let β := (G₂.isHermitian_signedLapMatrix σ₂ ℝ).eigenvalues₀
    let p := (matrixSpectrum (G₂.signedLapMatrix σ₂ ℝ)).count ((r₂ : ℝ) - (k₂ : ℝ))
    matrixSpectrum ((nbhdCoronaGraph G₁ G₂).signedLapMatrix
        (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ (SimpleGraph.canonicalMark σ₂)) ℝ) =
      Multiset.replicate (Fintype.card V₁ * (p - 1)) ((r₁ : ℝ) + (r₂ : ℝ) - (k₂ : ℝ)) +
        Fintype.card V₁ •
          ((Finset.univ.filter fun j : Fin (Fintype.card V₂) ↦ β j ≠ (r₂ : ℝ) - (k₂ : ℝ)).val.map
            fun j ↦ β j + (r₁ : ℝ)) +
        (Finset.univ.val.map
            (fun i ↦ qlCoRegularEigenRootPlus r₁ ((r₂ : ℤ) - k₂) (Fintype.card V₂) (α i)) +
          Finset.univ.val.map
            (fun i ↦ qlCoRegularEigenRootMinus r₁ ((r₂ : ℤ) - k₂) (Fintype.card V₂) (α i))) :=
  matrixSpectrum_coRegular_nbhdCorona_aux
    (charpoly_signedLapMatrix_nbhdCorona_of_isCoRegular_canonical hreg hμ₁ hco)

/-- Characteristic polynomial factorization for `L(Γ₁ * Γ₂)` when `G₁` is `r₁`-regular,
`(G₁, σ₁, μ₁)` is mark-consistent, `Γ₂` is a nonempty `(r₂, k₂)`-co-regular signed graph, and
`μ₂` is constant `c : ℤˣ`. -/
theorem charpoly_signedLapMatrix_nbhdCorona_of_isCoRegular_const {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ} {μ₂ : V₂ → ℤˣ}
    {r₁ r₂ : ℕ} {k₂ : ℤ} {c : ℤˣ} (hreg : G₁.IsRegularOfDegree r₁)
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) (hco : SimpleGraph.IsCoRegular σ₂ r₂ k₂)
    (hμ₂ : ∀ v, μ₂ v = c) :
    let α := (G₁.isHermitian_signedLapMatrix σ₁ ℝ).eigenvalues₀
    let β := (G₂.isHermitian_signedLapMatrix σ₂ ℝ).eigenvalues₀
    let p := (matrixSpectrum (G₂.signedLapMatrix σ₂ ℝ)).count ((r₂ : ℝ) - (k₂ : ℝ))
    ((nbhdCoronaGraph G₁ G₂).signedLapMatrix
        (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((r₁ : ℝ) + (r₂ : ℝ) - (k₂ : ℝ))) ^
          (Fintype.card V₁ * (p - 1)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₂) ↦ β j ≠ (r₂ : ℝ) - (k₂ : ℝ)),
          (Polynomial.X - Polynomial.C (β j + (r₁ : ℝ))) ^ Fintype.card V₁) *
        ∏ i : Fin (Fintype.card V₁),
          ((Polynomial.X - Polynomial.C
              (qlCoRegularEigenRootPlus r₁ ((r₂ : ℤ) - k₂) (Fintype.card V₂) (α i))) *
            (Polynomial.X - Polynomial.C
              (qlCoRegularEigenRootMinus r₁ ((r₂ : ℤ) - k₂) (Fintype.card V₂) (α i)))) :=
  charpoly_coRegular_nbhdCorona_aux _ _ _ (G₁.isHermitian_signedLapMatrix σ₁ ℝ)
    (G₂.isHermitian_signedLapMatrix σ₂ ℝ) (fun v ↦ ((μ₂ v : ℤ) : ℝ)) r₁ ((r₂ : ℤ) - k₂)
    ((r₂ : ℝ) - (k₂ : ℝ)) ((r₁ : ℝ) + (r₂ : ℝ) - (k₂ : ℝ)) (by push_cast; rfl)
    (add_sub_assoc _ _ _).symm (hco.signedLapMatrix_mulVec_one ℝ)
    (coronal_signedLapMatrix_of_isCoRegular_const (F := ℝ) hco (c := c)
      fun v ↦ by simp [hμ₂ v])
    (algebraMap_charpoly_signedLapMatrix_nbhdCorona_sub G₂ σ₂ μ₂ hreg hμ₁)

/-- `L`-spectrum multiset decomposition for `Γ₁ * Γ₂` when `G₁` is `r₁`-regular, `(G₁, σ₁, μ₁)` is
mark-consistent, `Γ₂` is a nonempty `(r₂, k₂)`-co-regular signed graph, and `μ₂` is constant. -/
theorem matrixSpectrum_signedLapMatrix_nbhdCorona_of_isCoRegular_const {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ} {μ₂ : V₂ → ℤˣ}
    {r₁ r₂ : ℕ} {k₂ : ℤ} {c : ℤˣ} (hreg : G₁.IsRegularOfDegree r₁)
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) (hco : SimpleGraph.IsCoRegular σ₂ r₂ k₂)
    (hμ₂ : ∀ v, μ₂ v = c) :
    let α := (G₁.isHermitian_signedLapMatrix σ₁ ℝ).eigenvalues₀
    let β := (G₂.isHermitian_signedLapMatrix σ₂ ℝ).eigenvalues₀
    let p := (matrixSpectrum (G₂.signedLapMatrix σ₂ ℝ)).count ((r₂ : ℝ) - (k₂ : ℝ))
    matrixSpectrum ((nbhdCoronaGraph G₁ G₂).signedLapMatrix
        (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) ℝ) =
      Multiset.replicate (Fintype.card V₁ * (p - 1)) ((r₁ : ℝ) + (r₂ : ℝ) - (k₂ : ℝ)) +
        Fintype.card V₁ •
          ((Finset.univ.filter fun j : Fin (Fintype.card V₂) ↦ β j ≠ (r₂ : ℝ) - (k₂ : ℝ)).val.map
            fun j ↦ β j + (r₁ : ℝ)) +
        (Finset.univ.val.map
            (fun i ↦ qlCoRegularEigenRootPlus r₁ ((r₂ : ℤ) - k₂) (Fintype.card V₂) (α i)) +
          Finset.univ.val.map
            (fun i ↦ qlCoRegularEigenRootMinus r₁ ((r₂ : ℤ) - k₂) (Fintype.card V₂) (α i))) :=
  matrixSpectrum_coRegular_nbhdCorona_aux
    (charpoly_signedLapMatrix_nbhdCorona_of_isCoRegular_const hreg hμ₁ hco hμ₂)

end CoRegularNbhdCoronaSpectra

/-! ### 4. Star-Graph Neighbourhood Corona `Q`- and `L`-Spectra -/

section StarNbhdCoronaSpectra

/-- The monic cubic polynomial whose roots yield `3 * Fintype.card V₁` eigenvalues of
`Q(Γ₁ * K_{1, n})` (with `c = 2 n μ₂(v₁)`) and `L(Γ₁ * K_{1, n})` (with `c = -2 n μ₂(v₁)`). -/
noncomputable def starQLCubic (r₁ n : ℕ) (α c : ℝ) : ℝ[X] :=
  Polynomial.X ^ 3 -
    Polynomial.C ((n + 3 : ℝ) * (r₁ : ℝ) + (n + 1 : ℝ) + α) * Polynomial.X ^ 2 +
    Polynomial.C ((r₁ : ℝ) ^ 2 * (2 * (n : ℝ) + 3) + (r₁ : ℝ) * (n + 1 : ℝ) * (n + 2 : ℝ) +
      (2 * (r₁ : ℝ) + (n : ℝ) + 1) * α - (n + 1 : ℝ) * (α - (r₁ : ℝ)) ^ 2) * Polynomial.X -
    Polynomial.C (((n + 1 : ℝ) * (r₁ : ℝ) + α) * (r₁ : ℝ) * ((r₁ : ℝ) + (n : ℝ) + 1) -
      ((n + 1 : ℝ) * (r₁ : ℝ) + ((n : ℝ) ^ 2 + 1) - c) * (α - (r₁ : ℝ)) ^ 2)

/-- Definitional expansion of `starQLCubic`. -/
theorem starQLCubic_def (r₁ n : ℕ) (α c : ℝ) :
    starQLCubic r₁ n α c =
      Polynomial.X ^ 3 -
        Polynomial.C ((n + 3 : ℝ) * (r₁ : ℝ) + (n + 1 : ℝ) + α) * Polynomial.X ^ 2 +
        Polynomial.C ((r₁ : ℝ) ^ 2 * (2 * (n : ℝ) + 3) + (r₁ : ℝ) * (n + 1 : ℝ) * (n + 2 : ℝ) +
          (2 * (r₁ : ℝ) + (n : ℝ) + 1) * α - (n + 1 : ℝ) * (α - (r₁ : ℝ)) ^ 2) *
          Polynomial.X -
        Polynomial.C (((n + 1 : ℝ) * (r₁ : ℝ) + α) * (r₁ : ℝ) * ((r₁ : ℝ) + (n : ℝ) + 1) -
          ((n + 1 : ℝ) * (r₁ : ℝ) + ((n : ℝ) ^ 2 + 1) - c) * (α - (r₁ : ℝ)) ^ 2) :=
  rfl

/-- Factored Schur-numerator representation of `starQLCubic`. -/
theorem starQLCubic_eq_factored (r₁ n : ℕ) (α c : ℝ) :
    starQLCubic r₁ n α c =
      (Polynomial.X - Polynomial.C ((n + 1 : ℝ) * (r₁ : ℝ) + α)) *
        (Polynomial.X - Polynomial.C (r₁ : ℝ)) *
        (Polynomial.X - Polynomial.C ((r₁ : ℝ) + (n : ℝ) + 1)) -
      (Polynomial.C (n + 1 : ℝ) * (Polynomial.X - Polynomial.C (r₁ : ℝ)) -
        Polynomial.C ((n : ℝ) ^ 2 + 1) + Polynomial.C c) *
        Polynomial.C ((α - (r₁ : ℝ)) ^ 2) := by
  rw [starQLCubic_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, Polynomial.C_1]
  ring

private lemma starQLCubic_eq_X_pow_sub (r₁ n : ℕ) (α c : ℝ) :
    ∃ q : ℝ[X], q.degree < (3 : ℕ) ∧ q.natDegree < (Polynomial.X ^ 3 : ℝ[X]).natDegree ∧
      starQLCubic r₁ n α c = Polynomial.X ^ 3 - q := by
  refine ⟨Polynomial.C ((n + 3 : ℝ) * (r₁ : ℝ) + (n + 1 : ℝ) + α) * Polynomial.X ^ 2 -
      Polynomial.C ((r₁ : ℝ) ^ 2 * (2 * (n : ℝ) + 3) + (r₁ : ℝ) * (n + 1 : ℝ) * (n + 2 : ℝ) +
        (2 * (r₁ : ℝ) + (n : ℝ) + 1) * α - (n + 1 : ℝ) * (α - (r₁ : ℝ)) ^ 2) * Polynomial.X +
      Polynomial.C (((n + 1 : ℝ) * (r₁ : ℝ) + α) * (r₁ : ℝ) * ((r₁ : ℝ) + (n : ℝ) + 1) -
        ((n + 1 : ℝ) * (r₁ : ℝ) + ((n : ℝ) ^ 2 + 1) - c) * (α - (r₁ : ℝ)) ^ 2),
    by compute_degree!, by rw [Polynomial.natDegree_X_pow]; compute_degree!,
    by rw [starQLCubic_def]; ring⟩

/-- `starQLCubic r₁ n α c` is monic of degree `3`. -/
theorem starQLCubic_monic (r₁ n : ℕ) (α c : ℝ) : (starQLCubic r₁ n α c).Monic := by
  obtain ⟨q, hdeg, -, hq⟩ := starQLCubic_eq_X_pow_sub r₁ n α c
  rw [hq]; exact Polynomial.monic_X_pow_sub hdeg

/-- `starQLCubic r₁ n α c` has `natDegree = 3`. -/
theorem starQLCubic_natDegree (r₁ n : ℕ) (α c : ℝ) : (starQLCubic r₁ n α c).natDegree = 3 := by
  obtain ⟨q, -, hdeg, hq⟩ := starQLCubic_eq_X_pow_sub r₁ n α c
  rw [hq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg, Polynomial.natDegree_X_pow]

private lemma charpoly_starGraph_nbhdCorona_aux {V₁ V₂ V_tot : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype V_tot] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V_tot]
    (M_cor : Matrix V_tot V_tot ℝ) (M₁ : Matrix V₁ V₁ ℝ) (M₂ : Matrix V₂ V₂ ℝ)
    (hM₁ : M₁.IsHermitian) {n : ℕ} (hcard : Fintype.card V₂ = n + 1) (μ₂ : V₂ → ℝ) (r₁ : ℕ)
    (c : ℝ)
    (hchar₂ : M₂.charpoly =
      Polynomial.X * (Polynomial.X - 1) ^ (n - 1) * (Polynomial.X - ((n : ℝ[X]) + 1)))
    (hcor : M₂.coronal μ₂ =
      ((n + 1 : RatFunc ℝ) * RatFunc.X - ((n : RatFunc ℝ) ^ 2 + 1) + RatFunc.C c) /
        (RatFunc.X * (RatFunc.X - ((n : RatFunc ℝ) + 1))))
    (hschur : algebraMap ℝ[X] (RatFunc ℝ) M_cor.charpoly =
      (shiftRatFunc (r₁ : ℝ) (algebraMap ℝ[X] (RatFunc ℝ) M₂.charpoly)) ^ Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁),
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((Fintype.card V₂ : ℝ) * (r₁ : ℝ)) -
            RatFunc.C (hM₁.eigenvalues₀ i) -
            shiftRatFunc (r₁ : ℝ) (M₂.coronal μ₂) *
              RatFunc.C (hM₁.eigenvalues₀ i - (r₁ : ℝ)) ^ 2)) :
    let α := hM₁.eigenvalues₀
    M_cor.charpoly =
      (Polynomial.X - Polynomial.C (1 + (r₁ : ℝ))) ^ (Fintype.card V₁ * (n - 1)) *
        ∏ i : Fin (Fintype.card V₁), starQLCubic r₁ n (α i) c := by
  intro α
  have hlin (x : ℝ) : (RatFunc.X : RatFunc ℝ) - RatFunc.C x =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C x) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hshift_M₂_pow :
      (shiftRatFunc (r₁ : ℝ) (algebraMap ℝ[X] (RatFunc ℝ) M₂.charpoly)) ^ Fintype.card V₁ =
        ((RatFunc.X : RatFunc ℝ) - RatFunc.C (r₁ : ℝ)) ^ Fintype.card V₁ *
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C (1 + (r₁ : ℝ))) ^
            (Fintype.card V₁ * (n - 1)) *
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((r₁ : ℝ) + (n : ℝ) + 1)) ^
            Fintype.card V₁ := by
    rw [shiftRatFunc_algebraMap, hchar₂]
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.add_comp, Polynomial.natCast_comp]
    rw [show (Polynomial.X - Polynomial.C (r₁ : ℝ) - 1 : ℝ[X]) =
        Polynomial.X - Polynomial.C (1 + (r₁ : ℝ)) by simp only [map_add, Polynomial.C_1]; ring,
      show (Polynomial.X - Polynomial.C (r₁ : ℝ) - ((n : ℝ[X]) + 1) : ℝ[X]) =
        Polynomial.X - Polynomial.C ((r₁ : ℝ) + (n : ℝ) + 1) by
        simp only [map_add, map_natCast, Polynomial.C_1]; ring]
    simp only [map_mul, map_pow, mul_pow, ← pow_mul, mul_comm (n - 1), ← hlin]
  have hshift_cor :
      shiftRatFunc (r₁ : ℝ) (M₂.coronal μ₂) =
        ((n + 1 : RatFunc ℝ) * (RatFunc.X - RatFunc.C (r₁ : ℝ)) -
            ((n : RatFunc ℝ) ^ 2 + 1) + RatFunc.C c) /
          ((RatFunc.X - RatFunc.C (r₁ : ℝ)) *
            (RatFunc.X - RatFunc.C ((r₁ : ℝ) + (n : ℝ) + 1))) := by
    rw [hcor, shiftRatFunc_div]
    simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_one, shiftRatFunc_X,
      shiftRatFunc_C]
    congr 2; ring
  have hden : ((RatFunc.X : RatFunc ℝ) - RatFunc.C (r₁ : ℝ)) *
      (RatFunc.X - RatFunc.C ((r₁ : ℝ) + (n : ℝ) + 1)) ≠ 0 :=
    mul_ne_zero (ratFunc_X_sub_C_ne_zero _) (ratFunc_X_sub_C_ne_zero _)
  let D : RatFunc ℝ := ((RatFunc.X : RatFunc ℝ) - RatFunc.C (r₁ : ℝ)) *
    (RatFunc.X - RatFunc.C ((r₁ : ℝ) + (n : ℝ) + 1))
  have hD_pow : D ^ Fintype.card V₁ = ∏ _i : Fin (Fintype.card V₁), D := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply RatFunc.algebraMap_injective ℝ
  rw [hschur, hshift_M₂_pow, hshift_cor]
  calc (((RatFunc.X : RatFunc ℝ) - RatFunc.C (r₁ : ℝ)) ^ Fintype.card V₁ *
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C (1 + (r₁ : ℝ))) ^
            (Fintype.card V₁ * (n - 1)) *
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((r₁ : ℝ) + (n : ℝ) + 1)) ^
            Fintype.card V₁) *
          ∏ i : Fin (Fintype.card V₁),
            ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((Fintype.card V₂ : ℝ) * (r₁ : ℝ)) -
              RatFunc.C (α i) -
              ((n + 1 : RatFunc ℝ) * (RatFunc.X - RatFunc.C (r₁ : ℝ)) -
                  ((n : RatFunc ℝ) ^ 2 + 1) + RatFunc.C c) /
                D * RatFunc.C (α i - (r₁ : ℝ)) ^ 2)
      = ((RatFunc.X : RatFunc ℝ) - RatFunc.C (1 + (r₁ : ℝ))) ^
            (Fintype.card V₁ * (n - 1)) *
          (D ^ Fintype.card V₁ *
            ∏ i : Fin (Fintype.card V₁),
              ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((Fintype.card V₂ : ℝ) * (r₁ : ℝ)) -
                RatFunc.C (α i) -
                ((n + 1 : RatFunc ℝ) * (RatFunc.X - RatFunc.C (r₁ : ℝ)) -
                    ((n : RatFunc ℝ) ^ 2 + 1) + RatFunc.C c) /
                  D * RatFunc.C (α i - (r₁ : ℝ)) ^ 2)) := by
          dsimp only [D]; rw [mul_pow]; ring
    _ = ((RatFunc.X : RatFunc ℝ) - RatFunc.C (1 + (r₁ : ℝ))) ^
            (Fintype.card V₁ * (n - 1)) *
          ∏ i : Fin (Fintype.card V₁), algebraMap ℝ[X] (RatFunc ℝ) (starQLCubic r₁ n (α i) c) := by
          rw [hD_pow, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [starQLCubic_eq_factored, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hden, hcard,
            Nat.cast_add, Nat.cast_one]
          dsimp only [D]
          simp only [map_sub, map_mul, map_add, map_pow, map_natCast, map_one,
            RatFunc.algebraMap_X, RatFunc.algebraMap_C]
          ring
    _ = algebraMap ℝ[X] (RatFunc ℝ)
          ((Polynomial.X - Polynomial.C (1 + (r₁ : ℝ))) ^ (Fintype.card V₁ * (n - 1)) *
            ∏ i : Fin (Fintype.card V₁), starQLCubic r₁ n (α i) c) := by
          rw [hlin]; simp only [map_mul, map_pow, map_prod]

private lemma splits_and_matrixSpectrum_starGraph_aux {V₁ V_tot : Type*} [Fintype V₁]
    [Fintype V_tot] [DecidableEq V_tot] {M_cor : Matrix V_tot V_tot ℝ}
    (hM_cor : M_cor.IsHermitian) {α : Fin (Fintype.card V₁) → ℝ} {r₁ n : ℕ} {c : ℝ}
    (hchar : M_cor.charpoly =
      (Polynomial.X - Polynomial.C (1 + (r₁ : ℝ))) ^ (Fintype.card V₁ * (n - 1)) *
        ∏ i : Fin (Fintype.card V₁), starQLCubic r₁ n (α i) c) :
    (∀ i : Fin (Fintype.card V₁),
        (starQLCubic r₁ n (α i) c).Splits ∧ (starQLCubic r₁ n (α i) c).roots.card = 3) ∧
      matrixSpectrum M_cor =
        Multiset.replicate (Fintype.card V₁ * (n - 1)) (1 + (r₁ : ℝ)) +
          Finset.univ.val.bind fun i : Fin (Fintype.card V₁) ↦
            (starQLCubic r₁ n (α i) c).roots := by
  have hsplits : ∀ i : Fin (Fintype.card V₁),
      (starQLCubic r₁ n (α i) c).Splits ∧ (starQLCubic r₁ n (α i) c).roots.card = 3 := by
    intro i
    have hdvd : starQLCubic r₁ n (α i) c ∣ M_cor.charpoly := by
      rw [hchar]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    have hs : (starQLCubic r₁ n (α i) c).Splits :=
      hM_cor.splits_charpoly.of_dvd (Matrix.charpoly_monic M_cor).ne_zero hdvd
    exact ⟨hs, by rw [← hs.natDegree_eq_card_roots, starQLCubic_natDegree]⟩
  refine ⟨hsplits, ?_⟩
  have hp1_ne : (Polynomial.X - Polynomial.C (1 + (r₁ : ℝ))) ^ (Fintype.card V₁ * (n - 1)) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hp2_ne : (∏ i : Fin (Fintype.card V₁), starQLCubic r₁ n (α i) c) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (starQLCubic_monic r₁ n (α i) c).ne_zero
  rw [matrixSpectrum_def, hchar, Polynomial.roots_mul (mul_ne_zero hp1_ne hp2_ne),
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    Polynomial.roots_prod _ _ hp2_ne]

/-- Characteristic polynomial factorization for `Q(Γ₁ * K_{1, n})` when `G₁` is `r₁`-regular,
`(G₁, σ₁, μ₁)` is mark-consistent, and `K_{1, n}` (`1 ≤ n`, `|V₂| = n + 1`, center `v₁`) carries
its canonical marking. -/
theorem charpoly_signedSignlessLapMatrix_nbhdCorona_starGraph {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card V₂ = n + 1) (v₁ : V₂)
    [DecidableRel (nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} (σ₂ : (SimpleGraph.starGraph v₁).EdgeLabeling ℤˣ)
    {μ₁ : V₁ → ℤˣ} {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁)
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) :
    let γ := (G₁.isHermitian_signedSignlessLapMatrix σ₁ ℝ).eigenvalues₀
    let c := 2 * (n : ℝ) * ((SimpleGraph.canonicalMark σ₂ v₁ : ℤ) : ℝ)
    ((nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).signedSignlessLapMatrix
        (nbhdCoronaSig G₁ (SimpleGraph.starGraph v₁) σ₁ σ₂ μ₁ (SimpleGraph.canonicalMark σ₂))
        ℝ).charpoly =
      (Polynomial.X - Polynomial.C (1 + (r₁ : ℝ))) ^ (Fintype.card V₁ * (n - 1)) *
        ∏ i : Fin (Fintype.card V₁), starQLCubic r₁ n (γ i) c :=
  charpoly_starGraph_nbhdCorona_aux _ (G₁.signedSignlessLapMatrix σ₁ ℝ)
    ((SimpleGraph.starGraph v₁).signedSignlessLapMatrix σ₂ ℝ)
    (G₁.isHermitian_signedSignlessLapMatrix σ₁ ℝ) hcard
    (fun v ↦ ((SimpleGraph.canonicalMark σ₂ v : ℤ) : ℝ)) r₁
    (2 * (n : ℝ) * ((SimpleGraph.canonicalMark σ₂ v₁ : ℤ) : ℝ))
    (SimpleGraph.charpoly_signedSignlessLapMatrix_starGraph hn hcard v₁ σ₂ ℝ)
    (by rw [coronal_signedSignlessLapMatrix_starGraph_canonical (F := ℝ) hcard v₁ σ₂]
        simp only [map_mul, map_ofNat, map_natCast, mul_assoc])
    (algebraMap_charpoly_signedSignlessLapMatrix_nbhdCorona (SimpleGraph.starGraph v₁) σ₂
      (SimpleGraph.canonicalMark σ₂) hreg hμ₁)

/-- Each cubic factor `starQLCubic` associated with `Q(Γ₁ * K_{1, n})` splits over `ℝ` with `3`
roots (counted with multiplicity). -/
theorem splits_starQLCubic_signedSignlessLapMatrix {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card V₂ = n + 1) (v₁ : V₂)
    {σ₁ : G₁.EdgeLabeling ℤˣ} (σ₂ : (SimpleGraph.starGraph v₁).EdgeLabeling ℤˣ)
    {μ₁ : V₁ → ℤˣ} {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁)
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) :
    let γ := (G₁.isHermitian_signedSignlessLapMatrix σ₁ ℝ).eigenvalues₀
    let c := 2 * (n : ℝ) * ((SimpleGraph.canonicalMark σ₂ v₁ : ℤ) : ℝ)
    ∀ i : Fin (Fintype.card V₁),
      (starQLCubic r₁ n (γ i) c).Splits ∧ (starQLCubic r₁ n (γ i) c).roots.card = 3 := by
  classical
  exact (splits_and_matrixSpectrum_starGraph_aux
    ((nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).isHermitian_signedSignlessLapMatrix _ ℝ)
    (charpoly_signedSignlessLapMatrix_nbhdCorona_starGraph hn hcard v₁ σ₂ hreg hμ₁)).1

/-- `Q`-spectrum multiset decomposition for `Γ₁ * K_{1, n}` when `G₁` is `r₁`-regular,
`(G₁, σ₁, μ₁)` is mark-consistent, and `K_{1, n}` (`1 ≤ n`, `|V₂| = n + 1`, center `v₁`) carries
its canonical marking. -/
theorem matrixSpectrum_signedSignlessLapMatrix_nbhdCorona_starGraph {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card V₂ = n + 1) (v₁ : V₂)
    [DecidableRel (nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} (σ₂ : (SimpleGraph.starGraph v₁).EdgeLabeling ℤˣ)
    {μ₁ : V₁ → ℤˣ} {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁)
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) :
    let γ := (G₁.isHermitian_signedSignlessLapMatrix σ₁ ℝ).eigenvalues₀
    let c := 2 * (n : ℝ) * ((SimpleGraph.canonicalMark σ₂ v₁ : ℤ) : ℝ)
    matrixSpectrum ((nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).signedSignlessLapMatrix
        (nbhdCoronaSig G₁ (SimpleGraph.starGraph v₁) σ₁ σ₂ μ₁ (SimpleGraph.canonicalMark σ₂))
        ℝ) =
      Multiset.replicate (Fintype.card V₁ * (n - 1)) (1 + (r₁ : ℝ)) +
        Finset.univ.val.bind fun i : Fin (Fintype.card V₁) ↦
          (starQLCubic r₁ n (γ i) c).roots :=
  (splits_and_matrixSpectrum_starGraph_aux
    ((nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).isHermitian_signedSignlessLapMatrix _ ℝ)
    (charpoly_signedSignlessLapMatrix_nbhdCorona_starGraph hn hcard v₁ σ₂ hreg hμ₁)).2

/-- Characteristic polynomial factorization for `L(Γ₁ * K_{1, n})` when `G₁` is `r₁`-regular,
`(G₁, σ₁, μ₁)` is mark-consistent, and `K_{1, n}` (`1 ≤ n`, `|V₂| = n + 1`, center `v₁`) carries
its canonical marking. -/
theorem charpoly_signedLapMatrix_nbhdCorona_starGraph {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card V₂ = n + 1) (v₁ : V₂)
    [DecidableRel (nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} (σ₂ : (SimpleGraph.starGraph v₁).EdgeLabeling ℤˣ)
    {μ₁ : V₁ → ℤˣ} {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁)
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) :
    let ν := (G₁.isHermitian_signedLapMatrix σ₁ ℝ).eigenvalues₀
    let c := -(2 * (n : ℝ) * ((SimpleGraph.canonicalMark σ₂ v₁ : ℤ) : ℝ))
    ((nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).signedLapMatrix
        (nbhdCoronaSig G₁ (SimpleGraph.starGraph v₁) σ₁ σ₂ μ₁ (SimpleGraph.canonicalMark σ₂))
        ℝ).charpoly =
      (Polynomial.X - Polynomial.C (1 + (r₁ : ℝ))) ^ (Fintype.card V₁ * (n - 1)) *
        ∏ i : Fin (Fintype.card V₁), starQLCubic r₁ n (ν i) c :=
  charpoly_starGraph_nbhdCorona_aux _ (G₁.signedLapMatrix σ₁ ℝ)
    ((SimpleGraph.starGraph v₁).signedLapMatrix σ₂ ℝ)
    (G₁.isHermitian_signedLapMatrix σ₁ ℝ) hcard
    (fun v ↦ ((SimpleGraph.canonicalMark σ₂ v : ℤ) : ℝ)) r₁
    (-(2 * (n : ℝ) * ((SimpleGraph.canonicalMark σ₂ v₁ : ℤ) : ℝ)))
    (SimpleGraph.charpoly_signedLapMatrix_starGraph hn hcard v₁ σ₂ ℝ)
    (by rw [coronal_signedLapMatrix_starGraph_canonical (F := ℝ) hcard v₁ σ₂, sub_eq_add_neg]
        simp only [map_neg, map_mul, map_ofNat, map_natCast, mul_assoc])
    (algebraMap_charpoly_signedLapMatrix_nbhdCorona_sub (SimpleGraph.starGraph v₁) σ₂
      (SimpleGraph.canonicalMark σ₂) hreg hμ₁)

/-- Each cubic factor `starQLCubic` associated with `L(Γ₁ * K_{1, n})` splits over `ℝ` with `3`
roots (counted with multiplicity). -/
theorem splits_starQLCubic_signedLapMatrix {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card V₂ = n + 1) (v₁ : V₂)
    {σ₁ : G₁.EdgeLabeling ℤˣ} (σ₂ : (SimpleGraph.starGraph v₁).EdgeLabeling ℤˣ)
    {μ₁ : V₁ → ℤˣ} {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁)
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) :
    let ν := (G₁.isHermitian_signedLapMatrix σ₁ ℝ).eigenvalues₀
    let c := -(2 * (n : ℝ) * ((SimpleGraph.canonicalMark σ₂ v₁ : ℤ) : ℝ))
    ∀ i : Fin (Fintype.card V₁),
      (starQLCubic r₁ n (ν i) c).Splits ∧ (starQLCubic r₁ n (ν i) c).roots.card = 3 := by
  classical
  exact (splits_and_matrixSpectrum_starGraph_aux
    ((nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).isHermitian_signedLapMatrix _ ℝ)
    (charpoly_signedLapMatrix_nbhdCorona_starGraph hn hcard v₁ σ₂ hreg hμ₁)).1

/-- `L`-spectrum multiset decomposition for `Γ₁ * K_{1, n}` when `G₁` is `r₁`-regular,
`(G₁, σ₁, μ₁)` is mark-consistent, and `K_{1, n}` (`1 ≤ n`, `|V₂| = n + 1`, center `v₁`) carries
its canonical marking. -/
theorem matrixSpectrum_signedLapMatrix_nbhdCorona_starGraph {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card V₂ = n + 1) (v₁ : V₂)
    [DecidableRel (nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} (σ₂ : (SimpleGraph.starGraph v₁).EdgeLabeling ℤˣ)
    {μ₁ : V₁ → ℤˣ} {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁)
    (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁) :
    let ν := (G₁.isHermitian_signedLapMatrix σ₁ ℝ).eigenvalues₀
    let c := -(2 * (n : ℝ) * ((SimpleGraph.canonicalMark σ₂ v₁ : ℤ) : ℝ))
    matrixSpectrum ((nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).signedLapMatrix
        (nbhdCoronaSig G₁ (SimpleGraph.starGraph v₁) σ₁ σ₂ μ₁ (SimpleGraph.canonicalMark σ₂))
        ℝ) =
      Multiset.replicate (Fintype.card V₁ * (n - 1)) (1 + (r₁ : ℝ)) +
        Finset.univ.val.bind fun i : Fin (Fintype.card V₁) ↦
          (starQLCubic r₁ n (ν i) c).roots :=
  (splits_and_matrixSpectrum_starGraph_aux
    ((nbhdCoronaGraph G₁ (SimpleGraph.starGraph v₁)).isHermitian_signedLapMatrix _ ℝ)
    (charpoly_signedLapMatrix_nbhdCorona_starGraph hn hcard v₁ σ₂ hreg hμ₁)).2

end StarNbhdCoronaSpectra

/-! ### 5. `Q`- and `L`-Cospectrality Constructions -/

section CospectralityConstructions

private lemma regular_deg_eq_of_charpoly_eq_of_diag {V₁ V₁' : Type*} [Fintype V₁] [Fintype V₁']
    [DecidableEq V₁] [DecidableEq V₁'] [Nonempty V₁]
    {M₁ : Matrix V₁ V₁ ℝ} {M₁' : Matrix V₁' V₁' ℝ} {r₁ r₁' : ℕ}
    (hchar : M₁.charpoly = M₁'.charpoly)
    (hdiag : ∀ v, M₁ v v = (r₁ : ℝ)) (hdiag' : ∀ v', M₁' v' v' = (r₁' : ℝ)) :
    r₁ = r₁' := by
  have hcard : Fintype.card V₁ = Fintype.card V₁' := by
    have hdeg := congrArg Polynomial.natDegree hchar
    rwa [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim] at hdeg
  have htr : M₁.trace = M₁'.trace := by
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff, hchar]
  have h1 : M₁.trace = (Fintype.card V₁ : ℝ) * (r₁ : ℝ) := by simp [Matrix.trace, hdiag]
  have h2 : M₁'.trace = (Fintype.card V₁' : ℝ) * (r₁' : ℝ) := by simp [Matrix.trace, hdiag']
  rw [h1, h2, hcard] at htr
  have hne : (Fintype.card V₁' : ℝ) ≠ 0 := by
    rw [← hcard]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact Nat.cast_injective (mul_left_cancel₀ hne htr)

private lemma prod_eigenvalues₀_eq_of_matrixSpectrum_eq {V₁ V₁' : Type*} [Fintype V₁] [Fintype V₁']
    [DecidableEq V₁] [DecidableEq V₁'] {M₁ : Matrix V₁ V₁ ℝ} {M₁' : Matrix V₁' V₁' ℝ}
    (hM₁ : M₁.IsHermitian) (hM₁' : M₁'.IsHermitian)
    (hspec : matrixSpectrum M₁ = matrixSpectrum M₁') (f : ℝ → RatFunc ℝ) :
    ∏ i : Fin (Fintype.card V₁), f (hM₁.eigenvalues₀ i) =
      ∏ i : Fin (Fintype.card V₁'), f (hM₁'.eigenvalues₀ i) := by
  have hL : (∏ i : Fin (Fintype.card V₁), f (hM₁.eigenvalues₀ i)) =
      ((matrixSpectrum M₁).map f).prod := by
    rw [matrixSpectrum_eq_map_eigenvalues₀ hM₁, Multiset.map_map]; rfl
  have hR : (∏ i : Fin (Fintype.card V₁'), f (hM₁'.eigenvalues₀ i)) =
      ((matrixSpectrum M₁').map f).prod := by
    rw [matrixSpectrum_eq_map_eigenvalues₀ hM₁', Multiset.map_map]; rfl
  rw [hL, hR, hspec]

private lemma charpoly_eq_one_of_isEmpty {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (M : Matrix V V ℝ) : M.charpoly = 1 := by
  rw [Matrix.charpoly, Matrix.det_isEmpty]

private lemma left_cospectral_from_schur {V₁ V₁' V_tot V_tot' : Type*}
    [Fintype V₁] [Fintype V₁'] [Fintype V_tot] [Fintype V_tot']
    [DecidableEq V₁] [DecidableEq V₁'] [DecidableEq V_tot] [DecidableEq V_tot']
    {M_cor : Matrix V_tot V_tot ℝ} {M_cor' : Matrix V_tot' V_tot' ℝ}
    {M₁ : Matrix V₁ V₁ ℝ} {M₁' : Matrix V₁' V₁' ℝ}
    (hM₁ : M₁.IsHermitian) (hM₁' : M₁'.IsHermitian)
    (hcard : Fintype.card V₁ = Fintype.card V₁') (hspec : matrixSpectrum M₁ = matrixSpectrum M₁')
    (f : ℝ → RatFunc ℝ) (C : RatFunc ℝ)
    (hL : algebraMap ℝ[X] (RatFunc ℝ) M_cor.charpoly =
      C ^ Fintype.card V₁ * ∏ i : Fin (Fintype.card V₁), f (hM₁.eigenvalues₀ i))
    (hR : algebraMap ℝ[X] (RatFunc ℝ) M_cor'.charpoly =
      C ^ Fintype.card V₁' * ∏ i : Fin (Fintype.card V₁'), f (hM₁'.eigenvalues₀ i)) :
    M_cor.charpoly = M_cor'.charpoly := by
  apply RatFunc.algebraMap_injective ℝ
  rw [hL, hR]
  exact congrArg₂ (· * ·) (by rw [hcard])
    (prod_eigenvalues₀_eq_of_matrixSpectrum_eq hM₁ hM₁' hspec f)

/-- Neighbourhood corona with a fixed right factor preserves `Q`-cospectrality for regular,
mark-consistent left factors. -/
theorem areQCospectral_nbhdCorona_left {V₁ V₁' V₂ : Type*} [Fintype V₁] [Fintype V₁']
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₁'] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'} (G : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₁'.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G).Adj] [DecidableRel (nbhdCoronaGraph G₁' G).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₁' : G₁'.EdgeLabeling ℤˣ} (σ : G.EdgeLabeling ℤˣ)
    {μ₁ : V₁ → ℤˣ} {μ₁' : V₁' → ℤˣ} (μ : V₂ → ℤˣ) {r₁ r₁' : ℕ}
    (hcos : AreQCospectral σ₁ σ₁') (hreg₁ : G₁.IsRegularOfDegree r₁)
    (hreg₁' : G₁'.IsRegularOfDegree r₁') (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁)
    (hμ₁' : IsMarkConsistent G₁' σ₁' μ₁') :
    AreQCospectral (nbhdCoronaSig G₁ G σ₁ σ μ₁ μ) (nbhdCoronaSig G₁' G σ₁' σ μ₁' μ) := by
  classical
  rw [areQCospectral_def]
  have hcard : Fintype.card V₁ = Fintype.card V₁' := hcos.card_eq
  rcases isEmpty_or_nonempty V₁ with hV₁ | hV₁
  · have hV₁' : IsEmpty V₁' := Fintype.card_eq_zero_iff.mp (hcard.symm.trans Fintype.card_eq_zero)
    rw [charpoly_eq_one_of_isEmpty, charpoly_eq_one_of_isEmpty]
  · obtain rfl : r₁ = r₁' := regular_deg_eq_of_charpoly_eq_of_diag
      ((areQCospectral_def σ₁ σ₁').mp hcos)
      (fun v ↦ by simp [hreg₁.degree_eq v]) (fun v' ↦ by simp [hreg₁'.degree_eq v'])
    exact left_cospectral_from_schur (G₁.isHermitian_signedSignlessLapMatrix σ₁ ℝ)
      (G₁'.isHermitian_signedSignlessLapMatrix σ₁' ℝ) hcard
      ((areQCospectral_iff_matrixSpectrum_eq σ₁ σ₁').mp hcos)
      (fun x ↦ (RatFunc.X : RatFunc ℝ) - RatFunc.C ((Fintype.card V₂ : ℝ) * (r₁ : ℝ)) -
        RatFunc.C x - shiftRatFunc (r₁ : ℝ)
          ((G.signedSignlessLapMatrix σ ℝ).coronal (fun v ↦ ((μ v : ℤ) : ℝ))) *
          RatFunc.C (x - (r₁ : ℝ)) ^ 2) _
      (algebraMap_charpoly_signedSignlessLapMatrix_nbhdCorona G σ μ hreg₁ hμ₁)
      (algebraMap_charpoly_signedSignlessLapMatrix_nbhdCorona G σ μ hreg₁' hμ₁')

/-- Unconditional right `Q`-cospectrality preservation: if `Γ₁` and `Γ₂` are `Q`-cospectral with
equal `Q`-coronals, then `Γ * Γ₁` and `Γ * Γ₂` are `Q`-cospectral for every signed graph `Γ`. -/
theorem areQCospectral_nbhdCorona_right {V₁ V₂ V₂' : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype V₂'] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₂']
    (G : SimpleGraph V₁) {G₁ : SimpleGraph V₂} {G₂ : SimpleGraph V₂'}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G G₁).Adj] [DecidableRel (nbhdCoronaGraph G G₂).Adj]
    (σ : G.EdgeLabeling ℤˣ) {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ}
    (μ : V₁ → ℤˣ) {μ₁ : V₂ → ℤˣ} {μ₂ : V₂' → ℤˣ} (hcos : AreQCospectral σ₁ σ₂)
    (hcor : (G₁.signedSignlessLapMatrix σ₁ ℝ).coronal (fun v ↦ ((μ₁ v : ℤ) : ℝ)) =
      (G₂.signedSignlessLapMatrix σ₂ ℝ).coronal (fun v ↦ ((μ₂ v : ℤ) : ℝ))) :
    AreQCospectral (nbhdCoronaSig G G₁ σ σ₁ μ μ₁) (nbhdCoronaSig G G₂ σ σ₂ μ μ₂) := by
  classical
  rw [areQCospectral_def, signedSignlessLapMatrix_nbhdCorona, signedSignlessLapMatrix_nbhdCorona,
    hcos.card_eq]
  have hdeg : G.degMatrix ℝ = Matrix.diagonal fun v ↦ (G.degree v : ℝ) := rfl
  rw [hdeg]
  exact charpoly_fromBlocks_kron_diagonal_eq_of_charpoly_eq_of_coronal_eq
    ((Fintype.card V₂' : ℝ) • Matrix.diagonal (fun v ↦ (G.degree v : ℝ)) +
      G.signedSignlessLapMatrix σ ℝ)
    (SimpleGraph.signDiagMatrix μ ℝ * G.adjMatrix ℝ)
    (G.adjMatrix ℝ * SimpleGraph.signDiagMatrix μ ℝ)
    (fun v ↦ (G.degree v : ℝ)) ((areQCospectral_def σ₁ σ₂).mp hcos) hcor

/-- Neighbourhood corona with a fixed right factor preserves `L`-cospectrality for regular,
mark-consistent left factors. -/
theorem areLCospectral_nbhdCorona_left {V₁ V₁' V₂ : Type*} [Fintype V₁] [Fintype V₁']
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₁'] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'} (G : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₁'.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G).Adj] [DecidableRel (nbhdCoronaGraph G₁' G).Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₁' : G₁'.EdgeLabeling ℤˣ} (σ : G.EdgeLabeling ℤˣ)
    {μ₁ : V₁ → ℤˣ} {μ₁' : V₁' → ℤˣ} (μ : V₂ → ℤˣ) {r₁ r₁' : ℕ}
    (hcos : AreLCospectral σ₁ σ₁') (hreg₁ : G₁.IsRegularOfDegree r₁)
    (hreg₁' : G₁'.IsRegularOfDegree r₁') (hμ₁ : IsMarkConsistent G₁ σ₁ μ₁)
    (hμ₁' : IsMarkConsistent G₁' σ₁' μ₁') :
    AreLCospectral (nbhdCoronaSig G₁ G σ₁ σ μ₁ μ) (nbhdCoronaSig G₁' G σ₁' σ μ₁' μ) := by
  classical
  rw [areLCospectral_def]
  have hcard : Fintype.card V₁ = Fintype.card V₁' := hcos.card_eq
  rcases isEmpty_or_nonempty V₁ with hV₁ | hV₁
  · have hV₁' : IsEmpty V₁' := Fintype.card_eq_zero_iff.mp (hcard.symm.trans Fintype.card_eq_zero)
    rw [charpoly_eq_one_of_isEmpty, charpoly_eq_one_of_isEmpty]
  · obtain rfl : r₁ = r₁' := regular_deg_eq_of_charpoly_eq_of_diag
      ((areLCospectral_def σ₁ σ₁').mp hcos)
      (fun v ↦ by simp [hreg₁.degree_eq v]) (fun v' ↦ by simp [hreg₁'.degree_eq v'])
    exact left_cospectral_from_schur (G₁.isHermitian_signedLapMatrix σ₁ ℝ)
      (G₁'.isHermitian_signedLapMatrix σ₁' ℝ) hcard
      ((areLCospectral_iff_matrixSpectrum_eq σ₁ σ₁').mp hcos)
      (fun x ↦ (RatFunc.X : RatFunc ℝ) - RatFunc.C ((Fintype.card V₂ : ℝ) * (r₁ : ℝ)) -
        RatFunc.C x - shiftRatFunc (r₁ : ℝ)
          ((G.signedLapMatrix σ ℝ).coronal (fun v ↦ ((μ v : ℤ) : ℝ))) *
          RatFunc.C ((r₁ : ℝ) - x) ^ 2) _
      (algebraMap_charpoly_signedLapMatrix_nbhdCorona G σ μ hreg₁ hμ₁)
      (algebraMap_charpoly_signedLapMatrix_nbhdCorona G σ μ hreg₁' hμ₁')

/-- Unconditional right `L`-cospectrality preservation: if `Γ₁` and `Γ₂` are `L`-cospectral with
equal `L`-coronals, then `Γ * Γ₁` and `Γ * Γ₂` are `L`-cospectral for every signed graph `Γ`. -/
theorem areLCospectral_nbhdCorona_right {V₁ V₂ V₂' : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype V₂'] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₂']
    (G : SimpleGraph V₁) {G₁ : SimpleGraph V₂} {G₂ : SimpleGraph V₂'}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G G₁).Adj] [DecidableRel (nbhdCoronaGraph G G₂).Adj]
    (σ : G.EdgeLabeling ℤˣ) {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ}
    (μ : V₁ → ℤˣ) {μ₁ : V₂ → ℤˣ} {μ₂ : V₂' → ℤˣ} (hcos : AreLCospectral σ₁ σ₂)
    (hcor : (G₁.signedLapMatrix σ₁ ℝ).coronal (fun v ↦ ((μ₁ v : ℤ) : ℝ)) =
      (G₂.signedLapMatrix σ₂ ℝ).coronal (fun v ↦ ((μ₂ v : ℤ) : ℝ))) :
    AreLCospectral (nbhdCoronaSig G G₁ σ σ₁ μ μ₁) (nbhdCoronaSig G G₂ σ σ₂ μ μ₂) := by
  classical
  rw [areLCospectral_def, signedLapMatrix_nbhdCorona, signedLapMatrix_nbhdCorona, hcos.card_eq]
  have hdeg : G.degMatrix ℝ = Matrix.diagonal fun v ↦ (G.degree v : ℝ) := rfl
  rw [hdeg]
  exact charpoly_fromBlocks_kron_diagonal_eq_of_charpoly_eq_of_coronal_eq
    ((Fintype.card V₂' : ℝ) • Matrix.diagonal (fun v ↦ (G.degree v : ℝ)) +
      G.signedLapMatrix σ ℝ)
    (-(SimpleGraph.signDiagMatrix μ ℝ * G.adjMatrix ℝ))
    (-(G.adjMatrix ℝ * SimpleGraph.signDiagMatrix μ ℝ))
    (fun v ↦ (G.degree v : ℝ)) ((areLCospectral_def σ₁ σ₂).mp hcos) hcor

end CospectralityConstructions

end Papers.arxiv_2310_12814
