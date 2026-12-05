module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Camerlo and Carla Massaza, "Reducibility by polynomial functions", arXiv:2301.12771 (v1),
https://arxiv.org/abs/2301.12771 (published in Journal of Pure and Applied Algebra, 2025,
https://doi.org/10.1016/j.jpaa.2025.107907). Original paper copyright (c) 2023-2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.Variety.AffineDimension
public import PaperLib.LinearAlgebra.Determinant.ConfluentVandermonde
public import Papers.arxiv_2301_12771.SigmaVariety

import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Enriched Vandermonde Matrices and Existence of Reducing Polynomials

This module formalizes the Appendix (`\label{310720221554}`, lines 1853–1904) together with the
degree-bound helpers and existence construction for reducing polynomials (Part (a) of Lemma
`\label{020820221452}`, lines 1413–1416) of Riccardo Camerlo and Carla Massaza, *Reducibility by
polynomial functions* (`arXiv:2301.12771v1`, `main.tex`), proved
under standard Lean axioms.

## Main declarations

- **Enriched Vandermonde matrices and solution subspaces**: `enrichedRowOffsets`,
  `enrichedRowOffsets_zero`, `enrichedRowOffsets_succ`,
  `confluentRowEquiv_val_eq_enrichedRowOffsets`, `existsUnique_enrichedRowOffsets_add`,
  `enrichedVandermonde`, `enrichedVandermonde_apply_of_offset`,
  `mulVec_enrichedVandermonde_eq_zero_iff`,
  `mem_ker_mulVecLin_enrichedVandermonde_iff`, `rank_enrichedVandermonde`,
  `finrank_ker_enrichedVandermonde`, `isClosed_affineZariski_ker_enrichedVandermonde`,
  `topologicalKrullDim_submodule_affineZariski`, `topologicalKrullDim_ker_enrichedVandermonde`.
- **Derivative multiplicity bounds and existence of reducing polynomials**:
  `natDegree_derivative_eq_sub_one`, `pow_sub_one_dvd_derivative`,
  `natDegree_bounds_of_preimage_finSubsetSet`, `exists_poly_natDegree_preimage_ncard`.

## Source correspondence

- `\label{310720221554}`, `\eqref{040820222128}` (lines 1853–1904):
  `enrichedRowOffsets`, `enrichedRowOffsets_zero`, `enrichedRowOffsets_succ`,
  `existsUnique_enrichedRowOffsets_add`, `enrichedVandermonde`,
  `enrichedVandermonde_apply_of_offset`, `mulVec_enrichedVandermonde_eq_zero_iff`,
  `rank_enrichedVandermonde`, `finrank_ker_enrichedVandermonde`,
  `topologicalKrullDim_ker_enrichedVandermonde`.
- `\label{020820221452}`, Part (a) (lines 1413–1416): `natDegree_derivative_eq_sub_one`,
  `pow_sub_one_dvd_derivative`, `natDegree_bounds_of_preimage_finSubsetSet`,
  `exists_poly_natDegree_preimage_ncard`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12771

open AlgebraicGeometry Polynomial Set TopologicalSpace

/-! ### 1. Enriched Vandermonde Matrix (Appendix `\label{310720221554}`) -/

section EnrichedVandermonde

/-- Prefix-offset sequence `r_ℓ = ∑_{i < ℓ} (s_i + 1)` indexing the starting row of block `ℓ` in
an enriched Vandermonde matrix. -/
def enrichedRowOffsets {h : ℕ} (s : Fin h → ℕ) (ℓ : Fin h) : ℕ :=
  ∑ i ∈ Finset.univ.filter (· < ℓ), (s i + 1)

theorem enrichedRowOffsets_def {h : ℕ} (s : Fin h → ℕ) (ℓ : Fin h) :
    enrichedRowOffsets s ℓ = ∑ i ∈ Finset.univ.filter (· < ℓ), (s i + 1) := rfl

/-- Base case `enrichedRowOffsets s ⟨0, hh⟩ = 0` of the prefix-offset sequence. -/
@[simp, grind =]
theorem enrichedRowOffsets_zero {h : ℕ} (hh : 0 < h) (s : Fin h → ℕ) :
    enrichedRowOffsets s ⟨0, hh⟩ = 0 := by
  rw [enrichedRowOffsets_def, Finset.sum_eq_zero]
  intro i hi
  exact absurd (Finset.mem_filter.mp hi).2 (Nat.not_lt_zero i.1)

/-- Step recurrence `r_{ℓ + 1} = r_ℓ + s_ℓ + 1` for the prefix-offset sequence. -/
theorem enrichedRowOffsets_succ {h : ℕ} (s : Fin h → ℕ) (ℓ : ℕ) (hℓ : ℓ + 1 < h) :
    enrichedRowOffsets s ⟨ℓ + 1, hℓ⟩ =
      enrichedRowOffsets s ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩ + s ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩ + 1 := by
  let ℓ₀ : Fin h := ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩
  have hfilt : Finset.univ.filter (· < (⟨ℓ + 1, hℓ⟩ : Fin h)) =
      insert ℓ₀ (Finset.univ.filter (· < ℓ₀)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff, ℓ₀]
    omega
  have hnot : ℓ₀ ∉ Finset.univ.filter (· < ℓ₀) := by simp [ℓ₀]
  rw [enrichedRowOffsets_def, hfilt, Finset.sum_insert hnot, ← enrichedRowOffsets_def]
  dsimp only [ℓ₀]
  omega

/-- Value of `Matrix.confluentRowEquiv s ⟨ℓ, u⟩` in terms of `enrichedRowOffsets s ℓ`. -/
theorem confluentRowEquiv_val_eq_enrichedRowOffsets {h : ℕ} (s : Fin h → ℕ) (ℓ : Fin h)
    (u : Fin (s ℓ + 1)) :
    (Matrix.confluentRowEquiv s ⟨ℓ, u⟩ : ℕ) = enrichedRowOffsets s ℓ + u.1 := by
  rw [Matrix.confluentRowEquiv_apply_val, enrichedRowOffsets_def]
  congr 1
  refine Finset.sum_bij (fun (i : Fin ℓ.1) _ ↦ Fin.castLE ℓ.2.le i) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

/-- Unique block-row decomposition `i = enrichedRowOffsets s ℓ + u` with `u ≤ s_ℓ` for each row
index `i : Fin (∑ ℓ, (s ℓ + 1))`. -/
theorem existsUnique_enrichedRowOffsets_add {h : ℕ} (s : Fin h → ℕ)
    (i : Fin (∑ ℓ : Fin h, (s ℓ + 1))) :
    ∃! p : (ℓ : Fin h) × Fin (s ℓ + 1), (i : ℕ) = enrichedRowOffsets s p.1 + p.2.1 := by
  refine ⟨(Matrix.confluentRowEquiv s).symm i, ?_, fun p hp ↦ ?_⟩
  · rcases hsymm : (Matrix.confluentRowEquiv s).symm i with ⟨ℓ, u⟩
    have hi : Matrix.confluentRowEquiv s ⟨ℓ, u⟩ = i := by
      rw [← hsymm, Equiv.apply_symm_apply]
    rw [← hi, confluentRowEquiv_val_eq_enrichedRowOffsets]
  · apply (Matrix.confluentRowEquiv s).injective
    rw [Equiv.apply_symm_apply]
    ext
    rw [confluentRowEquiv_val_eq_enrichedRowOffsets, hp]

/-- The enriched Vandermonde matrix associated with `(γ + 1, s, a)`, realized as the flattened
`Fin (∑ ℓ, (s ℓ + 1)) × Fin (γ + 1)` matrix `Matrix.confluentVandermondeFin (γ + 1) s a`. -/
noncomputable def enrichedVandermonde {k : Type*} [CommSemiring k] (γ : ℕ) {h : ℕ}
    (s : Fin h → ℕ) (a : Fin h → k) : Matrix (Fin (∑ ℓ : Fin h, (s ℓ + 1))) (Fin (γ + 1)) k :=
  Matrix.confluentVandermondeFin (γ + 1) s a

theorem enrichedVandermonde_def {k : Type*} [CommSemiring k] (γ : ℕ) {h : ℕ}
    (s : Fin h → ℕ) (a : Fin h → k) :
    enrichedVandermonde γ s a = Matrix.confluentVandermondeFin (γ + 1) s a := rfl

/-- Entry formula `M[i, j] = (d^u / dX^u (X^j))(a_ℓ)` when `i = enrichedRowOffsets s ℓ + u` with
`u ≤ s ℓ`. -/
theorem enrichedVandermonde_apply_of_offset {k : Type*} [CommSemiring k] (γ : ℕ) {h : ℕ}
    (s : Fin h → ℕ) (a : Fin h → k) {i : Fin (∑ ℓ : Fin h, (s ℓ + 1))} {ℓ : Fin h} {u : ℕ}
    (hu : u ≤ s ℓ) (hi : (i : ℕ) = enrichedRowOffsets s ℓ + u) (j : Fin (γ + 1)) :
    enrichedVandermonde γ s a i j =
      ((Polynomial.derivative^[u]) (Polynomial.X ^ j.1 : Polynomial k)).eval (a ℓ) := by
  have heq : i = Matrix.confluentRowEquiv s ⟨ℓ, ⟨u, Nat.lt_succ_of_le hu⟩⟩ := by
    ext; rw [hi, confluentRowEquiv_val_eq_enrichedRowOffsets]
  rw [heq, enrichedVandermonde_def, Matrix.confluentVandermondeFin_apply,
    Matrix.confluentVandermondeBlock_apply]

/-- Over a characteristic-zero field `k` with `a : Fin h → k` injective, a coefficient vector
`c : Fin (γ + 1) → k` solves `(enrichedVandermonde γ s a).mulVec c = 0` if and only if
`∏ ℓ : Fin h, (X - C (a ℓ)) ^ (s ℓ + 1)` divides `Matrix.polyOfCoeff c`. -/
theorem mulVec_enrichedVandermonde_eq_zero_iff {k : Type*} [Field k] [CharZero k] {γ h : ℕ}
    {s : Fin h → ℕ} {a : Fin h → k} (ha : Function.Injective a) (c : Fin (γ + 1) → k) :
    (enrichedVandermonde γ s a).mulVec c = 0 ↔
      (∏ ℓ : Fin h, (Polynomial.X - Polynomial.C (a ℓ)) ^ (s ℓ + 1)) ∣ Matrix.polyOfCoeff c := by
  rw [← Matrix.mem_ker_mulVecLin_confluentVandermondeBlock_iff ha c, LinearMap.mem_ker,
    Matrix.mulVecLin_apply]
  constructor
  · intro h0
    ext ⟨ℓ, u⟩
    have hi := congrFun h0 (Matrix.confluentRowEquiv s ⟨ℓ, u⟩)
    rw [Pi.zero_apply, enrichedVandermonde_def, Matrix.confluentVandermondeFin_mulVec_apply] at hi
    rw [Matrix.confluentVandermondeBlock_mulVec_apply, Pi.zero_apply, hi]
  · intro h0
    ext i
    obtain ⟨⟨ℓ, u⟩, rfl⟩ := (Matrix.confluentRowEquiv s).surjective i
    have hi := congrFun h0 ⟨ℓ, u⟩
    rw [Matrix.confluentVandermondeBlock_mulVec_apply, Pi.zero_apply] at hi
    rw [enrichedVandermonde_def, Matrix.confluentVandermondeFin_mulVec_apply, Pi.zero_apply, hi]

/-- Kernel membership characterization for `(enrichedVandermonde γ s a).mulVecLin` via root
multiplicity divisibility of `Matrix.polyOfCoeff c`. -/
theorem mem_ker_mulVecLin_enrichedVandermonde_iff {k : Type*} [Field k] [CharZero k] {γ h : ℕ}
    {s : Fin h → ℕ} {a : Fin h → k} (ha : Function.Injective a) (c : Fin (γ + 1) → k) :
    c ∈ LinearMap.ker (enrichedVandermonde γ s a).mulVecLin ↔
      (∏ ℓ : Fin h, (Polynomial.X - Polynomial.C (a ℓ)) ^ (s ℓ + 1)) ∣ Matrix.polyOfCoeff c := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_enrichedVandermonde_eq_zero_iff ha]

/-- Over a characteristic-zero field `k`, if `a : Fin h → k` is injective and
`∑ ℓ : Fin h, (s ℓ + 1) ≤ γ + 1`, then `enrichedVandermonde γ s a` has full row rank
`∑ ℓ : Fin h, (s ℓ + 1)`. -/
theorem rank_enrichedVandermonde {k : Type*} [Field k] [CharZero k] {γ h : ℕ} {s : Fin h → ℕ}
    {a : Fin h → k} (ha : Function.Injective a) (hs : ∑ ℓ : Fin h, (s ℓ + 1) ≤ γ + 1) :
    (enrichedVandermonde γ s a).rank = ∑ ℓ : Fin h, (s ℓ + 1) :=
  Matrix.rank_confluentVandermondeFin ha hs

/-- Over a characteristic-zero field `k`, if `a : Fin h → k` is injective and
`∑ ℓ : Fin h, (s ℓ + 1) ≤ γ + 1`, the solution subspace
`LinearMap.ker (enrichedVandermonde γ s a).mulVecLin` has `k`-vector-space dimension
`(γ + 1) - ∑ ℓ : Fin h, (s ℓ + 1)`. -/
theorem finrank_ker_enrichedVandermonde {k : Type*} [Field k] [CharZero k] {γ h : ℕ}
    {s : Fin h → ℕ} {a : Fin h → k} (ha : Function.Injective a)
    (hs : ∑ ℓ : Fin h, (s ℓ + 1) ≤ γ + 1) :
    Module.finrank k (LinearMap.ker (enrichedVandermonde γ s a).mulVecLin) =
      (γ + 1) - ∑ ℓ : Fin h, (s ℓ + 1) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (enrichedVandermonde γ s a).mulVecLin
  rw [Module.finrank_fin_fun, ← Matrix.rank, rank_enrichedVandermonde ha hs] at hrk
  omega

/-- The homogeneous solution set
`{c : Fin (γ + 1) → k | (enrichedVandermonde γ s a).mulVec c = 0}` is closed in the affine Zariski
topology on `Fin (γ + 1) → k`. -/
theorem isClosed_affineZariski_ker_enrichedVandermonde {k : Type*} [Field k] (γ : ℕ) {h : ℕ}
    (s : Fin h → ℕ) (a : Fin h → k) :
    @IsClosed (Fin (γ + 1) → k) (affineZariskiTopology k (Fin (γ + 1)))
      {c : Fin (γ + 1) → k | (enrichedVandermonde γ s a).mulVec c = 0} :=
  isClosed_affineZariski_submodule (LinearMap.ker (enrichedVandermonde γ s a).mulVecLin)

private theorem continuous_linearMap_affineZariski {k : Type*} [Field k] {m n : ℕ}
    (L : (Fin m → k) →ₗ[k] (Fin n → k)) :
    @Continuous (Fin m → k) (Fin n → k)
      (affineZariskiTopology k (Fin m)) (affineZariskiTopology k (Fin n)) L := by
  let p : Fin n → MvPolynomial (Fin m) k := fun j ↦
    ∑ i : Fin m, MvPolynomial.C (L (Pi.single i 1) j) * MvPolynomial.X i
  have hL : (L : (Fin m → k) → (Fin n → k)) = fun x j ↦ MvPolynomial.aeval x (p j) := by
    ext x j
    have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : k) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum, Finset.sum_apply]
    simp only [p, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hL]
  exact continuous_polynomialMap_affineZariski p

/-- Over an infinite field `k`, any linear subspace `W : Submodule k (Fin d → k)` endowed with the
subspace affine Zariski topology has topological Krull dimension `Module.finrank k W`. -/
theorem topologicalKrullDim_submodule_affineZariski {k : Type*} [Field k] [Infinite k] {d : ℕ}
    (W : Submodule k (Fin d → k)) :
    @topologicalKrullDim {c : Fin d → k // c ∈ W}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (Fin d))) =
      (Module.finrank k W : WithBot ℕ∞) := by
  set r := Module.finrank k W
  let _ : TopologicalSpace (Fin r → k) := affineZariskiTopology k (Fin r)
  let _ : TopologicalSpace (Fin d → k) := affineZariskiTopology k (Fin d)
  let e : (Fin r → k) ≃ₗ[k] W :=
    (LinearEquiv.ofFinrankEq W (Fin r → k) (by rw [Module.finrank_fin_fun])).symm
  obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  let iLin : (Fin r → k) →ₗ[k] (Fin d → k) := W.subtype.comp e.toLinearMap
  let pLin : (Fin d → k) →ₗ[k] (Fin r → k) := e.symm.toLinearMap.comp ret
  have hleft : (pLin : (Fin d → k) → (Fin r → k)) ∘ (iLin : (Fin r → k) → (Fin d → k)) = id := by
    ext v j
    have hv : ret (e v : Fin d → k) = e v := LinearMap.congr_fun hret (e v)
    simp [pLin, iLin, hv]
  have hi_ind : Topology.IsInducing (iLin : (Fin r → k) → (Fin d → k)) :=
    Topology.IsInducing.of_comp (continuous_linearMap_affineZariski iLin)
      (continuous_linearMap_affineZariski pLin) (by rw [hleft]; exact Topology.IsInducing.id)
  have hi_emb : Topology.IsEmbedding (iLin : (Fin r → k) → (Fin d → k)) :=
    ⟨hi_ind, Function.LeftInverse.injective (congrFun hleft)⟩
  have hrange : Set.range (iLin : (Fin r → k) → (Fin d → k)) = (W : Set (Fin d → k)) := by
    ext y
    simp only [Set.mem_range, iLin, LinearMap.coe_comp, Submodule.coe_subtype,
      Function.comp_apply, LinearEquiv.coe_coe, SetLike.mem_coe]
    exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ (e v).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
  have hhom : (Fin r → k) ≃ₜ {c : Fin d → k // c ∈ W} :=
    hi_emb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  rw [← hhom.isHomeomorph.topologicalKrullDim_eq, topologicalKrullDim_affineZariski_eq,
    Nat.card_fin]

/-- Over a characteristic-zero field `k`, if `a : Fin h → k` is injective and
`∑ ℓ : Fin h, (s ℓ + 1) ≤ γ + 1`, the homogeneous solution variety
`{c : Fin (γ + 1) → k | (enrichedVandermonde γ s a).mulVec c = 0}` has Zariski Krull dimension
`(γ + 1) - ∑ ℓ : Fin h, (s ℓ + 1)`. -/
theorem topologicalKrullDim_ker_enrichedVandermonde {k : Type*} [Field k] [CharZero k] {γ h : ℕ}
    {s : Fin h → ℕ} {a : Fin h → k} (ha : Function.Injective a)
    (hs : ∑ ℓ : Fin h, (s ℓ + 1) ≤ γ + 1) :
    @topologicalKrullDim
        {c // c ∈ {c : Fin (γ + 1) → k | (enrichedVandermonde γ s a).mulVec c = 0}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (Fin (γ + 1)))) =
      (((γ + 1) - ∑ ℓ : Fin h, (s ℓ + 1) : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin (γ + 1) → k) := affineZariskiTopology k (Fin (γ + 1))
  have hset : {c : Fin (γ + 1) → k | (enrichedVandermonde γ s a).mulVec c = 0} =
      (LinearMap.ker (enrichedVandermonde γ s a).mulVecLin : Set (Fin (γ + 1) → k)) := rfl
  exact (Homeomorph.setCongr hset).isHomeomorph.topologicalKrullDim_eq.trans <|
    (topologicalKrullDim_submodule_affineZariski
      (LinearMap.ker (enrichedVandermonde γ s a).mulVecLin)).trans <|
      congrArg (fun n : ℕ ↦ (n : WithBot ℕ∞)) (finrank_ker_enrichedVandermonde ha hs)

end EnrichedVandermonde

/-! ### 2. Degree Bounds and Existence of Reducing Polynomials -/

section ExistenceAndDegreeBounds

/-- Over a characteristic-zero field `k`, every polynomial `P` with `1 ≤ P.natDegree` has nonzero
derivative of degree `P.natDegree - 1`. -/
theorem natDegree_derivative_eq_sub_one {k : Type*} [Field k] [CharZero k]
    {P : Polynomial k} (hP : 1 ≤ P.natDegree) :
    P.derivative ≠ 0 ∧ P.derivative.natDegree = P.natDegree - 1 := by
  set γ := P.natDegree
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hcoeff : P.derivative.coeff (γ - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative, show γ - 1 + 1 = γ by omega]
    have hcast : (((γ - 1 : ℕ) : k) + 1) ≠ 0 := by
      exact_mod_cast (by omega : (γ - 1) + 1 ≠ 0)
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP0) hcast
  have hne : P.derivative ≠ 0 := fun h0 ↦ hcoeff (by simp [h0])
  exact ⟨hne, le_antisymm (Polynomial.natDegree_derivative_le P)
    (Polynomial.le_natDegree_of_ne_zero hcoeff)⟩

/-- Over a characteristic-zero field `k`, `(X - C x) ^ ((P - C b).rootMultiplicity x - 1)` divides
`P.derivative` for every `b, x : k`. -/
theorem pow_sub_one_dvd_derivative {k : Type*} [Field k] [CharZero k]
    (P : Polynomial k) (b x : k) :
    (Polynomial.X - Polynomial.C x) ^ ((P - Polynomial.C b).rootMultiplicity x - 1) ∣
      P.derivative := by
  set r := (P - Polynomial.C b).rootMultiplicity x
  rcases eq_or_ne (r - 1) 0 with h0 | hpos
  · rw [h0, pow_zero]; exact one_dvd _
  · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    rw [ht, ← Matrix.forall_eval_iterate_derivative_eq_zero_iff_pow_dvd]
    intro u
    have hdvd : (Polynomial.X - Polynomial.C x) ^ (t + 2) ∣ (P - Polynomial.C b) := by
      have hle : t + 2 ≤ r := by omega
      exact (pow_dvd_pow _ hle).trans (Polynomial.pow_rootMultiplicity_dvd (P - Polynomial.C b) x)
    have hall := (Matrix.forall_eval_iterate_derivative_eq_zero_iff_pow_dvd
      (P - Polynomial.C b) x (t + 1)).mpr hdvd ⟨u.1 + 1, by omega⟩
    have hiter : (Polynomial.derivative^[u.1 + 1]) (P - Polynomial.C b) =
        (Polynomial.derivative^[u.1]) P.derivative := by
      rw [Function.iterate_succ_apply, Polynomial.derivative_sub, Polynomial.derivative_C,
        sub_zero]
    rwa [hiter] at hall

private theorem preimage_singleton_toFinset_eq_roots {k : Type*} [Field k] [DecidableEq k]
    {P : Polynomial k} (hP : P.natDegree ≠ 0) (b : k) :
    (finite_preimage_singleton_eval hP b).toFinset = (P - Polynomial.C b).roots.toFinset := by
  have hne : P - Polynomial.C b ≠ 0 := fun h0 ↦
    hP (by simpa [Polynomial.natDegree_sub_C] using congrArg Polynomial.natDegree h0)
  ext x
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, Multiset.mem_toFinset,
    Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C,
    sub_eq_zero]

/-- Over an algebraically closed field `k` of characteristic zero, if `2 ≤ n`, `n < m`,
`A ∈ FinSubsetSet k m`, `B ∈ FinSubsetSet k n`, and `A = P.eval ⁻¹' B`, then `P.natDegree`
satisfies `P.natDegree * (n - 1) + 1 ≤ m` and `m ≤ P.natDegree * n`. -/
theorem natDegree_bounds_of_preimage_finSubsetSet {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m) {A B : Set k}
    (hA : A ∈ FinSubsetSet k m) (hB : B ∈ FinSubsetSet k n) {P : Polynomial k}
    (hP : A = P.eval ⁻¹' B) :
    P.natDegree * (n - 1) + 1 ≤ m ∧ m ≤ P.natDegree * n := by
  classical
  have hAne : A ≠ ∅ := fun h0 ↦ by have := hA.2; rw [h0, Set.ncard_empty] at this; omega
  have hAu : A ≠ Set.univ := fun hu ↦ (hu ▸ Set.infinite_univ : A.Infinite) hA.1
  have hdeg_ne : P.natDegree ≠ 0 := fun h0 ↦ by
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0
    by_cases hc : c ∈ B
    · exact hAu (by rw [hP]; ext x; simp [hc])
    · exact hAne (by rw [hP]; ext x; simp [hc])
  set γ := P.natDegree
  let FB := hB.1.toFinset
  have hFB_card : FB.card = n := by rw [← Set.ncard_coe_finset, hB.1.coe_toFinset, hB.2]
  let Fb : k → Finset k := fun b ↦ (finite_preimage_singleton_eval hdeg_ne b).toFinset
  have hdisj : (↑FB : Set k).PairwiseDisjoint Fb := fun b₁ _ b₂ _ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| by
      have h1 : P.eval x = b₁ := (finite_preimage_singleton_eval hdeg_ne b₁).mem_toFinset.mp hx₁
      have h2 : P.eval x = b₂ := (finite_preimage_singleton_eval hdeg_ne b₂).mem_toFinset.mp hx₂
      exact h1.symm.trans h2
  have hbiU : FB.biUnion Fb = hA.1.toFinset := by
    ext x
    simp only [Finset.mem_biUnion, FB, Fb, Set.Finite.mem_toFinset, hP, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨b, hb, hxb⟩ ↦ hxb ▸ hb, fun hx ↦ ⟨P.eval x, hx, rfl⟩⟩
  have hm_sum : ∑ b ∈ FB, (Fb b).card = m := by
    rw [← Finset.card_biUnion hdisj, hbiU, ← Set.ncard_coe_finset, hA.1.coe_toFinset, hA.2]
  have hfb_le : ∀ b ∈ FB, (Fb b).card ≤ γ := fun b _ ↦ by
    rw [← Set.ncard_coe_finset, (finite_preimage_singleton_eval hdeg_ne b).coe_toFinset]
    exact ncard_preimage_singleton_eval_le hdeg_ne b
  have hm_hi : m ≤ γ * n := by
    calc m = ∑ b ∈ FB, (Fb b).card := hm_sum.symm
      _ ≤ ∑ _ ∈ FB, γ := Finset.sum_le_sum hfb_le
      _ = n * γ := by rw [Finset.sum_const, hFB_card, smul_eq_mul]
      _ = γ * n := mul_comm n γ
  have hγ1 : 1 ≤ γ := by
    by_contra! h0
    have hγ0 : γ = 0 := by omega
    exact hdeg_ne hγ0
  obtain ⟨hP'_ne, hP'_deg⟩ := natDegree_derivative_eq_sub_one hγ1
  have hmult_sum : ∀ b ∈ FB,
      (∑ x ∈ Fb b, ((P - Polynomial.C b).rootMultiplicity x - 1)) + (Fb b).card = γ := by
    intro b _
    have hne_b : P - Polynomial.C b ≠ 0 := fun h0 ↦
      hdeg_ne (by simpa [Polynomial.natDegree_sub_C] using congrArg Polynomial.natDegree h0)
    have hroots : Fb b = (P - Polynomial.C b).roots.toFinset :=
      preimage_singleton_toFinset_eq_roots hdeg_ne b
    have hpos : ∀ x ∈ Fb b, 1 ≤ (P - Polynomial.C b).rootMultiplicity x := fun x hx ↦ by
      rw [hroots, Multiset.mem_toFinset, Polynomial.mem_roots hne_b] at hx
      exact Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hne_b).mpr hx)
    have hcard_one : (Fb b).card = ∑ _ ∈ Fb b, 1 := by simp
    calc (∑ x ∈ Fb b, ((P - Polynomial.C b).rootMultiplicity x - 1)) + (Fb b).card
        = ∑ x ∈ Fb b, ((P - Polynomial.C b).rootMultiplicity x - 1 + 1) := by
          rw [hcard_one, ← Finset.sum_add_distrib]
      _ = ∑ x ∈ (P - Polynomial.C b).roots.toFinset,
            Multiset.count x (P - Polynomial.C b).roots := by
          rw [← hroots]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Nat.sub_add_cancel (hpos x hx), Polynomial.count_roots]
      _ = (P - Polynomial.C b).roots.card := Multiset.toFinset_sum_count_eq _
      _ = (P - Polynomial.C b).natDegree := IsAlgClosed.card_roots_eq_natDegree
      _ = γ := Polynomial.natDegree_sub_C
  let mult : k → ℕ := fun x ↦ (P - Polynomial.C (P.eval x)).rootMultiplicity x - 1
  have hdvd_prod : (∏ x ∈ hA.1.toFinset, (Polynomial.X - Polynomial.C x) ^ mult x) ∣
      P.derivative := by
    refine Finset.prod_dvd_of_coprime ?_ fun x _ ↦ pow_sub_one_dvd_derivative P (P.eval x) x
    intro x _ y _ hne
    change IsCoprime _ _
    exact (Polynomial.pairwise_coprime_X_sub_C Function.injective_id hne).pow
  have hprod_deg : (∏ x ∈ hA.1.toFinset, (Polynomial.X - Polynomial.C x) ^ mult x).natDegree =
      ∑ x ∈ hA.1.toFinset, mult x := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun x _ ↦ (Polynomial.monic_X_sub_C x).pow _]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hsum_mult_le : ∑ x ∈ hA.1.toFinset, mult x ≤ γ - 1 := by
    have hd := Polynomial.natDegree_le_of_dvd hdvd_prod hP'_ne
    rwa [hprod_deg, hP'_deg] at hd
  have hsum_mult_eq : (∑ x ∈ hA.1.toFinset, mult x) + m = n * γ := by
    rw [← hbiU, Finset.sum_biUnion hdisj, ← hm_sum, ← Finset.sum_add_distrib]
    calc ∑ b ∈ FB, ((∑ x ∈ Fb b, mult x) + (Fb b).card)
        = ∑ b ∈ FB, ((∑ x ∈ Fb b, ((P - Polynomial.C b).rootMultiplicity x - 1)) +
            (Fb b).card) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxb : P.eval x = b := (finite_preimage_singleton_eval hdeg_ne b).mem_toFinset.mp hx
          simp [mult, hxb]
      _ = ∑ _ ∈ FB, γ := Finset.sum_congr rfl hmult_sum
      _ = n * γ := by rw [Finset.sum_const, hFB_card, smul_eq_mul]
  have hlo : γ * (n - 1) + 1 ≤ m := by
    have h1 : γ * (n - 1) + γ = n * γ := by
      calc γ * (n - 1) + γ = γ * (n - 1 + 1) := (mul_add_one γ (n - 1)).symm
        _ = γ * n := by rw [Nat.sub_add_cancel (by omega)]
        _ = n * γ := mul_comm γ n
    omega
  exact ⟨hlo, hm_hi⟩

/-- Over an algebraically closed field `k` of characteristic zero, whenever `2 ≤ n`, `n < m`,
`γ * (n - 1) + 1 ≤ m`, and `m ≤ γ * n`, for every `B ∈ FinSubsetSet k n` there exists
`P : Polynomial k` of degree `γ` such that `(P.eval ⁻¹' B).ncard = m`. -/
theorem exists_poly_natDegree_preimage_ncard {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hlo : γ * (n - 1) + 1 ≤ m) (hhi : m ≤ γ * n)
    {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    ∃ P : Polynomial k, P.natDegree = γ ∧ (P.eval ⁻¹' B).ncard = m := by
  classical
  have hγ2 : 2 ≤ γ := by nlinarith
  set r := γ * n - m
  have hr_add : r + m = γ * n := Nat.sub_add_cancel hhi
  have hr_le : r + 1 ≤ γ := by
    have h1 : γ * (n - 1) + γ = γ * n := by
      calc γ * (n - 1) + γ = γ * (n - 1 + 1) := (mul_add_one γ (n - 1)).symm
        _ = γ * n := by rw [Nat.sub_add_cancel (by omega)]
    omega
  set t := γ - (r + 1)
  have hrt : (r + 1) + t = γ := Nat.add_sub_of_le hr_le
  have hBcard : B.ncard = n := hB.2
  have hBne : B.Nonempty := (Set.ncard_pos hB.1).mp (by omega)
  obtain ⟨b₀, hb₀⟩ := hBne
  let Q : Polynomial k :=
    Polynomial.X ^ (r + 1) *
      ∏ i ∈ Finset.range t, (Polynomial.X - Polynomial.C ((i + 1 : ℕ) : k))
  have hQ_deg : Q.natDegree = γ := by
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_pow _).ne_zero
      (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _).ne_zero,
      Polynomial.natDegree_X_pow,
      Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _,
      Finset.sum_congr rfl fun i _ ↦ Polynomial.natDegree_X_sub_C _]
    simp [hrt]
  obtain ⟨hQ'_ne, _⟩ := natDegree_derivative_eq_sub_one (by rw [hQ_deg]; omega)
  let S : Finset k := Q.derivative.roots.toFinset.filter (fun x ↦ Q.eval x ≠ 0)
  let Bad : Set k := {0} ∪ ⋃ x ∈ (S : Set k), (fun b ↦ (b - b₀) / Q.eval x) '' (B \ {b₀})
  have hBad_fin : Bad.Finite :=
    (Set.finite_singleton 0).union <| S.finite_toSet.biUnion fun x _ ↦ (hB.1.sdiff).image _
  have hBad_ne : Bad ≠ Set.univ := fun hu ↦ (hu ▸ Set.infinite_univ : Bad.Infinite) hBad_fin
  obtain ⟨μ, hμ_not⟩ : ∃ μ : k, μ ∉ Bad := by
    by_contra hall; push Not at hall; exact hBad_ne (Set.eq_univ_of_forall hall)
  have hμ0 : μ ≠ 0 := fun h0 ↦ hμ_not (Or.inl h0)
  let P : Polynomial k := Polynomial.C μ * Q + Polynomial.C b₀
  have hP_deg : P.natDegree = γ := by
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul hμ0, hQ_deg]
  have hP_deg_ne : P.natDegree ≠ 0 := by omega
  refine ⟨P, hP_deg, ?_⟩
  let FB := hB.1.toFinset
  have hFB_card : FB.card = n := by rw [← Set.ncard_coe_finset, hB.1.coe_toFinset, hB.2]
  let Fb : k → Finset k := fun b ↦ (finite_preimage_singleton_eval hP_deg_ne b).toFinset
  have hdisj : (↑FB : Set k).PairwiseDisjoint Fb := fun b₁ _ b₂ _ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| by
      have h1 : P.eval x = b₁ := (finite_preimage_singleton_eval hP_deg_ne b₁).mem_toFinset.mp hx₁
      have h2 : P.eval x = b₂ := (finite_preimage_singleton_eval hP_deg_ne b₂).mem_toFinset.mp hx₂
      exact h1.symm.trans h2
  have hpre_eq : P.eval ⁻¹' B = (FB.biUnion Fb : Set k) := by
    ext x
    simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, FB, Fb,
      Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨P.eval x, hx, rfl⟩, fun ⟨b, hb, hxb⟩ ↦ hxb ▸ hb⟩
  have hcard_b₀ : (Fb b₀).card = t + 1 := by
    have hset : Fb b₀ = (Finset.range (t + 1)).image (Nat.cast : ℕ → k) := by
      ext x
      simp only [Fb, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, P,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, add_eq_right, mul_eq_zero,
        hμ0, false_or, Q, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod,
        Polynomial.eval_sub, pow_eq_zero_iff (Nat.succ_ne_zero r), Finset.prod_eq_zero_iff,
        Finset.mem_range, sub_eq_zero, Finset.mem_image]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, by omega, Nat.cast_zero⟩
        · exact ⟨i + 1, by omega, by push_cast; rfl⟩
      · rintro ⟨j, hj, rfl⟩
        rcases j with _ | i
        · left; exact Nat.cast_zero
        · right; exact ⟨i, by omega, by push_cast; rfl⟩
    rw [hset, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard_other : ∀ b ∈ FB.erase b₀, (Fb b).card = γ := by
    intro b hb
    obtain ⟨hb_ne, hb_mem⟩ := Finset.mem_erase.mp hb
    have hbB : b ∈ B := hB.1.mem_toFinset.mp hb_mem
    have hRb_deg : (P - Polynomial.C b).natDegree = γ := by
      rw [Polynomial.natDegree_sub_C, hP_deg]
    have hRb_ne : P - Polynomial.C b ≠ 0 :=
      Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
    have hnodup : (P - Polynomial.C b).roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro x
      rw [Polynomial.count_roots]
      by_contra! hgt
      have h01 := (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative hRb_ne).mp hgt
      have h0 : P.eval x = b :=
        sub_eq_zero.mp (by simpa [Polynomial.IsRoot.def] using h01 0 (Nat.zero_le 1))
      have h1 : (P - Polynomial.C b).derivative.eval x = 0 := by
        simpa [Polynomial.IsRoot.def] using h01 1 le_rfl
      have hder : (P - Polynomial.C b).derivative = Polynomial.C μ * Q.derivative := by
        simp [P]
      rw [hder, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at h1
      have hQ'x : Q.derivative.eval x = 0 := h1.resolve_left hμ0
      have hQx_ne : Q.eval x ≠ 0 := fun hQx0 ↦ hb_ne <| by
        simpa [P, hQx0] using h0.symm
      have hxS : x ∈ S := Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ'_ne).mpr hQ'x), hQx_ne⟩
      have hμ_eq : μ = (b - b₀) / Q.eval x := by
        have hPx : μ * Q.eval x + b₀ = b := by simpa [P] using h0
        exact eq_div_of_mul_eq hQx_ne (by linear_combination hPx)
      exact hμ_not (Or.inr (Set.mem_biUnion hxS ⟨b, ⟨hbB, hb_ne⟩, hμ_eq.symm⟩))
    dsimp only [Fb]
    rw [preimage_singleton_toFinset_eq_roots hP_deg_ne b, Multiset.toFinset_card_of_nodup hnodup,
      IsAlgClosed.card_roots_eq_natDegree, hRb_deg]
  rw [hpre_eq, Set.ncard_coe_finset, Finset.card_biUnion hdisj,
    ← Finset.add_sum_erase _ _ (hB.1.mem_toFinset.mpr hb₀), hcard_b₀,
    Finset.sum_congr rfl hcard_other, Finset.sum_const,
    Finset.card_erase_of_mem (hB.1.mem_toFinset.mpr hb₀), hFB_card, smul_eq_mul]
  have hmul : (n - 1) * γ + γ = γ * n := by
    calc (n - 1) * γ + γ = (n - 1 + 1) * γ := (add_one_mul (n - 1) γ).symm
      _ = n * γ := by rw [Nat.sub_add_cancel (by omega)]
      _ = γ * n := mul_comm n γ
  omega

end ExistenceAndDegreeBounds

end Papers.arxiv_2301_12771
