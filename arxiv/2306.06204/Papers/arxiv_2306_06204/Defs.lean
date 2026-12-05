module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Babecki, Stefan Steinerberger,
   Rekha R. Thomas, "Spectrahedral Geometry of Graph Sparsifiers", arXiv:2306.06204v1,
   https://arxiv.org/abs/2306.06204v1, DOI: https://doi.org/10.1137/23m1610069. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2306_06204.WeightedLaplacian

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Ordered Eigenbases, Low-Frequency Eigenspace Spans, and $k$-Sparsifiers

This module develops ordered orthonormal eigenbases of symmetric matrices and the spectral graph
theory of $k$-isospectral subgraphs and $k$-sparsifiers in `Papers.«arxiv-2306.06204»` under
standard Lean axioms:

1. Ordered orthonormal eigenbases (`IsOrderedEigenbasis`, `exists_isOrderedEigenbasis`,
   `exists_isOrderedEigenbasis_of_mulVec_eq_zero`), Courant–Fischer eigenvalue uniqueness
   (`IsOrderedEigenbasis.lam_eq`), and low-frequency eigenspace spans (`lowEigenSpan`).
2. Graph Laplacian eigenbases (`IsLaplacianEigenbasis`,
   `IsPosEdgeWeight.exists_isLaplacianEigenbasis`, `exists_isLaplacianEigenbasis_of_connected`) and
   positivity of algebraic connectivity (`IsPosEdgeWeight.connected_iff_lam_one_pos`).
3. $k$-isospectral subgraphs (`IsKIsospectralSubgraph`), $k$-sparsifiers (`IsKSparsifier`),
   $\mathrm{Sp}_G(k)$ (`isospectralLaplacianSet`), connectivity preservation, quadratic-form
   preservation, and tree rigidity (`eq_of_isKIsospectralSubgraph_of_isTree`,
   `not_isKSparsifier_of_isTree`).

## Source correspondence

`main.tex`:
- `\label{def:k-sparsifier}`: `IsKIsospectralSubgraph`, `IsKSparsifier`, `isospectralLaplacianSet`.
- `\label{lem: cant disconnect}`: `IsKIsospectralSubgraph.connected`.
- `\label{lem:low spec equality implies quadratic form equality}`:
  `IsKIsospectralSubgraph.weightedQuadForm_eq_on_lowEigenSpan`,
  `IsLaplacianEigenbasis.weightedQuadForm_eq_on_lowEigenSpan`.
- Unlabelled tree rigidity lemma (`main.tex:691`):
  `eq_of_isKIsospectralSubgraph_of_isTree`, `not_isKSparsifier_of_isTree`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06204

open Matrix SimpleGraph
open scoped BigOperators Matrix

/-! ### Ordered Orthonormal Eigenbases and Low-Frequency Eigenspace Spans -/

section OrderedEigenbasis
variable {V : Type*} [Fintype V]

/-- Predicate that `(lam, phi)` is an orthonormal eigenbasis of `L : Matrix V V ℝ` indexed by
`Fin n` (with `Fintype.card V = n`) in nondecreasing eigenvalue order. -/
def IsOrderedEigenbasis (L : Matrix V V ℝ) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) : Prop :=
  Fintype.card V = n ∧ (∀ i j : Fin n, phi i ⬝ᵥ phi j = if i = j then 1 else 0) ∧
    (∀ i : Fin n, L *ᵥ phi i = lam i • phi i) ∧ Monotone lam

/-- Definitional expansion of `IsOrderedEigenbasis`. -/
theorem isOrderedEigenbasis_def (L : Matrix V V ℝ) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) :
    IsOrderedEigenbasis L lam phi = (Fintype.card V = n ∧
      (∀ i j : Fin n, phi i ⬝ᵥ phi j = if i = j then 1 else 0) ∧
      (∀ i : Fin n, L *ᵥ phi i = lam i • phi i) ∧ Monotone lam) := rfl

@[simp, grind =] theorem isOrderedEigenbasis_iff (L : Matrix V V ℝ) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) :
    IsOrderedEigenbasis L lam phi ↔ Fintype.card V = n ∧
      (∀ i j : Fin n, phi i ⬝ᵥ phi j = if i = j then 1 else 0) ∧
      (∀ i : Fin n, L *ᵥ phi i = lam i • phi i) ∧ Monotone lam := Iff.rfl

section OrderedProjections
variable {L : Matrix V V ℝ} {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}

/-- Cardinality projection `Fintype.card V = n` from `IsOrderedEigenbasis`. -/
theorem IsOrderedEigenbasis.card_eq (h : IsOrderedEigenbasis L lam phi) : Fintype.card V = n := h.1

/-- Orthonormality relation `phi i ⬝ᵥ phi j = if i = j then 1 else 0`. -/
theorem IsOrderedEigenbasis.dotProduct_phi (h : IsOrderedEigenbasis L lam phi) (i j : Fin n) :
    phi i ⬝ᵥ phi j = if i = j then 1 else 0 := h.2.1 i j

/-- Unit-norm property `phi i ⬝ᵥ phi i = 1` from `IsOrderedEigenbasis`. -/
theorem IsOrderedEigenbasis.dotProduct_phi_self (h : IsOrderedEigenbasis L lam phi) (i : Fin n) :
    phi i ⬝ᵥ phi i = 1 := by simpa using h.dotProduct_phi i i

/-- Distinct basis vectors in `IsOrderedEigenbasis` are orthogonal. -/
theorem IsOrderedEigenbasis.dotProduct_phi_of_ne (h : IsOrderedEigenbasis L lam phi)
    {i j : Fin n} (hij : i ≠ j) : phi i ⬝ᵥ phi j = 0 := by simpa [hij] using h.dotProduct_phi i j

/-- Every basis vector in `IsOrderedEigenbasis` is nonzero. -/
theorem IsOrderedEigenbasis.phi_ne_zero (h : IsOrderedEigenbasis L lam phi) (i : Fin n) :
    phi i ≠ 0 := fun h0 ↦ by have h1 := h.dotProduct_phi_self i; simp [h0] at h1

/-- Eigenvector equation `L *ᵥ phi i = lam i • phi i` from `IsOrderedEigenbasis`. -/
theorem IsOrderedEigenbasis.mulVec_phi (h : IsOrderedEigenbasis L lam phi) (i : Fin n) :
    L *ᵥ phi i = lam i • phi i := h.2.2.1 i

/-- Eigenvalue monotonicity `Monotone lam` from `IsOrderedEigenbasis`. -/
theorem IsOrderedEigenbasis.monotone_lam (h : IsOrderedEigenbasis L lam phi) : Monotone lam :=
  h.2.2.2

private lemma vecMulVec_mulVec_eq (u v x : V → ℝ) : vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext w; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Completeness relation `∑ i, phi i (phi i)ᵀ = 1` for an ordered orthonormal eigenbasis. -/
theorem IsOrderedEigenbasis.sum_vecMulVec_phi_eq_one [DecidableEq V]
    (h : IsOrderedEigenbasis L lam phi) : ∑ i : Fin n, vecMulVec (phi i) (phi i) = 1 := by
  let e : V ≃ Fin n := Fintype.equivOfCardEq (h.card_eq.trans (Fintype.card_fin n).symm)
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k i ↦ phi i (e.symm k)
  have hQTQ : Qᵀ * Q = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply, ← h.dotProduct_phi i j, dotProduct]
    exact e.symm.sum_comp (fun v ↦ phi i v * phi j v)
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  ext u v
  have h1 := congrFun (congrFun hQQT (e u)) (e v)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, e.injective.eq_iff,
    Q, Matrix.of_apply, Equiv.symm_apply_apply] at h1
  simpa [Matrix.sum_apply, vecMulVec_apply, Matrix.one_apply] using h1

/-- Orthonormal expansion `x = ∑ i, (phi i ⬝ᵥ x) • phi i` of any vector `x : V → ℝ`. -/
theorem IsOrderedEigenbasis.eq_sum_dotProduct_phi (h : IsOrderedEigenbasis L lam phi)
    (x : V → ℝ) : x = ∑ i : Fin n, (phi i ⬝ᵥ x) • phi i := by
  let _ : DecidableEq V := Classical.decEq V
  have h1 : (∑ i : Fin n, vecMulVec (phi i) (phi i)) *ᵥ x = x := by
    rw [h.sum_vecMulVec_phi_eq_one, one_mulVec]
  conv_lhs => rw [← h1]
  ext v; simp only [mulVec, dotProduct, Matrix.sum_apply, vecMulVec_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Parseval identity `x ⬝ᵥ y = ∑ i, (phi i ⬝ᵥ x) * (phi i ⬝ᵥ y)` in an ordered eigenbasis. -/
theorem IsOrderedEigenbasis.dotProduct_eq_sum_dotProduct_phi (h : IsOrderedEigenbasis L lam phi)
    (x y : V → ℝ) : x ⬝ᵥ y = ∑ i : Fin n, (phi i ⬝ᵥ x) * (phi i ⬝ᵥ y) := by
  conv_lhs => rw [h.eq_sum_dotProduct_phi x]
  rw [sum_dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_dotProduct, smul_eq_mul]

/-- Spectral decomposition `L = ∑ i, lam i • phi i (phi i)ᵀ`. -/
theorem IsOrderedEigenbasis.spectral_decomp (h : IsOrderedEigenbasis L lam phi) :
    L = ∑ i : Fin n, lam i • vecMulVec (phi i) (phi i) := by
  let _ : DecidableEq V := Classical.decEq V
  calc
    L = L * 1 := (Matrix.mul_one L).symm
    _ = L * ∑ i : Fin n, vecMulVec (phi i) (phi i) := by rw [h.sum_vecMulVec_phi_eq_one]
    _ = ∑ i : Fin n, L * vecMulVec (phi i) (phi i) := Matrix.mul_sum _ _ _
    _ = ∑ i : Fin n, lam i • vecMulVec (phi i) (phi i) := Finset.sum_congr rfl fun i _ ↦ by
      ext u v; have hi := congrFun (h.mulVec_phi i) u
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
      simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        ← mul_assoc, ← Finset.sum_mul, hi]

/-- Any matrix admitting an ordered orthonormal eigenbasis is symmetric. -/
theorem IsOrderedEigenbasis.isSymm (h : IsOrderedEigenbasis L lam phi) : L.IsSymm := by
  rw [h.spectral_decomp]; ext u v
  simp only [transpose_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    mul_comm (phi _ v)]

/-- Any matrix admitting an ordered orthonormal eigenbasis is Hermitian over `ℝ`. -/
theorem IsOrderedEigenbasis.isHermitian (h : IsOrderedEigenbasis L lam phi) : L.IsHermitian :=
  isHermitian_iff_isSymm.mpr h.isSymm

/-- Spectral expansion `xᵀ L x = ∑ i, lam i * (phi i ⬝ᵥ x)^2` of the quadratic form. -/
theorem IsOrderedEigenbasis.quadForm_eq_sum (h : IsOrderedEigenbasis L lam phi) (x : V → ℝ) :
    x ⬝ᵥ (L *ᵥ x) = ∑ i : Fin n, lam i * (phi i ⬝ᵥ x) ^ 2 := by
  conv_lhs => enter [2, 2]; rw [h.eq_sum_dotProduct_phi x]
  rw [mulVec_sum, dotProduct_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_smul, h.mulVec_phi i, smul_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm]; ring

/-- A matrix with an ordered eigenbasis `(lam, phi)` is positive semidefinite if and only if
every eigenvalue `lam i` is nonnegative. -/
theorem IsOrderedEigenbasis.posSemidef_iff_lam_nonneg (h : IsOrderedEigenbasis L lam phi) :
    L.PosSemidef ↔ ∀ i : Fin n, 0 ≤ lam i := by
  refine ⟨fun hPSD i ↦ ?_,
    fun hnn ↦ PosSemidef.of_dotProduct_mulVec_nonneg h.isHermitian fun x ↦ ?_⟩
  · have hi := hPSD.dotProduct_mulVec_nonneg (phi i)
    rwa [star_trivial, h.mulVec_phi i, dotProduct_smul, h.dotProduct_phi_self i,
      smul_eq_mul, mul_one] at hi
  · rw [star_trivial, h.quadForm_eq_sum x]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnn i) (sq_nonneg _)

end OrderedProjections

/-- Every real symmetric `V × V` matrix with `Fintype.card V = n` admits an ordered orthonormal
eigenbasis. -/
theorem exists_isOrderedEigenbasis {L : Matrix V V ℝ} (hL : L.IsSymm) {n : ℕ}
    (hn : Fintype.card V = n) :
    ∃ (lam : Fin n → ℝ) (phi : Fin n → V → ℝ), IsOrderedEigenbasis L lam phi := by
  classical
  have hH : L.IsHermitian := isHermitian_iff_isSymm.mpr hL
  let e₀ : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let idx : Fin n ≃ V := (Fin.revPerm.trans (finCongr hn.symm)).trans e₀
  refine ⟨fun i ↦ hH.eigenvalues (idx i), fun i v ↦ hH.eigenvectorBasis (idx i) v,
    hn, fun i j ↦ ?_, fun i ↦ hH.mulVec_eigenvectorBasis (idx i), fun i j hij ↦ ?_⟩
  · have horth := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal (idx j) (idx i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
    simpa [idx.injective.eq_iff, eq_comm] using horth
  · simpa [IsHermitian.eigenvalues, idx, e₀] using
      hH.eigenvalues₀_antitone (by simpa using (Fin.rev_le_rev.mpr hij : j.rev ≤ i.rev))

/-- Every positive semidefinite matrix `L` with a prescribed unit kernel vector `v₀` admits an
ordered orthonormal eigenbasis starting with `(0, v₀)`. -/
theorem exists_isOrderedEigenbasis_of_mulVec_eq_zero {L : Matrix V V ℝ}
    (hPSD : L.PosSemidef) {n : ℕ} (hn : Fintype.card V = n) (h0 : 0 < n)
    {v₀ : V → ℝ} (hv₀_norm : v₀ ⬝ᵥ v₀ = 1) (hv₀_ker : L *ᵥ v₀ = 0) :
    ∃ (lam : Fin n → ℝ) (phi : Fin n → V → ℝ),
      IsOrderedEigenbasis L lam phi ∧ lam ⟨0, h0⟩ = 0 ∧ phi ⟨0, h0⟩ = v₀ := by
  let M : Matrix V V ℝ := L - vecMulVec v₀ v₀
  have hMSymm : M.IsSymm := by
    have hLSymm : L.IsSymm := isHermitian_iff_isSymm.mp hPSD.isHermitian
    ext u v; simp [M, Matrix.sub_apply, hLSymm.apply u v, vecMulVec_apply, mul_comm]
  obtain ⟨μ, ψ, hM⟩ := exists_isOrderedEigenbasis hMSymm hn
  let i0 : Fin n := ⟨0, h0⟩
  have hi0_le : ∀ i : Fin n, i0 ≤ i := fun i ↦ Fin.mk_le_mk.mpr (Nat.zero_le i.1)
  have hM_quad : ∀ x : V → ℝ, x ⬝ᵥ x = 1 →
      x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (L *ᵥ x) + ((x - (v₀ ⬝ᵥ x) • v₀) ⬝ᵥ (x - (v₀ ⬝ᵥ x) • v₀)) - 1 := by
    intro x hx
    have h1 : x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (L *ᵥ x) - (v₀ ⬝ᵥ x) ^ 2 := by
      rw [sub_mulVec, dotProduct_sub, vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul,
        dotProduct_comm v₀ x]; ring
    have h2 : (x - (v₀ ⬝ᵥ x) • v₀) ⬝ᵥ (x - (v₀ ⬝ᵥ x) • v₀) = 1 - (v₀ ⬝ᵥ x) ^ 2 := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hx, hv₀_norm, dotProduct_comm x v₀]; ring
    linarith
  have hμ0_ge : -1 ≤ μ i0 := by
    have hq := hM_quad (ψ i0) (hM.dotProduct_phi_self i0)
    have hqL : 0 ≤ ψ i0 ⬝ᵥ (L *ᵥ ψ i0) := by simpa using hPSD.dotProduct_mulVec_nonneg (ψ i0)
    have hqy : 0 ≤ (ψ i0 - (v₀ ⬝ᵥ ψ i0) • v₀) ⬝ᵥ (ψ i0 - (v₀ ⬝ᵥ ψ i0) • v₀) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hqM : ψ i0 ⬝ᵥ (M *ᵥ ψ i0) = μ i0 := by
      rw [hM.mulVec_phi i0, dotProduct_smul, hM.dotProduct_phi_self i0, smul_eq_mul, mul_one]
    linarith
  have hμ0_le : μ i0 ≤ -1 := by
    have hvM : v₀ ⬝ᵥ (M *ᵥ v₀) = -1 := by
      rw [sub_mulVec, hv₀_ker, zero_sub, dotProduct_neg, vecMulVec_mulVec_eq, hv₀_norm, one_smul,
        hv₀_norm]
    rw [hM.quadForm_eq_sum v₀] at hvM
    have hparseval : ∑ i : Fin n, (ψ i ⬝ᵥ v₀) ^ 2 = 1 := by
      simpa [sq] using (hM.dotProduct_eq_sum_dotProduct_phi v₀ v₀).symm.trans hv₀_norm
    have hle : μ i0 * ∑ i : Fin n, (ψ i ⬝ᵥ v₀) ^ 2 ≤ ∑ i : Fin n, μ i * (ψ i ⬝ᵥ v₀) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hM.monotone_lam (hi0_le i)) (sq_nonneg _)
    rw [hparseval, mul_one] at hle; linarith
  have hμ0 : μ i0 = -1 := le_antisymm hμ0_le hμ0_ge
  have hψ0_col : ψ i0 = (v₀ ⬝ᵥ ψ i0) • v₀ := by
    have hq := hM_quad (ψ i0) (hM.dotProduct_phi_self i0)
    have hqM : ψ i0 ⬝ᵥ (M *ᵥ ψ i0) = -1 := by
      rw [hM.mulVec_phi i0, dotProduct_smul, hM.dotProduct_phi_self i0, smul_eq_mul, mul_one, hμ0]
    have hqL : 0 ≤ ψ i0 ⬝ᵥ (L *ᵥ ψ i0) := by simpa using hPSD.dotProduct_mulVec_nonneg (ψ i0)
    have hqy_eq : (ψ i0 - (v₀ ⬝ᵥ ψ i0) • v₀) ⬝ᵥ (ψ i0 - (v₀ ⬝ᵥ ψ i0) • v₀) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp hqy_eq
    ext v; have hv := mul_self_eq_zero.mp (hall v (Finset.mem_univ v))
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hv ⊢; linarith
  have hv0_orth : ∀ j : Fin n, j ≠ i0 → v₀ ⬝ᵥ ψ j = 0 := fun j hj ↦ by
    have hc2 : (v₀ ⬝ᵥ ψ i0) ^ 2 = 1 := by
      have h1 := hM.dotProduct_phi_self i0
      rw [hψ0_col, smul_dotProduct, dotProduct_smul, hv₀_norm, smul_eq_mul, smul_eq_mul] at h1
      nlinarith
    have hc_ne : v₀ ⬝ᵥ ψ i0 ≠ 0 := fun hc0 ↦ by simp [hc0] at hc2
    have h0j := hM.dotProduct_phi_of_ne hj.symm
    rw [hψ0_col, smul_dotProduct, smul_eq_mul] at h0j; exact (mul_eq_zero.mp h0j).resolve_left hc_ne
  have hL_ψ : ∀ j : Fin n, j ≠ i0 → L *ᵥ ψ j = μ j • ψ j := fun j hj ↦ by
    have hMj := hM.mulVec_phi j
    rwa [sub_mulVec, vecMulVec_mulVec_eq, hv0_orth j hj, zero_smul, sub_zero] at hMj
  have hμ_nonneg : ∀ j : Fin n, j ≠ i0 → 0 ≤ μ j := fun j hj ↦ by
    have hnn := hPSD.dotProduct_mulVec_nonneg (ψ j)
    rwa [star_trivial, hL_ψ j hj, dotProduct_smul, hM.dotProduct_phi_self j,
      smul_eq_mul, mul_one] at hnn
  let lam : Fin n → ℝ := fun i ↦ if i = i0 then 0 else μ i
  let phi : Fin n → V → ℝ := fun i ↦ if i = i0 then v₀ else ψ i
  refine ⟨lam, phi, ⟨hn, fun i j ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩,
    by simp [lam, i0], by simp [phi, i0]⟩
  · by_cases hi : i = i0 <;> by_cases hj : j = i0
    · subst hi hj; simp [phi, hv₀_norm]
    · subst hi; simp [phi, hj, Ne.symm hj, hv0_orth j hj]
    · subst hj; simp [phi, hi, dotProduct_comm (ψ i) v₀, hv0_orth i hi]
    · simp [phi, hi, hj, hM.dotProduct_phi i j]
  · by_cases hi : i = i0
    · subst hi; simp [lam, phi, hv₀_ker]
    · simp [lam, phi, hi, hL_ψ i hi]
  · by_cases hi : i = i0
    · subst hi; by_cases hj : j = i0 <;> simp [lam, hj, hμ_nonneg j]
    · simp [lam, hi, show j ≠ i0 from fun hj0 ↦ hi (le_antisymm (hj0 ▸ hij) (hi0_le i)),
        hM.monotone_lam hij]

private lemma lam_le_of_isOrderedEigenbasis {L : Matrix V V ℝ} {n : ℕ}
    {lam₁ lam₂ : Fin n → ℝ} {phi₁ phi₂ : Fin n → V → ℝ}
    (h₁ : IsOrderedEigenbasis L lam₁ phi₁) (h₂ : IsOrderedEigenbasis L lam₂ phi₂) (k : Fin n) :
    lam₂ k ≤ lam₁ k := by
  let vecOf : (Fin (k.1 + 1) → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun c ↦ ∑ i : Fin (k.1 + 1), c i • phi₁ ⟨i.1, by omega⟩
      map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Finset.smul_sum, mul_smul] }
  let projOf : (V → ℝ) →ₗ[ℝ] (Fin k.1 → ℝ) :=
    { toFun := fun x j ↦ phi₂ ⟨j.1, by omega⟩ ⬝ᵥ x
      map_add' := fun x y ↦ by ext j; simp [dotProduct_add]
      map_smul' := fun r x ↦ by ext j; simp [dotProduct_smul] }
  let T : (Fin (k.1 + 1) → ℝ) →ₗ[ℝ] (Fin k.1 → ℝ) := projOf.comp vecOf
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by
    have hdim := LinearMap.finrank_range_add_finrank_ker T
    have hrng := Submodule.finrank_le (LinearMap.range T)
    rw [Module.finrank_fin_fun] at hdim hrng; omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Module.finrank_eq_zero_of_subsingleton] at hker_pos; omega
  obtain ⟨c, hcT, hc0⟩ : ∃ c ∈ LinearMap.ker T, c ≠ 0 := by
    by_contra! hall; exact hker_ne ((Submodule.eq_bot_iff _).mpr hall)
  let x : V → ℝ := vecOf c
  have hphi₁_dot : ∀ m : Fin n,
      phi₁ m ⬝ᵥ x = if hm : m.1 < k.1 + 1 then c ⟨m.1, hm⟩ else 0 := fun m ↦ by
    simp only [x, vecOf, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_sum, dotProduct_smul,
      h₁.dotProduct_phi, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with hm
    · rw [Finset.sum_eq_single ⟨m.1, hm⟩]
      · simp
      · intro i _ hi
        simp [show m ≠ ⟨i.1, by omega⟩ from fun h ↦ hi (Fin.ext (Fin.ext_iff.mp h).symm)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [ite_eq_right_iff]; rintro rfl; exact False.elim (hm i.2)
  have hx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc0
    rw [h₁.dotProduct_eq_sum_dotProduct_phi x x]
    refine Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨⟨i₀.1, by omega⟩, Finset.mem_univ _, ?_⟩
    rw [hphi₁_dot]; simp only [i₀.2, dite_true]; exact mul_self_pos.mpr hi₀
  have hupper : x ⬝ᵥ (L *ᵥ x) ≤ lam₁ k * (x ⬝ᵥ x) := by
    rw [h₁.quadForm_eq_sum x, h₁.dotProduct_eq_sum_dotProduct_phi x x, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [hphi₁_dot m]; split_ifs with hm
    · rw [sq]; exact mul_le_mul_of_nonneg_right
        (h₁.monotone_lam (Fin.mk_le_mk.mpr (by omega))) (mul_self_nonneg _)
    · simp
  have hlower : lam₂ k * (x ⬝ᵥ x) ≤ x ⬝ᵥ (L *ᵥ x) := by
    rw [h₂.quadForm_eq_sum x, h₂.dotProduct_eq_sum_dotProduct_phi x x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j.1 < k.1
    · simp [show phi₂ j ⬝ᵥ x = 0 by
        simpa [T, projOf, x] using congrFun (LinearMap.mem_ker.mp hcT) ⟨j.1, hj⟩]
    · rw [sq]; exact mul_le_mul_of_nonneg_right
        (h₂.monotone_lam (Fin.mk_le_mk.mpr (by omega))) (mul_self_nonneg _)
  exact le_of_mul_le_mul_right (hlower.trans hupper) hx_pos

/-- Ordered eigenvalues of a matrix admitting an ordered orthonormal eigenbasis are unique. -/
theorem IsOrderedEigenbasis.lam_eq {L : Matrix V V ℝ} {n : ℕ}
    {lam₁ lam₂ : Fin n → ℝ} {phi₁ phi₂ : Fin n → V → ℝ}
    (h₁ : IsOrderedEigenbasis L lam₁ phi₁) (h₂ : IsOrderedEigenbasis L lam₂ phi₂) : lam₁ = lam₂ :=
  funext fun k ↦
    le_antisymm (lam_le_of_isOrderedEigenbasis h₂ h₁ k) (lam_le_of_isOrderedEigenbasis h₁ h₂ k)

end OrderedEigenbasis

section LowEigenSpan
variable {V : Type*}

/-- Subspace of `V → ℝ` spanned by the first `k` vectors `{phi i | i.1 < k}`. -/
def lowEigenSpan {n : ℕ} (phi : Fin n → V → ℝ) (k : ℕ) : Submodule ℝ (V → ℝ) :=
  Submodule.span ℝ {v | ∃ i : Fin n, i.1 < k ∧ v = phi i}

/-- Definitional expansion of `lowEigenSpan`. -/
theorem lowEigenSpan_def {n : ℕ} (phi : Fin n → V → ℝ) (k : ℕ) :
    lowEigenSpan phi k = Submodule.span ℝ {v | ∃ i : Fin n, i.1 < k ∧ v = phi i} := rfl

/-- Each vector `phi i` with `i.1 < k` belongs to `lowEigenSpan phi k`. -/
theorem phi_mem_lowEigenSpan {n : ℕ} (phi : Fin n → V → ℝ) {k : ℕ} {i : Fin n} (hi : i.1 < k) :
    phi i ∈ lowEigenSpan phi k := Submodule.subset_span ⟨i, hi, rfl⟩

@[simp] theorem lowEigenSpan_zero {n : ℕ} (phi : Fin n → V → ℝ) : lowEigenSpan phi 0 = ⊥ := by
  rw [lowEigenSpan_def, show {v : V → ℝ | ∃ i : Fin n, i.1 < 0 ∧ v = phi i} = ∅ by ext; simp,
    Submodule.span_empty]

/-- `lowEigenSpan phi k` is monotone in the cutoff `k`. -/
theorem lowEigenSpan_mono {n : ℕ} (phi : Fin n → V → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    lowEigenSpan phi k₁ ≤ lowEigenSpan phi k₂ :=
  Submodule.span_mono fun _ ⟨i, hi, hv⟩ ↦ ⟨i, lt_of_lt_of_le hi hk, hv⟩

/-- For an ordered eigenbasis of size `n`, `lowEigenSpan phi k = ⊤` whenever `n ≤ k`. -/
theorem IsOrderedEigenbasis.lowEigenSpan_eq_top_of_le [Fintype V] {L : Matrix V V ℝ} {n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} (h : IsOrderedEigenbasis L lam phi)
    {k : ℕ} (hk : n ≤ k) : lowEigenSpan phi k = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [h.eq_sum_dotProduct_phi x]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (phi_mem_lowEigenSpan phi (lt_of_lt_of_le i.2 hk))

/-- For an ordered eigenbasis, membership in `lowEigenSpan phi k` is equivalent to orthogonality
to all higher eigenvectors `phi j` (`k ≤ j.1`). -/
theorem IsOrderedEigenbasis.mem_lowEigenSpan_iff_dotProduct_eq_zero [Fintype V]
    {L : Matrix V V ℝ} {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    (h : IsOrderedEigenbasis L lam phi) (k : ℕ) (x : V → ℝ) :
    x ∈ lowEigenSpan phi k ↔ ∀ j : Fin n, k ≤ j.1 → phi j ⬝ᵥ x = 0 := by
  refine ⟨fun hx j hj ↦ ?_, fun hperp ↦ ?_⟩
  · refine Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz ↦ by
      rw [dotProduct_add, hy, hz, add_zero]) (fun c y _ hy ↦ by
      rw [dotProduct_smul, hy, smul_zero]) hx
    rintro _ ⟨i, hi, rfl⟩; exact h.dotProduct_phi_of_ne fun hij ↦ by subst hij; omega
  · rw [h.eq_sum_dotProduct_phi x]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i.1 < k
    · exact Submodule.smul_mem _ _ (phi_mem_lowEigenSpan phi hi)
    · rw [hperp i (not_lt.mp hi), zero_smul]; exact Submodule.zero_mem _

/-- Explicit coordinate expansion of vectors in `lowEigenSpan phi k`. -/
theorem IsOrderedEigenbasis.eq_sum_lowEigenSpan [Fintype V] {L : Matrix V V ℝ} {n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} (h : IsOrderedEigenbasis L lam phi)
    {k : ℕ} {x : V → ℝ} (hx : x ∈ lowEigenSpan phi k) :
    x = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), (phi i ⬝ᵥ x) • phi i := by
  have hperp := (h.mem_lowEigenSpan_iff_dotProduct_eq_zero k x).mp hx
  conv_lhs => rw [h.eq_sum_dotProduct_phi x]
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · rw [hperp i (not_lt.mp hi), zero_smul]

end LowEigenSpan

/-! ### Graph Laplacian Eigenbases, $k$-Isospectral Subgraphs, and $k$-Sparsifiers -/

section LaplacianEigenbasis
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate that `(lam, phi)` is an ordered orthonormal eigenbasis of `G.weightedLapMatrix w`
whose initial eigenpair (when `0 < n`) is `(0, 1 / √n)`. -/
def IsLaplacianEigenbasis (G : SimpleGraph V) (w : V → V → ℝ) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) : Prop :=
  IsOrderedEigenbasis (G.weightedLapMatrix w) lam phi ∧
    ∀ h0 : 0 < n, lam ⟨0, h0⟩ = 0 ∧ phi ⟨0, h0⟩ = fun _ ↦ 1 / Real.sqrt (n : ℝ)

/-- Definitional expansion of `IsLaplacianEigenbasis`. -/
theorem isLaplacianEigenbasis_def (G : SimpleGraph V) (w : V → V → ℝ) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) :
    IsLaplacianEigenbasis G w lam phi =
      (IsOrderedEigenbasis (G.weightedLapMatrix w) lam phi ∧
        ∀ h0 : 0 < n, lam ⟨0, h0⟩ = 0 ∧ phi ⟨0, h0⟩ = fun _ ↦ 1 / Real.sqrt (n : ℝ)) := rfl

@[simp, grind =] theorem isLaplacianEigenbasis_iff (G : SimpleGraph V) (w : V → V → ℝ) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) :
    IsLaplacianEigenbasis G w lam phi ↔
      IsOrderedEigenbasis (G.weightedLapMatrix w) lam phi ∧
        ∀ h0 : 0 < n, lam ⟨0, h0⟩ = 0 ∧ phi ⟨0, h0⟩ = fun _ ↦ 1 / Real.sqrt (n : ℝ) := Iff.rfl

section LaplacianProjections
variable {G : SimpleGraph V} {w : V → V → ℝ} {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}

/-- Underlying `IsOrderedEigenbasis` from `IsLaplacianEigenbasis`. -/
theorem IsLaplacianEigenbasis.isOrderedEigenbasis (h : IsLaplacianEigenbasis G w lam phi) :
    IsOrderedEigenbasis (G.weightedLapMatrix w) lam phi := h.1

/-- Cardinality projection `Fintype.card V = n` from `IsLaplacianEigenbasis`. -/
theorem IsLaplacianEigenbasis.card_eq (h : IsLaplacianEigenbasis G w lam phi) :
    Fintype.card V = n := h.1.card_eq

/-- Ground-state eigenvalue `lam ⟨0, h0⟩ = 0` in `IsLaplacianEigenbasis`. -/
theorem IsLaplacianEigenbasis.lam_zero (h : IsLaplacianEigenbasis G w lam phi) (h0 : 0 < n) :
    lam ⟨0, h0⟩ = 0 := (h.2 h0).1

/-- Normalized all-ones ground-state eigenvector `phi ⟨0, h0⟩ = fun _ ↦ 1 / √n`. -/
theorem IsLaplacianEigenbasis.phi_zero (h : IsLaplacianEigenbasis G w lam phi) (h0 : 0 < n) :
    phi ⟨0, h0⟩ = fun _ ↦ 1 / Real.sqrt (n : ℝ) := (h.2 h0).2

/-- Pointwise evaluation of the normalized all-ones ground-state eigenvector. -/
theorem IsLaplacianEigenbasis.phi_zero_apply (h : IsLaplacianEigenbasis G w lam phi)
    (h0 : 0 < n) (v : V) : phi ⟨0, h0⟩ v = 1 / Real.sqrt (n : ℝ) := congrFun (h.phi_zero h0) v

/-- Every higher eigenvector `phi i` (`0 < i.1`) in a Laplacian eigenbasis has zero coordinate
sum (`1 ⬝ᵥ phi i = 0`). -/
theorem IsLaplacianEigenbasis.sum_phi_eq_zero_of_pos (h : IsLaplacianEigenbasis G w lam phi)
    {i : Fin n} (hi : 0 < i.1) : ∑ v : V, phi i v = 0 := by
  have h0 : 0 < n := lt_trans hi i.2
  have horth := h.isOrderedEigenbasis.dotProduct_phi_of_ne (i := ⟨0, h0⟩) (j := i)
    (fun heq ↦ by simp [Fin.ext_iff] at heq; omega)
  rw [h.phi_zero h0, dotProduct, ← Finset.mul_sum] at horth
  exact (mul_eq_zero.mp horth).resolve_left
    (one_div_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr h0)))

end LaplacianProjections

/-- Every positively weighted graph `(G, w)` with `Fintype.card V = n` admits an
`IsLaplacianEigenbasis`. -/
theorem IsPosEdgeWeight.exists_isLaplacianEigenbasis {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) {n : ℕ} (hn : Fintype.card V = n) :
    ∃ (lam : Fin n → ℝ) (phi : Fin n → V → ℝ), IsLaplacianEigenbasis G w lam phi := by
  by_cases h0 : 0 < n
  · let v₀ : V → ℝ := fun _ ↦ 1 / Real.sqrt (n : ℝ)
    have hv₀_norm : v₀ ⬝ᵥ v₀ = 1 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h0
      simp only [v₀, dotProduct, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
      rw [one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le, mul_one_div_cancel hn_pos.ne']
    have hv₀_ker : G.weightedLapMatrix w *ᵥ v₀ = 0 := by
      have hv₀_smul : v₀ = (1 / Real.sqrt (n : ℝ)) • (1 : V → ℝ) := by ext; simp [v₀]
      rw [hv₀_smul, mulVec_smul, hw.weightedLapMatrix_mulVec_one, smul_zero]
    obtain ⟨lam, phi, hBasis, hlam0, hphi0⟩ := exists_isOrderedEigenbasis_of_mulVec_eq_zero
      hw.posSemidef_weightedLapMatrix hn h0 hv₀_norm hv₀_ker
    exact ⟨lam, phi, hBasis, fun _ ↦ ⟨hlam0, hphi0⟩⟩
  · obtain ⟨lam, phi, hBasis⟩ := exists_isOrderedEigenbasis hw.isSymm_weightedLapMatrix hn
    exact ⟨lam, phi, hBasis, fun hpos ↦ False.elim (h0 hpos)⟩

/-- Every connected positively weighted graph `(G, w)` with `Fintype.card V = n` admits an
`IsLaplacianEigenbasis`. -/
theorem exists_isLaplacianEigenbasis_of_connected {G : SimpleGraph V} {w : V → V → ℝ}
    (hG : G.Connected) (hw : IsPosEdgeWeight G w) {n : ℕ} (hn : Fintype.card V = n) :
    ∃ (lam : Fin n → ℝ) (phi : Fin n → V → ℝ), IsLaplacianEigenbasis G w lam phi := by
  have : Nonempty V := hG.nonempty; have h0 : 0 < n := hn ▸ Fintype.card_pos
  obtain ⟨lam, ψ, hBasis⟩ := exists_isOrderedEigenbasis hw.isSymm_weightedLapMatrix hn
  let i0 : Fin n := ⟨0, h0⟩
  have hlam0_nonneg : 0 ≤ lam i0 :=
    (hBasis.posSemidef_iff_lam_nonneg.mp hw.posSemidef_weightedLapMatrix) i0
  have hlam0_le : lam i0 ≤ 0 := by
    have hone_q : (1 : V → ℝ) ⬝ᵥ (G.weightedLapMatrix w *ᵥ (1 : V → ℝ)) = 0 := by
      rw [hw.weightedLapMatrix_mulVec_one, dotProduct_zero]
    rw [hBasis.quadForm_eq_sum] at hone_q
    have hparseval : ∑ i : Fin n, (ψ i ⬝ᵥ (1 : V → ℝ)) ^ 2 = n := by
      have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = n := by simp [dotProduct, hn]
      simpa [sq] using (hBasis.dotProduct_eq_sum_dotProduct_phi 1 1).symm.trans h11
    have hle : lam i0 * ∑ i : Fin n, (ψ i ⬝ᵥ (1 : V → ℝ)) ^ 2 ≤
        ∑ i : Fin n, lam i * (ψ i ⬝ᵥ (1 : V → ℝ)) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (hBasis.monotone_lam (Fin.mk_le_mk.mpr (Nat.zero_le i.1))) (sq_nonneg _)
    rw [hparseval, hone_q] at hle; exact nonpos_of_mul_nonpos_left hle (Nat.cast_pos.mpr h0)
  have hlam0 : lam i0 = 0 := le_antisymm hlam0_le hlam0_nonneg
  have hψ0_ker : G.weightedLapMatrix w *ᵥ ψ i0 = 0 := by
    rw [hBasis.mulVec_phi i0, hlam0, zero_smul]
  obtain ⟨c, hc⟩ := (weightedLapMatrix_mulVec_eq_zero_iff_exists_const hG hw).mp hψ0_ker
  have hc_sq : c ^ 2 = 1 / (n : ℝ) := by
    have hnorm := hBasis.dotProduct_phi_self i0; rw [hc] at hnorm
    simp only [Function.const_apply, dotProduct, Finset.sum_const, Finset.card_univ, hn,
      nsmul_eq_mul, ← sq] at hnorm
    exact eq_one_div_of_mul_eq_one_right hnorm
  let s : ℝ := if 0 ≤ c then 1 else -1
  have hs_sq : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
  have hsc : s * c = 1 / Real.sqrt (n : ℝ) := by
    have hsc_nonneg : 0 ≤ s * c := by simp only [s]; split_ifs <;> linarith
    have hsc_sq : (s * c) ^ 2 = (1 / Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, hs_sq, one_mul, hc_sq, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hrhs_nonneg : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
    nlinarith [sq_nonneg (s * c - 1 / Real.sqrt (n : ℝ))]
  let phi : Fin n → V → ℝ := fun i ↦ if i = i0 then s • ψ i0 else ψ i
  refine ⟨lam, phi, ⟨hn, fun i j ↦ ?_, fun i ↦ ?_, hBasis.monotone_lam⟩, fun _ ↦ ⟨hlam0, ?_⟩⟩
  · by_cases hi : i = i0 <;> by_cases hj : j = i0
    · subst hi hj
      simp only [phi, ↓reduceIte, smul_dotProduct, dotProduct_smul,
        hBasis.dotProduct_phi_self i0, smul_eq_mul]; nlinarith [hs_sq]
    · subst hi; simp [phi, hj, Ne.symm hj, hBasis.dotProduct_phi_of_ne (Ne.symm hj)]
    · subst hj; simp [phi, hi, hBasis.dotProduct_phi_of_ne hi]
    · simp [phi, hi, hj, hBasis.dotProduct_phi i j]
  · by_cases hi : i = i0
    · subst hi; simp [phi, mulVec_smul, hψ0_ker, hlam0]
    · simp [phi, hi, hBasis.mulVec_phi i]
  · ext v; simp [phi, i0, hc, hsc]

/-- For a positively weighted graph on `n ≥ 2` vertices with Laplacian eigenbasis `(lam, phi)`,
`G` is connected if and only if its algebraic connectivity `lam ⟨1, _⟩` is strictly positive. -/
theorem IsPosEdgeWeight.connected_iff_lam_one_pos {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsPosEdgeWeight G w) {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    (hBasis : IsLaplacianEigenbasis G w lam phi) (h2 : 2 ≤ n) :
    G.Connected ↔ 0 < lam ⟨1, by omega⟩ := by
  have hn := hBasis.card_eq; have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have hlam_nonneg : ∀ i : Fin n, 0 ≤ lam i :=
    hBasis.isOrderedEigenbasis.posSemidef_iff_lam_nonneg.mp hw.posSemidef_weightedLapMatrix
  refine ⟨fun hG ↦ lt_of_le_of_ne (hlam_nonneg i1) fun h01 ↦ ?_, fun hpos ↦ ?_⟩
  · have hker : G.weightedLapMatrix w *ᵥ phi i1 = 0 := by
      rw [hBasis.isOrderedEigenbasis.mulVec_phi i1, ← h01, zero_smul]
    obtain ⟨c, hc⟩ := (weightedLapMatrix_mulVec_eq_zero_iff_exists_const hG hw).mp hker
    have hsum := hBasis.sum_phi_eq_zero_of_pos (i := i1) (by simp [i1])
    rw [hc] at hsum
    simp only [Function.const_apply, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul] at hsum
    have hc0 : c = 0 := (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    exact hBasis.isOrderedEigenbasis.phi_ne_zero i1 (by ext v; simp [hc, hc0])
  · rw [hw.connected_iff_ker_eq_const]; intro x hx
    have hq0 : x ⬝ᵥ (G.weightedLapMatrix w *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [hBasis.isOrderedEigenbasis.quadForm_eq_sum x] at hq0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hlam_nonneg i) (sq_nonneg _)).mp hq0
    have hperp : ∀ i : Fin n, i ≠ i0 → phi i ⬝ᵥ x = 0 := fun i hi ↦ by
      have hi1 : i1 ≤ i := Fin.mk_le_mk.mpr (by have : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); omega)
      have hli : 0 < lam i := lt_of_lt_of_le hpos (hBasis.isOrderedEigenbasis.monotone_lam hi1)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left hli.ne')
    refine ⟨(phi i0 ⬝ᵥ x) * (1 / Real.sqrt (n : ℝ)), ?_⟩
    conv_lhs => rw [hBasis.isOrderedEigenbasis.eq_sum_dotProduct_phi x]
    rw [Finset.sum_eq_single i0]
    · ext v; simp [i0, hBasis.phi_zero_apply (by omega) v]
    · intro i _ hi; rw [hperp i hi, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ i0) hmem

end LaplacianEigenbasis

section Sparsifiers
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A positively weighted subgraph `(H, w')` of `G` is `$k$-isospectral` to `(G, w)` with respect
to `(lam, phi)` if `H.weightedLapMatrix w'` admits an ordered orthonormal eigenbasis whose first
`k` eigenpairs agree with `(lam, phi)`. -/
def IsKIsospectralSubgraph (G : SimpleGraph V) : (V → V → ℝ) → ∀ {n : ℕ},
    (Fin n → ℝ) → (Fin n → V → ℝ) → ℕ → SimpleGraph V → (V → V → ℝ) → Prop :=
  fun _ {n} lam phi k H w' ↦ H ≤ G ∧ IsPosEdgeWeight H w' ∧
    ∃ (lam' : Fin n → ℝ) (phi' : Fin n → V → ℝ),
      IsOrderedEigenbasis (H.weightedLapMatrix w') lam' phi' ∧
      ∀ i : Fin n, i.1 < k → lam' i = lam i ∧ phi' i = phi i

/-- Definitional expansion of `IsKIsospectralSubgraph`. -/
theorem isKIsospectralSubgraph_def (G : SimpleGraph V) (w : V → V → ℝ) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) (H : SimpleGraph V) (w' : V → V → ℝ) :
    IsKIsospectralSubgraph G w lam phi k H w' = (H ≤ G ∧ IsPosEdgeWeight H w' ∧
      ∃ (lam' : Fin n → ℝ) (phi' : Fin n → V → ℝ),
        IsOrderedEigenbasis (H.weightedLapMatrix w') lam' phi' ∧
        ∀ i : Fin n, i.1 < k → lam' i = lam i ∧ phi' i = phi i) := rfl

@[simp, grind =] theorem isKIsospectralSubgraph_iff (G : SimpleGraph V) (w : V → V → ℝ) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) (H : SimpleGraph V) (w' : V → V → ℝ) :
    IsKIsospectralSubgraph G w lam phi k H w' ↔ H ≤ G ∧ IsPosEdgeWeight H w' ∧
      ∃ (lam' : Fin n → ℝ) (phi' : Fin n → V → ℝ),
        IsOrderedEigenbasis (H.weightedLapMatrix w') lam' phi' ∧
        ∀ i : Fin n, i.1 < k → lam' i = lam i ∧ phi' i = phi i := Iff.rfl

/-- A `$k$-sparsifier` of `(G, w)` with respect to `(lam, phi)` is a strict subgraph `H < G`
equipped with positive edge weights `w'` that is `$k$-isospectral` to `(G, w)`. -/
def IsKSparsifier (G : SimpleGraph V) (w : V → V → ℝ) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) (H : SimpleGraph V) (w' : V → V → ℝ) : Prop :=
  H < G ∧ IsKIsospectralSubgraph G w lam phi k H w'

/-- Definitional expansion of `IsKSparsifier`. -/
theorem isKSparsifier_def (G : SimpleGraph V) (w : V → V → ℝ) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) (H : SimpleGraph V) (w' : V → V → ℝ) :
    IsKSparsifier G w lam phi k H w' = (H < G ∧ IsKIsospectralSubgraph G w lam phi k H w') := rfl

@[simp, grind =] theorem isKSparsifier_iff (G : SimpleGraph V) (w : V → V → ℝ) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) (H : SimpleGraph V) (w' : V → V → ℝ) :
    IsKSparsifier G w lam phi k H w' ↔ H < G ∧ IsKIsospectralSubgraph G w lam phi k H w' := Iff.rfl

/-- The set $\mathrm{Sp}_G(k)$ of weighted Laplacian matrices of all `$k$-isospectral` subgraphs
of `(G, w)` with respect to `(lam, phi)`. -/
def isospectralLaplacianSet (G : SimpleGraph V) (w : V → V → ℝ) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) : Set (Matrix V V ℝ) :=
  {L | ∃ H w', IsKIsospectralSubgraph G w lam phi k H w' ∧ L = H.weightedLapMatrix w'}

/-- Definitional expansion of `isospectralLaplacianSet`. -/
theorem isospectralLaplacianSet_def (G : SimpleGraph V) (w : V → V → ℝ) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) :
    isospectralLaplacianSet G w lam phi k =
      {L | ∃ H w', IsKIsospectralSubgraph G w lam phi k H w' ∧ L = H.weightedLapMatrix w'} := rfl

@[simp, grind =] theorem mem_isospectralLaplacianSet_iff (G : SimpleGraph V) (w : V → V → ℝ)
    {n : ℕ} (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) (L : Matrix V V ℝ) :
    L ∈ isospectralLaplacianSet G w lam phi k ↔
      ∃ H w', IsKIsospectralSubgraph G w lam phi k H w' ∧ L = H.weightedLapMatrix w' := Iff.rfl

section SparsifierAPI
variable {G H : SimpleGraph V} {w w' : V → V → ℝ} {n : ℕ}
  {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ}

/-- Subgraph inclusion `H ≤ G` from `IsKIsospectralSubgraph`. -/
theorem IsKIsospectralSubgraph.le (h : IsKIsospectralSubgraph G w lam phi k H w') : H ≤ G := h.1

/-- Positive edge-weight property `IsPosEdgeWeight H w'` from `IsKIsospectralSubgraph`. -/
theorem IsKIsospectralSubgraph.isPosEdgeWeight (h : IsKIsospectralSubgraph G w lam phi k H w') :
    IsPosEdgeWeight H w' := h.2.1

/-- Witnessing ordered eigenbasis of `H.weightedLapMatrix w'` from `IsKIsospectralSubgraph`. -/
theorem IsKIsospectralSubgraph.exists_isOrderedEigenbasis
    (h : IsKIsospectralSubgraph G w lam phi k H w') :
    ∃ (lam' : Fin n → ℝ) (phi' : Fin n → V → ℝ),
      IsOrderedEigenbasis (H.weightedLapMatrix w') lam' phi' ∧
      ∀ i : Fin n, i.1 < k → lam' i = lam i ∧ phi' i = phi i := h.2.2

/-- Strict subgraph inclusion `H < G` from `IsKSparsifier`. -/
theorem IsKSparsifier.lt (h : IsKSparsifier G w lam phi k H w') : H < G := h.1

/-- Non-equality `H ≠ G` from `IsKSparsifier`. -/
theorem IsKSparsifier.ne (h : IsKSparsifier G w lam phi k H w') : H ≠ G := h.1.ne

/-- Underlying `IsKIsospectralSubgraph` from `IsKSparsifier`. -/
theorem IsKSparsifier.isKIsospectralSubgraph (h : IsKSparsifier G w lam phi k H w') :
    IsKIsospectralSubgraph G w lam phi k H w' := h.2

/-- Every `$k$-sparsifier` deletes at least one edge of `G`. -/
theorem IsKSparsifier.exists_adj_not_adj (h : IsKSparsifier G w lam phi k H w') :
    ∃ u v : V, G.Adj u v ∧ ¬H.Adj u v := by
  by_contra! hall; exact h.ne (le_antisymm h.isKIsospectralSubgraph.le fun u v hadj ↦ hall u v hadj)

/-- For `IsPosEdgeWeight H w'`, `H.weightedLapMatrix w' ∈ isospectralLaplacianSet G w lam phi k`
iff `(H, w')` is `$k$-isospectral` to `(G, w)`. -/
theorem weightedLapMatrix_mem_isospectralLaplacianSet_iff (hw' : IsPosEdgeWeight H w') :
    H.weightedLapMatrix w' ∈ isospectralLaplacianSet G w lam phi k ↔
      IsKIsospectralSubgraph G w lam phi k H w' := by
  rw [mem_isospectralLaplacianSet_iff]
  refine ⟨fun ⟨_, _, hIso, hEq⟩ ↦ ?_, fun hIso ↦ ⟨H, w', hIso, rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_weightedLapMatrix_eq hw' hIso.isPosEdgeWeight hEq; exact hIso

/-- `(G, w)` is `$k$-isospectral` to itself for every `k` under any ordered eigenbasis. -/
theorem IsOrderedEigenbasis.isKIsospectralSubgraph_self (hw : IsPosEdgeWeight G w)
    (hBasis : IsOrderedEigenbasis (G.weightedLapMatrix w) lam phi) (k : ℕ) :
    IsKIsospectralSubgraph G w lam phi k G w :=
  ⟨le_rfl, hw, lam, phi, hBasis, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- `(G, w)` is `$k$-isospectral` to itself for every `k` under any Laplacian eigenbasis. -/
theorem IsLaplacianEigenbasis.isKIsospectralSubgraph_self (hw : IsPosEdgeWeight G w)
    (hBasis : IsLaplacianEigenbasis G w lam phi) (k : ℕ) :
    IsKIsospectralSubgraph G w lam phi k G w :=
  hBasis.isOrderedEigenbasis.isKIsospectralSubgraph_self hw k

/-- `G.weightedLapMatrix w` always belongs to `isospectralLaplacianSet G w lam phi k`. -/
theorem IsLaplacianEigenbasis.weightedLapMatrix_mem_isospectralLaplacianSet
    (hw : IsPosEdgeWeight G w) (hBasis : IsLaplacianEigenbasis G w lam phi) (k : ℕ) :
    G.weightedLapMatrix w ∈ isospectralLaplacianSet G w lam phi k :=
  ⟨G, w, hBasis.isKIsospectralSubgraph_self hw k, rfl⟩

/-- Antitonicity of `IsKIsospectralSubgraph` in the spectral cutoff `k`. -/
theorem IsKIsospectralSubgraph.anti_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : IsKIsospectralSubgraph G w lam phi k₂ H w') : IsKIsospectralSubgraph G w lam phi k₁ H w' :=
  let ⟨hHG, hw', lam', phi', hBasis', hAgree⟩ := h
  ⟨hHG, hw', lam', phi', hBasis', fun i hi ↦ hAgree i (lt_of_lt_of_le hi hk)⟩

/-- Antitonicity of `IsKSparsifier` in the spectral cutoff `k`. -/
theorem IsKSparsifier.anti_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : IsKSparsifier G w lam phi k₂ H w') :
    IsKSparsifier G w lam phi k₁ H w' := ⟨h.lt, h.isKIsospectralSubgraph.anti_k hk⟩

/-- Nestedness $\mathrm{Sp}_G(k_2) \subseteq \mathrm{Sp}_G(k_1)$ for $k_1 \le k_2$. -/
theorem isospectralLaplacianSet_anti (G : SimpleGraph V) (w : V → V → ℝ) (lam : Fin n → ℝ)
    (phi : Fin n → V → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    isospectralLaplacianSet G w lam phi k₂ ⊆ isospectralLaplacianSet G w lam phi k₁ :=
  fun _ ⟨H, w', hIso, hL⟩ ↦ ⟨H, w', hIso.anti_k hk, hL⟩

/-- At `k = 0`, every positively weighted subgraph `(H, w')` of `G` is `0`-isospectral to `G`. -/
theorem isKIsospectralSubgraph_zero_iff (hn : Fintype.card V = n) (lam : Fin n → ℝ)
    (phi : Fin n → V → ℝ) : IsKIsospectralSubgraph G w lam phi 0 H w' ↔
      H ≤ G ∧ IsPosEdgeWeight H w' := by
  refine ⟨fun h ↦ ⟨h.le, h.isPosEdgeWeight⟩, fun ⟨hHG, hw'⟩ ↦ ?_⟩
  obtain ⟨lam', phi', hBasis'⟩ := exists_isOrderedEigenbasis hw'.isSymm_weightedLapMatrix hn
  exact ⟨hHG, hw', lam', phi', hBasis', fun i hi ↦ False.elim (Nat.not_lt_zero i.1 hi)⟩

/-- At `k = 1`, every positively weighted subgraph `(H, w')` of `G` is `1`-isospectral to `(G, w)`
with respect to any `IsLaplacianEigenbasis` of `(G, w)`. -/
theorem isKIsospectralSubgraph_one_iff (hBasis : IsLaplacianEigenbasis G w lam phi) :
    IsKIsospectralSubgraph G w lam phi 1 H w' ↔ H ≤ G ∧ IsPosEdgeWeight H w' := by
  refine ⟨fun h ↦ ⟨h.le, h.isPosEdgeWeight⟩, fun ⟨hHG, hw'⟩ ↦ ?_⟩
  obtain ⟨lam', phi', hBasis'⟩ := hw'.exists_isLaplacianEigenbasis hBasis.card_eq
  refine ⟨hHG, hw', lam', phi', hBasis'.isOrderedEigenbasis, fun i hi ↦ ?_⟩
  have h0 : 0 < n := Nat.zero_lt_of_lt i.2
  have hi0 : i = ⟨0, h0⟩ := Fin.ext (by simp; omega); subst hi0
  exact ⟨(hBasis'.lam_zero h0).trans (hBasis.lam_zero h0).symm,
    (hBasis'.phi_zero h0).trans (hBasis.phi_zero h0).symm⟩

/-- In particular, the empty subgraph `(⊥, 0)` is `1`-isospectral to `(G, w)`. -/
theorem IsLaplacianEigenbasis.bot_isKIsospectralSubgraph_one
    (hBasis : IsLaplacianEigenbasis G w lam phi) : IsKIsospectralSubgraph G w lam phi 1 ⊥ 0 :=
  (isKIsospectralSubgraph_one_iff hBasis).mpr ⟨bot_le, isPosEdgeWeight_bot_zero⟩

/-- When `n ≤ k`, the only `$k$-isospectral` subgraph of `(G, w)` is `(G, w)` itself. -/
theorem IsKIsospectralSubgraph.eq_self_of_card_le (hk : n ≤ k) (hw : IsPosEdgeWeight G w)
    (hBasis : IsLaplacianEigenbasis G w lam phi)
    (hIso : IsKIsospectralSubgraph G w lam phi k H w') : H = G ∧ w' = w := by
  obtain ⟨_, hw', lam', phi', hBasis', hAgree⟩ := hIso
  have hlam : lam' = lam := funext fun i ↦ (hAgree i (lt_of_lt_of_le i.2 hk)).1
  have hphi : phi' = phi := funext fun i ↦ (hAgree i (lt_of_lt_of_le i.2 hk)).2
  exact eq_and_eq_of_weightedLapMatrix_eq hw' hw <| by
    rw [hBasis'.spectral_decomp, hBasis.isOrderedEigenbasis.spectral_decomp, hlam, hphi]

/-- No positively weighted graph admits a `$k$-sparsifier` for `n ≤ k`. -/
theorem not_isKSparsifier_of_card_le (hk : n ≤ k) (hw : IsPosEdgeWeight G w)
    (hBasis : IsLaplacianEigenbasis G w lam phi) : ¬IsKSparsifier G w lam phi k H w' :=
  fun hSp ↦ hSp.ne (hSp.isKIsospectralSubgraph.eq_self_of_card_le hk hw hBasis).1

/-- For `k ≥ 2`, every `$k$-isospectral` subgraph of a connected `(G, w)` is connected. -/
theorem IsKIsospectralSubgraph.connected (hG : G.Connected) (hw : IsPosEdgeWeight G w)
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hk : 2 ≤ k)
    (hIso : IsKIsospectralSubgraph G w lam phi k H w') : H.Connected := by
  by_cases h2 : 2 ≤ n
  · have hposG : 0 < lam ⟨1, by omega⟩ := (hw.connected_iff_lam_one_pos hBasis h2).mp hG
    obtain ⟨_, hw', lam', phi', hBasis', hAgree⟩ := hIso
    have hBasisH : IsLaplacianEigenbasis H w' lam' phi' := ⟨hBasis', fun h0 ↦
      let ⟨hl0, hp0⟩ := hAgree ⟨0, h0⟩ (by simp; omega)
      ⟨hl0.trans (hBasis.lam_zero h0), hp0.trans (hBasis.phi_zero h0)⟩⟩
    exact (hw'.connected_iff_lam_one_pos hBasisH h2).mpr
      ((hAgree ⟨1, by omega⟩ (by simp; omega)).1.symm ▸ hposG)
  · have hn := hBasis.card_eq; have : Nonempty V := hG.nonempty
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨Preconnected.of_subsingleton⟩

/-- `G.weightedLapMatrix w` and `H.weightedLapMatrix w'` agree on `lowEigenSpan phi k`. -/
theorem IsKIsospectralSubgraph.weightedLapMatrix_mulVec_eq_on_lowEigenSpan
    (hBasis : IsOrderedEigenbasis (G.weightedLapMatrix w) lam phi)
    (hIso : IsKIsospectralSubgraph G w lam phi k H w') {x : V → ℝ} (hx : x ∈ lowEigenSpan phi k) :
    G.weightedLapMatrix w *ᵥ x = H.weightedLapMatrix w' *ᵥ x := by
  obtain ⟨_, _, lam', phi', hBasis', hAgree⟩ := hIso
  refine Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz ↦ by
    rw [mulVec_add, mulVec_add, hy, hz]) (fun c y _ hy ↦ by rw [mulVec_smul, mulVec_smul, hy]) hx
  rintro _ ⟨i, hi, rfl⟩; obtain ⟨hli, hpi⟩ := hAgree i hi
  rw [hBasis.mulVec_phi i, ← hpi, hBasis'.mulVec_phi i, hli, hpi]

/-- Laplacian quadratic forms of `(G, w)` and `(H, w')` agree on `lowEigenSpan phi k`. -/
theorem IsKIsospectralSubgraph.weightedQuadForm_eq_on_lowEigenSpan
    (hBasis : IsOrderedEigenbasis (G.weightedLapMatrix w) lam phi)
    (hIso : IsKIsospectralSubgraph G w lam phi k H w') {x : V → ℝ} (hx : x ∈ lowEigenSpan phi k) :
    weightedQuadForm G w x = weightedQuadForm H w' x := by
  rw [weightedQuadForm_def, weightedQuadForm_def,
    hIso.weightedLapMatrix_mulVec_eq_on_lowEigenSpan hBasis hx]

/-- `IsLaplacianEigenbasis` form of `weightedQuadForm_eq_on_lowEigenSpan`. -/
theorem IsLaplacianEigenbasis.weightedQuadForm_eq_on_lowEigenSpan
    (hBasis : IsLaplacianEigenbasis G w lam phi)
    (hIso : IsKIsospectralSubgraph G w lam phi k H w') {x : V → ℝ} (hx : x ∈ lowEigenSpan phi k) :
    weightedQuadForm G w x = weightedQuadForm H w' x :=
  hIso.weightedQuadForm_eq_on_lowEigenSpan hBasis.isOrderedEigenbasis hx

end SparsifierAPI
end Sparsifiers

section TreeRigidity

/-- Any connected spanning subgraph `H ≤ G` of a tree `G` coincides with `G`. -/
theorem eq_of_le_of_connected_of_isTree {V : Type*} {G H : SimpleGraph V}
    (hTree : G.IsTree) (hHG : H ≤ G) (hH : H.Connected) : H = G := by
  refine le_antisymm hHG fun u v hadj ↦ ?_
  obtain ⟨p, hp⟩ := hH.preconnected.exists_isPath u v
  let f : H →g G := SimpleGraph.Hom.ofLE hHG
  have huniq : (⟨p.map f, hp.map Function.injective_id⟩ : G.Path u v) = Path.singleton hadj :=
    (hTree.isAcyclic.subsingleton_path u v).elim _ _
  have hwalk : p.map f = Walk.cons hadj Walk.nil := by
    simpa [Path.singleton] using congrArg Subtype.val huniq
  cases p with
  | nil => simp only [Walk.map_nil] at hwalk; nomatch hwalk
  | cons hadjH q => cases q with
    | nil => exact hadjH
    | cons _ _ => have hlen := congrArg Walk.length hwalk; simp at hlen

/-- Every `$k$-isospectral` subgraph (`2 ≤ k`) of a positively weighted tree `G` satisfies
`H = G`. -/
theorem eq_of_isKIsospectralSubgraph_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {w w' : V → V → ℝ} {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ}
    (hTree : G.IsTree) (hw : IsPosEdgeWeight G w) (hBasis : IsLaplacianEigenbasis G w lam phi)
    (hk : 2 ≤ k) (hIso : IsKIsospectralSubgraph G w lam phi k H w') : H = G :=
  eq_of_le_of_connected_of_isTree hTree hIso.le (hIso.connected hTree.connected hw hBasis hk)

/-- A positively weighted tree admits no `$k$-sparsifiers` for any `2 ≤ k`. -/
theorem not_isKSparsifier_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {w w' : V → V → ℝ} {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ}
    (hTree : G.IsTree) (hw : IsPosEdgeWeight G w) (hBasis : IsLaplacianEigenbasis G w lam phi)
    (hk : 2 ≤ k) : ¬IsKSparsifier G w lam phi k H w' :=
  fun hSp ↦ hSp.ne
    (eq_of_isKIsospectralSubgraph_of_isTree hTree hw hBasis hk hSp.isKIsospectralSubgraph)

end TreeRigidity
end Papers.arxiv_2306_06204
