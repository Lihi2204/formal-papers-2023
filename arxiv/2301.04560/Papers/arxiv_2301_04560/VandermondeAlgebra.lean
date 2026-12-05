module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joar Axås, George Haller, "Model reduction
   for nonlinearizable dynamics via delay-embedded spectral submanifolds", arXiv:2301.04560
   (v1), https://arxiv.org/abs/2301.04560. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04560.Defs

import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Delay Vandermonde, Khatri–Rao, and Complexification Algebra (`arXiv:2301.04560v1`)

This module proves the core linear-algebraic and matrix-theoretic results for delay-embedded
spectral submanifolds from Axås and Haller, *Model reduction for nonlinearizable dynamics via
delay-embedded spectral submanifolds* (`arXiv:2301.04560v1`):

1. **Complexification bridges**: injectivity equivalence for `complexifyLin`, real-intersection
   characterization of `complexifySubmodule`, and conjugate-closure reconstruction of real
   subspaces from complex spectral subspaces.
2. **Delay Vandermonde full column rank and pseudoinverse identities**: injectivity of
   `(delayVandermonde p lam τ).mulVec` and full rank `d` under `d ≤ p` and distinct delay
   multipliers `exp (λ_k τ)`, left inverse `V† V = 1`, column eigenvectors of `V Λ V†`,
   invariance under nonzero diagonal rescaling, and real-valuedness of `V V†` and `V Λ V†` when
   the spectrum is closed under complex conjugation.
3. **Multidimensional Khatri–Rao rank and range invariance**: column-space injectivity from
   either the Vandermonde factor (`d ≤ p` and non-orthogonal mode shapes) or full-column-rank
   mode shapes `E` (`0 < p`), together with column-space invariance under nonzero modal rescaling.
4. **Delay orthogonality cost equivalence**: vanishing of `delayOrthogonalityCost` if and only
   if the column-normalized delay Vandermonde matrix is isometric (`V_normᴴ V_norm = 1`).

## Main declarations

* `Papers.arxiv_2301_04560.complexifyLin_injective_iff`,
  `Papers.arxiv_2301_04560.complexifySubmodule_inter_real`,
  `Papers.arxiv_2301_04560.complexifySubmodule_conj_closed`: complexification linear-algebra
  bridges.
* `Papers.arxiv_2301_04560.delayVandermonde_mulVec_injective`,
  `Papers.arxiv_2301_04560.delayVandermonde_rank`,
  `Papers.arxiv_2301_04560.delayVandermonde_pinv_mul_self`,
  `Papers.arxiv_2301_04560.delayVandermonde_diag_pinv_mulVec_col`,
  `Papers.arxiv_2301_04560.delayVandermonde_diag_pinv_im_eq_zero`: rank, spectral
  pseudoinverse, and conjugate-closed realness properties of `delayVandermonde`.
* `Papers.arxiv_2301_04560.khatriRao_mulVec_injective_of_vandermonde`,
  `Papers.arxiv_2301_04560.khatriRao_mulVec_injective_of_modeShapes`,
  `Papers.arxiv_2301_04560.khatriRao_range_mul_diagonal`: rank and range invariance for the
  Khatri–Rao product `khatriRao E V`.
* `Papers.arxiv_2301_04560.delayOrthogonalityCost_eq_zero_iff`: isometric characterization of
  zero delay orthogonality cost.

## Source correspondence

* `delaypaper.tex`:
  - Section 3.1, Theorem 1, Theorem 2, Theorem 3, and Appendix A.
  - Section 3.2, `\label{eq:multidimeig}` and `\label{eq:delaycost}`.
-/

public section

namespace Papers.arxiv_2301_04560

open Matrix
open scoped ComplexOrder Matrix.Norms.Frobenius

/-! ### 1. Complexification Linear Algebra Bridges -/

section Complexification

/-- Complexification preserves and reflects injectivity of `ℝ`-linear maps. -/
theorem complexifyLin_injective_iff {m p : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ)) :
    Function.Injective (complexifyLin L) ↔ Function.Injective L := by
  refine ⟨fun h x y hxy ↦ ?_, fun h z w hzw ↦ ?_⟩
  · apply realToComplex_injective m
    apply h
    rw [complexifyLin_realToComplex, complexifyLin_realToComplex, hxy]
  · have hre_eq : (fun i ↦ (z i).re) = (fun i ↦ (w i).re) := by
      apply h
      ext j
      have hj := congrArg Complex.re (congrFun hzw j)
      simpa [complexifyLin_apply] using hj
    have him_eq : (fun i ↦ (z i).im) = (fun i ↦ (w i).im) := by
      apply h
      ext j
      have hj := congrArg Complex.im (congrFun hzw j)
      simpa [complexifyLin_apply] using hj
    exact funext fun i ↦ Complex.ext (congrFun hre_eq i) (congrFun him_eq i)

/-- A vector in `Fin m → ℂ` belongs to `complexifySubmodule W` if and only if both its real
and imaginary parts belong to `W`. -/
theorem mem_complexifySubmodule_iff {m : ℕ} (W : Submodule ℝ (Fin m → ℝ)) (z : Fin m → ℂ) :
    z ∈ complexifySubmodule W ↔ (fun i ↦ (z i).re) ∈ W ∧ (fun i ↦ (z i).im) ∈ W := by
  refine ⟨fun hz ↦ ?_, fun ⟨hre, him⟩ ↦ ?_⟩
  · rw [complexifySubmodule_def] at hz
    refine Submodule.span_induction (p := fun v _ ↦
      (fun i ↦ (v i).re) ∈ W ∧ (fun i ↦ (v i).im) ∈ W) ?_ ?_ ?_ ?_ hz
    · rintro y ⟨x, hx, rfl⟩
      have hre : (fun i ↦ (realToComplex m x i).re) = x := by ext i; simp
      have him : (fun i ↦ (realToComplex m x i).im) = 0 := by ext i; simp
      rw [hre, him]
      exact ⟨hx, W.zero_mem⟩
    · exact ⟨W.zero_mem, W.zero_mem⟩
    · rintro u v _ _ ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
      have hre : (fun i ↦ ((u + v) i).re) = (fun i ↦ (u i).re) + (fun i ↦ (v i).re) := by
        ext i; simp
      have him : (fun i ↦ ((u + v) i).im) = (fun i ↦ (u i).im) + (fun i ↦ (v i).im) := by
        ext i; simp
      rw [hre, him]
      exact ⟨W.add_mem hu1 hv1, W.add_mem hu2 hv2⟩
    · rintro c u _ ⟨hu1, hu2⟩
      have hre : (fun i ↦ ((c • u) i).re) =
          c.re • (fun i ↦ (u i).re) - c.im • (fun i ↦ (u i).im) := by
        ext i; simp [Complex.mul_re, sub_eq_add_neg]
      have him : (fun i ↦ ((c • u) i).im) =
          c.re • (fun i ↦ (u i).im) + c.im • (fun i ↦ (u i).re) := by
        ext i; simp [Complex.mul_im]
      rw [hre, him]
      exact ⟨W.sub_mem (W.smul_mem c.re hu1) (W.smul_mem c.im hu2),
        W.add_mem (W.smul_mem c.re hu2) (W.smul_mem c.im hu1)⟩
  · have hz_eq : z = realToComplex m (fun i ↦ (z i).re) +
        Complex.I • realToComplex m (fun i ↦ (z i).im) := by
      ext i
      apply Complex.ext <;> simp
    rw [hz_eq]
    exact Submodule.add_mem _ (realToComplex_mem_complexifySubmodule hre)
      (Submodule.smul_mem _ Complex.I (realToComplex_mem_complexifySubmodule him))

/-- The real vectors embedded into `complexifySubmodule W` are precisely the elements of `W`. -/
@[simp]
theorem complexifySubmodule_inter_real {m : ℕ} (W : Submodule ℝ (Fin m → ℝ)) (x : Fin m → ℝ) :
    realToComplex m x ∈ complexifySubmodule W ↔ x ∈ W := by
  rw [mem_complexifySubmodule_iff]
  have hre : (fun i ↦ (realToComplex m x i).re) = x := by ext i; simp
  have him : (fun i ↦ (realToComplex m x i).im) = 0 := by ext i; simp
  rw [hre, him]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, W.zero_mem⟩⟩

/-- Every complexified real subspace is closed under componentwise complex conjugation. -/
theorem complexifySubmodule_conj_closed {m : ℕ} (W : Submodule ℝ (Fin m → ℝ)) {z : Fin m → ℂ}
    (hz : z ∈ complexifySubmodule W) :
    star z ∈ complexifySubmodule W := by
  rw [mem_complexifySubmodule_iff] at hz ⊢
  have hre : (fun i ↦ ((star z) i).re) = fun i ↦ (z i).re := by ext i; simp
  have him : (fun i ↦ ((star z) i).im) = -(fun i ↦ (z i).im) := by ext i; simp
  rw [hre, him]
  exact ⟨hz.1, W.neg_mem hz.2⟩

/-- A complex subspace closed under componentwise complex conjugation equals the complexification
of its real intersection. -/
theorem complexifySubmodule_comap_of_conj_closed {m : ℕ} (S : Submodule ℂ (Fin m → ℂ))
    (hconj : ∀ z ∈ S, star z ∈ S) :
    complexifySubmodule ((S.restrictScalars ℝ).comap (realToComplex m)) = S := by
  refine le_antisymm ?_ ?_
  · rw [complexifySubmodule_def, Submodule.span_le]
    rintro y ⟨x, hx, rfl⟩
    exact hx
  · intro z hz
    rw [mem_complexifySubmodule_iff]
    have hstar : star z ∈ S := hconj z hz
    have hre_eq : realToComplex m (fun i ↦ (z i).re) = ((2 : ℂ)⁻¹) • (z + star z) := by
      ext i
      apply Complex.ext
      · simp; ring
      · simp
    have him_eq : realToComplex m (fun i ↦ (z i).im) =
        (-(Complex.I / (2 : ℂ))) • (z - star z) := by
      ext i
      apply Complex.ext
      · simp; ring
      · simp
    refine ⟨?_, ?_⟩
    · change realToComplex m (fun i ↦ (z i).re) ∈ S
      rw [hre_eq]
      exact S.smul_mem _ (S.add_mem hz hstar)
    · change realToComplex m (fun i ↦ (z i).im) ∈ S
      rw [him_eq]
      exact S.smul_mem _ (S.sub_mem hz hstar)

/-- Every conjugate-closed complex subspace `S ≤ (Fin m → ℂ)` is the complexification of a real
subspace `W` whose embedded elements characterize `realToComplex m x ∈ S`. -/
theorem exists_real_submodule_of_conj_closed {m : ℕ} (S : Submodule ℂ (Fin m → ℂ))
    (hconj : ∀ z ∈ S, star z ∈ S) :
    ∃ W : Submodule ℝ (Fin m → ℝ),
      S = complexifySubmodule W ∧ ∀ x : Fin m → ℝ, x ∈ W ↔ realToComplex m x ∈ S := by
  refine ⟨(S.restrictScalars ℝ).comap (realToComplex m),
    (complexifySubmodule_comap_of_conj_closed S hconj).symm, fun x ↦ Iff.rfl⟩

/-- When `S = complexifySubmodule W`, membership of `realToComplex m x` in `S` is equivalent to
`x ∈ W`. -/
theorem realToComplex_mem_iff_of_complexifySubmodule {m : ℕ} {S : Submodule ℂ (Fin m → ℂ)}
    {W : Submodule ℝ (Fin m → ℝ)} (hS : S = complexifySubmodule W) (x : Fin m → ℝ) :
    x ∈ W ↔ realToComplex m x ∈ S := by
  rw [hS, complexifySubmodule_inter_real]

end Complexification

/-! ### 2. Delay Vandermonde Rank, Pseudoinverse, and Conjugate-Closed Realness -/

section DelayVandermonde

/-- If `d ≤ p` and the delay multipliers `exp (λ_k τ)` are pairwise distinct, then the delay
Vandermonde matrix `delayVandermonde p lam τ` has injective `mulVec` map. -/
theorem delayVandermonde_mulVec_injective {p d : ℕ} (hd : d ≤ p) (lam : Fin d → ℂ) (τ : ℝ)
    (hinj : Function.Injective (fun k ↦ Complex.exp (lam k * (τ : ℂ)))) :
    Function.Injective (delayVandermonde p lam τ).mulVec := by
  intro z₁ z₂ hz
  have hsub : (delayVandermonde p lam τ) *ᵥ (z₁ - z₂) = 0 := by
    rw [Matrix.mulVec_sub, hz, sub_self]
  have hz_zero : z₁ - z₂ = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj fun i ↦ ?_
    have hi := congrFun hsub (Fin.castLE hd i)
    simpa [Matrix.mulVec, dotProduct, delayVandermonde_apply, mul_comm] using hi
  exact sub_eq_zero.mp hz_zero

/-- Under `d ≤ p` and distinct delay multipliers `exp (λ_k τ)`, the `p × d` delay Vandermonde
matrix has full column rank `d`. -/
theorem delayVandermonde_rank {p d : ℕ} (hd : d ≤ p) (lam : Fin d → ℂ) (τ : ℝ)
    (hinj : Function.Injective (fun k ↦ Complex.exp (lam k * (τ : ℂ)))) :
    (delayVandermonde p lam τ).rank = d := by
  simpa only [Fintype.card_fin] using
    (Matrix.rank_eq_card_iff_mulVec_injective (delayVandermonde p lam τ)).mpr
      (delayVandermonde_mulVec_injective hd lam τ hinj)

/-- Under `d ≤ p` and distinct delay multipliers `exp (λ_k τ)`, the Moore–Penrose pseudoinverse
of `V = delayVandermonde p lam τ` is a left inverse: `V† V = I`. -/
theorem delayVandermonde_pinv_mul_self {p d : ℕ} (hd : d ≤ p) (lam : Fin d → ℂ) (τ : ℝ)
    (hinj : Function.Injective (fun k ↦ Complex.exp (lam k * (τ : ℂ)))) :
    (delayVandermonde p lam τ).pinv * delayVandermonde p lam τ = 1 := by
  let V := delayVandermonde p lam τ
  have hV : Function.Injective V.mulVec := delayVandermonde_mulVec_injective hd lam τ hinj
  have hunit : IsUnit (Vᴴ * V) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective V).mpr hV
  have hdet : IsUnit (Vᴴ * V).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.pinv_eq_of_mulVec_injective hV, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

/-- Every column of `V = delayVandermonde p lam τ` is fixed by the orthogonal projector
`V V†`. -/
theorem delayVandermonde_mul_pinv_mulVec_col (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (τ : ℝ)
    (k : Fin d) :
    (delayVandermonde p lam τ * (delayVandermonde p lam τ).pinv) *ᵥ
        (delayVandermonde p lam τ).col k =
      (delayVandermonde p lam τ).col k := by
  have hcol : delayVandermonde p lam τ *ᵥ Pi.single k (1 : ℂ) =
      (delayVandermonde p lam τ).col k := by
    ext j
    simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
  rw [← hcol, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]

/-- Under `d ≤ p` and distinct delay multipliers `exp (λ_k τ)`, the `k`-th column of `V` is an
eigenvector of `V Λ V†` with eigenvalue `λ_k`. -/
theorem delayVandermonde_diag_pinv_mulVec_col {p d : ℕ} (hd : d ≤ p) (lam : Fin d → ℂ) (τ : ℝ)
    (hinj : Function.Injective (fun k ↦ Complex.exp (lam k * (τ : ℂ)))) (k : Fin d) :
    (delayVandermonde p lam τ * Matrix.diagonal lam * (delayVandermonde p lam τ).pinv) *ᵥ
        (delayVandermonde p lam τ).col k =
      lam k • (delayVandermonde p lam τ).col k := by
  let V := delayVandermonde p lam τ
  change (V * Matrix.diagonal lam * V.pinv) *ᵥ V.col k = lam k • V.col k
  have hcol : V *ᵥ Pi.single k (1 : ℂ) = V.col k := by
    ext j
    simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
  have hpinv : V.pinv *ᵥ V.col k = Pi.single k (1 : ℂ) := by
    rw [← hcol, Matrix.mulVec_mulVec, delayVandermonde_pinv_mul_self hd lam τ hinj,
      Matrix.one_mulVec]
  have hdiag : Matrix.diagonal lam *ᵥ Pi.single k (1 : ℂ) = lam k • Pi.single k (1 : ℂ) := by
    ext i
    by_cases hi : i = k <;> simp [Matrix.mulVec_diagonal, hi]
  rw [← Matrix.mulVec_mulVec _ (V * Matrix.diagonal lam) V.pinv, hpinv,
    ← Matrix.mulVec_mulVec _ V (Matrix.diagonal lam), hdiag, Matrix.mulVec_smul, hcol]

/-- Rescaling the columns of `V` by any diagonal matrix `diagonal D` intertwines `V Λ V†` with
`diagonal lam`, independently of `D`. -/
theorem delayVandermonde_diag_pinv_mulVec_mul_diagonal {p d : ℕ} (hd : d ≤ p) (lam : Fin d → ℂ)
    (τ : ℝ) (hinj : Function.Injective (fun k ↦ Complex.exp (lam k * (τ : ℂ))))
    (D z : Fin d → ℂ) :
    (delayVandermonde p lam τ * Matrix.diagonal lam * (delayVandermonde p lam τ).pinv) *ᵥ
        ((delayVandermonde p lam τ * Matrix.diagonal D) *ᵥ z) =
      (delayVandermonde p lam τ * Matrix.diagonal D) *ᵥ (Matrix.diagonal lam *ᵥ z) := by
  let V := delayVandermonde p lam τ
  have hleft : V.pinv * V = 1 := delayVandermonde_pinv_mul_self hd lam τ hinj
  have hcomm : Matrix.diagonal lam * Matrix.diagonal D =
      Matrix.diagonal D * Matrix.diagonal lam := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext k
    exact mul_comm (lam k) (D k)
  calc
    (V * Matrix.diagonal lam * V.pinv) *ᵥ ((V * Matrix.diagonal D) *ᵥ z)
        = (V * Matrix.diagonal lam * (V.pinv * V) * Matrix.diagonal D) *ᵥ z := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (V * (Matrix.diagonal lam * Matrix.diagonal D)) *ᵥ z := by
            rw [hleft, Matrix.mul_one, Matrix.mul_assoc]
    _ = (V * (Matrix.diagonal D * Matrix.diagonal lam)) *ᵥ z := by rw [hcomm]
    _ = (V * Matrix.diagonal D) *ᵥ (Matrix.diagonal lam *ᵥ z) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Similarity cancellation of invertible diagonal mode sensitivities in `(V D) Λ (D⁻¹ V†)`. -/
theorem delayVandermonde_mul_diagonal_conj_eq (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (τ : ℝ)
    (D : Fin d → ℂ) (hD : ∀ k, D k ≠ 0) :
    (delayVandermonde p lam τ * Matrix.diagonal D) * Matrix.diagonal lam *
        (Matrix.diagonal (fun k ↦ (D k)⁻¹) * (delayVandermonde p lam τ).pinv) =
      delayVandermonde p lam τ * Matrix.diagonal lam * (delayVandermonde p lam τ).pinv := by
  have hmid : Matrix.diagonal D * Matrix.diagonal lam * Matrix.diagonal (fun k ↦ (D k)⁻¹) =
      Matrix.diagonal lam := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext k
    rw [mul_assoc, mul_comm (lam k), ← mul_assoc, mul_inv_cancel₀ (hD k), one_mul]
  calc
    (delayVandermonde p lam τ * Matrix.diagonal D) * Matrix.diagonal lam *
        (Matrix.diagonal (fun k ↦ (D k)⁻¹) * (delayVandermonde p lam τ).pinv)
        = delayVandermonde p lam τ *
            (Matrix.diagonal D * Matrix.diagonal lam * Matrix.diagonal (fun k ↦ (D k)⁻¹)) *
            (delayVandermonde p lam τ).pinv := by
            simp only [Matrix.mul_assoc]
    _ = delayVandermonde p lam τ * Matrix.diagonal lam * (delayVandermonde p lam τ).pinv := by
          rw [hmid]

private theorem range_mul_diagonal_eq {m n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) {c : n → K} (hc : ∀ k, c k ≠ 0) :
    LinearMap.range (A * Matrix.diagonal c).mulVecLin = LinearMap.range A.mulVecLin := by
  ext y
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨Matrix.diagonal c *ᵥ z, by rwa [Matrix.mulVec_mulVec]⟩,
    fun ⟨z, hz⟩ ↦ ⟨Matrix.diagonal (fun k ↦ (c k)⁻¹) *ᵥ z, ?_⟩⟩
  rw [← Matrix.mulVec_mulVec _ A (Matrix.diagonal c),
    Matrix.mulVec_mulVec z (Matrix.diagonal c), Matrix.diagonal_mul_diagonal]
  have hdiag : Matrix.diagonal (fun k ↦ c k * (c k)⁻¹) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hc]
  rw [hdiag, Matrix.one_mulVec, hz]

/-- Right-multiplying `delayVandermonde p lam τ` by an invertible diagonal matrix preserves its
column space. -/
theorem delayVandermonde_mul_diagonal_range (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (τ : ℝ)
    {c : Fin d → ℂ} (hc : ∀ k, c k ≠ 0) :
    LinearMap.range (delayVandermonde p lam τ * Matrix.diagonal c).mulVecLin =
      LinearMap.range (delayVandermonde p lam τ).mulVecLin :=
  range_mul_diagonal_eq (delayVandermonde p lam τ) hc

private theorem map_star_mul {l m n : Type*} [Fintype m]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply]

private theorem isHermitian_map_star {m : Type*} {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    (A.map star).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  have hji := hA.apply j i
  simpa [Matrix.map_apply, star_star] using hji.symm

private theorem pinv_map_star {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    (M.map star).pinv = M.pinv.map star := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hmp := Matrix.isMoorePenroseInverse_pinv M
  rw [Matrix.isMoorePenroseInverse_iff] at hmp ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_star_mul, ← map_star_mul, hmp.1]
  · rw [← map_star_mul, ← map_star_mul, hmp.2.1]
  · rw [← map_star_mul]
    exact isHermitian_map_star hmp.2.2.1
  · rw [← map_star_mul]
    exact isHermitian_map_star hmp.2.2.2

private theorem pinv_mul_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (V : Matrix m n ℂ) {U : Matrix n n ℂ} (hU1 : U * Uᴴ = 1) :
    (V * U).pinv = Uᴴ * V.pinv := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hmp := Matrix.isMoorePenroseInverse_pinv V
  rw [Matrix.isMoorePenroseInverse_iff] at hmp ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (V * U) * (Uᴴ * V.pinv) * (V * U) = V * (U * Uᴴ) * V.pinv * V * U := by
        simp only [Matrix.mul_assoc]
      _ = (V * V.pinv * V) * U := by rw [hU1, Matrix.mul_one, Matrix.mul_assoc]
      _ = V * U := by rw [hmp.1]
  · calc
      (Uᴴ * V.pinv) * (V * U) * (Uᴴ * V.pinv) = Uᴴ * V.pinv * V * (U * Uᴴ) * V.pinv := by
        simp only [Matrix.mul_assoc]
      _ = Uᴴ * (V.pinv * V * V.pinv) := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * V.pinv := by rw [hmp.2.1]
  · have heq : (V * U) * (Uᴴ * V.pinv) = V * V.pinv := by
      calc
        (V * U) * (Uᴴ * V.pinv) = V * (U * Uᴴ) * V.pinv := by simp only [Matrix.mul_assoc]
        _ = V * V.pinv := by rw [hU1, Matrix.mul_one]
    rw [heq]
    exact hmp.2.2.1
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    have heq : ((Uᴴ * V.pinv) * (V * U))ᴴ = (Uᴴ * V.pinv) * (V * U) := by
      calc
        ((Uᴴ * V.pinv) * (V * U))ᴴ = Uᴴ * (V.pinv * V)ᴴ * U := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Uᴴ * (V.pinv * V) * U := by rw [hmp.2.2.2.eq]
        _ = (Uᴴ * V.pinv) * (V * U) := by simp only [Matrix.mul_assoc]
    exact congrArg (fun M : Matrix n n ℂ ↦ M i j) heq

private noncomputable def permMat {d : ℕ} (σ : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0

private theorem permMat_mul_conjTranspose {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    permMat σ * (permMat σ)ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · by_cases hij : i = j <;> simp [hij, eq_comm]
  · intro k _ hk
    have hne : i ≠ σ k := fun h ↦ hk (σ.eq_symm_apply.mpr h.symm)
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Entrywise complex conjugation of `delayVandermonde p lam τ` permutes columns according to
a conjugation permutation of `lam`. -/
theorem delayVandermonde_star_entry (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (τ : ℝ)
    (σ : Equiv.Perm (Fin d)) (hσ : ∀ k, lam (σ k) = star (lam k)) (j : Fin p) (k : Fin d) :
    star (delayVandermonde p lam τ j k) = delayVandermonde p lam τ j (σ k) := by
  rw [delayVandermonde_apply, delayVandermonde_apply, star_pow]
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  change star (lam k * (τ : ℂ)) = lam (σ k) * (τ : ℂ)
  rw [star_mul', hσ k, Complex.star_def, Complex.conj_ofReal, mul_comm]

private theorem delayVandermonde_map_star (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (τ : ℝ)
    (σ : Equiv.Perm (Fin d)) (hσ : ∀ k, lam (σ k) = star (lam k)) :
    (delayVandermonde p lam τ).map star = delayVandermonde p lam τ * permMat σ := by
  ext i k
  rw [Matrix.map_apply, delayVandermonde_star_entry p lam τ σ hσ i k]
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ k)]
  · simp
  · intro l _ hl
    simp [hl]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- When `lam` is closed under complex conjugation, the column space of `delayVandermonde p lam τ`
is closed under componentwise conjugation. -/
theorem delayVandermonde_range_conj_closed (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (τ : ℝ)
    (hconj : ∃ σ : Equiv.Perm (Fin d), ∀ k, lam (σ k) = star (lam k)) :
    ∀ y ∈ LinearMap.range (delayVandermonde p lam τ).mulVecLin,
      star y ∈ LinearMap.range (delayVandermonde p lam τ).mulVecLin := by
  obtain ⟨σ, hσ⟩ := hconj
  rintro y ⟨z, rfl⟩
  refine ⟨permMat σ *ᵥ star z, ?_⟩
  have hstar_mul : star (delayVandermonde p lam τ *ᵥ z) =
      ((delayVandermonde p lam τ).map star) *ᵥ star z := by
    ext i
    simp [Matrix.mulVec, dotProduct, star_sum, star_mul']
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hstar_mul,
    delayVandermonde_map_star p lam τ σ hσ, Matrix.mulVec_mulVec]

/-- When `lam` is closed under complex conjugation, `V V†` is invariant under entrywise
complex conjugation and hence purely real. -/
theorem delayVandermonde_mul_pinv_star_eq (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (τ : ℝ)
    (hconj : ∃ σ : Equiv.Perm (Fin d), ∀ k, lam (σ k) = star (lam k)) (i j : Fin p) :
    star ((delayVandermonde p lam τ * (delayVandermonde p lam τ).pinv) i j) =
      (delayVandermonde p lam τ * (delayVandermonde p lam τ).pinv) i j := by
  obtain ⟨σ, hσ⟩ := hconj
  let V := delayVandermonde p lam τ
  have hV : V.map star = V * permMat σ := delayVandermonde_map_star p lam τ σ hσ
  have hPinv : V.pinv.map star = (permMat σ)ᴴ * V.pinv := by
    rw [← pinv_map_star, hV, pinv_mul_unitary V (permMat_mul_conjTranspose σ)]
  have hprod : (V * V.pinv).map star = V * V.pinv := by
    rw [map_star_mul, hV, hPinv, Matrix.mul_assoc, ← Matrix.mul_assoc (permMat σ),
      permMat_mul_conjTranspose σ, Matrix.one_mul]
  exact congrArg (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M i j) hprod

/-- When `lam` is closed under complex conjugation, every entry of `V V†` has zero imaginary
part. -/
theorem delayVandermonde_mul_pinv_im_eq_zero (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (τ : ℝ)
    (hconj : ∃ σ : Equiv.Perm (Fin d), ∀ k, lam (σ k) = star (lam k)) (i j : Fin p) :
    ((delayVandermonde p lam τ * (delayVandermonde p lam τ).pinv) i j).im = 0 := by
  have h := congrArg Complex.im (delayVandermonde_mul_pinv_star_eq p lam τ hconj i j)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

/-- When `lam` is closed under complex conjugation, the linearized delay operator `V Λ V†` is
invariant under entrywise complex conjugation. -/
theorem delayVandermonde_diag_pinv_star_eq (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (τ : ℝ)
    (hconj : ∃ σ : Equiv.Perm (Fin d), ∀ k, lam (σ k) = star (lam k)) (i j : Fin p) :
    star ((delayVandermonde p lam τ * Matrix.diagonal lam *
        (delayVandermonde p lam τ).pinv) i j) =
      (delayVandermonde p lam τ * Matrix.diagonal lam *
        (delayVandermonde p lam τ).pinv) i j := by
  obtain ⟨σ, hσ⟩ := hconj
  let V := delayVandermonde p lam τ
  have hV : V.map star = V * permMat σ := delayVandermonde_map_star p lam τ σ hσ
  have hPinv : V.pinv.map star = (permMat σ)ᴴ * V.pinv := by
    rw [← pinv_map_star, hV, pinv_mul_unitary V (permMat_mul_conjTranspose σ)]
  have hD : (Matrix.diagonal lam).map star = (permMat σ)ᴴ * Matrix.diagonal lam * permMat σ := by
    ext a b
    rw [Matrix.mul_assoc]
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, permMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ a)]
    · by_cases hab : a = b
      · subst hab; simp [hσ a]
      · have hsab : σ a ≠ σ b := fun h ↦ hab (σ.injective h)
        simp [hab, hsab]
    · intro k _ hk
      simp [hk]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hprod : (V * Matrix.diagonal lam * V.pinv).map star = V * Matrix.diagonal lam * V.pinv := by
    rw [map_star_mul, map_star_mul, hV, hD, hPinv]
    calc
      V * permMat σ * ((permMat σ)ᴴ * Matrix.diagonal lam * permMat σ) *
          ((permMat σ)ᴴ * V.pinv)
          = V * (permMat σ * (permMat σ)ᴴ) * Matrix.diagonal lam *
              (permMat σ * (permMat σ)ᴴ) * V.pinv := by
              simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal lam * V.pinv := by
            rw [permMat_mul_conjTranspose σ, Matrix.mul_one, Matrix.mul_one]
  exact congrArg (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M i j) hprod

/-- When `lam` is closed under complex conjugation, every entry of `V Λ V†` has zero imaginary
part (it is a real matrix). -/
theorem delayVandermonde_diag_pinv_im_eq_zero (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (τ : ℝ)
    (hconj : ∃ σ : Equiv.Perm (Fin d), ∀ k, lam (σ k) = star (lam k)) (i j : Fin p) :
    ((delayVandermonde p lam τ * Matrix.diagonal lam *
        (delayVandermonde p lam τ).pinv) i j).im = 0 := by
  have h := congrArg Complex.im (delayVandermonde_diag_pinv_star_eq p lam τ hconj i j)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

end DelayVandermonde

/-! ### 3. Multidimensional Khatri–Rao Rank and Range Equivalence -/

section KhatriRao

/-- If `d ≤ p`, the delay multipliers `exp (λ_k τ)` are distinct, and every mode `k` has a
nonzero sensitivity entry `E l k ≠ 0`, then `(E ⊙ V).mulVec` is injective. -/
theorem khatriRao_mulVec_injective_of_vandermonde {q p d : ℕ} (hd : d ≤ p)
    (E : Matrix (Fin q) (Fin d) ℂ) (lam : Fin d → ℂ) (τ : ℝ)
    (hinj : Function.Injective (fun k ↦ Complex.exp (lam k * (τ : ℂ))))
    (hE : ∀ k : Fin d, ∃ l : Fin q, E l k ≠ 0) :
    Function.Injective (khatriRao E (delayVandermonde p lam τ)).mulVec := by
  intro z₁ z₂ hz
  have hsub : khatriRao E (delayVandermonde p lam τ) *ᵥ (z₁ - z₂) = 0 := by
    rw [Matrix.mulVec_sub, hz, sub_self]
  have hV_inj : Function.Injective (delayVandermonde p lam τ).mulVec :=
    delayVandermonde_mulVec_injective hd lam τ hinj
  have hprod : ∀ l : Fin q, ∀ k : Fin d, E l k * (z₁ k - z₂ k) = 0 := by
    intro l
    have hV_zero : delayVandermonde p lam τ *ᵥ (fun k ↦ E l k * (z₁ k - z₂ k)) =
        delayVandermonde p lam τ *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      ext j
      have hj := congrFun hsub (l, j)
      simpa [Matrix.mulVec, dotProduct, khatriRao_apply, mul_left_comm, mul_assoc] using hj
    exact congrFun (hV_inj hV_zero)
  ext k
  obtain ⟨l, hl⟩ := hE k
  have hk := mul_eq_zero.mp (hprod l k)
  rcases hk with h0 | hdiff
  · exact False.elim (hl h0)
  · exact sub_eq_zero.mp hdiff

/-- If `0 < p` and the mode-shape matrix `E` has injective `mulVec`, then `(E ⊙ V).mulVec` is
injective regardless of whether `d ≤ p` or eigenvalues collide. -/
theorem khatriRao_mulVec_injective_of_modeShapes {q p d : ℕ} (hp : 0 < p)
    (E : Matrix (Fin q) (Fin d) ℂ) (lam : Fin d → ℂ) (τ : ℝ)
    (hE : Function.Injective E.mulVec) :
    Function.Injective (khatriRao E (delayVandermonde p lam τ)).mulVec := by
  intro z₁ z₂ hz
  apply hE
  ext l
  have hlj := congrFun hz (l, ⟨0, hp⟩)
  simpa [Matrix.mulVec, dotProduct, khatriRao_apply, delayVandermonde_apply] using hlj

/-- Right-multiplying the left factor of `khatriRao` by a diagonal matrix factors out on the
right. -/
theorem khatriRao_mul_diagonal {q p d R : Type*} [Fintype d] [DecidableEq d] [CommSemiring R]
    (E : Matrix q d R) (V : Matrix p d R) (c : d → R) :
    khatriRao (E * Matrix.diagonal c) V = khatriRao E V * Matrix.diagonal c := by
  ext ⟨l, j⟩ k
  simp [khatriRao_apply, Matrix.mul_diagonal, mul_right_comm]

/-- Mode-shape column rescaling by nonzero constants preserves the column space of `E ⊙ V`. -/
theorem khatriRao_range_mul_diagonal {q p d K : Type*} [Fintype d] [DecidableEq d] [Field K]
    (E : Matrix q d K) (V : Matrix p d K) {c : d → K} (hc : ∀ k, c k ≠ 0) :
    LinearMap.range (khatriRao (E * Matrix.diagonal c) V).mulVecLin =
      LinearMap.range (khatriRao E V).mulVecLin := by
  rw [khatriRao_mul_diagonal]
  exact range_mul_diagonal_eq (khatriRao E V) hc

end KhatriRao

/-! ### 4. Delay Orthogonality Cost Equivalence -/

section DelayOrthogonalityCost

/-- The delay orthogonality cost is nonnegative. -/
theorem delayOrthogonalityCost_nonneg (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (κ : ℕ) (Δt : ℝ) :
    0 ≤ delayOrthogonalityCost p lam κ Δt := by
  rw [delayOrthogonalityCost_def]
  exact norm_nonneg _

/-- The delay orthogonality cost vanishes if and only if the column-normalized delay Vandermonde
matrix `V_norm` satisfies `V_normᴴ * V_norm = 1`. -/
theorem delayOrthogonalityCost_eq_zero_iff (p : ℕ) {d : ℕ} (lam : Fin d → ℂ) (κ : ℕ) (Δt : ℝ) :
    delayOrthogonalityCost p lam κ Δt = 0 ↔
      (normalizeMatrixCols (delayVandermonde p lam ((κ : ℝ) * Δt)))ᴴ *
        normalizeMatrixCols (delayVandermonde p lam ((κ : ℝ) * Δt)) = 1 := by
  rw [delayOrthogonalityCost_def, norm_eq_zero, sub_eq_zero]

/-- Any column `k` of `V` having a nonzero entry normalizes to unit Euclidean `ℓ²`-norm. -/
theorem normalizeMatrixCols_conjTranspose_mul_self_diag {p d : ℕ} (V : Matrix (Fin p) (Fin d) ℂ)
    {k : Fin d} (hk : ∃ i : Fin p, V i k ≠ 0) :
    ((normalizeMatrixCols V)ᴴ * normalizeMatrixCols V) k k = 1 := by
  obtain ⟨i₀, hi₀⟩ := hk
  let s : ℝ := ∑ i : Fin p, ‖V i k‖ ^ 2
  have hs_pos : 0 < s := by
    refine Finset.sum_pos' (fun i _ ↦ sq_nonneg ‖V i k‖) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact sq_pos_of_pos (norm_pos_iff.mpr hi₀)
  have hnrm_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hnrm_ne : Real.sqrt s ≠ 0 := hnrm_pos.ne'
  have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, normalizeMatrixCols_apply]
  change ∑ i : Fin p,
      star (if Real.sqrt s = 0 then 0 else V i k / (Real.sqrt s : ℂ)) *
        (if Real.sqrt s = 0 then 0 else V i k / (Real.sqrt s : ℂ)) = 1
  simp only [hnrm_ne, ↓reduceIte]
  have hterm : ∀ i : Fin p,
      star (V i k / (Real.sqrt s : ℂ)) * (V i k / (Real.sqrt s : ℂ)) =
        ((‖V i k‖ ^ 2 : ℝ) : ℂ) / ((s : ℝ) : ℂ) := by
    intro i
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
    have hmul : (starRingEnd ℂ) (V i k) * V i k = ((‖V i k‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [div_mul_div_comm, hmul, ← Complex.ofReal_mul, hsq]
  simp_rw [hterm, ← Finset.sum_div, ← Complex.ofReal_sum]
  change (s : ℂ) / (s : ℂ) = 1
  exact div_self (Complex.ofReal_ne_zero.mpr hs_pos.ne')

/-- For `0 < p`, the delay orthogonality cost vanishes if and only if distinct normalized columns
of `delayVandermonde p lam (κ * Δt)` are pairwise Hermitian-orthogonal. -/
theorem delayOrthogonalityCost_eq_zero_iff_col_orthogonal {p d : ℕ} (hp : 0 < p)
    (lam : Fin d → ℂ) (κ : ℕ) (Δt : ℝ) :
    delayOrthogonalityCost p lam κ Δt = 0 ↔
      ∀ k l : Fin d, k ≠ l →
        ∑ i : Fin p,
          star (normalizeMatrixCols (delayVandermonde p lam ((κ : ℝ) * Δt)) i k) *
            normalizeMatrixCols (delayVandermonde p lam ((κ : ℝ) * Δt)) i l = 0 := by
  let V := delayVandermonde p lam ((κ : ℝ) * Δt)
  let Vn := normalizeMatrixCols V
  rw [delayOrthogonalityCost_eq_zero_iff]
  refine ⟨fun h k l hkl ↦ ?_, fun h ↦ ?_⟩
  · have hkl' := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M k l) h
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hkl] using hkl'
  · ext k l
    by_cases hkl : k = l
    · subst hkl
      have hdiag : ((Vnᴴ * Vn) k k) = 1 := by
        refine normalizeMatrixCols_conjTranspose_mul_self_diag V ⟨⟨0, hp⟩, ?_⟩
        simp [V, delayVandermonde_apply]
      simpa [Matrix.one_apply] using hdiag
    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hkl] using h k l hkl

end DelayOrthogonalityCost

end Papers.arxiv_2301_04560
