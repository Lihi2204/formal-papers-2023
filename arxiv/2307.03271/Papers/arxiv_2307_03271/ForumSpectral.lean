module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On the spectra of
   multidimensional normal discrete Hausdorff operators", arXiv:2307.03271,
   https://arxiv.org/abs/2307.03271. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03271.Symbol
public import PaperLib.Analysis.Fredholm.NormalWeyl

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Spectral Theory of Matrix-Symbol Multiplication (`[Forum]` Thm 1 `σ`, Cor 3)

This module formalizes the `[Forum]` spectral and norm characterizations (Mirotin,
*Forum Math.* 32, 2020) under standard Lean axioms:

1. Unitary conjugation invariance of the spectrum, operator norm, point spectrum, Weyl spectrum,
   and `π₀₀` (`isolatedFiniteEigenvalues`).
2. `[Forum, Theorem 1]` (`σ`) and `[Forum, Corollary 3]` (`‖·‖`) for
   `decomposableOp volume (matrixSymbol c a)` and `discreteHausdorffOp 2 c A`.
-/

public section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal Topology InnerProductSpace Matrix ComplexConjugate

namespace Papers.arxiv_2307_03271

section ConjugationInvariance

/-- Algebra equivalence on bounded operators induced by conjugation with a unitary operator
`W : H₁ ≃ₗᵢ[ℂ] H₂`. -/
noncomputable def unitaryConjAlgEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (W : H₁ ≃ₗᵢ[ℂ] H₂) :
    (H₁ →L[ℂ] H₁) ≃ₐ[ℂ] (H₂ →L[ℂ] H₂) where
  toFun T :=
    W.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      W.symm.toContinuousLinearEquiv.toContinuousLinearMap
  invFun S :=
    W.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L S ∘L
      W.toContinuousLinearEquiv.toContinuousLinearMap
  left_inv T := by
    ext x
    simp
  right_inv S := by
    ext y
    simp
  map_mul' T₁ T₂ := by
    ext y
    simp
  map_add' T₁ T₂ := by
    ext y
    simp
  commutes' r := by
    ext y
    change W ((algebraMap ℂ (H₁ →L[ℂ] H₁) r) (W.symm y)) =
      (algebraMap ℂ (H₂ →L[ℂ] H₂) r) y
    simp only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
    rw [map_smul, W.apply_symm_apply]

/-- Unitary conjugation preserves the spectrum. -/
theorem spectrum_eq_of_unitary_conj {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (W : H₁ ≃ₗᵢ[ℂ] H₂) {T : H₁ →L[ℂ] H₁} {M : H₂ →L[ℂ] H₂}
    (hconj : W.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      W.symm.toContinuousLinearEquiv.toContinuousLinearMap = M) :
    spectrum ℂ T = spectrum ℂ M := by
  have hM : unitaryConjAlgEquiv W T = M := hconj
  rw [← hM, AlgEquiv.spectrum_eq]

/-- Unitary conjugation preserves the operator norm. -/
theorem norm_eq_of_unitary_conj {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (W : H₁ ≃ₗᵢ[ℂ] H₂) {T : H₁ →L[ℂ] H₁} {M : H₂ →L[ℂ] H₂}
    (hconj : W.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      W.symm.toContinuousLinearEquiv.toContinuousLinearMap = M) :
    ‖T‖ = ‖M‖ := by
  have hM_le : ‖M‖ ≤ ‖T‖ := by
    rw [← hconj]
    refine opNorm_le_bound _ (norm_nonneg T) fun y ↦ ?_
    change ‖W (T (W.symm y))‖ ≤ ‖T‖ * ‖y‖
    rw [W.norm_map]
    exact (T.le_opNorm _).trans_eq (by rw [W.symm.norm_map])
  have hT_le : ‖T‖ ≤ ‖M‖ := by
    refine opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
    have hx : T x = W.symm (M (W x)) := by
      have hMx := DFunLike.congr_fun hconj (W x)
      change W (T (W.symm (W x))) = M (W x) at hMx
      rw [W.symm_apply_apply] at hMx
      exact (W.symm_apply_apply (T x)).symm.trans (congrArg W.symm hMx)
    rw [hx, W.symm.norm_map]
    exact (M.le_opNorm _).trans_eq (by rw [W.norm_map])
  exact le_antisymm hT_le hM_le

private lemma unitary_conj_sub_smul {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (W : H₁ ≃ₗᵢ[ℂ] H₂) {T : H₁ →L[ℂ] H₁} {M : H₂ →L[ℂ] H₂}
    (hconj : W.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      W.symm.toContinuousLinearEquiv.toContinuousLinearMap = M)
    (lam : ℂ) :
    W.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (T - lam • (1 : H₁ →L[ℂ] H₁)) ∘L
        W.symm.toContinuousLinearEquiv.toContinuousLinearMap =
      M - lam • (1 : H₂ →L[ℂ] H₂) := by
  ext y
  have h1 := DFunLike.congr_fun hconj y
  simpa using h1

/-- Unitary conjugation preserves the point spectrum. -/
theorem pointSpectrum_eq_of_unitary_conj {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (W : H₁ ≃ₗᵢ[ℂ] H₂) {T : H₁ →L[ℂ] H₁} {M : H₂ →L[ℂ] H₂}
    (hconj : W.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      W.symm.toContinuousLinearEquiv.toContinuousLinearMap = M) :
    pointSpectrum ℂ T = pointSpectrum ℂ M := by
  ext lam
  rw [mem_pointSpectrum_iff, mem_pointSpectrum_iff, ne_eq, ne_eq, not_iff_not]
  have hsub := unitary_conj_sub_smul W hconj lam
  constructor
  · intro hbot
    rw [Submodule.eq_bot_iff _] at hbot ⊢
    intro y hy
    rw [LinearMap.mem_ker] at hy
    have hy' : (M - lam • (1 : H₂ →L[ℂ] H₂)) y = 0 := hy
    have hker : W.symm y ∈ (T - lam • (1 : H₁ →L[ℂ] H₁)).ker := by
      rw [LinearMap.mem_ker]
      have h1 := DFunLike.congr_fun hsub y
      change W ((T - lam • (1 : H₁ →L[ℂ] H₁)) (W.symm y)) =
        (M - lam • (1 : H₂ →L[ℂ] H₂)) y at h1
      rw [hy'] at h1
      exact W.injective (h1.trans (map_zero W).symm)
    have h0 := hbot _ hker
    simpa using congrArg W h0
  · intro hbot
    rw [Submodule.eq_bot_iff _] at hbot ⊢
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hx' : (T - lam • (1 : H₁ →L[ℂ] H₁)) x = 0 := hx
    have hker : W x ∈ (M - lam • (1 : H₂ →L[ℂ] H₂)).ker := by
      rw [LinearMap.mem_ker]
      have h1 := DFunLike.congr_fun hsub (W x)
      change W ((T - lam • (1 : H₁ →L[ℂ] H₁)) (W.symm (W x))) =
        (M - lam • (1 : H₂ →L[ℂ] H₂)) (W x) at h1
      rw [W.symm_apply_apply, hx', map_zero] at h1
      exact h1.symm
    have h0 := hbot _ hker
    exact W.injective (h0.trans (map_zero W).symm)

/-- Unitary conjugation preserves the Weyl spectrum. -/
theorem weylSpectrum_eq_of_unitary_conj {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (W : H₁ ≃ₗᵢ[ℂ] H₂) {T : H₁ →L[ℂ] H₁} {M : H₂ →L[ℂ] H₂}
    (hconj : W.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      W.symm.toContinuousLinearEquiv.toContinuousLinearMap = M) :
    weylSpectrum ℂ T = weylSpectrum ℂ M := by
  ext lam
  rw [mem_weylSpectrum_iff, mem_weylSpectrum_iff, not_iff_not]
  have hsub := unitary_conj_sub_smul W hconj lam
  constructor
  · intro hW
    rw [← hsub]
    exact (hW.comp_equiv W.symm.toContinuousLinearEquiv).equiv_comp W.toContinuousLinearEquiv
  · intro hW
    have hinv :
        W.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          (M - lam • (1 : H₂ →L[ℂ] H₂)) ∘L
          W.toContinuousLinearEquiv.toContinuousLinearMap =
          T - lam • (1 : H₁ →L[ℂ] H₁) := by
      rw [← hsub]
      ext x
      simp
    rw [← hinv]
    exact (hW.comp_equiv W.toContinuousLinearEquiv).equiv_comp W.symm.toContinuousLinearEquiv

/-- Unitary conjugation preserves isolated finite-multiplicity eigenvalues `π₀₀`. -/
theorem isolatedFiniteEigenvalues_eq_of_unitary_conj {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (W : H₁ ≃ₗᵢ[ℂ] H₂) {T : H₁ →L[ℂ] H₁} {M : H₂ →L[ℂ] H₂}
    (hconj : W.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
      W.symm.toContinuousLinearEquiv.toContinuousLinearMap = M) :
    isolatedFiniteEigenvalues ℂ T = isolatedFiniteEigenvalues ℂ M := by
  ext lam
  rw [mem_isolatedFiniteEigenvalues_iff, mem_isolatedFiniteEigenvalues_iff,
    spectrum_eq_of_unitary_conj W hconj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hsub := unitary_conj_sub_smul W hconj lam
  let e : (T - lam • (1 : H₁ →L[ℂ] H₁)).ker ≃ₗ[ℂ] (M - lam • (1 : H₂ →L[ℂ] H₂)).ker :=
    { toFun x := ⟨W x.1, by
        rw [LinearMap.mem_ker]
        have hx' : (T - lam • (1 : H₁ →L[ℂ] H₁)) x.1 = 0 := LinearMap.mem_ker.mp x.2
        have h1 := DFunLike.congr_fun hsub (W x.1)
        change W ((T - lam • (1 : H₁ →L[ℂ] H₁)) (W.symm (W x.1))) =
          (M - lam • (1 : H₂ →L[ℂ] H₂)) (W x.1) at h1
        rw [W.symm_apply_apply, hx', map_zero] at h1
        exact h1.symm⟩
      invFun y := ⟨W.symm y.1, by
        rw [LinearMap.mem_ker]
        have hy' : (M - lam • (1 : H₂ →L[ℂ] H₂)) y.1 = 0 := LinearMap.mem_ker.mp y.2
        have h1 := DFunLike.congr_fun hsub y.1
        change W ((T - lam • (1 : H₁ →L[ℂ] H₁)) (W.symm y.1)) =
          (M - lam • (1 : H₂ →L[ℂ] H₂)) y.1 at h1
        rw [hy'] at h1
        exact W.injective (h1.trans (map_zero W).symm)⟩
      left_inv x := Subtype.ext (W.symm_apply_apply x.1)
      right_inv y := Subtype.ext (W.apply_symm_apply y.1)
      map_add' x y := Subtype.ext (map_add W x.1 y.1)
      map_smul' c x := Subtype.ext (map_smul W c x.1) }
  constructor
  · rintro ⟨hne, hfin⟩
    exact ⟨fun hbot ↦ hne ((Submodule.eq_bot_iff _).mpr fun x hx ↦ by
        have hx' : (e ⟨x, hx⟩).1 = 0 := (Submodule.eq_bot_iff _).mp hbot _ (e ⟨x, hx⟩).2
        have hx0 : W x = 0 := hx'
        exact W.injective (hx0.trans (map_zero W).symm)),
      e.finiteDimensional⟩
  · rintro ⟨hne, hfin⟩
    exact ⟨fun hbot ↦ hne ((Submodule.eq_bot_iff _).mpr fun y hy ↦ by
        have hy' : (e.symm ⟨y, hy⟩).1 = 0 :=
          (Submodule.eq_bot_iff _).mp hbot _ (e.symm ⟨y, hy⟩).2
        have hy0 : W.symm y = 0 := hy'
        exact W.symm.injective (hy0.trans (map_zero W.symm).symm)),
      e.symm.finiteDimensional⟩

end ConjugationInvariance

section MatrixSymbolDeterminantAndSpectrum

/-- Conversion of `(lam • 1 - matrixSymbolMatrix c a s)` into `lam • 1 - matrixSymbol c a s`. -/
theorem toEuclideanLin_sub_smul_matrixSymbolMatrix {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (lam : ℂ) (s : EuclideanSpace ℝ (Fin d)) :
    (Matrix.toEuclideanLin
        (lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s) :
        EuclideanSpace ℂ (Octant d) →ₗ[ℂ] EuclideanSpace ℂ (Octant d)).toContinuousLinearMap =
      lam • (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) -
        matrixSymbol c a s := by
  ext v σ
  rw [matrixSymbol_def]
  simp only [LinearMap.coe_toContinuousLinearMap', sub_apply, smul_apply,
    Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Pi.smul_apply]
  rfl

private lemma inner_toEuclideanLin_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    ⟪v, (Matrix.toEuclideanLin (Mᴴ * M) v)⟫_ℂ =
      ⟪Matrix.toEuclideanLin M v, Matrix.toEuclideanLin M v⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change ((Mᴴ * M) *ᵥ v.ofLp) ⬝ᵥ star v.ofLp = (M *ᵥ v.ofLp) ⬝ᵥ star (M *ᵥ v.ofLp)
  rw [dotProduct_comm _ (star v.ofLp), dotProduct_comm _ (star (M *ᵥ v.ofLp)),
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
      rw [Finset.prod_insert his, Finset.prod_insert his]
      refine mul_le_mul (hfg i (Finset.mem_insert_self i s))
        (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
        (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        ((hf i (Finset.mem_insert_self i s)).trans (hfg i (Finset.mem_insert_self i s)))

private lemma exists_unit_vec_norm_lt_of_det_lt {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {eta : ℝ} (heta : 0 < eta)
    (hdet : ‖M.det‖ < eta ^ Fintype.card n) :
    ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧ ‖(Matrix.toEuclideanLin M) v‖ < eta := by
  let H : Matrix n n ℂ := Mᴴ * M
  have hHerm : H.IsHermitian := by simp [Matrix.IsHermitian, H]
  have hprod : ∏ i : n, hHerm.eigenvalues i = ‖M.det‖ ^ 2 := by
    have hdetH : H.det = ((∏ i : n, hHerm.eigenvalues i : ℝ) : ℂ) := by
      rw [hHerm.det_eq_prod_eigenvalues]
      push_cast
      rfl
    have hdetH2 : H.det = ((‖M.det‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [H]
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj']
      push_cast
      rfl
    have hre := congrArg Complex.re (hdetH.symm.trans hdetH2)
    simpa only [Complex.ofReal_re] using hre
  have hex : ∃ i : n, hHerm.eigenvalues i < eta ^ 2 := by
    by_contra hall
    push Not at hall
    have hle : (eta ^ 2) ^ Fintype.card n ≤ ∏ i : n, hHerm.eigenvalues i := by
      calc (eta ^ 2) ^ Fintype.card n = ∏ _i : n, eta ^ 2 := by
            rw [Finset.prod_const, Finset.card_univ]
        _ ≤ ∏ i : n, hHerm.eigenvalues i :=
            prod_le_prod_nonneg Finset.univ (fun _ _ ↦ sq_nonneg eta) (fun i _ ↦ hall i)
    have hpow : (eta ^ Fintype.card n) ^ 2 = (eta ^ 2) ^ Fintype.card n := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    have hsq : ‖M.det‖ ^ 2 < (eta ^ Fintype.card n) ^ 2 :=
      pow_lt_pow_left₀ hdet (norm_nonneg _) (by norm_num)
    linarith
  obtain ⟨i, hi⟩ := hex
  let v : EuclideanSpace ℂ n := hHerm.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hHerm.eigenvectorBasis.orthonormal.norm_eq_one i
  refine ⟨v, hv_norm, ?_⟩
  have heig_vec : Matrix.toEuclideanLin H v = (hHerm.eigenvalues i : ℂ) • v := by
    ext j
    have hmv := congrFun (hHerm.mulVec_eigenvectorBasis i) j
    simpa [Matrix.toLpLin_apply, Complex.real_smul] using hmv
  have hsq_eq : ‖(Matrix.toEuclideanLin M) v‖ ^ 2 = hHerm.eigenvalues i := by
    have hc : ((‖(Matrix.toEuclideanLin M) v‖ ^ 2 : ℝ) : ℂ) =
        ⟪(Matrix.toEuclideanLin M) v, (Matrix.toEuclideanLin M) v⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [← inner_toEuclideanLin_conjTranspose_mul_self, heig_vec, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hv_norm] at hc
    simpa [← Complex.ofReal_pow] using congrArg Complex.re hc
  rw [← sq_lt_sq₀ (norm_nonneg _) heta.le, hsq_eq]
  exact hi

private lemma opNorm_toEuclideanLin_le_of_entry_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {B : ℝ} (hB : 0 ≤ B) (hM : ∀ i j : n, ‖M i j‖ ≤ B) :
    ‖(Matrix.toEuclideanLin M : EuclideanSpace ℂ n →ₗ[ℂ]
        EuclideanSpace ℂ n).toContinuousLinearMap‖ ≤
      (Fintype.card n : ℝ) * B := by
  refine opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _) hB) fun v ↦ ?_
  have hentry : ∀ i : n, ‖(M *ᵥ v.ofLp) i‖ ≤ Real.sqrt (Fintype.card n) * B * ‖v‖ := by
    intro i
    rw [Matrix.mulVec]
    have hcs : ∑ j : n, ‖M i j‖ * ‖v j‖ ≤
        Real.sqrt (∑ _j : n, ‖M i _j‖ ^ 2) * Real.sqrt (∑ j : n, ‖v j‖ ^ 2) := by
      simpa [Real.sqrt_eq_rpow] using
        Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset n) (fun j ↦ ‖M i j‖) (fun j ↦ ‖v j‖)
    have hnorm_v : Real.sqrt (∑ j : n, ‖v j‖ ^ 2) = ‖v‖ := (EuclideanSpace.norm_eq v).symm
    have hM_sq : ∑ j : n, ‖M i j‖ ^ 2 ≤ (Fintype.card n : ℝ) * B ^ 2 := by
      calc ∑ j : n, ‖M i j‖ ^ 2 ≤ ∑ _j : n, B ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hM i j) 2
        _ = (Fintype.card n : ℝ) * B ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hM_rt : Real.sqrt (∑ j : n, ‖M i j‖ ^ 2) ≤ Real.sqrt (Fintype.card n) * B := by
      calc Real.sqrt (∑ j : n, ‖M i j‖ ^ 2)
          ≤ Real.sqrt ((Fintype.card n : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hM_sq
        _ = Real.sqrt (Fintype.card n) * Real.sqrt (B ^ 2) :=
            Real.sqrt_mul (Nat.cast_nonneg _) (B ^ 2)
        _ = Real.sqrt (Fintype.card n) * B := by rw [Real.sqrt_sq hB]
    calc ‖∑ j : n, M i j * v j‖
        ≤ ∑ j : n, ‖M i j * v j‖ := norm_sum_le _ _
      _ = ∑ j : n, ‖M i j‖ * ‖v j‖ := by simp_rw [norm_mul]
      _ ≤ Real.sqrt (∑ j : n, ‖M i j‖ ^ 2) * Real.sqrt (∑ j : n, ‖v j‖ ^ 2) := hcs
      _ = Real.sqrt (∑ j : n, ‖M i j‖ ^ 2) * ‖v‖ := by rw [hnorm_v]
      _ ≤ (Real.sqrt (Fintype.card n) * B) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hM_rt (norm_nonneg v)
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : n, ‖(Matrix.toEuclideanLin M v) i‖ ^ 2 ≤
      ((Fintype.card n : ℝ) * B * ‖v‖) ^ 2 := by
    calc ∑ i : n, ‖(Matrix.toEuclideanLin M v) i‖ ^ 2
        = ∑ i : n, ‖(M *ᵥ v.ofLp) i‖ ^ 2 := by simp [Matrix.toLpLin_apply]
      _ ≤ ∑ _i : n, (Real.sqrt (Fintype.card n) * B * ‖v‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hentry i) 2
      _ = (Fintype.card n : ℝ) * (Real.sqrt (Fintype.card n) * B * ‖v‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((Fintype.card n : ℝ) * B * ‖v‖) ^ 2 := by
          have hcard : Real.sqrt (Fintype.card n) ^ 2 = (Fintype.card n : ℝ) :=
            Real.sq_sqrt (Nat.cast_nonneg _)
          calc (Fintype.card n : ℝ) * (Real.sqrt (Fintype.card n) * B * ‖v‖) ^ 2
              = ((Fintype.card n : ℝ) * Real.sqrt (Fintype.card n) ^ 2) * (B * ‖v‖) ^ 2 := by
                  ring
            _ = (Fintype.card n : ℝ) ^ 2 * (B * ‖v‖) ^ 2 := by rw [hcard]; ring
            _ = ((Fintype.card n : ℝ) * B * ‖v‖) ^ 2 := by ring
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (norm_nonneg v)))

/-- Entrywise norm bound for `matrixSymbolEntry c a σ τ s`. -/
theorem norm_matrixSymbolEntry_le {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)))
    (σ τ : Octant d) (s : EuclideanSpace ℝ (Fin d)) :
    ‖matrixSymbolEntry c a σ τ s‖ ≤ hausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)) := by
  rw [matrixSymbolEntry_def, hausdorffNorm_two]
  have hs := summable_matrixSymbolEntry_term hc σ τ s
  have hs_n : Summable fun k : ℤ ↦
      ‖(signIndex a σ τ).indicator (scalarSymbolTerm c a s) k‖ := hs.norm
  have hs_diag : Summable fun k : ℤ ↦ ‖c k‖ * (Real.sqrt |(Matrix.diagonal (a k)).det|)⁻¹ := by
    rw [hasFiniteHausdorffNorm_iff] at hc
    exact hc.congr fun k ↦ by
      rw [← symbolWeight_eq_rpow_det_diagonal, symbolWeight_def, Matrix.det_diagonal,
        Finset.abs_prod]
  refine (norm_tsum_le_tsum_norm hs_n).trans (hs_n.tsum_le_tsum (fun k ↦ ?_) hs_diag)
  by_cases hk : k ∈ signIndex a σ τ
  · rw [Set.indicator_of_mem hk, Matrix.det_diagonal, Finset.abs_prod, ← symbolWeight_def]
    exact norm_scalarSymbolTerm_le c a s k
  · rw [Set.indicator_of_notMem hk, norm_zero]
    exact mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Continuity of each entry `s ↦ matrixSymbolMatrix c a s σ τ`. -/
theorem continuous_matrixSymbolMatrix_entry {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k))) (σ τ : Octant d) :
    Continuous fun s : EuclideanSpace ℝ (Fin d) ↦ matrixSymbolMatrix c a s σ τ := by
  have heq : (fun s : EuclideanSpace ℝ (Fin d) ↦ matrixSymbolMatrix c a s σ τ) =
      fun s ↦ matrixSymbol c a s (PiLp.single 2 τ (1 : ℂ)) σ := by
    ext s
    rw [matrixSymbol_def]
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single τ]
    · have hτ : (PiLp.single 2 τ (1 : ℂ) : EuclideanSpace ℂ (Octant d)) τ = 1 := by
        simp
      rw [hτ, mul_one, matrixSymbolMatrix_apply]
    · intro ν _ hne
      have hν : (PiLp.single 2 τ (1 : ℂ) : EuclideanSpace ℂ (Octant d)) ν = 0 := by
        simp [hne]
      rw [hν, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ τ) hmem
  rw [heq]
  exact ((continuous_apply σ).comp (EuclideanSpace.equiv (Octant d) ℂ).continuous).comp
    ((continuous_matrixSymbol hc).clm_apply continuous_const)

/-- Continuity of `s ↦ (lam • 1 - matrixSymbolMatrix c a s).det`. -/
theorem continuous_det_sub_matrixSymbolMatrix {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k))) (lam : ℂ) :
    Continuous fun s : EuclideanSpace ℝ (Fin d) ↦
      (lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s).det := by
  have hdet :
      (fun s : EuclideanSpace ℝ (Fin d) ↦
        (lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s).det) =
        fun s ↦ ∑ π : Equiv.Perm (Octant d),
          (Equiv.Perm.sign π : ℂ) * ∏ σ : Octant d,
            (lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s)
              (π σ) σ := by
    ext s
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine continuous_finsetSum _ fun π _ ↦ continuous_const.mul (continuous_finsetProd _ fun σ _ ↦
    continuous_const.sub (continuous_matrixSymbolMatrix_entry hc (π σ) σ))

/-- Upper bound on `‖M.det‖` in terms of a uniform entry bound. -/
theorem norm_det_le_of_entry_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {C : ℝ} (hM : ∀ i j : n, ‖M i j‖ ≤ C) :
    ‖M.det‖ ≤ ((Nat.factorial (Fintype.card n) : ℕ) : ℝ) * C ^ Fintype.card n := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ π : Equiv.Perm n, ‖Equiv.Perm.sign π • ∏ i : n, M (π i) i‖
      = ∑ π : Equiv.Perm n, ∏ i : n, ‖M (π i) i‖ := by
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
            simp [h, norm_prod]
    _ ≤ ∑ _π : Equiv.Perm n, C ^ Fintype.card n := by
          refine Finset.sum_le_sum fun π _ ↦ ?_
          calc ∏ i : n, ‖M (π i) i‖ ≤ ∏ _i : n, C :=
                prod_le_prod_nonneg Finset.univ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hM (π i) i)
            _ = C ^ Fintype.card n := by rw [Finset.prod_const, Finset.card_univ]
    _ = ((Nat.factorial (Fintype.card n) : ℕ) : ℝ) * C ^ Fintype.card n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private noncomputable def basisUnitMat {n : Type*} [DecidableEq n] (σ τ : n) : Matrix n n ℂ :=
  fun i j ↦ if i = σ ∧ j = τ then 1 else 0

private lemma matrix_eq_sum_basisUnitMat {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    M = ∑ σ : n, ∑ τ : n, M σ τ • basisUnitMat σ τ := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · rw [Matrix.sum_apply, Finset.sum_eq_single j]
    · simp [basisUnitMat]
    · intro τ _ hne
      simp [basisUnitMat, hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  · intro σ _ hne
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun τ _ ↦ by simp [basisUnitMat, hne.symm]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

private lemma memLp_top_lam_sub_matrixSymbol {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k))) (lam : ℂ) :
    MemLp (fun s : EuclideanSpace ℝ (Fin d) ↦
      lam • (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) -
        matrixSymbol c a s) ⊤ volume :=
  ((memLp_top_const (1 : EuclideanSpace ℂ (Octant d) →L[ℂ]
    EuclideanSpace ℂ (Octant d))).const_smul lam).sub (memLp_top_matrixSymbol hc)

private lemma decomposable_lam_sub_matrixSymbol_eq {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k))) (lam : ℂ) :
    lam • (1 : DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (EuclideanSpace ℂ (Octant d)) →L[ℂ]
        DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (EuclideanSpace ℂ (Octant d))) -
      decomposableOp volume (matrixSymbol c a) (memLp_top_matrixSymbol hc) =
      decomposableOp volume (fun s ↦ lam • 1 - matrixSymbol c a s)
        (memLp_top_lam_sub_matrixSymbol hc lam) := by
  rw [← decomposableOp_one (μ := volume), decomposableOp_smul, decomposableOp_sub]

private lemma mem_spectrum_decomposable_matrixSymbol_fwd {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k))) (lam : ℂ)
    (hlam : lam ∈ spectrum ℂ (decomposableOp volume (matrixSymbol c a)
      (memLp_top_matrixSymbol hc))) :
    ∀ ε > 0, ∃ s : EuclideanSpace ℝ (Fin d),
      ‖(lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s).det‖ < ε := by
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hmin⟩ := hnot
  let B : EuclideanSpace ℝ (Fin d) → Matrix (Octant d) (Octant d) ℂ :=
    fun s ↦ lam • 1 - matrixSymbolMatrix c a s
  let Rmat : EuclideanSpace ℝ (Fin d) → Matrix (Octant d) (Octant d) ℂ :=
    fun s ↦ ((B s).det)⁻¹ • (B s).adjugate
  let elemCLM : Octant d → Octant d →
      (EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) :=
    fun σ τ ↦ (Matrix.toEuclideanLin (basisUnitMat σ τ) :
      EuclideanSpace ℂ (Octant d) →ₗ[ℂ] EuclideanSpace ℂ (Octant d)).toContinuousLinearMap
  let Rop : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) :=
    fun s ↦ (Matrix.toEuclideanLin (Rmat s) :
      EuclideanSpace ℂ (Octant d) →ₗ[ℂ] EuclideanSpace ℂ (Octant d)).toContinuousLinearMap
  have hdet_ne : ∀ s, (B s).det ≠ 0 := fun s h0 ↦ by
    have hs := hmin s
    rw [h0, norm_zero] at hs
    linarith
  have hcont_det : Continuous fun s ↦ (B s).det := continuous_det_sub_matrixSymbolMatrix hc lam
  have hcont_entry : ∀ σ τ : Octant d, Continuous fun s ↦ Rmat s σ τ := fun σ τ ↦ by
    have hadj : Continuous fun s ↦ (B s).adjugate σ τ := by
      have hadj_eq : (fun s ↦ (B s).adjugate σ τ) =
          fun s ↦ ((B s).updateRow τ (Pi.single σ 1)).det :=
        funext fun s ↦ Matrix.adjugate_apply (B s) σ τ
      rw [hadj_eq]
      have hdet_upd :
          (fun s ↦ ((B s).updateRow τ (Pi.single σ 1)).det) =
            fun s ↦ ∑ π : Equiv.Perm (Octant d),
              (Equiv.Perm.sign π : ℂ) * ∏ ν : Octant d,
                ((B s).updateRow τ (Pi.single σ 1)) (π ν) ν := by
        ext s
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        simp [Units.smul_def, zsmul_eq_mul]
      rw [hdet_upd]
      refine continuous_finsetSum _ fun π _ ↦
        continuous_const.mul (continuous_finsetProd _ fun ν _ ↦ ?_)
      by_cases hrow : π ν = τ
      · simp [Matrix.updateRow_apply, hrow, continuous_const]
      · simp only [Matrix.updateRow_apply, hrow, ↓reduceIte, B, Matrix.sub_apply]
        exact continuous_const.sub (continuous_matrixSymbolMatrix_entry hc (π ν) ν)
    exact (hcont_det.inv₀ hdet_ne).mul hadj
  have hcont_Rop : Continuous Rop := by
    have heq : Rop = fun s ↦ ∑ σ : Octant d, ∑ τ : Octant d, Rmat s σ τ • elemCLM σ τ := by
      funext s
      dsimp only [Rop, elemCLM]
      conv_lhs => rw [matrix_eq_sum_basisUnitMat (Rmat s)]
      ext v ν
      simp only [LinearMap.coe_toContinuousLinearMap', map_sum, map_smul, sum_apply, smul_apply]
    rw [heq]
    refine continuous_finsetSum _ fun σ _ ↦ continuous_finsetSum _ fun τ _ ↦
      (hcont_entry σ τ).smul continuous_const
  let C₂ : ℝ := max 1 (‖lam‖ + hausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)))
  have hC₂ : 0 ≤ C₂ := le_trans zero_le_one (le_max_left _ _)
  have hB_entry : ∀ (s : EuclideanSpace ℝ (Fin d)) (i j : Octant d), ‖B s i j‖ ≤ C₂ :=
    fun s i j ↦ by
      dsimp only [B]
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖lam • (if i = j then (1 : ℂ) else 0)‖ ≤ ‖lam‖ := by
        by_cases hij : i = j <;> simp [hij]
      have h2 : ‖matrixSymbolMatrix c a s i j‖ ≤
          hausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)) := by
        rw [matrixSymbolMatrix_apply]
        exact norm_matrixSymbolEntry_le hc i j s
      exact (add_le_add h1 h2).trans (le_max_right _ _)
  let Mdet : ℝ := ((Nat.factorial (Fintype.card (Octant d)) : ℕ) : ℝ) *
    C₂ ^ Fintype.card (Octant d)
  have hMdet : 0 ≤ Mdet := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC₂ _)
  have hR_entry : ∀ (s : EuclideanSpace ℝ (Fin d)) (σ τ : Octant d), ‖Rmat s σ τ‖ ≤ ε⁻¹ * Mdet :=
    fun s σ τ ↦ by
      dsimp only [Rmat]
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Matrix.adjugate_apply]
      have hdet_inv : ‖(B s).det‖⁻¹ ≤ ε⁻¹ := inv_anti₀ hε (hmin s)
      have hadj_le : ‖((B s).updateRow τ (Pi.single σ 1)).det‖ ≤ Mdet := by
        refine norm_det_le_of_entry_le _ fun i j ↦ ?_
        by_cases hrow : i = τ
        · simp only [Matrix.updateRow_apply, hrow, ↓reduceIte]
          by_cases hj : j = σ
          · simp only [hj, Pi.single_eq_same, norm_one]
            exact le_max_left 1 _
          · simp only [Pi.single_apply, hj, ↓reduceIte, norm_zero]
            exact hC₂
        · simp only [Matrix.updateRow_apply, hrow, ↓reduceIte]
          exact hB_entry s i j
      exact mul_le_mul hdet_inv hadj_le (norm_nonneg _) (inv_nonneg.mpr hε.le)
  have hR_bound : ∀ s, ‖Rop s‖ ≤ (Fintype.card (Octant d) : ℝ) * (ε⁻¹ * Mdet) := fun s ↦
    opNorm_toEuclideanLin_le_of_entry_le (Rmat s) (mul_nonneg (inv_nonneg.mpr hε.le) hMdet)
      (hR_entry s)
  have hRop_mem : MemLp Rop ⊤ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [MemLp, eLpNorm_exponent_top hcont_Rop.aestronglyMeasurable]
    exact (eLpNormEssSup_le_of_ae_bound (.of_forall hR_bound)).trans_lt ENNReal.ofReal_lt_top
  let R := decomposableOp volume Rop hRop_mem
  let Aop := lam • (1 : DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℂ (Octant d)) →L[ℂ]
    DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℂ (Octant d))) -
    decomposableOp volume (matrixSymbol c a) (memLp_top_matrixSymbol hc)
  have hRA : R * Aop = 1 := by
    rw [show Aop = decomposableOp volume (fun s ↦ lam • 1 - matrixSymbol c a s)
      (memLp_top_lam_sub_matrixSymbol hc lam) from decomposable_lam_sub_matrixSymbol_eq hc lam]
    rw [decomposableOp_mul, ← decomposableOp_one (μ := volume)]
    refine decomposableOp_congr_ae _ _ (.of_forall fun s ↦ ?_)
    dsimp only
    rw [← toEuclideanLin_sub_smul_matrixSymbolMatrix c a lam s]
    ext v σ
    change (Matrix.toEuclideanLin (Rmat s) (Matrix.toEuclideanLin (B s) v)) σ = v σ
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    have hmul : Rmat s * B s = 1 := by
      dsimp only [Rmat]
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ (hdet_ne s), one_smul]
    rw [hmul, Matrix.toLpLin_one]
    rfl
  have hAR : Aop * R = 1 := by
    rw [show Aop = decomposableOp volume (fun s ↦ lam • 1 - matrixSymbol c a s)
      (memLp_top_lam_sub_matrixSymbol hc lam) from decomposable_lam_sub_matrixSymbol_eq hc lam]
    rw [decomposableOp_mul, ← decomposableOp_one (μ := volume)]
    refine decomposableOp_congr_ae _ _ (.of_forall fun s ↦ ?_)
    dsimp only
    rw [← toEuclideanLin_sub_smul_matrixSymbolMatrix c a lam s]
    ext v σ
    change (Matrix.toEuclideanLin (B s) (Matrix.toEuclideanLin (Rmat s) v)) σ = v σ
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    have hmul : B s * Rmat s = 1 := by
      dsimp only [Rmat]
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (hdet_ne s), one_smul]
    rw [hmul, Matrix.toLpLin_one]
    rfl
  have hu : IsUnit Aop := ⟨⟨Aop, R, hAR, hRA⟩, rfl⟩
  exact (spectrum.mem_iff.mp hlam) (by rwa [Algebra.algebraMap_eq_smul_one])

private lemma mem_spectrum_decomposable_matrixSymbol_bwd {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k))) (lam : ℂ)
    (hinf : ∀ ε > 0, ∃ s : EuclideanSpace ℝ (Fin d),
      ‖(lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s).det‖ < ε) :
    lam ∈ spectrum ℂ (decomposableOp volume (matrixSymbol c a)
      (memLp_top_matrixSymbol hc)) := by
  by_contra hnot
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hnot
  obtain ⟨u, hu⟩ := hnot
  let Uinv : DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (EuclideanSpace ℂ (Octant d)) →L[ℂ]
      DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (EuclideanSpace ℂ (Octant d)) :=
    ((u⁻¹ : (DirectIntegral volume (EuclideanSpace ℂ (Octant d)) →L[ℂ] _)ˣ) : _)
  let eta : ℝ := (4 * (‖Uinv‖ + 1))⁻¹
  have heta : 0 < eta := by positivity
  obtain ⟨s₀, hs₀⟩ := hinf (eta ^ Fintype.card (Octant d)) (pow_pos heta _)
  let B : EuclideanSpace ℝ (Fin d) → Matrix (Octant d) (Octant d) ℂ :=
    fun s ↦ lam • 1 - matrixSymbolMatrix c a s
  obtain ⟨v₀, hv₀_norm, hv₀_lt⟩ := exists_unit_vec_norm_lt_of_det_lt (B s₀) heta hs₀
  have hB₀ := congrArg (fun T ↦ T v₀) (toEuclideanLin_sub_smul_matrixSymbolMatrix c a lam s₀)
  change (Matrix.toEuclideanLin (B s₀)) v₀ =
    (lam • (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) -
      matrixSymbol c a s₀) v₀ at hB₀
  rw [hB₀] at hv₀_lt
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp
    ((continuous_matrixSymbol hc).continuousAt (x := s₀)) eta heta
  let F : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball s₀ r
  have hF_meas : MeasurableSet F := Metric.isOpen_ball.measurableSet
  have hF_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) F :=
    Metric.measure_ball_pos volume s₀ hr_pos
  have hF_top : (volume : Measure (EuclideanSpace ℝ (Fin d))) F ≠ ⊤ :=
    (MeasureTheory.measure_ball_lt_top (x := s₀) (r := r)).ne
  let f : DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℂ (Octant d)) :=
    indicatorConstLp 2 hF_meas hF_top v₀
  have hf_pos : 0 < ‖f‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simpa [hv₀_norm, Measure.real] using Real.rpow_pos_of_pos
      (ENNReal.toReal_pos hF_pos.ne' hF_top) ((1 : ℝ) / 2)
  have hA_eq : (u.val : DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (EuclideanSpace ℂ (Octant d)) →L[ℂ] _) =
      decomposableOp volume (fun s ↦ lam • 1 - matrixSymbol c a s)
        (memLp_top_lam_sub_matrixSymbol hc lam) :=
    hu.trans (decomposable_lam_sub_matrixSymbol_eq hc lam)
  have huf_le : ‖(u.val : DirectIntegral volume (EuclideanSpace ℂ (Octant d)) →L[ℂ] _) f‖ ≤
      (2 * eta) * ‖f‖ := by
    rw [hA_eq]
    let g := decomposableOp volume (fun s ↦ lam • 1 - matrixSymbol c a s)
      (memLp_top_lam_sub_matrixSymbol hc lam) f
    have hle_ae : ∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ‖(g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Octant d)) s‖ ≤
          ‖((2 * eta) • (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Octant d))) s‖ := by
      filter_upwards [decomposableOp_apply_ae (fun s ↦ lam • 1 - matrixSymbol c a s)
          (memLp_top_lam_sub_matrixSymbol hc lam) f,
        indicatorConstLp_coeFn (p := 2) (hs := hF_meas) (hμs := hF_top) (c := v₀)]
        with s hTf hfs
      rw [show (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Octant d)) s =
        (lam • (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) -
          matrixSymbol c a s) (f s) from hTf, Pi.smul_apply, hfs]
      by_cases hmem : s ∈ F
      · rw [Set.indicator_of_mem hmem, norm_smul, Real.norm_of_nonneg (by positivity), hv₀_norm,
          mul_one]
        have hdecomp : (lam • (1 : EuclideanSpace ℂ (Octant d) →L[ℂ]
              EuclideanSpace ℂ (Octant d)) - matrixSymbol c a s) v₀ =
            (lam • 1 - matrixSymbol c a s₀) v₀ +
              (matrixSymbol c a s₀ - matrixSymbol c a s) v₀ := by
          simp only [sub_apply, smul_apply]
          abel
        rw [hdecomp]
        have hdist : ‖matrixSymbol c a s₀ - matrixSymbol c a s‖ < eta := by
          rw [← dist_eq_norm, dist_comm]
          exact hr hmem
        calc ‖(lam • 1 - matrixSymbol c a s₀) v₀ +
                (matrixSymbol c a s₀ - matrixSymbol c a s) v₀‖
            ≤ ‖(lam • 1 - matrixSymbol c a s₀) v₀‖ +
                ‖(matrixSymbol c a s₀ - matrixSymbol c a s) v₀‖ := norm_add_le _ _
          _ ≤ eta + ‖matrixSymbol c a s₀ - matrixSymbol c a s‖ * ‖v₀‖ :=
              add_le_add hv₀_lt.le ((matrixSymbol c a s₀ - matrixSymbol c a s).le_opNorm v₀)
          _ ≤ 2 * eta := by rw [hv₀_norm, mul_one]; linarith
      · simp [Set.indicator_of_notMem hmem]
    have h1 : eLpNorm (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Octant d)) 2 volume ≤
        eLpNorm ((2 * eta) • (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Octant d)))
          2 volume :=
      eLpNorm_mono_ae (Lp.aestronglyMeasurable g) hle_ae
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)] at h1
    have h3 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
    simpa [Lp.norm_def] using h3
  have hf_rec : Uinv ((u.val : DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℂ (Octant d)) →L[ℂ] _) f) = f := by
    change (Uinv * (u.val : DirectIntegral volume (EuclideanSpace ℂ (Octant d)) →L[ℂ] _)) f = f
    rw [Units.inv_mul]
    rfl
  have hcontra : ‖f‖ ≤ ‖Uinv‖ * (2 * eta * ‖f‖) := by
    calc ‖f‖ = ‖Uinv ((u.val : DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
            (EuclideanSpace ℂ (Octant d)) →L[ℂ] _) f)‖ := by rw [hf_rec]
      _ ≤ ‖Uinv‖ * ‖(u.val : DirectIntegral volume (EuclideanSpace ℂ (Octant d)) →L[ℂ] _) f‖ :=
          Uinv.le_opNorm _
      _ ≤ ‖Uinv‖ * (2 * eta * ‖f‖) := mul_le_mul_of_nonneg_left huf_le (norm_nonneg Uinv)
  have hlt1 : ‖Uinv‖ * (2 * eta) < 1 := by
    dsimp only [eta]
    have hpos_den : 0 < ‖Uinv‖ + 1 := by positivity
    calc ‖Uinv‖ * (2 * (4 * (‖Uinv‖ + 1))⁻¹)
        = ‖Uinv‖ / (2 * (‖Uinv‖ + 1)) := by
            field_simp
            ring
      _ < (‖Uinv‖ + 1) / (2 * (‖Uinv‖ + 1)) :=
          div_lt_div_of_pos_right (by linarith) (by positivity)
      _ = 1 / 2 := by
          rw [div_eq_div_iff (by positivity) (by norm_num)]
          ring
      _ < 1 := by norm_num
  nlinarith

/-- **`[Forum]` Theorem 1 (`σ`) for matrix-symbol multiplication**: `lam` lies in
`spectrum ℂ (decomposableOp volume (matrixSymbol c a) (memLp_top_matrixSymbol hc))` if and
only if `∀ ε > 0, ∃ s, ‖(lam • 1 - matrixSymbolMatrix c a s).det‖ < ε`. -/
theorem mem_spectrum_decomposable_matrixSymbol_iff {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k))) (lam : ℂ) :
    lam ∈ spectrum ℂ (decomposableOp volume (matrixSymbol c a) (memLp_top_matrixSymbol hc)) ↔
      ∀ ε > 0, ∃ s : EuclideanSpace ℝ (Fin d),
        ‖(lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s).det‖ < ε :=
  ⟨mem_spectrum_decomposable_matrixSymbol_fwd hc lam,
    mem_spectrum_decomposable_matrixSymbol_bwd hc lam⟩

/-- **`[Forum]` Theorem 1 (`σ`) in `iInf` form** for `decomposableOp volume (matrixSymbol c a)`. -/
theorem spectrum_decomposable_matrixSymbol_eq {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k))) :
    spectrum ℂ (decomposableOp volume (matrixSymbol c a) (memLp_top_matrixSymbol hc)) =
      {lam : ℂ |
        (⨅ s : EuclideanSpace ℝ (Fin d),
          ‖(lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s).det‖) = 0} := by
  ext lam
  rw [mem_spectrum_decomposable_matrixSymbol_iff hc lam, Set.mem_ofPred_eq]
  have hbdd : BddBelow (Set.range fun s : EuclideanSpace ℝ (Fin d) ↦
      ‖(lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s).det‖) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact norm_nonneg _⟩
  constructor
  · intro hinf
    refine le_antisymm ?_ (le_ciInf fun s ↦ norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨s, hs⟩ := hinf ε hε
    exact (ciInf_le hbdd s).trans (by linarith)
  · intro hiInf ε hε
    by_contra hnot
    push Not at hnot
    have hle : ε ≤ ⨅ s, ‖(lam • (1 : Matrix (Octant d) (Octant d) ℂ) -
        matrixSymbolMatrix c a s).det‖ := le_ciInf hnot
    linarith

/-- **`[Forum]` Theorem 1 (`σ`) for normal discrete Hausdorff operators**
`discreteHausdorffOp 2 c A` simultaneously orthogonally diagonalized to `a`. -/
theorem mem_spectrum_discreteHausdorffOp_iff {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k)) (lam : ℂ) :
    lam ∈ spectrum ℂ (discreteHausdorffOp 2 c A hc hA) ↔
      ∀ ε > 0, ∃ s : EuclideanSpace ℝ (Fin d),
        ‖(lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s).det‖ < ε := by
  have hconj := conj_discreteHausdorffOp_eq_decomposableOp_of_orthogonal_diag c A hc hA Q a hQ hdiag
  let W := (orthogonalPrecompEquiv Q hQ).trans (hyperoctantMellinFourier d)
  let hc' := hasFiniteHausdorffNorm_diagonal_of_orthogonal hQ hdiag hc
  rw [spectrum_eq_of_unitary_conj W hconj]
  exact mem_spectrum_decomposable_matrixSymbol_iff hc' lam

/-- Set equality form of `[Forum]` Theorem 1 (`σ`) for `discreteHausdorffOp 2 c A`. -/
theorem spectrum_discreteHausdorffOp_eq {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k)) :
    spectrum ℂ (discreteHausdorffOp 2 c A hc hA) =
      {lam : ℂ |
        (⨅ s : EuclideanSpace ℝ (Fin d),
          ‖(lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s).det‖) = 0} := by
  have hconj := conj_discreteHausdorffOp_eq_decomposableOp_of_orthogonal_diag c A hc hA Q a hQ hdiag
  let W := (orthogonalPrecompEquiv Q hQ).trans (hyperoctantMellinFourier d)
  let hc' := hasFiniteHausdorffNorm_diagonal_of_orthogonal hQ hdiag hc
  rw [spectrum_eq_of_unitary_conj W hconj]
  exact spectrum_decomposable_matrixSymbol_eq hc'

private lemma toReal_eLpNorm_top_eq_iSup_of_continuous {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H]
    (μ : Measure E) [μ.IsOpenPosMeasure] [Nonempty E]
    {f : E → H} (hcont : Continuous f) {C : ℝ} (hb : ∀ s : E, ‖f s‖ ≤ C) :
    (eLpNorm f ⊤ μ).toReal = ⨆ s : E, ‖f s‖ := by
  have hbdd : BddAbove (Set.range fun s : E ↦ ‖f s‖) := ⟨C, by rintro _ ⟨s, rfl⟩; exact hb s⟩
  have hmem : MemLp f ⊤ μ := by
    rw [MemLp, eLpNorm_exponent_top hcont.aestronglyMeasurable]
    exact (eLpNormEssSup_le_of_ae_bound (.of_forall hb)).trans_lt ENNReal.ofReal_lt_top
  refine le_antisymm ?_ ?_
  · have hle : eLpNorm f ⊤ μ ≤ ENNReal.ofReal (⨆ s : E, ‖f s‖) := by
      rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (.of_forall fun s ↦ le_ciSup hbdd s)
    let x₀ : E := Classical.arbitrary E
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (le_ciSup_of_le hbdd x₀ (norm_nonneg _)))
  · refine ciSup_le fun s₀ ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp
      (hcont.norm.continuousAt (x := s₀)) ε hε
    have hball_pos : 0 < μ (Metric.ball s₀ r) :=
      Metric.measure_ball_pos μ s₀ hr
    have hae := ae_le_eLpNormEssSup (f := f) (μ := μ)
    rw [← eLpNorm_exponent_top hcont.aestronglyMeasurable] at hae
    have hae_res : ∀ᵐ s ∂(μ.restrict (Metric.ball s₀ r)),
        s ∈ Metric.ball s₀ r ∧ ‖f s‖ ≤ (eLpNorm f ⊤ μ).toReal := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
        ae_restrict_of_ae hae] with s hs_mem hs_le
      refine ⟨hs_mem, ?_⟩
      simpa [eNorm_eq_nnNorm] using ENNReal.toReal_mono hmem.ne hs_le
    have hneBot : (ae (μ.restrict (Metric.ball s₀ r))).NeBot :=
      ae_neBot.mpr (by simpa using hball_pos.ne')
    obtain ⟨s, hs_mem, hs_le⟩ := hae_res.exists
    have hdist := hball hs_mem
    rw [Real.dist_eq] at hdist
    have hsub : ‖f s₀‖ - ‖f s‖ < ε := (le_abs_self _).trans_lt (by rwa [abs_sub_comm])
    linarith

/-- **`[Forum]` Corollary 3 (`‖·‖`)**: for `matrixSymbol c a`,
`‖decomposableOp volume (matrixSymbol c a) _‖ = ⨆ s, ‖matrixSymbol c a s‖`. -/
theorem norm_decomposable_matrixSymbol_eq_iSup {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k))) :
    ‖decomposableOp volume (matrixSymbol c a) (memLp_top_matrixSymbol hc)‖ =
      ⨆ s : EuclideanSpace ℝ (Fin d), ‖matrixSymbol c a s‖ := by
  rw [norm_decomposableOp]
  exact toReal_eLpNorm_top_eq_iSup_of_continuous volume (continuous_matrixSymbol hc)
    (norm_matrixSymbol_le hc)

/-- **`[Forum]` Corollary 3 (`‖·‖`)**: for `discreteHausdorffOp 2 c A`,
`‖discreteHausdorffOp 2 c A hc hA‖ = ⨆ s, ‖matrixSymbol c a s‖`. -/
theorem norm_discreteHausdorffOp_eq_iSup_symbol {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k)) :
    ‖discreteHausdorffOp 2 c A hc hA‖ =
      ⨆ s : EuclideanSpace ℝ (Fin d), ‖matrixSymbol c a s‖ := by
  have hconj := conj_discreteHausdorffOp_eq_decomposableOp_of_orthogonal_diag c A hc hA Q a hQ hdiag
  let W := (orthogonalPrecompEquiv Q hQ).trans (hyperoctantMellinFourier d)
  let hc' := hasFiniteHausdorffNorm_diagonal_of_orthogonal hQ hdiag hc
  rw [norm_eq_of_unitary_conj W hconj]
  exact norm_decomposable_matrixSymbol_eq_iSup hc'

/-- **`[Forum]` Corollary 3 (`‖·‖` = spectral radius)**: for commuting matrices `A(k)`,
`‖discreteHausdorffOp 2 c A hc hA‖ =`
`sSup (norm '' spectrum ℂ (discreteHausdorffOp 2 c A hc hA))`. -/
theorem norm_discreteHausdorffOp_eq_sSup_norm_spectrum {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (hcomm : ∀ j k : ℤ, Commute (A j) (A k)) :
    ‖discreteHausdorffOp 2 c A hc hA‖ =
      sSup (norm '' spectrum ℂ (discreteHausdorffOp 2 c A hc hA)) := by
  let H := discreteHausdorffOp 2 c A hc hA
  have : Nontrivial (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    let B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
    have hB_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) B :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    have hB_top : (volume : Measure (EuclideanSpace ℝ (Fin d))) B ≠ ⊤ :=
      (MeasureTheory.measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).ne
    let f := indicatorConstLp 2 Metric.isOpen_ball.measurableSet hB_top (1 : ℂ)
    have hf_pos : 0 < ‖f‖ := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
      simpa [Measure.real] using Real.rpow_pos_of_pos
        (ENNReal.toReal_pos hB_pos.ne' hB_top) ((1 : ℝ) / 2)
    exact ⟨⟨f, 0, fun h0 ↦ by simp [h0] at hf_pos⟩⟩
  have hNorm : IsStarNormal H := isStarNormal_discreteHausdorffOp c A hc hA hcomm
  have hNormaloid : H.IsNormaloid :=
    (hNorm.isQuasinormal.isHyponormal.isParanormal.isKParanormal le_rfl).isNormaloid
  have hsr : (spectralRadius ℂ H).toReal = ‖H‖ :=
    (isNormaloid_iff_spectralRadius_toReal_eq_norm H).mp hNormaloid
  rw [← hsr]
  have hbdd : BddAbove (norm '' spectrum ℂ H) := by
    refine ⟨‖H‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ‖(1 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ] _)‖ ≤ 1 :=
      norm_id_le
    exact (spectrum.norm_le_norm_mul_of_mem hz).trans (mul_le_of_le_one_right (norm_nonneg H) h1)
  have hne : (norm '' spectrum ℂ H).Nonempty := (spectrum.nonempty H).image norm
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz, hz_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius H
    have htz : (spectralRadius ℂ H).toReal = ‖z‖ := by
      rw [← hz_eq]
      simp [coe_nnNorm]
    rw [htz]
    exact le_csSup hbdd ⟨z, hz, rfl⟩
  · refine csSup_le hne ?_
    rintro _ ⟨z, hz, rfl⟩
    have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ H := by
      rw [spectralRadius_eq_of_unital]
      exact le_biSup (fun k : ℂ ↦ (‖k‖₊ : ℝ≥0∞)) hz
    have hfin : spectralRadius ℂ H ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm H)
    simpa [coe_nnNorm] using ENNReal.toReal_mono hfin hle

end MatrixSymbolDeterminantAndSpectrum

end Papers.arxiv_2307_03271
