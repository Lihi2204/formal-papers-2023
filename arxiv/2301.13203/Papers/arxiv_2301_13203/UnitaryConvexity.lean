module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2301_13203.MomentMap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Unitary Iwasawa Decomposition, Log-Norm Convexity, and Compactness of $\mathrm{U}(n)$

Analytic and Lie-theoretic infrastructure supporting Theorem 3.8 and
compactness arguments from Section 3 and Section 4 of Zhiqi Chen, Saiyu Wang, and Hui Zhang,
*The moment map for the variety of Leibniz algebras* (`arXiv:2301.13203v3`), proved in Lean with
standard axioms.

## Main declarations

- `exists_monotone_eigenbasis`: sorted orthonormal eigenbasis of a Hermitian endomorphism.
- `exists_unitary_mul_lowerTriangular`, `lowerTriangular_inv`: Gram–Schmidt lower-triangular
  Iwasawa decomposition $\mathrm{GL}(n, \mathbb{C}) = \mathrm{U}(n) \cdot B_{\mathrm{lower}}$.
- `blockDiagOp`, `exists_gl_eq_blockDiagOp`, `blockDiagOp_commute_hermitian`,
  `tendsto_expGL_conj_atBot`, `tendsto_expGL_conj_smul_algSpace`: asymptotic block-diagonal
  limit of $\exp(t B) b \exp(-t B)$ as $t \to -\infty$.
- `eigenWeight`, `eigenWeightExp`, `norm_sq_expGL_smul`, `hasDerivAt_log_norm_sq_expGL`,
  `inner_momentMap_expGL_eq_ratio`, `monotone_inner_momentMap_expGL`,
  `eq_smul_exp_of_inner_momentMap_expGL_eq`, `eq_smul_exp_of_inner_momentMap_le_min_weight`:
  weight decomposition, log-norm convexity, and rigidity along $\exp(t H)$.
- `exists_unitary_mul_exp_hermitian_commute`, `isCompact_unitarySubgroup`,
  `isCompact_unitary_orbit_algSpace`: Hermitian polar logarithm preserving commutation and
  compactness of $\mathrm{U}(n)$ and its orbits.

## Source correspondence

- `main.tex` (`\label{min_cri}`, line 355):
  support for Ness minimization (Theorem 3.8) and orbit compactness.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2301_13203

noncomputable section

section UnitaryConvexity

variable {n : ℕ}

/-! ### 1. Exponential Group Laws and Sorted Eigenbases -/

private theorem commute_toCLM {A B : Module.End ℂ (Cn n)} (h : A * B = B * A) :
    Commute (LinearMap.toContinuousLinearMap A) (LinearMap.toContinuousLinearMap B) := by
  apply ContinuousLinearMap.ext
  intro v
  exact LinearMap.congr_fun h v

theorem expGL_add_of_commute {A B : Module.End ℂ (Cn n)} (h : A * B = B * A) :
    expGL (A + B) = expGL A * expGL B := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  have hexp := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (commute_toCLM h)
    ((NormedSpace.expSeries_radius_eq_top ℂ (Cn n →L[ℂ] Cn n)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ (Cn n →L[ℂ] Cn n)).symm ▸ edist_lt_top _ _)
  have hlin : LinearMap.toContinuousLinearMap (A + B) =
      LinearMap.toContinuousLinearMap A + LinearMap.toContinuousLinearMap B := map_add _ A B
  rw [Units.val_mul, expGL_coe, expGL_coe, expGL_coe, hlin, hexp]
  rfl

theorem expGL_add_smul (A : Module.End ℂ (Cn n)) (s t : ℝ) :
    expGL ((s + t) • A) = expGL (s • A) * expGL (t • A) := by
  rw [add_smul]
  refine expGL_add_of_commute ?_
  refine LinearMap.ext fun v ↦ ?_
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.smul_apply]
  rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, smul_comm]

theorem commute_expGL_of_commute {A B : Module.End ℂ (Cn n)} (h : A * B = B * A) :
    (expGL A).1 * B = B * (expGL A).1 := by
  let A_c : Cn n →L[ℂ] Cn n := LinearMap.toContinuousLinearMap A
  let B_c : Cn n →L[ℂ] Cn n := LinearMap.toContinuousLinearMap B
  have hsum : HasSum (fun m : ℕ ↦ ((Nat.factorial m : ℂ)⁻¹) • A_c ^ m)
      (NormedSpace.exp A_c) := by
    simpa only [inv_eq_one_div] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A_c
  have hsemi : SemiconjBy B_c (NormedSpace.exp A_c) (NormedSpace.exp A_c) := by
    rw [← hsum.tsum_eq]
    refine SemiconjBy.tsum_right B_c hsum.summable hsum.summable fun m ↦ ?_
    exact ((commute_toCLM h).symm.semiconjBy.pow_right m).smul_right _
  refine LinearMap.ext fun v ↦ ?_
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, expGL_coe]
  exact (DFunLike.congr_fun hsemi.eq v).symm

theorem expGL_apply_of_eigen {A : Module.End ℂ (Cn n)} {v : Cn n} {c : ℂ}
    (hv : A v = c • v) : (expGL A).1 v = Complex.exp c • v := by
  let A_c : Cn n →L[ℂ] Cn n := LinearMap.toContinuousLinearMap A
  have hpow : ∀ m : ℕ, (A_c ^ m) v = c ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul]
      change c ^ m • A v = c ^ (m + 1) • v
      rw [hv, smul_smul, mul_comm, ← pow_succ']
  have hsum : HasSum (fun m : ℕ ↦ ((Nat.factorial m : ℂ)⁻¹) • A_c ^ m)
      (NormedSpace.exp A_c) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A_c
  have hev : (expGL A).1 v = (NormedSpace.exp A_c) v := by rw [expGL_coe]; rfl
  rw [hev, ← hsum.tsum_eq]
  change (ContinuousLinearMap.apply ℂ (Cn n) v)
    (∑' m : ℕ, ((Nat.factorial m : ℂ)⁻¹) • A_c ^ m) = Complex.exp c • v
  rw [(ContinuousLinearMap.apply ℂ (Cn n) v).map_tsum hsum.summable]
  have hterm (m : ℕ) :
      (ContinuousLinearMap.apply ℂ (Cn n) v) (((Nat.factorial m : ℂ)⁻¹) • A_c ^ m) =
        (((Nat.factorial m : ℂ)⁻¹) * c ^ m) • v := by
    simp [hpow m, smul_smul]
  simp_rw [hterm]
  have hcsum : HasSum (fun m : ℕ ↦ ((Nat.factorial m : ℂ)⁻¹) * c ^ m) (Complex.exp c) := by
    simpa [smul_eq_mul, Complex.exp_eq_exp_ℂ] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c)
  rw [hcsum.summable.tsum_smul_const v, hcsum.tsum_eq]

theorem expGL_smul_apply_of_eigen {A : Module.End ℂ (Cn n)} {v : Cn n} {c : ℂ}
    (hv : A v = c • v) (t : ℝ) :
    (expGL (t • A)).1 v = Complex.exp ((t : ℂ) * c) • v := by
  refine expGL_apply_of_eigen ?_
  change ((t : ℂ) • A) v = ((t : ℂ) * c) • v
  rw [LinearMap.smul_apply, hv, smul_smul]

theorem expGL_smul_apply_of_real_eigen {A : Module.End ℂ (Cn n)} {v : Cn n} {r : ℝ}
    (hv : A v = (r : ℂ) • v) (t : ℝ) :
    (expGL (t • A)).1 v = (Real.exp (t * r) : ℂ) • v := by
  rw [expGL_smul_apply_of_eigen hv t, ← Complex.ofReal_mul, Complex.ofReal_exp]

theorem hermitianEnd_isSymmetric (H : HermitianEnd n) : H.1.IsSymmetric := fun x y ↦ by
  rw [← LinearMap.adjoint_inner_right, H.2]

theorem hermitian_of_orthonormalBasis_real_eigen (b : OrthonormalBasis (Fin n) ℂ (Cn n))
    (r : Fin n → ℝ) {T : Module.End ℂ (Cn n)}
    (hT : ∀ i : Fin n, T (b i) = (r i : ℂ) • b i) :
    LinearMap.adjoint T = T := by
  refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [LinearMap.adjoint_inner_right]
  have hx : x = ∑ i : Fin n, ⟪b i, x⟫_ℂ • b i := (b.sum_repr' x).symm
  have hy : y = ∑ j : Fin n, ⟪b j, y⟫_ℂ • b j := (b.sum_repr' y).symm
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hT]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [mul_comm]
  · simp [b.orthonormal.2 hij]

theorem exists_monotone_eigenbasis (H : HermitianEnd n) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (ev : Fin n → ℝ),
      Monotone ev ∧ ∀ i : Fin n, H.1 (b i) = (ev i : ℂ) • b i := by
  have hSym := hermitianEnd_isSymmetric H
  have hn : Module.finrank ℂ (Cn n) = n := finrank_euclideanSpace_fin
  let eb := hSym.eigenvectorBasis hn
  let ev₀ := hSym.eigenvalues hn
  let b : OrthonormalBasis (Fin n) ℂ (Cn n) := eb.reindex Fin.revPerm
  let ev : Fin n → ℝ := fun i ↦ ev₀ (Fin.rev i)
  refine ⟨b, ev, fun i j hij ↦ hSym.eigenvalues_antitone hn (Fin.rev_le_rev.mpr hij), fun i ↦ ?_⟩
  rw [OrthonormalBasis.reindex_apply]
  exact hSym.apply_eigenvectorBasis hn (Fin.rev i)

/-! ### 2. Gram–Schmidt Lower-Triangular Iwasawa Decomposition -/

theorem exists_unitary_mul_lowerTriangular (b : OrthonormalBasis (Fin n) ℂ (Cn n))
    (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) :
    ∃ k ∈ UnitarySubgroup n, ∃ bOp : LinearMap.GeneralLinearGroup ℂ (Cn n),
      g = k * bOp ∧ ∀ i j : Fin n, i < j → ⟪b i, bOp.1 (b j)⟫_ℂ = 0 := by
  let f : Fin n → Cn n := fun j ↦ g.1 (b (Fin.rev j))
  let hn : Module.finrank ℂ (Cn n) = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  let w := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℂ) hn f
  let U : Cn n ≃ₗᵢ[ℂ] Cn n := b.equiv w Fin.revPerm
  let k : LinearMap.GeneralLinearGroup ℂ (Cn n) :=
    LinearMap.GeneralLinearGroup.ofLinearEquiv U.toLinearEquiv
  have hk : k ∈ UnitarySubgroup n :=
    (mem_unitarySubgroup_iff_forall_inner k).mpr fun x y ↦ U.inner_map_map x y
  refine ⟨k, hk, k⁻¹ * g, by simp, fun i j hij ↦ ?_⟩
  have hk_bi : k.1 (b i) = w (Fin.rev i) := b.equiv_apply_basis w Fin.revPerm i
  calc
    ⟪b i, (k⁻¹ * g).1 (b j)⟫_ℂ
        = ⟪b i, (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 (g.1 (b j))⟫_ℂ := rfl
    _ = ⟪b i, LinearMap.adjoint k.1 (g.1 (b j))⟫_ℂ := by
          rw [adjoint_eq_inv_of_mem_unitarySubgroup hk]
    _ = ⟪k.1 (b i), g.1 (b j)⟫_ℂ := LinearMap.adjoint_inner_right k.1 (b i) (g.1 (b j))
    _ = ⟪w (Fin.rev i), f (Fin.rev j)⟫_ℂ := by simp [hk_bi, f]
    _ = 0 := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hn f
          (Fin.rev_lt_rev.mpr hij)

theorem lowerTriangular_inv {b : OrthonormalBasis (Fin n) ℂ (Cn n)}
    {bOp : LinearMap.GeneralLinearGroup ℂ (Cn n)}
    (hbOp : ∀ i j : Fin n, i < j → ⟪b i, bOp.1 (b j)⟫_ℂ = 0) :
    ∀ i j : Fin n, i < j →
      ⟪b i, (bOp⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 (b j)⟫_ℂ = 0 := by
  intro i j hij
  let S : Submodule ℂ (Cn n) := Submodule.span ℂ ((fun k : Fin n ↦ b k) '' Set.Ici j)
  have hmem_iff (x : Cn n) : x ∈ S ↔ ∀ m : Fin n, m < j → ⟪b m, x⟫_ℂ = 0 := by
    constructor
    · intro hx m hm
      induction hx using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨k, hk, rfl⟩
        exact b.orthonormal.2 (ne_of_lt (lt_of_lt_of_le hm hk))
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [inner_add_right, ih1, ih2, add_zero]
      | smul c _ _ ih => rw [inner_smul_right, ih, mul_zero]
    · intro hzero
      rw [← b.sum_repr' x]
      refine Submodule.sum_mem S fun k _ ↦ ?_
      by_cases hkj : j ≤ k
      · exact Submodule.smul_mem S _ (Submodule.subset_span ⟨k, hkj, rfl⟩)
      · rw [hzero k (lt_of_not_ge hkj), zero_smul]
        exact S.zero_mem
  have hmap_le : Submodule.map bOp.1 S ≤ S := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact (hmem_iff _).mpr fun m hm ↦ hbOp m k (lt_of_lt_of_le hm hk)
  have hfin : Module.finrank ℂ (Submodule.map bOp.1 S) = Module.finrank ℂ S :=
    (S.equivMapOfInjective bOp.1 bOp.toLinearEquiv.injective).finrank_eq.symm
  have hbj_mem : b j ∈ Submodule.map bOp.1 S := by
    rw [Submodule.eq_of_le_of_finrank_eq hmap_le hfin]
    exact Submodule.subset_span ⟨j, Set.mem_Ici.mpr le_rfl, rfl⟩
  rcases hbj_mem with ⟨y, hyS, hy_eq⟩
  have hy_inv : (bOp⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 (b j) = y := by
    rw [← hy_eq]
    exact bOp.toLinearEquiv.symm_apply_apply y
  rw [hy_inv]
  exact (hmem_iff y).mp hyS i hij

/-! ### 3. Block-Diagonal Asymptotics of Conjugated Flows -/

section BlockDiag

/-- Block-diagonal part of `bOp` with respect to the orthonormal basis `b` and eigenvalue map
`ev`, obtained by zeroing out matrix entries where `ev i ≠ ev j`. -/
def blockDiagOp (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (ev : Fin n → ℝ)
    (bOp : LinearMap.GeneralLinearGroup ℂ (Cn n)) : Module.End ℂ (Cn n) :=
  b.toBasis.constr ℂ fun j ↦
    ∑ i : Fin n,
      (@ite _ (ev i = ev j) (Classical.propDecidable _) ⟪b i, bOp.1 (b j)⟫_ℂ 0) • b i

theorem blockDiagOp_def (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (ev : Fin n → ℝ)
    (bOp : LinearMap.GeneralLinearGroup ℂ (Cn n)) :
    blockDiagOp b ev bOp =
      b.toBasis.constr ℂ fun j ↦
        ∑ i : Fin n,
          (@ite _ (ev i = ev j) (Classical.propDecidable _) ⟪b i, bOp.1 (b j)⟫_ℂ 0) • b i :=
  (rfl)

theorem blockDiagOp_apply_basis (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (ev : Fin n → ℝ)
    (bOp : LinearMap.GeneralLinearGroup ℂ (Cn n)) (j : Fin n) :
    blockDiagOp b ev bOp (b j) =
      ∑ i : Fin n,
        (@ite _ (ev i = ev j) (Classical.propDecidable _) ⟪b i, bOp.1 (b j)⟫_ℂ 0) • b i := by
  rw [blockDiagOp_def]
  change (b.toBasis.constr ℂ _) (b.toBasis j) = _
  simp

theorem inner_blockDiagOp_apply_basis_of_eq (b : OrthonormalBasis (Fin n) ℂ (Cn n))
    (ev : Fin n → ℝ) (bOp : LinearMap.GeneralLinearGroup ℂ (Cn n)) {i j : Fin n}
    (hij : ev i = ev j) :
    ⟪b i, blockDiagOp b ev bOp (b j)⟫_ℂ = ⟪b i, bOp.1 (b j)⟫_ℂ := by
  rw [blockDiagOp_apply_basis, inner_sum, Finset.sum_eq_single i]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h), inner_smul_right, b.inner_eq_one, mul_one]
  · intro m _ hm
    split_ifs <;> simp [inner_smul_right, b.orthonormal.2 (Ne.symm hm)]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

theorem inner_blockDiagOp_apply_basis_of_ne (b : OrthonormalBasis (Fin n) ℂ (Cn n))
    (ev : Fin n → ℝ) (bOp : LinearMap.GeneralLinearGroup ℂ (Cn n)) {i j : Fin n}
    (hij : ev i ≠ ev j) :
    ⟪b i, blockDiagOp b ev bOp (b j)⟫_ℂ = 0 := by
  rw [blockDiagOp_apply_basis, inner_sum, Finset.sum_eq_single i]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_smul, inner_zero_right]
  · intro m _ hm
    split_ifs <;> simp [inner_smul_right, b.orthonormal.2 (Ne.symm hm)]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

end BlockDiag

theorem exists_gl_eq_blockDiagOp {b : OrthonormalBasis (Fin n) ℂ (Cn n)} {ev : Fin n → ℝ}
    {bOp : LinearMap.GeneralLinearGroup ℂ (Cn n)}
    (hbOp : ∀ i j : Fin n, i < j → ⟪b i, bOp.1 (b j)⟫_ℂ = 0) :
    ∃ b0 : LinearMap.GeneralLinearGroup ℂ (Cn n), b0.1 = blockDiagOp b ev bOp := by
  let T := blockDiagOp b ev bOp
  let M : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b.toBasis b.toBasis bOp.1
  let M0 : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b.toBasis b.toBasis T
  have hM (i j : Fin n) : M i j = ⟪b i, bOp.1 (b j)⟫_ℂ := by
    simp [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
  have hM0 (i j : Fin n) : M0 i j = ⟪b i, T (b j)⟫_ℂ := by
    simp [M0, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
  have hMT_tri : M.transpose.IsUpperTriangular := fun i j hij ↦ by
    rw [Matrix.transpose_apply, hM]; exact hbOp j i hij
  have hM0T_tri : M0.transpose.IsUpperTriangular := fun i j hij ↦ by
    rw [Matrix.transpose_apply, hM0]
    by_cases hev : ev j = ev i
    · rw [inner_blockDiagOp_apply_basis_of_eq b ev bOp hev]; exact hbOp j i hij
    · exact inner_blockDiagOp_apply_basis_of_ne b ev bOp hev
  have hdet_eq : LinearMap.det T = LinearMap.det bOp.1 := by
    rw [← LinearMap.det_toMatrix b.toBasis T, ← LinearMap.det_toMatrix b.toBasis bOp.1]
    change M0.det = M.det
    rw [← Matrix.det_transpose M0, ← Matrix.det_transpose M,
      Matrix.det_of_isUpperTriangular hM0T_tri, Matrix.det_of_isUpperTriangular hMT_tri]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Matrix.transpose_apply, hM0, hM]
    exact inner_blockDiagOp_apply_basis_of_eq b ev bOp rfl
  have hunit_bOp : IsUnit (LinearMap.det bOp.1) :=
    (LinearMap.isUnit_iff_isUnit_det bOp.1).mp bOp.isUnit
  exact ⟨((LinearMap.isUnit_iff_isUnit_det T).mpr (hdet_eq ▸ hunit_bOp)).unit, rfl⟩

theorem blockDiagOp_commute_hermitian {B : HermitianEnd n}
    {b : OrthonormalBasis (Fin n) ℂ (Cn n)} {ev : Fin n → ℝ}
    (hb : ∀ i : Fin n, B.1 (b i) = (ev i : ℂ) • b i)
    (bOp : LinearMap.GeneralLinearGroup ℂ (Cn n)) :
    blockDiagOp b ev bOp * B.1 = B.1 * blockDiagOp b ev bOp := by
  refine b.toBasis.ext fun j ↦ ext_inner_left ℂ fun i' ↦ ?_
  rw [← b.sum_repr' i', sum_inner]
  conv_rhs => rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, inner_smul_left]
  congr 1
  have hL : ⟪b i, (blockDiagOp b ev bOp * B.1) (b j)⟫_ℂ =
      (ev j : ℂ) * ⟪b i, blockDiagOp b ev bOp (b j)⟫_ℂ := by
    change ⟪b i, blockDiagOp b ev bOp (B.1 (b j))⟫_ℂ = _
    rw [hb j, map_smul, inner_smul_right]
  have hR : ⟪b i, (B.1 * blockDiagOp b ev bOp) (b j)⟫_ℂ =
      (ev i : ℂ) * ⟪b i, blockDiagOp b ev bOp (b j)⟫_ℂ := by
    change ⟪b i, B.1 (blockDiagOp b ev bOp (b j))⟫_ℂ = _
    rw [← B.2, LinearMap.adjoint_inner_right, hb i, inner_smul_left]
    simp
  change ⟪b i, (blockDiagOp b ev bOp * B.1) (b j)⟫_ℂ =
    ⟪b i, (B.1 * blockDiagOp b ev bOp) (b j)⟫_ℂ
  rw [hL, hR]
  by_cases hev : ev i = ev j
  · rw [hev]
  · rw [inner_blockDiagOp_apply_basis_of_ne b ev bOp hev, mul_zero, mul_zero]

private theorem inner_expGL_conj_apply_basis {B : HermitianEnd n}
    {b : OrthonormalBasis (Fin n) ℂ (Cn n)} {ev : Fin n → ℝ}
    (hb : ∀ i : Fin n, B.1 (b i) = (ev i : ℂ) • b i)
    (bOp : LinearMap.GeneralLinearGroup ℂ (Cn n)) (t : ℝ) (i j : Fin n) :
    ⟪b i, (expGL (t • B.1) * bOp * expGL (-t • B.1)).1 (b j)⟫_ℂ =
      (Real.exp (t * (ev i - ev j)) : ℂ) * ⟪b i, bOp.1 (b j)⟫_ℂ := by
  have hL : (expGL (-t • B.1)).1 (b j) = (Real.exp (-t * ev j) : ℂ) • b j :=
    expGL_smul_apply_of_real_eigen (hb j) (-t)
  have hR : ⟪b i, (expGL (t • B.1)).1 (bOp.1 (b j))⟫_ℂ =
      (Real.exp (t * ev i) : ℂ) * ⟪b i, bOp.1 (b j)⟫_ℂ := by
    conv_lhs => rhs; arg 2; rw [(b.sum_repr' (bOp.1 (b j))).symm]
    rw [map_sum, inner_sum]
    simp_rw [map_smul, expGL_smul_apply_of_real_eigen (hb _) t, inner_smul_right]
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · exact fun k _ hk ↦ by simp [b.orthonormal.2 (Ne.symm hk)]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  change ⟪b i, (expGL (t • B.1)).1 (bOp.1 ((expGL (-t • B.1)).1 (b j)))⟫_ℂ = _
  rw [hL, map_smul, map_smul, inner_smul_right, hR, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add]
  congr 3
  ring

theorem tendsto_expGL_conj_atBot {B : HermitianEnd n}
    {b : OrthonormalBasis (Fin n) ℂ (Cn n)} {ev : Fin n → ℝ}
    (hev : Monotone ev) (hb : ∀ i : Fin n, B.1 (b i) = (ev i : ℂ) • b i)
    {bOp b0 : LinearMap.GeneralLinearGroup ℂ (Cn n)}
    (hbOp : ∀ i j : Fin n, i < j → ⟪b i, bOp.1 (b j)⟫_ℂ = 0)
    (hb0 : b0.1 = blockDiagOp b ev bOp) :
    Filter.Tendsto
      (fun t : ℝ ↦
        LinearMap.toContinuousLinearMap (expGL (t • B.1) * bOp * expGL (-t • B.1)).1)
      Filter.atBot (nhds (LinearMap.toContinuousLinearMap b0.1)) := by
  let Ψ : (Fin n → Fin n → ℂ) →ₗ[ℂ] Module.End ℂ (Cn n) :=
    { toFun := fun M ↦ b.toBasis.constr ℂ fun j ↦ ∑ i : Fin n, M i j • b i
      map_add' := fun M₁ M₂ ↦ b.toBasis.ext fun j ↦ by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M ↦ b.toBasis.ext fun j ↦ by
        simp [Finset.smul_sum, smul_smul] }
  let Φ : (Fin n → Fin n → ℂ) →ₗ[ℂ] (Cn n →L[ℂ] Cn n) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Ψ
  have hΦ_apply (T : Module.End ℂ (Cn n)) :
      Φ (fun i j ↦ ⟪b i, T (b j)⟫_ℂ) = LinearMap.toContinuousLinearMap T := by
    apply ContinuousLinearMap.ext
    intro x
    change (b.toBasis.constr ℂ fun j ↦ ∑ i : Fin n, ⟪b i, T (b j)⟫_ℂ • b i) x = T x
    congr 1
    exact b.toBasis.ext fun j ↦ by simp [b.sum_repr']
  have hentry (i j : Fin n) :
      Filter.Tendsto
        (fun t : ℝ ↦ ⟪b i, (expGL (t • B.1) * bOp * expGL (-t • B.1)).1 (b j)⟫_ℂ)
        Filter.atBot (nhds ⟪b i, b0.1 (b j)⟫_ℂ) := by
    simp_rw [inner_expGL_conj_apply_basis hb bOp]
    rw [hb0]
    by_cases hij : i < j
    · have h0 : ⟪b i, bOp.1 (b j)⟫_ℂ = 0 := hbOp i j hij
      have h0' : ⟪b i, blockDiagOp b ev bOp (b j)⟫_ℂ = 0 := by
        by_cases he : ev i = ev j
        · rw [inner_blockDiagOp_apply_basis_of_eq b ev bOp he, h0]
        · exact inner_blockDiagOp_apply_basis_of_ne b ev bOp he
      rw [h0, h0']
      simp only [mul_zero]
      exact tendsto_const_nhds
    · by_cases he : ev i = ev j
      · rw [inner_blockDiagOp_apply_basis_of_eq b ev bOp he]; simp [he]
      · rw [inner_blockDiagOp_apply_basis_of_ne b ev bOp he]
        have hpos : 0 < ev i - ev j :=
          sub_pos.mpr (lt_of_le_of_ne (hev (le_of_not_gt hij)) (Ne.symm he))
        have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (t * (ev i - ev j)))
            Filter.atBot (nhds 0) :=
          Real.tendsto_exp_atBot.comp (Filter.Tendsto.atBot_mul_const hpos Filter.tendsto_id)
        simpa using ((Complex.continuous_ofReal.tendsto 0 |>.comp hexp).mul_const
          ⟪b i, bOp.1 (b j)⟫_ℂ)
  have hM : Filter.Tendsto
      (fun t : ℝ ↦ fun i j : Fin n ↦
        ⟪b i, (expGL (t • B.1) * bOp * expGL (-t • B.1)).1 (b j)⟫_ℂ)
      Filter.atBot (nhds (fun i j : Fin n ↦ ⟪b i, b0.1 (b j)⟫_ℂ)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hentry i j
  have hcomp : Filter.Tendsto
      (fun t : ℝ ↦ Φ (fun i j : Fin n ↦
        ⟪b i, (expGL (t • B.1) * bOp * expGL (-t • B.1)).1 (b j)⟫_ℂ))
      Filter.atBot (nhds (Φ (fun i j : Fin n ↦ ⟪b i, b0.1 (b j)⟫_ℂ))) :=
    (Φ.continuous_of_finiteDimensional.tendsto _).comp hM
  simpa only [hΦ_apply] using hcomp

theorem tendsto_expGL_conj_inv_atBot {B : HermitianEnd n}
    {b : OrthonormalBasis (Fin n) ℂ (Cn n)} {ev : Fin n → ℝ}
    (hev : Monotone ev) (hb : ∀ i : Fin n, B.1 (b i) = (ev i : ℂ) • b i)
    {bOp b0 : LinearMap.GeneralLinearGroup ℂ (Cn n)}
    (hbOp : ∀ i j : Fin n, i < j → ⟪b i, bOp.1 (b j)⟫_ℂ = 0)
    (hb0 : b0.1 = blockDiagOp b ev bOp) :
    Filter.Tendsto
      (fun t : ℝ ↦
        LinearMap.toContinuousLinearMap
          (((expGL (t • B.1) * bOp * expGL (-t • B.1))⁻¹ :
            LinearMap.GeneralLinearGroup ℂ (Cn n)).1))
      Filter.atBot (nhds (LinearMap.toContinuousLinearMap (b0⁻¹ :
        LinearMap.GeneralLinearGroup ℂ (Cn n)).1)) := by
  have hbOp_inv := lowerTriangular_inv hbOp
  obtain ⟨b0_inv, hb0_inv⟩ := exists_gl_eq_blockDiagOp (ev := ev) hbOp_inv
  have hlim_inv := tendsto_expGL_conj_atBot hev hb hbOp_inv hb0_inv
  have hlim := tendsto_expGL_conj_atBot hev hb hbOp hb0
  have heq_t (t : ℝ) :
      (expGL (t • B.1) * bOp * expGL (-t • B.1))⁻¹ =
        expGL (t • B.1) * bOp⁻¹ * expGL (-t • B.1) := by
    have h1 : expGL (-t • B.1) = (expGL (t • B.1))⁻¹ := by
      rw [neg_smul, expGL_neg]
    rw [h1, mul_inv_rev, mul_inv_rev, inv_inv]
    group
  have hprod := hlim_inv.mul hlim
  have hid :
      (fun t : ℝ ↦
          LinearMap.toContinuousLinearMap (expGL (t • B.1) * bOp⁻¹ * expGL (-t • B.1)).1 *
            LinearMap.toContinuousLinearMap (expGL (t • B.1) * bOp * expGL (-t • B.1)).1) =
        fun _ ↦ 1 := by
    funext t
    rw [← heq_t t]
    apply ContinuousLinearMap.ext
    intro x
    change (((expGL (t • B.1) * bOp * expGL (-t • B.1))⁻¹) *
      (expGL (t • B.1) * bOp * expGL (-t • B.1))).1 x = x
    rw [inv_mul_cancel]
    rfl
  rw [hid] at hprod
  have hmul_eq : LinearMap.toContinuousLinearMap b0_inv.1 *
      LinearMap.toContinuousLinearMap b0.1 = 1 :=
    tendsto_nhds_unique hprod tendsto_const_nhds
  have hb0_inv_eq : b0_inv = b0⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    exact Units.ext (LinearMap.ext fun x ↦ by simpa using DFunLike.congr_fun hmul_eq x)
  rw [← hb0_inv_eq]
  simpa only [heq_t] using hlim_inv

private theorem continuous_algSpace_of_clm (μ : AlgSpace n) :
    Continuous (fun p : (Cn n →L[ℂ] Cn n) × (Cn n →L[ℂ] Cn n) ↦
      AlgSpace.mk (LinearMap.mk₂ ℂ
        (fun x y ↦ p.1 (μ (p.2 x) (p.2 y)))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))) := by
  let L : (Fin n → Fin n → Cn n) →ₗ[ℂ] AlgSpace n :=
    { toFun := fun M ↦
        ⟨LinearMap.mk₂ ℂ
          (fun x y ↦ ∑ i : Fin n, ∑ j : Fin n,
            (⟪stdBasis n i, x⟫_ℂ * ⟪stdBasis n j, y⟫_ℂ) • M i j)
          (fun _ _ _ ↦ by simp [inner_add_right, add_mul, add_smul, Finset.sum_add_distrib])
          (fun _ _ _ ↦ by simp [inner_smul_right, mul_assoc, ← smul_smul, ← Finset.smul_sum])
          (fun x y₁ y₂ ↦ by
            simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib])
          (fun _ _ _ ↦ by
            simp [inner_smul_right, mul_left_comm, ← smul_smul, ← Finset.smul_sum])⟩
      map_add' := fun _ _ ↦ AlgSpace.ext fun _ _ ↦ by simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ AlgSpace.ext fun _ _ ↦ by
        simp [Finset.smul_sum, smul_smul, mul_comm] }
  have heval (p : (Cn n →L[ℂ] Cn n) × (Cn n →L[ℂ] Cn n)) :
      AlgSpace.mk (LinearMap.mk₂ ℂ (fun x y ↦ p.1 (μ (p.2 x) (p.2 y)))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) =
        L (fun i j ↦ p.1 (μ (p.2 (stdBasis n i)) (p.2 (stdBasis n j)))) := by
    refine AlgSpace.ext fun x y ↦ ?_
    dsimp only [L]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply]
    conv_lhs => rw [← (stdBasis n).sum_repr' x, ← (stdBasis n).sum_repr' y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_comm]
  have hbilin : Continuous (fun q : Cn n × Cn n ↦ μ q.1 q.2) := by
    let B : (Fin n → Fin n → ℂ) →ₗ[ℂ] Cn n :=
      { toFun := fun M ↦ ∑ i : Fin n, ∑ j : Fin n, M i j • μ (stdBasis n i) (stdBasis n j)
        map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
    have hrep (q : Cn n × Cn n) : μ q.1 q.2 =
        B (fun i j ↦ ⟪stdBasis n i, q.1⟫_ℂ * ⟪stdBasis n j, q.2⟫_ℂ) := by
      conv_lhs => rw [← (stdBasis n).sum_repr' q.1, ← (stdBasis n).sum_repr' q.2]
      change (μ.toBilin (∑ i : Fin n, ⟪stdBasis n i, q.1⟫_ℂ • stdBasis n i))
          (∑ j : Fin n, ⟪stdBasis n j, q.2⟫_ℂ • stdBasis n j) =
        ∑ i : Fin n, ∑ j : Fin n,
          (⟪stdBasis n i, q.1⟫_ℂ * ⟪stdBasis n j, q.2⟫_ℂ) • μ (stdBasis n i) (stdBasis n j)
      simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_smul,
        mul_comm ⟪stdBasis n _, q.2⟫_ℂ]
      exact Finset.sum_comm
    simp_rw [hrep]
    refine B.continuous_of_finiteDimensional.comp (continuous_pi fun _ ↦ continuous_pi fun _ ↦ ?_)
    exact (continuous_inner.comp (continuous_const.prodMk continuous_fst)).mul
      (continuous_inner.comp (continuous_const.prodMk continuous_snd))
  have hcomp : Continuous (fun p : (Cn n →L[ℂ] Cn n) × (Cn n →L[ℂ] Cn n) ↦
      fun i j : Fin n ↦ p.1 (μ (p.2 (stdBasis n i)) (p.2 (stdBasis n j)))) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hp2 (k : Fin n) : Continuous (fun p : (Cn n →L[ℂ] Cn n) × (Cn n →L[ℂ] Cn n) ↦
        p.2 (stdBasis n k)) :=
      (ContinuousLinearMap.apply ℂ (Cn n) (stdBasis n k)).continuous.comp continuous_snd
    exact isBoundedBilinearMap_apply.continuous.comp
      (continuous_fst.prodMk (hbilin.comp ((hp2 i).prodMk (hp2 j))))
  simpa [Function.comp_def, heval] using L.continuous_of_finiteDimensional.comp hcomp

theorem tendsto_expGL_conj_smul_algSpace {B : HermitianEnd n}
    {b : OrthonormalBasis (Fin n) ℂ (Cn n)} {ev : Fin n → ℝ}
    (hev : Monotone ev) (hb : ∀ i : Fin n, B.1 (b i) = (ev i : ℂ) • b i)
    {bOp b0 : LinearMap.GeneralLinearGroup ℂ (Cn n)}
    (hbOp : ∀ i j : Fin n, i < j → ⟪b i, bOp.1 (b j)⟫_ℂ = 0)
    (hb0 : b0.1 = blockDiagOp b ev bOp) (ν : AlgSpace n) :
    Filter.Tendsto (fun t : ℝ ↦ (expGL (t • B.1) * bOp * expGL (-t • B.1)) • ν)
      Filter.atBot (nhds (b0 • ν)) := by
  have h1 := tendsto_expGL_conj_atBot hev hb hbOp hb0
  have h2 := tendsto_expGL_conj_inv_atBot hev hb hbOp hb0
  have hact (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) :
      AlgSpace.mk (LinearMap.mk₂ ℂ
        (fun x y ↦ (LinearMap.toContinuousLinearMap g.1)
          (ν ((LinearMap.toContinuousLinearMap (g⁻¹ :
            LinearMap.GeneralLinearGroup ℂ (Cn n)).1) x)
            ((LinearMap.toContinuousLinearMap (g⁻¹ :
              LinearMap.GeneralLinearGroup ℂ (Cn n)).1) y)))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) = g • ν :=
    AlgSpace.ext fun _ _ ↦ rfl
  have hres := ((continuous_algSpace_of_clm ν).tendsto _).comp (h1.prodMk_nhds h2)
  rw [hact b0] at hres
  exact hres.congr (fun t ↦ hact _)

/-! ### 4. Weight Decomposition, Log-Norm Convexity, and Rigidity -/

/-- Squared magnitude `‖⟪ν (b i) (b j), b k⟫_ℂ‖ ^ 2` of the `(i, j, k)` structure-constant
entry of `ν` with respect to the orthonormal basis `b`. -/
def eigenWeight (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (ν : AlgSpace n)
    (i j k : Fin n) : ℝ :=
  ‖⟪ν (b i) (b j), b k⟫_ℂ‖ ^ 2

theorem eigenWeight_def (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (ν : AlgSpace n)
    (i j k : Fin n) :
    eigenWeight b ν i j k = ‖⟪ν (b i) (b j), b k⟫_ℂ‖ ^ 2 :=
  (rfl)

theorem eigenWeight_nonneg (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (ν : AlgSpace n)
    (i j k : Fin n) : 0 ≤ eigenWeight b ν i j k :=
  sq_nonneg _

/-- Exponential weight `ev k - ev i - ev j` of the `(i, j, k)` basis component under a
Hermitian endomorphism with eigenvalues `ev`. -/
def eigenWeightExp (ev : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  ev k - ev i - ev j

theorem eigenWeightExp_def (ev : Fin n → ℝ) (i j k : Fin n) :
    eigenWeightExp ev i j k = ev k - ev i - ev j :=
  (rfl)

theorem inner_expGL_smul_basis {H : HermitianEnd n}
    {b : OrthonormalBasis (Fin n) ℂ (Cn n)} {ev : Fin n → ℝ}
    (hb : ∀ i : Fin n, H.1 (b i) = (ev i : ℂ) • b i)
    (ν : AlgSpace n) (t : ℝ) (i j k : Fin n) :
    ⟪(expGL (t • H.1) • ν) (b i) (b j), b k⟫_ℂ =
      (Real.exp (t * eigenWeightExp ev i j k) : ℂ) * ⟪ν (b i) (b j), b k⟫_ℂ := by
  have hinv (m : Fin n) :
      (expGL (t • H.1)).toLinearEquiv.symm (b m) = (Real.exp (-t * ev m) : ℂ) • b m := by
    have he := expGL_neg (t • H.1)
    rw [← neg_smul t H.1] at he
    change ((expGL (t • H.1))⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 (b m) = _
    rw [← he]
    exact expGL_smul_apply_of_real_eigen (hb m) (-t)
  have hk_inner : ⟪(expGL (t • H.1)).1 (ν (b i) (b j)), b k⟫_ℂ =
      (Real.exp (t * ev k) : ℂ) * ⟪ν (b i) (b j), b k⟫_ℂ := by
    have hexp_rep : (expGL (t • H.1)).1 (ν (b i) (b j)) =
        ∑ m : Fin n, (⟪b m, ν (b i) (b j)⟫_ℂ * (Real.exp (t * ev m) : ℂ)) • b m := by
      conv_lhs => rw [← b.sum_repr' (ν (b i) (b j))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, expGL_smul_apply_of_real_eigen (hb m) t, smul_smul]
    rw [hexp_rep, sum_inner, Finset.sum_eq_single k]
    · rw [inner_smul_left, b.inner_eq_one, mul_one, map_mul, starRingEnd_apply,
        Complex.star_def, Complex.conj_ofReal, inner_conj_symm, mul_comm]
    · exact fun m _ hm ↦ by simp [inner_smul_left, b.orthonormal.2 hm]
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  rw [gl_smul_algSpace_apply, hinv i, hinv j, AlgSpace.map_smul_left, AlgSpace.map_smul_right]
  change ⟪(expGL (t • H.1)).1 ((Real.exp (-t * ev i) : ℂ) •
      ((Real.exp (-t * ev j) : ℂ) • ν (b i) (b j))), b k⟫_ℂ = _
  rw [map_smul, map_smul, inner_smul_left, inner_smul_left, hk_inner]
  rw [starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Real.exp_add, ← Real.exp_add]
  congr 3
  rw [eigenWeightExp_def]
  ring

theorem norm_sq_expGL_smul {H : HermitianEnd n}
    {b : OrthonormalBasis (Fin n) ℂ (Cn n)} {ev : Fin n → ℝ}
    (hb : ∀ i : Fin n, H.1 (b i) = (ev i : ℂ) • b i)
    (ν : AlgSpace n) (t : ℝ) :
    ‖expGL (t • H.1) • ν‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        eigenWeight b ν i j k * Real.exp (2 * t * eigenWeightExp ev i j k) := by
  have h1 : ‖expGL (t • H.1) • ν‖ ^ 2 = (⟪expGL (t • H.1) • ν, expGL (t • H.1) • ν⟫_ℂ).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [h1, inner_algSpace_eq_sum_orthonormalBasis b, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
    inner_expGL_smul_basis hb ν t i j k, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, eigenWeight_def]
  ring_nf

theorem hasDerivAt_log_norm_sq_expGL (H : HermitianEnd n) {ν : AlgSpace n} (hν : ν ≠ 0)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (‖expGL (s • H.1) • ν‖ ^ 2))
      ⟪momentMap n (Projectivization.mk ℂ (expGL (t • H.1) • ν)
        ((smul_ne_zero_iff_ne (expGL (t • H.1))).mpr hν)), H⟫_ℝ t := by
  let ν_t := expGL (t • H.1) • ν
  have hνt : ν_t ≠ 0 := (smul_ne_zero_iff_ne (expGL (t • H.1))).mpr hν
  have hrho := hasDerivAt_rhoNormSq_expGL ν_t H.1
  have hnorm_pos : ‖ν_t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hνt)
  have hlog := hrho.log (by simpa [rhoNormSq_def] using hnorm_pos)
  rw [← sub_self t] at hlog
  have hlin : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hshift := HasDerivAt.comp (h := fun s : ℝ ↦ s - t) t hlog hlin
  have hfun : (fun s : ℝ ↦ Real.log (rhoNormSq ν_t (expGL ((s - t) • H.1)))) =
      fun s : ℝ ↦ Real.log (‖expGL (s • H.1) • ν‖ ^ 2) := by
    funext s
    rw [rhoNormSq_def, ← mul_smul, ← expGL_add_smul, sub_add_cancel]
  have hval : (2 * (⟪lieAct H.1 ν_t, ν_t⟫_ℂ).re) / rhoNormSq ν_t 1 =
      ⟪momentMap n (Projectivization.mk ℂ ν_t hνt), H⟫_ℝ := by
    rw [rhoNormSq_def, one_smul, momentMap_mk hνt, inner_smul_left, inner_momentOpHerm]
    simp [div_eq_inv_mul]
  simp only [Function.comp_def, hfun, sub_self, zero_smul, expGL_zero, mul_one] at hshift
  rwa [hval] at hshift

theorem inner_momentMap_expGL_eq_ratio {H : HermitianEnd n}
    {b : OrthonormalBasis (Fin n) ℂ (Cn n)} {ev : Fin n → ℝ}
    (hb : ∀ i : Fin n, H.1 (b i) = (ev i : ℂ) • b i)
    {ν : AlgSpace n} (hν : ν ≠ 0) (t : ℝ) :
    ⟪momentMap n (Projectivization.mk ℂ (expGL (t • H.1) • ν)
      ((smul_ne_zero_iff_ne (expGL (t • H.1))).mpr hν)), H⟫_ℝ =
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        2 * eigenWeightExp ev i j k * eigenWeight b ν i j k *
          Real.exp (2 * t * eigenWeightExp ev i j k)) /
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          eigenWeight b ν i j k * Real.exp (2 * t * eigenWeightExp ev i j k)) := by
  have h1 := hasDerivAt_log_norm_sq_expGL H hν t
  have hsum :
      HasDerivAt
        (fun s : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          eigenWeight b ν i j k * Real.exp (2 * s * eigenWeightExp ev i j k))
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          2 * eigenWeightExp ev i j k * eigenWeight b ν i j k *
            Real.exp (2 * t * eigenWeightExp ev i j k)) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      HasDerivAt.fun_sum fun k _ ↦ ?_
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s * eigenWeightExp ev i j k)
        (2 * 1 * eigenWeightExp ev i j k) t :=
      ((hasDerivAt_id t).const_mul 2).mul_const (eigenWeightExp ev i j k)
    exact ((Real.hasDerivAt_exp _).comp t hlin).const_mul (eigenWeight b ν i j k) |>.congr_deriv
      (by ring)
  have hden_ne : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      eigenWeight b ν i j k * Real.exp (2 * t * eigenWeightExp ev i j k)) ≠ 0 := by
    rw [← norm_sq_expGL_smul hb ν t]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ((smul_ne_zero_iff_ne (expGL (t • H.1))).mpr hν))
  have h2 := hsum.log hden_ne
  have heq : (fun s : ℝ ↦ Real.log (‖expGL (s • H.1) • ν‖ ^ 2)) =
      fun s : ℝ ↦ Real.log (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        eigenWeight b ν i j k * Real.exp (2 * s * eigenWeightExp ev i j k)) := by
    funext s
    rw [norm_sq_expGL_smul hb ν s]
  rw [← heq] at h2
  exact h1.unique h2

private theorem nonneg_double_sum_identity {ι : Type*} [Fintype ι] (P a : ι → ℝ) :
    2 * ((∑ p : ι, P p) * (∑ p : ι, P p * a p ^ 2) - (∑ p : ι, P p * a p) ^ 2) =
      ∑ p : ι, ∑ q : ι, P p * P q * (a p - a q) ^ 2 := by
  have hterm (p q : ι) :
      P p * P q * (a p - a q) ^ 2 =
        (P p * a p ^ 2) * P q - 2 * ((P p * a p) * (P q * a q)) + P p * (P q * a q ^ 2) := by
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

private theorem hasDerivAt_inner_momentMap_expGL {H : HermitianEnd n}
    {b : OrthonormalBasis (Fin n) ℂ (Cn n)} {ev : Fin n → ℝ}
    (hb : ∀ i : Fin n, H.1 (b i) = (ev i : ℂ) • b i)
    {ν : AlgSpace n} (hν : ν ≠ 0) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ⟪momentMap n (Projectivization.mk ℂ (expGL (s • H.1) • ν)
        ((smul_ne_zero_iff_ne (expGL (s • H.1))).mpr hν)), H⟫_ℝ)
      (((∑ p : Fin n × Fin n × Fin n,
          eigenWeight b ν p.1 p.2.1 p.2.2 *
            Real.exp (2 * t * eigenWeightExp ev p.1 p.2.1 p.2.2) *
            (2 * eigenWeightExp ev p.1 p.2.1 p.2.2) ^ 2) *
        (∑ p : Fin n × Fin n × Fin n,
          eigenWeight b ν p.1 p.2.1 p.2.2 *
            Real.exp (2 * t * eigenWeightExp ev p.1 p.2.1 p.2.2)) -
        (∑ p : Fin n × Fin n × Fin n,
          eigenWeight b ν p.1 p.2.1 p.2.2 *
            Real.exp (2 * t * eigenWeightExp ev p.1 p.2.1 p.2.2) *
            (2 * eigenWeightExp ev p.1 p.2.1 p.2.2)) ^ 2) /
        (∑ p : Fin n × Fin n × Fin n,
          eigenWeight b ν p.1 p.2.1 p.2.2 *
            Real.exp (2 * t * eigenWeightExp ev p.1 p.2.1 p.2.2)) ^ 2) t := by
  let P (s : ℝ) (p : Fin n × Fin n × Fin n) : ℝ :=
    eigenWeight b ν p.1 p.2.1 p.2.2 * Real.exp (2 * s * eigenWeightExp ev p.1 p.2.1 p.2.2)
  let a (p : Fin n × Fin n × Fin n) : ℝ := 2 * eigenWeightExp ev p.1 p.2.1 p.2.2
  have hP (p : Fin n × Fin n × Fin n) : HasDerivAt (fun s ↦ P s p) (P t p * a p) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s * eigenWeightExp ev p.1 p.2.1 p.2.2)
        (2 * 1 * eigenWeightExp ev p.1 p.2.1 p.2.2) t :=
      ((hasDerivAt_id t).const_mul 2).mul_const (eigenWeightExp ev p.1 p.2.1 p.2.2)
    exact (((Real.hasDerivAt_exp _).comp t hlin).const_mul
      (eigenWeight b ν p.1 p.2.1 p.2.2)).congr_deriv (by simp only [P, a]; ring)
  have hS : HasDerivAt (fun s ↦ ∑ p, P s p) (∑ p, P t p * a p) t :=
    HasDerivAt.fun_sum fun p _ ↦ hP p
  have hS' : HasDerivAt (fun s ↦ ∑ p, P s p * a p) (∑ p, P t p * a p ^ 2) t := by
    refine HasDerivAt.fun_sum fun p _ ↦ ?_
    simpa [sq, mul_assoc] using (hP p).mul_const (a p)
  have hS_ne : (∑ p, P t p) ≠ 0 := by
    have hsum_eq : (∑ p : Fin n × Fin n × Fin n, P t p) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          eigenWeight b ν i j k * Real.exp (2 * t * eigenWeightExp ev i j k) := by
      simp [P, Fintype.sum_prod_type]
    rw [hsum_eq, ← norm_sq_expGL_smul hb ν t]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ((smul_ne_zero_iff_ne (expGL (t • H.1))).mpr hν))
  have hfun : (fun s : ℝ ↦ (∑ p, P s p * a p) / ∑ p, P s p) =
      fun s : ℝ ↦ ⟪momentMap n (Projectivization.mk ℂ (expGL (s • H.1) • ν)
        ((smul_ne_zero_iff_ne (expGL (s • H.1))).mpr hν)), H⟫_ℝ := by
    funext s
    rw [inner_momentMap_expGL_eq_ratio hb hν s]
    simp only [P, a, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have hquot : HasDerivAt (fun s ↦ (∑ p, P s p * a p) / ∑ p, P s p)
      (((∑ p, P t p * a p ^ 2) * (∑ p, P t p) - (∑ p, P t p * a p) ^ 2) /
        (∑ p, P t p) ^ 2) t := by
    refine (hS'.fun_div hS hS_ne).congr_deriv ?_
    field_simp [hS_ne]
  dsimp only [P, a] at hquot
  rwa [hfun] at hquot

theorem monotone_inner_momentMap_expGL (H : HermitianEnd n) {ν : AlgSpace n} (hν : ν ≠ 0) :
    Monotone (fun t : ℝ ↦ ⟪momentMap n (Projectivization.mk ℂ (expGL (t • H.1) • ν)
      ((smul_ne_zero_iff_ne (expGL (t • H.1))).mpr hν)), H⟫_ℝ) := by
  obtain ⟨b, ev, _, hb⟩ := exists_monotone_eigenbasis H
  refine monotone_of_deriv_nonneg
    (fun t ↦ (hasDerivAt_inner_momentMap_expGL hb hν t).differentiableAt) fun t ↦ ?_
  rw [(hasDerivAt_inner_momentMap_expGL hb hν t).deriv]
  refine div_nonneg ?_ (sq_nonneg _)
  let P (p : Fin n × Fin n × Fin n) : ℝ :=
    eigenWeight b ν p.1 p.2.1 p.2.2 * Real.exp (2 * t * eigenWeightExp ev p.1 p.2.1 p.2.2)
  let a (p : Fin n × Fin n × Fin n) : ℝ := 2 * eigenWeightExp ev p.1 p.2.1 p.2.2
  have h2 := nonneg_double_sum_identity P a
  have hnn : 0 ≤ ∑ p, ∑ q, P p * P q * (a p - a q) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (eigenWeight_nonneg _ _ _ _ _) (Real.exp_pos _).le)
        (mul_nonneg (eigenWeight_nonneg _ _ _ _ _) (Real.exp_pos _).le)) (sq_nonneg _)
  linarith

private theorem expGL_smul_eq_of_constant_weight {H : HermitianEnd n}
    {b : OrthonormalBasis (Fin n) ℂ (Cn n)} {ev : Fin n → ℝ}
    (hb : ∀ i : Fin n, H.1 (b i) = (ev i : ℂ) • b i)
    {ν : AlgSpace n} {c₀ : ℝ}
    (hc₀ : ∀ i j k : Fin n, eigenWeight b ν i j k ≠ 0 → eigenWeightExp ev i j k = c₀)
    (t : ℝ) :
    expGL (t • H.1) • ν = (Real.exp (t * c₀) : ℂ) • ν := by
  refine AlgSpace.ext fun x y ↦ ?_
  rw [← b.sum_repr' x, ← b.sum_repr' y]
  simp only [AlgSpace.map_smul_left, AlgSpace.map_smul_right, AlgSpace.smul_complex_apply,
    map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  refine ext_inner_right ℂ fun z ↦ ?_
  rw [← b.sum_repr' z, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, inner_smul_right]
  congr 1
  rw [inner_expGL_smul_basis hb ν t j i k, inner_smul_left, starRingEnd_apply, Complex.star_def,
    Complex.conj_ofReal]
  by_cases h0 : ⟪ν (b j) (b i), b k⟫_ℂ = 0
  · simp [h0]
  · have hw : eigenWeight b ν j i k ≠ 0 := by
      rw [eigenWeight_def]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
    rw [hc₀ j i k hw]

theorem eq_smul_exp_of_inner_momentMap_expGL_eq (H : HermitianEnd n) {ν : AlgSpace n}
    (hν : ν ≠ 0) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (heq :
      ⟪momentMap n (Projectivization.mk ℂ (expGL (t₀ • H.1) • ν)
          ((smul_ne_zero_iff_ne (expGL (t₀ • H.1))).mpr hν)), H⟫_ℝ =
        ⟪momentMap n (Projectivization.mk ℂ (expGL (t₁ • H.1) • ν)
          ((smul_ne_zero_iff_ne (expGL (t₁ • H.1))).mpr hν)), H⟫_ℝ) :
    ∃ c₀ : ℝ, ∀ t : ℝ, expGL (t • H.1) • ν = (Real.exp (t * c₀) : ℂ) • ν := by
  obtain ⟨b, ev, _, hb⟩ := exists_monotone_eigenbasis H
  let φ : ℝ → ℝ := fun t ↦ ⟪momentMap n (Projectivization.mk ℂ (expGL (t • H.1) • ν)
    ((smul_ne_zero_iff_ne (expGL (t • H.1))).mpr hν)), H⟫_ℝ
  have hmono : Monotone φ := monotone_inner_momentMap_expGL H hν
  have hconst : ∀ t ∈ Set.Ioo t₀ t₁, φ t = φ ((t₀ + t₁) / 2) := fun t htmem ↦ by
    have h1 := hmono htmem.1.le
    have h2 := hmono htmem.2.le
    have h3 : φ t₀ ≤ φ ((t₀ + t₁) / 2) := hmono (by linarith)
    have h4 : φ ((t₀ + t₁) / 2) ≤ φ t₁ := hmono (by linarith)
    linarith
  have hderiv_zero : HasDerivAt φ 0 ((t₀ + t₁) / 2) := by
    have hnhds : φ =ᶠ[nhds ((t₀ + t₁) / 2)] fun _ ↦ φ ((t₀ + t₁) / 2) :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hconst
    exact (hasDerivAt_const ((t₀ + t₁) / 2) (φ ((t₀ + t₁) / 2))).congr_of_eventuallyEq hnhds
  have hderiv := hasDerivAt_inner_momentMap_expGL hb hν ((t₀ + t₁) / 2)
  let tm := (t₀ + t₁) / 2
  have hnum0 :
      ((∑ p : Fin n × Fin n × Fin n,
          eigenWeight b ν p.1 p.2.1 p.2.2 *
            Real.exp (2 * tm * eigenWeightExp ev p.1 p.2.1 p.2.2) *
            (2 * eigenWeightExp ev p.1 p.2.1 p.2.2) ^ 2) *
        (∑ p : Fin n × Fin n × Fin n,
          eigenWeight b ν p.1 p.2.1 p.2.2 *
            Real.exp (2 * tm * eigenWeightExp ev p.1 p.2.1 p.2.2)) -
        (∑ p : Fin n × Fin n × Fin n,
          eigenWeight b ν p.1 p.2.1 p.2.2 *
            Real.exp (2 * tm * eigenWeightExp ev p.1 p.2.1 p.2.2) *
            (2 * eigenWeightExp ev p.1 p.2.1 p.2.2)) ^ 2) = 0 := by
    have hzero := hderiv.unique hderiv_zero
    have hden_pos : 0 < (∑ p : Fin n × Fin n × Fin n,
        eigenWeight b ν p.1 p.2.1 p.2.2 *
          Real.exp (2 * tm * eigenWeightExp ev p.1 p.2.1 p.2.2)) ^ 2 := by
      have hsum_eq : (∑ p : Fin n × Fin n × Fin n,
          eigenWeight b ν p.1 p.2.1 p.2.2 *
            Real.exp (2 * tm * eigenWeightExp ev p.1 p.2.1 p.2.2)) =
          ‖expGL (tm • H.1) • ν‖ ^ 2 := by
        rw [norm_sq_expGL_smul hb ν tm]
        simp [Fintype.sum_prod_type]
      rw [hsum_eq]
      positivity [norm_pos_iff.mpr ((smul_ne_zero_iff_ne (expGL (tm • H.1))).mpr hν)]
    exact (div_eq_zero_iff.mp hzero).resolve_right hden_pos.ne'
  let P (p : Fin n × Fin n × Fin n) : ℝ :=
    eigenWeight b ν p.1 p.2.1 p.2.2 * Real.exp (2 * tm * eigenWeightExp ev p.1 p.2.1 p.2.2)
  let a (p : Fin n × Fin n × Fin n) : ℝ := 2 * eigenWeightExp ev p.1 p.2.1 p.2.2
  have hdbl : ∑ p, ∑ q, P p * P q * (a p - a q) ^ 2 = 0 := by
    rw [← nonneg_double_sum_identity P a]
    linarith [hnum0]
  have hp_nonneg (p) : 0 ≤ P p :=
    mul_nonneg (eigenWeight_nonneg _ _ _ _ _) (Real.exp_pos _).le
  have hterm0 (p q : Fin n × Fin n × Fin n) : P p * P q * (a p - a q) ^ 2 = 0 := by
    have h1 : (∑ q, P p * P q * (a p - a q) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p' _ ↦
        Finset.sum_nonneg fun q' _ ↦
          mul_nonneg (mul_nonneg (hp_nonneg p') (hp_nonneg q')) (sq_nonneg _)).mp hdbl
        p (Finset.mem_univ p)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦
      mul_nonneg (mul_nonneg (hp_nonneg p) (hp_nonneg q')) (sq_nonneg _)).mp h1
      q (Finset.mem_univ q)
  have hex_pos : ∃ p₀ : Fin n × Fin n × Fin n, eigenWeight b ν p₀.1 p₀.2.1 p₀.2.2 ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hnorm0 : ‖ν‖ ^ 2 = 0 := by
      have h0 := norm_sq_expGL_smul hb ν 0
      rw [zero_smul, expGL_zero, one_smul] at h0
      simp only [mul_zero, zero_mul, Real.exp_zero, mul_one] at h0
      rw [h0]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun k _ ↦ hnone (i, j, k)
    exact hν (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  obtain ⟨p₀, hp₀⟩ := hex_pos
  refine ⟨eigenWeightExp ev p₀.1 p₀.2.1 p₀.2.2, fun t ↦
    expGL_smul_eq_of_constant_weight hb (fun i j k hw ↦ ?_) t⟩
  have ha : a (i, j, k) - a p₀ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm0 (i, j, k) p₀)).resolve_left
      (mul_ne_zero (mul_ne_zero hw (Real.exp_pos _).ne') (mul_ne_zero hp₀ (Real.exp_pos _).ne')))
  simp only [a] at ha
  linarith

theorem eq_smul_exp_of_inner_momentMap_le_min_weight {H : HermitianEnd n}
    {b : OrthonormalBasis (Fin n) ℂ (Cn n)} {ev : Fin n → ℝ}
    (hb : ∀ i : Fin n, H.1 (b i) = (ev i : ℂ) • b i)
    {ν : AlgSpace n} (hν : ν ≠ 0) {c₀ : ℝ}
    (hmin : ∀ i j k : Fin n, eigenWeight b ν i j k ≠ 0 → c₀ ≤ eigenWeightExp ev i j k)
    (hle : ⟪momentMap n (Projectivization.mk ℂ ν hν), H⟫_ℝ ≤ 2 * c₀) :
    ∀ t : ℝ, expGL (t • H.1) • ν = (Real.exp (t * c₀) : ℂ) • ν := by
  have hratio := inner_momentMap_expGL_eq_ratio hb hν 0
  have hmk : Projectivization.mk ℂ (expGL ((0 : ℝ) • H.1) • ν)
      ((smul_ne_zero_iff_ne (expGL ((0 : ℝ) • H.1))).mpr hν) =
      Projectivization.mk ℂ ν hν := by
    congr 1
    simp
  rw [hmk] at hratio
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one] at hratio
  have hden_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, eigenWeight b ν i j k := by
    have h0 := norm_sq_expGL_smul hb ν 0
    rw [zero_smul, expGL_zero, one_smul] at h0
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one] at h0
    rw [← h0]
    positivity [norm_pos_iff.mpr hν]
  rw [hratio] at hle
  have hnum_le := (div_le_iff₀ hden_pos).mp hle
  have hdiff_le : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      2 * (eigenWeightExp ev i j k - c₀) * eigenWeight b ν i j k ≤ 0 := by
    have hexp :
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          2 * (eigenWeightExp ev i j k - c₀) * eigenWeight b ν i j k =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            2 * eigenWeightExp ev i j k * eigenWeight b ν i j k) -
          2 * c₀ * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, eigenWeight b ν i j k) := by
      simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hterm_nonneg (i j k : Fin n) :
      0 ≤ 2 * (eigenWeightExp ev i j k - c₀) * eigenWeight b ν i j k := by
    by_cases hw : eigenWeight b ν i j k = 0
    · simp [hw]
    · exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (hmin i j k hw)))
        (eigenWeight_nonneg _ _ _ _ _)
  have hsum_zero : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      2 * (eigenWeightExp ev i j k - c₀) * eigenWeight b ν i j k = 0 :=
    le_antisymm hdiff_le
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        Finset.sum_nonneg fun k _ ↦ hterm_nonneg i j k)
  refine expGL_smul_eq_of_constant_weight hb (fun i j k hw ↦ ?_)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b' _ ↦ Finset.sum_nonneg fun c' _ ↦ hterm_nonneg a b' c').mp
    hsum_zero i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦
    Finset.sum_nonneg fun c' _ ↦ hterm_nonneg i b' c').mp hi j (Finset.mem_univ j)
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦ hterm_nonneg i j c').mp
    hj k (Finset.mem_univ k)
  have h2 : 2 * (eigenWeightExp ev i j k - c₀) = 0 := (mul_eq_zero.mp hk).resolve_right hw
  linarith

/-! ### 5. Hermitian Polar Logarithm and Compactness of $\mathrm{U}(n)$ -/

theorem exists_unitary_mul_exp_hermitian_commute {B : HermitianEnd n}
    {b0 : LinearMap.GeneralLinearGroup ℂ (Cn n)} (hcomm : b0.1 * B.1 = B.1 * b0.1) :
    ∃ k0 ∈ UnitarySubgroup n, ∃ H : HermitianEnd n,
      H.1 * B.1 = B.1 * H.1 ∧ b0 = k0 * expGL H.1 := by
  let P_op : Module.End ℂ (Cn n) := LinearMap.adjoint b0.1 * b0.1
  have hP_herm : LinearMap.adjoint P_op = P_op := by
    simp [P_op, Module.End.mul_eq_comp, LinearMap.adjoint_comp]
  let P : HermitianEnd n := ⟨P_op, hP_herm⟩
  have hB_adj : LinearMap.adjoint b0.1 * B.1 = B.1 * LinearMap.adjoint b0.1 := by
    have h := congrArg LinearMap.adjoint hcomm
    simpa [Module.End.mul_eq_comp, LinearMap.adjoint_comp, B.2] using h.symm
  have hP_comm : P_op * B.1 = B.1 * P_op := calc
    (LinearMap.adjoint b0.1 * b0.1) * B.1 = LinearMap.adjoint b0.1 * (B.1 * b0.1) := by
      rw [mul_assoc, hcomm]
    _ = B.1 * (LinearMap.adjoint b0.1 * b0.1) := by rw [← mul_assoc, hB_adj, mul_assoc]
  have hPsym := hermitianEnd_isSymmetric P
  have hn : Module.finrank ℂ (Cn n) = n := finrank_euclideanSpace_fin
  let eb := hPsym.eigenvectorBasis hn
  let ev := hPsym.eigenvalues hn
  have hev_pos (i : Fin n) : 0 < ev i := by
    have hne : b0.1 (eb i) ≠ 0 := fun h0 ↦
      eb.toBasis.ne_zero i (b0.toLinearEquiv.injective (by simpa using h0))
    have hpos : 0 < RCLike.re ⟪b0.1 (eb i), b0.1 (eb i)⟫_ℂ := by
      rw [inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hpe : ⟪b0.1 (eb i), b0.1 (eb i)⟫_ℂ = (ev i : ℂ) := by
      calc
        ⟪b0.1 (eb i), b0.1 (eb i)⟫_ℂ
            = ⟪eb i, (LinearMap.adjoint b0.1 * b0.1) (eb i)⟫_ℂ := by
              rw [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
        _ = ⟪eb i, (ev i : ℂ) • eb i⟫_ℂ := by
              rw [hPsym.apply_eigenvectorBasis hn i]; rfl
        _ = (ev i : ℂ) := by
              rw [inner_smul_right, eb.inner_eq_one, mul_one]
    have hre : RCLike.re ⟪b0.1 (eb i), b0.1 (eb i)⟫_ℂ = ev i := by
      rw [hpe]; rfl
    linarith
  let p : Polynomial ℝ :=
    Lagrange.interpolate (Finset.univ.image ev) id (fun x ↦ (1 / 2 : ℝ) * Real.log x)
  let H_op : Module.End ℂ (Cn n) := Polynomial.aeval P_op (p.map (algebraMap ℝ ℂ))
  have hH_sum : H_op =
      ∑ m ∈ Finset.range (p.natDegree + 1), (p.coeff m : ℂ) • P_op ^ m := by
    dsimp [H_op]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Algebra.algebraMap_eq_smul_one]
  have hpow_herm (m : ℕ) : LinearMap.adjoint (P_op ^ m) = P_op ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        LinearMap.adjoint (P_op ^ (m + 1))
            = LinearMap.adjoint (P_op ∘ₗ P_op ^ m) := by rw [pow_succ', Module.End.mul_eq_comp]
        _ = LinearMap.adjoint (P_op ^ m) ∘ₗ LinearMap.adjoint P_op := LinearMap.adjoint_comp _ _
        _ = P_op ^ m * P_op := by rw [ih, hP_herm, ← Module.End.mul_eq_comp]
        _ = P_op ^ (m + 1) := (pow_succ P_op m).symm
  have hH_herm : LinearMap.adjoint H_op = H_op := by
    rw [hH_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, hpow_herm m]
  let H : HermitianEnd n := ⟨H_op, hH_herm⟩
  have hpow_comm (m : ℕ) : P_op ^ m * B.1 = B.1 * P_op ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, hP_comm, ← mul_assoc, ih, mul_assoc]
  have hH_comm : H.1 * B.1 = B.1 * H.1 := by
    change H_op * B.1 = B.1 * H_op
    rw [hH_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hpow_comm m]
  have hH_eig (i : Fin n) : H.1 (eb i) = (((1 / 2 : ℝ) * Real.log (ev i) : ℝ) : ℂ) • eb i := by
    have hev_eval : p.eval (ev i) = (1 / 2 : ℝ) * Real.log (ev i) :=
      Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn
        (Finset.mem_image_of_mem ev (Finset.mem_univ i))
    have hpow (m : ℕ) : (P_op ^ m) (eb i) = (ev i : ℂ) ^ m • eb i := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, map_smul]
        have hPe : P_op (eb i) = (ev i : ℂ) • eb i := hPsym.apply_eigenvectorBasis hn i
        rw [hPe, smul_smul, mul_comm, ← pow_succ']
    change H_op (eb i) = _
    rw [hH_sum, LinearMap.sum_apply]
    simp_rw [LinearMap.smul_apply, hpow, smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    rw [← hev_eval, Polynomial.eval_eq_sum_range]
    push_cast
    rfl
  have hexp_eig (i : Fin n) : (expGL H.1).1 (eb i) = (Real.sqrt (ev i) : ℂ) • eb i := by
    have h1 := expGL_apply_of_eigen (hH_eig i)
    rw [← Complex.ofReal_exp,
      show Real.exp ((1 / 2 : ℝ) * Real.log (ev i)) = Real.sqrt (ev i) by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hev_pos i), mul_comm]] at h1
    exact h1
  have hexp_neg_eig (i : Fin n) :
      (expGL (-H.1)).1 (eb i) = ((Real.sqrt (ev i))⁻¹ : ℂ) • eb i := by
    have hneg : (-H.1) (eb i) = ((-((1 / 2 : ℝ) * Real.log (ev i)) : ℝ) : ℂ) • eb i := by
      simp [hH_eig i]
    have h1 := expGL_apply_of_eigen hneg
    rw [← Complex.ofReal_exp, Real.exp_neg,
      show Real.exp ((1 / 2 : ℝ) * Real.log (ev i)) = Real.sqrt (ev i) by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hev_pos i), mul_comm],
      Complex.ofReal_inv] at h1
    exact h1
  have hexp_sq : (expGL H.1).1 * (expGL H.1).1 = P_op := by
    refine eb.toBasis.ext fun i ↦ ?_
    simp only [eb.coe_toBasis, mul_apply_eq_comp, hexp_eig, map_smul, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hev_pos i).le]
    exact (hPsym.apply_eigenvectorBasis hn i).symm
  have hexp_inv_herm : LinearMap.adjoint (expGL H.1).inv = (expGL H.1).inv := by
    have hinv_eq : (expGL H.1).inv = (expGL (-H.1)).1 := by rw [expGL_neg]; rfl
    rw [hinv_eq]
    exact hermitian_of_orthonormalBasis_real_eigen eb (fun i ↦ (Real.sqrt (ev i))⁻¹)
      fun i ↦ by simpa using hexp_neg_eig i
  let k0 : LinearMap.GeneralLinearGroup ℂ (Cn n) := b0 * (expGL H.1)⁻¹
  refine ⟨k0, ?_, H, hH_comm, by simp [k0]⟩
  rw [mem_unitarySubgroup_iff]
  have hk0_adj : LinearMap.adjoint k0.1 = (expGL H.1).inv * LinearMap.adjoint b0.1 := by
    change LinearMap.adjoint (b0.1 * (expGL H.1).inv) = _
    rw [Module.End.mul_eq_comp, LinearMap.adjoint_comp, hexp_inv_herm, ← Module.End.mul_eq_comp]
  calc
    LinearMap.adjoint k0.1 * k0.1
        = ((expGL H.1).inv * LinearMap.adjoint b0.1) * (b0.1 * (expGL H.1).inv) := by
          rw [hk0_adj]; rfl
    _ = (expGL H.1).inv * (P_op * (expGL H.1).inv) := by simp [P_op, mul_assoc]
    _ = ((expGL H.1).inv * (expGL H.1).1) * ((expGL H.1).1 * (expGL H.1).inv) := by
          rw [← hexp_sq]; noncomm_ring
    _ = 1 := by rw [(expGL H.1).inv_val, (expGL H.1).val_inv, mul_one]

private theorem clm_adjoint_of_mem_unitarySubgroup {u : LinearMap.GeneralLinearGroup ℂ (Cn n)}
    (hu : u ∈ UnitarySubgroup n) :
    ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap u.1) =
      LinearMap.toContinuousLinearMap (u⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 := by
  apply ContinuousLinearMap.ext
  intro x
  change (LinearMap.adjoint u.1) x = (u⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 x
  rw [adjoint_eq_inv_of_mem_unitarySubgroup hu]

theorem isCompact_unitarySubgroup (n : ℕ) :
    IsCompact {g : Cn n →L[ℂ] Cn n |
      ∃ u ∈ UnitarySubgroup n, LinearMap.toContinuousLinearMap u.1 = g} := by
  let K : Set (Cn n →L[ℂ] Cn n) :=
    {g | ∃ u ∈ UnitarySubgroup n, LinearMap.toContinuousLinearMap u.1 = g}
  have hK_eq : K = {T : Cn n →L[ℂ] Cn n |
      ContinuousLinearMap.adjoint T * T = 1 ∧ T * ContinuousLinearMap.adjoint T = 1} := by
    ext T
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Set.mem_ofPred_eq, clm_adjoint_of_mem_unitarySubgroup hu]
      exact ⟨ContinuousLinearMap.ext fun x ↦ by
          change ((u⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)) * u).1 x = x; simp,
        ContinuousLinearMap.ext fun x ↦ by
          change (u * (u⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n))).1 x = x; simp⟩
    · rintro ⟨h1, h2⟩
      have hT_adj : LinearMap.adjoint T.toLinearMap =
          (ContinuousLinearMap.adjoint T).toLinearMap := by
        refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
        rw [LinearMap.adjoint_inner_right]
        exact (ContinuousLinearMap.adjoint_inner_right T x y).symm
      let u : LinearMap.GeneralLinearGroup ℂ (Cn n) :=
        { val := T.toLinearMap
          inv := (ContinuousLinearMap.adjoint T).toLinearMap
          val_inv := LinearMap.ext fun x ↦ DFunLike.congr_fun h2 x
          inv_val := LinearMap.ext fun x ↦ DFunLike.congr_fun h1 x }
      refine ⟨u, ?_, ContinuousLinearMap.ext fun _ ↦ rfl⟩
      rw [mem_unitarySubgroup_iff]
      refine LinearMap.ext fun x ↦ ?_
      change (LinearMap.adjoint T.toLinearMap) (T x) = x
      rw [hT_adj]
      exact DFunLike.congr_fun h1 x
  have hclosed : IsClosed K := by
    rw [hK_eq, Set.ofPred_and]
    exact IsClosed.inter
      (isClosed_eq (ContinuousLinearMap.adjoint.continuous.mul continuous_id) continuous_const)
      (isClosed_eq (continuous_id.mul ContinuousLinearMap.adjoint.continuous) continuous_const)
  have hsub : K ⊆ Metric.closedBall (0 : Cn n →L[ℂ] Cn n) 1 := by
    intro T hT
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun x ↦ ?_
    rw [one_mul]
    rcases hT with ⟨u, hu, rfl⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact (congrArg Complex.re (inner_apply_of_mem_unitarySubgroup hu x x)).le
  have : ProperSpace (Cn n →L[ℂ] Cn n) := FiniteDimensional.proper_rclike ℂ _
  exact (isCompact_closedBall (0 : Cn n →L[ℂ] Cn n) 1).of_isClosed_subset hclosed hsub

theorem isCompact_unitary_orbit_algSpace (μ : AlgSpace n) :
    IsCompact {ν : AlgSpace n | ∃ u ∈ UnitarySubgroup n, u • μ = ν} := by
  let K : Set (Cn n →L[ℂ] Cn n) :=
    {g | ∃ u ∈ UnitarySubgroup n, LinearMap.toContinuousLinearMap u.1 = g}
  let φ : (Cn n →L[ℂ] Cn n) → AlgSpace n := fun T ↦
    ⟨LinearMap.mk₂ ℂ
      (fun x y ↦ T (μ (ContinuousLinearMap.adjoint T x) (ContinuousLinearMap.adjoint T y)))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)⟩
  have hcont : Continuous φ :=
    (continuous_algSpace_of_clm μ).comp
      (continuous_id.prodMk ContinuousLinearMap.adjoint.continuous)
  have hφ_eq (u : LinearMap.GeneralLinearGroup ℂ (Cn n)) (hu : u ∈ UnitarySubgroup n) :
      φ (LinearMap.toContinuousLinearMap u.1) = u • μ := by
    refine AlgSpace.ext fun x y ↦ ?_
    change u.1 (μ ((ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap u.1)) x)
      ((ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap u.1)) y)) =
      u.1 (μ (u.toLinearEquiv.symm x) (u.toLinearEquiv.symm y))
    rw [clm_adjoint_of_mem_unitarySubgroup hu]
    rfl
  have himg : {ν : AlgSpace n | ∃ u ∈ UnitarySubgroup n, u • μ = ν} = φ '' K := by
    ext ν
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨LinearMap.toContinuousLinearMap u.1, ⟨u, hu, rfl⟩, hφ_eq u hu⟩
    · rintro ⟨T, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, (hφ_eq u hu).symm⟩
  rw [himg]
  exact (isCompact_unitarySubgroup n).image hcont

end UnitaryConvexity

end

end Papers.arxiv_2301_13203
