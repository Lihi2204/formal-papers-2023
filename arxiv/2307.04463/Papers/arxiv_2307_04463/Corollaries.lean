module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, "On the distance from a
   matrix to nilpotents", arXiv:2307.04463, https://arxiv.org/abs/2307.04463, DOI:
   https://doi.org/10.1016/j.laa.2023.09.011. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2307_04463.Main

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Block-Matrix Equivalence, Normal Criterion, Hilbert Corollary, and Witnesses

This module completes Section 2 of Michiya Mori's paper *On the distance from a matrix to
nilpotents* (arXiv:2307.04463) and provides concrete intended-domain non-vacuity witnesses inside
`namespace Papers.arxiv_2307_04463`:

- **Block-matrix equivalence**: `M : Matrix (Fin n) (Fin n) ℂ` satisfies the hypothesis of
  Theorem 1 iff it is unitarily equivalent to `fromBlocks M₀ 0 0 0` for some
  `1 ≤ m ≤ n` and `M₀ : Matrix (Fin m) (Fin m) ℂ` with `1 ≤ M₀ᴴ * M₀`.
- **Normal-matrix criterion**: every nonzero normal matrix whose spectrum lies in
  `{0} ∪ {z : ℂ | 1 ≤ ‖z‖}` satisfies the hypothesis of Theorem 1 and therefore has
  $\nu(M) \ge \frac{1}{2}\sec\frac{\pi}{n + 2}$.
- **Hilbert-space distance corollary**: when `(n : Cardinal) ≤ Module.rank ℂ H`, the infimum
  distance from `projSupportedSet H` to $\{N \in \mathcal{B}(H) \mid N^n = 0\}$
  equals $\nu(Q) = \frac{1}{2}\sec\frac{\pi}{n + 2}$ for `Q ∈ rankProjSet n 1`.
- **Intended-domain joint non-vacuity witnesses**: explicit non-normal, non-projection witnesses in
  $M_3(\mathbb{C})$ and on the infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$.

## Main declarations

* `exists_isStarProjection_mul_eq_iff_exists_unitary_fromBlocks`: block-matrix unitary equivalence
  criterion (line 184).
* `exists_isStarProjection_mul_eq_of_isStarNormal`,
  `inv_two_mul_cos_le_nilpotentDist_of_isStarNormal`: normal-matrix criterion (line 185).
* `sInf_dist_projSupportedSet_pow_eq_nilpotentDist`,
  `sInf_powNilpotentDist_projSupportedSet_eq_nilpotentDist`,
  `sInf_dist_projSupportedSet_pow_eq_inv_two_mul_cos`: exact distance corollary for $\dim H \ge n$
  (lines 210--222).
* `exists_nonNormal_nonProjection_projSupported_fin_three`, `natCast_le_rank_lp_two_complex`,
  `exists_nonNormal_nonProjection_projSupported_lp_two_complex`: joint intended-domain witnesses on
  $M_3(\mathbb{C})$ and $\ell^2(\mathbb{N}, \mathbb{C})$.

## Source correspondence

Corresponds to `main.tex`:
* Lines 184--185 (block-matrix and normal-matrix remarks):
  `exists_isStarProjection_mul_eq_iff_exists_unitary_fromBlocks`,
  `exists_isStarProjection_mul_eq_of_isStarNormal`,
  `inv_two_mul_cos_le_nilpotentDist_of_isStarNormal`.
* Lines 210--222 (unnumbered Hilbert-space corollary):
  `sInf_dist_projSupportedSet_pow_eq_nilpotentDist`,
  `sInf_powNilpotentDist_projSupportedSet_eq_nilpotentDist`,
  `sInf_dist_projSupportedSet_pow_eq_inv_two_mul_cos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04463

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProduct InnerProductSpace

/-! ### 1. Block-Matrix Equivalence and Normal-Matrix Criterion -/

section BlockAndNormal

open Matrix

private lemma reindex_mul {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℂ) : reindex e e A * reindex e e B = reindex e e (A * B) := by
  rw [reindex_apply, reindex_apply, reindex_apply]
  exact submatrix_mul_equiv A B e.symm e.symm e.symm

private lemma posSemidef_fromBlocks_zero {m k : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) :
    (fromBlocks A (0 : Matrix (Fin m) (Fin k) ℂ) 0 0).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂
    · exact congrFun (congrFun hA.isHermitian.eq i₁) j₁
    · simp
    · simp
    · simp
  · have hsum : star x ⬝ᵥ fromBlocks A (0 : Matrix (Fin m) (Fin k) ℂ) 0 0 *ᵥ x =
        star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
        Function.comp_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero]
    rw [hsum]
    exact hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)

private lemma exists_unitary_fromBlocks_of_isStarProjection_mul_eq {n : ℕ}
    {M P : Matrix (Fin n) (Fin n) ℂ} (hP0 : P ≠ 0) (hP : IsStarProjection P)
    (hPMP : P * M * P = M) (hPM : P ≤ Mᴴ * M) :
    ∃ (m : ℕ) (hmn : m ≤ n) (M₀ : Matrix (Fin m) (Fin m) ℂ) (U : Matrix (Fin n) (Fin n) ℂ),
      1 ≤ m ∧ U ∈ unitaryGroup (Fin n) ℂ ∧ 1 ≤ M₀ᴴ * M₀ ∧
        Uᴴ * M * U =
          reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn)))
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn)))
            (fromBlocks M₀ 0 0 0) := by
  classical
  let m : ℕ := P.rank
  have hm1 : 1 ≤ m := by
    by_contra! h0
    have hrk0 : P.rank = 0 := Nat.lt_one_iff.mp h0
    exact hP0 (isStarProjection_eq_zero_of_rank_eq_zero hP hrk0)
  have hmn : m ≤ n := P.rank_le_width
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
  obtain ⟨v, hv, hPv⟩ := hP.exists_orthonormal_sum_vecMulVec
  let s : Set (Fin n) := {i : Fin n | i.val < m}
  let f : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦ if h : i.val < m then v ⟨i.val, h⟩ else 0
  have horth : Orthonormal ℂ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.1.val < m := a.2
    have hb : b.1.val < m := b.2
    simp only [Set.domRestrict_apply, f, dite_eq_left ha, dite_eq_left hb]
    rw [orthonormal_iff_ite.mp hv]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (⟨a.1.val, ha⟩ : Fin m) ≠ ⟨b.1.val, hb⟩ := fun h ↦
        hab (Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h)))
      simp [hab, hne]
  obtain ⟨B, hB⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Matrix (Fin n) (Fin n) ℂ := of fun i j ↦ (B j).ofLp i
  have hUtU : Uᴴ * U = 1 := by
    ext j k
    have hjk := orthonormal_iff_ite.mp B.orthonormal j k
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hjk
    simp only [U, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    rw [← hjk]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hUUh : U * Uᴴ = 1 := _root_.mul_eq_one_comm.mpr hUtU
  have hU : U ∈ unitaryGroup (Fin n) ℂ := by
    simpa only [mem_unitaryGroup_iff, star_eq_conjTranspose] using hUUh
  have hB_inl : ∀ k : Fin m, B (e (Sum.inl k)) = v k := fun k ↦ by
    have hk_lt : (e (Sum.inl k)).val < m := by simp [e, finSumFinEquiv_apply_left]
    have hk_eq := hB (e (Sum.inl k)) hk_lt
    dsimp only [f] at hk_eq
    rw [dite_eq_left hk_lt] at hk_eq
    convert hk_eq using 2
    ext; simp [e, finSumFinEquiv_apply_left]
  let P₀ : Matrix (Fin n) (Fin n) ℂ := reindex e e (fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 0)
  have hP_entry : ∀ r s : Fin n, P r s = ∑ k : Fin m, (v k).ofLp r * star ((v k).ofLp s) :=
    fun r s ↦ by
      rw [hPv]
      simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
      rfl
  have hUhPU : Uᴴ * P * U = P₀ := by
    have hU_mul : ∀ a b : Fin n, (Uᴴ * P * U) a b = ∑ k : Fin m, ⟪B a, v k⟫_ℂ * ⟪v k, B b⟫_ℂ := by
      intro a b
      have hmid : ∑ s : Fin n, (∑ r : Fin n, Uᴴ a r * P r s) * U s b =
          ∑ r : Fin n, ∑ s : Fin n, ∑ k : Fin m,
            (star ((B a).ofLp r) * (v k).ofLp r) * (star ((v k).ofLp s) * (B b).ofLp s) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [U, conjTranspose_apply, of_apply, hP_entry r s, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply]
      rw [hmid]
      have hswap : ∀ r : Fin n,
          (∑ s : Fin n, ∑ k : Fin m,
            (star ((B a).ofLp r) * (v k).ofLp r) * (star ((v k).ofLp s) * (B b).ofLp s)) =
          ∑ k : Fin m, ∑ s : Fin n,
            (star ((B a).ofLp r) * (v k).ofLp r) * (star ((v k).ofLp s) * (B b).ofLp s) :=
        fun r ↦ Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      · exact mul_comm _ _
      · exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    ext i j
    rw [hU_mul i j]
    dsimp only [P₀]
    have hid := e.apply_symm_apply i
    have hjd := e.apply_symm_apply j
    rw [reindex_apply, submatrix_apply]
    rcases hi : e.symm i with i₁ | i₂ <;> rcases hj : e.symm j with j₁ | j₂
    · have hi' : i = e (Sum.inl i₁) := by rw [← hi, hid]
      have hj' : j = e (Sum.inl j₁) := by rw [← hj, hjd]
      rw [hi', hj', hB_inl i₁, hB_inl j₁]
      simp only [fromBlocks_apply₁₁, Matrix.one_apply]
      have hsum : ∑ k : Fin m, ⟪v i₁, v k⟫_ℂ * ⟪v k, v j₁⟫_ℂ =
          ⟪v i₁, v i₁⟫_ℂ * ⟪v i₁, v j₁⟫_ℂ := by
        refine Finset.sum_eq_single i₁ (fun k _ hki ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ i₁) h)
        rw [orthonormal_iff_ite.mp hv i₁ k, ite_eq_right hki.symm, zero_mul]
      rw [hsum, orthonormal_iff_ite.mp hv i₁ i₁, ite_eq_left rfl, one_mul,
        orthonormal_iff_ite.mp hv i₁ j₁]
    · have hj' : j = e (Sum.inr j₂) := by rw [← hj, hjd]
      rw [hj']
      simp only [fromBlocks_apply₁₂, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : e (Sum.inl k) ≠ e (Sum.inr j₂) := e.injective.ne Sum.inl_ne_inr
      rw [← hB_inl k, orthonormal_iff_ite.mp B.orthonormal (e (Sum.inl k)) (e (Sum.inr j₂)),
        ite_eq_right hne, mul_zero]
    · have hi' : i = e (Sum.inr i₂) := by rw [← hi, hid]
      rw [hi']
      simp only [fromBlocks_apply₂₁, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : e (Sum.inr i₂) ≠ e (Sum.inl k) := e.injective.ne Sum.inr_ne_inl
      rw [← hB_inl k, orthonormal_iff_ite.mp B.orthonormal (e (Sum.inr i₂)) (e (Sum.inl k)),
        ite_eq_right hne, zero_mul]
    · have hi' : i = e (Sum.inr i₂) := by rw [← hi, hid]
      rw [hi']
      simp only [fromBlocks_apply₂₂, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : e (Sum.inr i₂) ≠ e (Sum.inl k) := e.injective.ne Sum.inr_ne_inl
      rw [← hB_inl k, orthonormal_iff_ite.mp B.orthonormal (e (Sum.inr i₂)) (e (Sum.inl k)),
        ite_eq_right hne, zero_mul]
  let A : Matrix (Fin n) (Fin n) ℂ := Uᴴ * M * U
  have hP₀AP₀ : P₀ * A * P₀ = A := by
    calc P₀ * A * P₀
        = (Uᴴ * P * U) * (Uᴴ * M * U) * (Uᴴ * P * U) := by rw [hUhPU]
      _ = Uᴴ * (P * (U * Uᴴ) * M * (U * Uᴴ) * P) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (P * M * P) * U := by rw [hUUh, Matrix.mul_one, Matrix.mul_one]
      _ = A := by rw [hPMP]
  let M₀ : Matrix (Fin m) (Fin m) ℂ := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  have hA_eq : A = reindex e e (fromBlocks M₀ 0 0 0) := by
    have hP₀_row : ∀ r s : Fin n, P₀ r s = if r = s ∧ (e.symm r).isLeft then 1 else 0 := by
      intro r s
      dsimp only [P₀]
      rw [reindex_apply, submatrix_apply]
      rcases hr : e.symm r with r₁ | r₂ <;> rcases hs : e.symm s with s₁ | s₂
      · have hrs : r = s ↔ r₁ = s₁ := by rw [← e.symm.injective.eq_iff, hr, hs, Sum.inl.injEq]
        simp [hrs, Matrix.one_apply]
      · have hrs : r ≠ s := fun h ↦ by subst h; rw [hr] at hs; exact Sum.inl_ne_inr hs
        simp [hrs]
      · have hrs : r ≠ s := fun h ↦ by subst h; rw [hr] at hs; exact Sum.inr_ne_inl hs
        simp [hrs]
      · simp
    have hP₀_mul : ∀ i j : Fin n,
        (P₀ * A * P₀) i j = if (e.symm i).isLeft ∧ (e.symm j).isLeft then A i j else 0 := by
      intro i j
      rw [Matrix.mul_apply]
      have hsum_j : ∑ s : Fin n, (P₀ * A) i s * P₀ s j =
          (P₀ * A) i j * (if (e.symm j).isLeft then 1 else 0) := by
        refine (Finset.sum_eq_single j (fun s _ hsj ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ j) h)).trans ?_
        · rw [hP₀_row s j, ite_eq_right fun h ↦ absurd h.1 hsj, mul_zero]
        · rw [hP₀_row j j]; simp
      have hsum_i : (P₀ * A) i j = (if (e.symm i).isLeft then 1 else 0) * A i j := by
        rw [Matrix.mul_apply]
        refine (Finset.sum_eq_single i (fun r _ hri ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ i) h)).trans ?_
        · rw [hP₀_row i r, ite_eq_right fun h ↦ absurd h.1.symm hri, zero_mul]
        · rw [hP₀_row i i]; simp
      rw [hsum_j, hsum_i]
      by_cases hi : (e.symm i).isLeft <;> by_cases hj : (e.symm j).isLeft <;> simp [hi, hj]
    ext i j
    rw [← hP₀AP₀, hP₀_mul i j, reindex_apply, submatrix_apply]
    rcases hi : e.symm i with i₁ | i₂ <;> rcases hj : e.symm j with j₁ | j₂
    · simp only [Sum.isLeft_inl, and_self, ite_true, fromBlocks_apply₁₁, M₀,
        submatrix_apply, Function.comp_apply]
      rw [← hi, e.apply_symm_apply i, ← hj, e.apply_symm_apply j]
    · simp
    · simp
    · simp
  have h1_le : 1 ≤ M₀ᴴ * M₀ := by
    have hA_sub : P₀ ≤ Aᴴ * A := by
      rw [Matrix.le_iff]
      have heq : Aᴴ * A - P₀ = Uᴴ * (Mᴴ * M - P) * U := by
        dsimp only [A]
        rw [← hUhPU]
        calc (Uᴴ * M * U)ᴴ * (Uᴴ * M * U) - Uᴴ * P * U
            = Uᴴ * Mᴴ * (U * Uᴴ) * M * U - Uᴴ * P * U := by
                simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = Uᴴ * (Mᴴ * M) * U - Uᴴ * P * U := by
                rw [hUUh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Uᴴ * (Mᴴ * M - P) * U := by
                rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      rw [heq]
      exact (Matrix.le_iff.mp hPM).conjTranspose_mul_mul_same U
    have hsub_mat : (Aᴴ * A - P₀).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = M₀ᴴ * M₀ - 1 := by
      have hAA : Aᴴ * A = reindex e e (fromBlocks (M₀ᴴ * M₀) 0 0 0) := by
        rw [hA_eq, conjTranspose_reindex, fromBlocks_conjTranspose, conjTranspose_zero,
          reindex_mul, fromBlocks_multiply]
        simp
      rw [hAA]
      dsimp only [P₀]
      ext i₁ j₁
      simp [Matrix.sub_apply, submatrix_apply, Function.comp_def, reindex_apply]
    rw [Matrix.le_iff, ← hsub_mat]
    exact (Matrix.le_iff.mp hA_sub).submatrix (e ∘ Sum.inl)
  exact ⟨m, hmn, M₀, U, hm1, hU, h1_le, hA_eq⟩

private lemma exists_isStarProjection_mul_eq_of_unitary_fromBlocks {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (M₀ : Matrix (Fin m) (Fin m) ℂ)
    {M U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (hM₀ : 1 ≤ M₀ᴴ * M₀)
    (hUM : Uᴴ * M * U =
      reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn)))
        (fromBlocks M₀ 0 0 0)) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ,
      P ≠ 0 ∧ IsStarProjection P ∧ P * M * P = M ∧ P ≤ Mᴴ * M := by
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
  have hU_left : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hU_right : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  let P₀ : Matrix (Fin n) (Fin n) ℂ :=
    reindex e e (fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 0)
  let P : Matrix (Fin n) (Fin n) ℂ := U * P₀ * Uᴴ
  have hP₀_proj : IsStarProjection P₀ := by
    refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
    · change P₀ * P₀ = P₀
      dsimp only [P₀]
      rw [reindex_mul, fromBlocks_multiply]
      simp
    · change P₀ᴴ = P₀
      dsimp only [P₀]
      rw [conjTranspose_reindex, fromBlocks_conjTranspose]
      simp
  have hP0 : P ≠ 0 := by
    intro h0
    have hP₀_0 : P₀ = 0 := by
      calc P₀ = (Uᴴ * U) * P₀ * (Uᴴ * U) := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
        _ = Uᴴ * P * U := by dsimp only [P]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    let k₀ : Fin m := ⟨0, hm1⟩
    have h1 : P₀ (e (Sum.inl k₀)) (e (Sum.inl k₀)) = 1 := by simp [P₀, reindex_apply]
    rw [hP₀_0, Matrix.zero_apply] at h1
    exact zero_ne_one h1
  have hP_proj : IsStarProjection P := by
    refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
    · change (U * P₀ * Uᴴ) * (U * P₀ * Uᴴ) = U * P₀ * Uᴴ
      calc (U * P₀ * Uᴴ) * (U * P₀ * Uᴴ)
          = U * (P₀ * (Uᴴ * U) * P₀) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (P₀ * P₀) * Uᴴ := by rw [hU_left, Matrix.mul_one]
        _ = U * P₀ * Uᴴ := by rw [hP₀_proj.isIdempotentElem.eq]
    · change (U * P₀ * Uᴴ)ᴴ = U * P₀ * Uᴴ
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        hP₀_proj.isHermitian.eq]
  have hPMP : P * M * P = M := by
    let A := Uᴴ * M * U
    have hM_eq : M = U * A * Uᴴ := by
      calc M = (U * Uᴴ) * M * (U * Uᴴ) := by rw [hU_right, Matrix.one_mul, Matrix.mul_one]
        _ = U * A * Uᴴ := by simp only [A, Matrix.mul_assoc]
    have hP₀AP₀ : P₀ * A * P₀ = A := by
      have hA_eq : A = reindex e e (fromBlocks M₀ 0 0 0) := hUM
      rw [hA_eq]
      dsimp only [P₀]
      rw [reindex_mul, reindex_mul, fromBlocks_multiply, fromBlocks_multiply]
      simp
    calc P * M * P
        = (U * P₀ * Uᴴ) * (U * A * Uᴴ) * (U * P₀ * Uᴴ) := by rw [← hM_eq]
      _ = U * (P₀ * (Uᴴ * U) * A * (Uᴴ * U) * P₀) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (P₀ * A * P₀) * Uᴴ := by rw [hU_left, Matrix.mul_one, Matrix.mul_one]
      _ = M := by rw [hP₀AP₀, ← hM_eq]
  have hPM : P ≤ Mᴴ * M := by
    have hsub_blk : (M₀ᴴ * M₀ - 1).PosSemidef := Matrix.le_iff.mp hM₀
    have hblk_psd :
        (fromBlocks (M₀ᴴ * M₀ - 1) (0 : Matrix (Fin m) (Fin (n - m)) ℂ) 0 0).PosSemidef :=
      posSemidef_fromBlocks_zero hsub_blk
    have hre_psd : (reindex e e (fromBlocks (M₀ᴴ * M₀ - 1) 0 0 0)).PosSemidef := by
      rw [reindex_apply]
      exact hblk_psd.submatrix e.symm
    have hconj_eq : Mᴴ * M - P = U * reindex e e (fromBlocks (M₀ᴴ * M₀ - 1) 0 0 0) * Uᴴ := by
      let A := Uᴴ * M * U
      have hM_eq : M = U * A * Uᴴ := by
        calc M = (U * Uᴴ) * M * (U * Uᴴ) := by rw [hU_right, Matrix.one_mul, Matrix.mul_one]
          _ = U * A * Uᴴ := by simp only [A, Matrix.mul_assoc]
      have hMM_eq : Mᴴ * M = U * (Aᴴ * A) * Uᴴ := by
        rw [hM_eq]
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU_left, Matrix.one_mul]
      have hAA : Aᴴ * A = reindex e e (fromBlocks (M₀ᴴ * M₀) 0 0 0) := by
        have hUM' : Uᴴ * M * U = reindex e e (fromBlocks M₀ 0 0 0) := hUM
        change (Uᴴ * M * U)ᴴ * (Uᴴ * M * U) = _
        rw [hUM', conjTranspose_reindex, fromBlocks_conjTranspose, conjTranspose_zero,
          reindex_mul, fromBlocks_multiply]
        simp
      have hsub_re : Aᴴ * A - P₀ = reindex e e (fromBlocks (M₀ᴴ * M₀ - 1) 0 0 0) := by
        rw [hAA]
        ext i j
        simp only [P₀, Matrix.sub_apply, reindex_apply, submatrix_apply]
        rcases e.symm i <;> rcases e.symm j <;> simp
      rw [hMM_eq, ← hsub_re]
      calc U * (Aᴴ * A) * Uᴴ - P
          = U * (Aᴴ * A) * Uᴴ - U * P₀ * Uᴴ := rfl
        _ = (U * (Aᴴ * A) - U * P₀) * Uᴴ := (Matrix.sub_mul _ _ _).symm
        _ = U * (Aᴴ * A - P₀) * Uᴴ := by rw [← Matrix.mul_sub]
    rw [Matrix.le_iff, hconj_eq]
    exact hre_psd.mul_mul_conjTranspose_same U
  exact ⟨P, hP0, hP_proj, hPMP, hPM⟩

/-- **Block-matrix equivalence**: `M : Matrix (Fin n) (Fin n) ℂ` admits a nonzero orthogonal
projection `P` with `P * M * P = M` and `P ≤ Mᴴ * M` iff `M` is unitarily equivalent to a
top-left block matrix `fromBlocks M₀ 0 0 0` with `1 ≤ m ≤ n` and `1 ≤ M₀ᴴ * M₀`. -/
theorem exists_isStarProjection_mul_eq_iff_exists_unitary_fromBlocks {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) :
    (∃ P : Matrix (Fin n) (Fin n) ℂ,
      P ≠ 0 ∧ IsStarProjection P ∧ P * M * P = M ∧ P ≤ Mᴴ * M) ↔
      ∃ (m : ℕ) (hmn : m ≤ n) (M₀ : Matrix (Fin m) (Fin m) ℂ)
        (U : Matrix (Fin n) (Fin n) ℂ),
        1 ≤ m ∧ U ∈ unitaryGroup (Fin n) ℂ ∧ 1 ≤ M₀ᴴ * M₀ ∧
          Uᴴ * M * U =
            reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn)))
              (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn)))
              (fromBlocks M₀ 0 0 0) :=
  ⟨fun ⟨_, hP0, hP, hPMP, hPM⟩ ↦
    exists_unitary_fromBlocks_of_isStarProjection_mul_eq hP0 hP hPMP hPM,
   fun ⟨_, hmn, M₀, _, hm1, hU, hM₀, hUM⟩ ↦
    exists_isStarProjection_mul_eq_of_unitary_fromBlocks hm1 hmn M₀ hU hM₀ hUM⟩

/-- **Normal-matrix criterion**: every nonzero normal matrix `M : Matrix (Fin n) (Fin n) ℂ` whose
spectrum is contained in `{0} ∪ {z : ℂ | 1 ≤ ‖z‖}` admits a nonzero orthogonal projection `P`
satisfying `P * M * P = M` and `P ≤ Mᴴ * M`. -/
theorem exists_isStarProjection_mul_eq_of_isStarNormal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM0 : M ≠ 0) (hM : IsStarNormal M)
    (hspec : spectrum ℂ M ⊆ ({0} : Set ℂ) ∪ {z : ℂ | 1 ≤ ‖z‖}) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ,
      P ≠ 0 ∧ IsStarProjection P ∧ P * M * P = M ∧ P ≤ Mᴴ * M := by
  classical
  obtain ⟨U, hU, d, hUM⟩ :=
    (isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star M).mp hM
  have hU_left : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hchar : M.charpoly = (diagonal d).charpoly := by
    calc M.charpoly
        = (U * (diagonal d * star U)).charpoly := by rw [hUM, Matrix.mul_assoc]
      _ = ((diagonal d * star U) * U).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (diagonal d * (star U * U)).charpoly := by rw [Matrix.mul_assoc]
      _ = (diagonal d).charpoly := by rw [mem_unitaryGroup_iff'.mp hU, Matrix.mul_one]
  have hd_spec : ∀ i : Fin n, d i ∈ spectrum ℂ M := fun i ↦ by
    refine mem_spectrum_iff_isRoot_charpoly.mpr ?_
    rw [hchar, charpoly_diagonal, Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hd_dich : ∀ i : Fin n, d i = 0 ∨ 1 ≤ ‖d i‖ := fun i ↦ by
    have hmem := hspec (hd_spec i)
    simpa only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] using hmem
  let p : Fin n → ℂ := fun i ↦ if d i = 0 then 0 else 1
  let P : Matrix (Fin n) (Fin n) ℂ := U * diagonal p * Uᴴ
  have hP0 : P ≠ 0 := by
    intro h0
    have hp0 : diagonal p = 0 := by
      calc diagonal p
          = (Uᴴ * U) * diagonal p * (Uᴴ * U) := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
        _ = Uᴴ * P * U := by dsimp only [P]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    have hd0 : diagonal d = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hpi := congrFun (congrFun hp0 i) i
        simp only [diagonal_apply_eq, Matrix.zero_apply, p] at hpi ⊢
        by_contra hdi
        simp [hdi] at hpi
      · simp [hij]
    apply hM0
    rw [hUM, hd0, Matrix.mul_zero, Matrix.zero_mul]
  have hP_proj : IsStarProjection P := by
    have hdp : diagonal p * diagonal p = diagonal p := by
      rw [diagonal_mul_diagonal]
      congr 1; ext i; dsimp only [p]; by_cases h : d i = 0 <;> simp [h]
    have hdp_h : (diagonal p)ᴴ = diagonal p := by
      rw [diagonal_conjTranspose]
      congr 1; ext i; dsimp only [p]; by_cases h : d i = 0 <;> simp [h]
    refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
    · calc P * P
          = U * (diagonal p * (Uᴴ * U) * diagonal p) * Uᴴ := by
              dsimp only [P]; simp only [Matrix.mul_assoc]
        _ = P := by rw [hU_left, Matrix.mul_one, hdp]
    · change (U * diagonal p * Uᴴ)ᴴ = U * diagonal p * Uᴴ
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hdp_h]
  have hPMP : P * M * P = M := by
    have hdpmp : diagonal p * diagonal d * diagonal p = diagonal d := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i; dsimp only [p]; split_ifs with h <;> simp [h]
    calc P * M * P
        = (U * diagonal p * Uᴴ) * (U * diagonal d * Uᴴ) * (U * diagonal p * Uᴴ) := by
            rw [hUM, star_eq_conjTranspose]
      _ = U * (diagonal p * (Uᴴ * U) * diagonal d * (Uᴴ * U) * diagonal p) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal p * diagonal d * diagonal p) * Uᴴ := by
            rw [hU_left, Matrix.mul_one, Matrix.mul_one]
      _ = M := by rw [hdpmp, hUM, star_eq_conjTranspose]
  have hPM : P ≤ Mᴴ * M := by
    have hMM_eq : Mᴴ * M = U * diagonal (fun i ↦ star (d i) * d i) * Uᴴ := by
      calc Mᴴ * M
          = (U * diagonal d * Uᴴ)ᴴ * (U * diagonal d * Uᴴ) := by
              rw [hUM, star_eq_conjTranspose]
        _ = U * ((diagonal d)ᴴ * (Uᴴ * U) * diagonal d) * Uᴴ := by
              simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = U * (diagonal (star d) * diagonal d) * Uᴴ := by
              rw [hU_left, Matrix.mul_one, diagonal_conjTranspose]
        _ = U * diagonal (fun i ↦ star (d i) * d i) * Uᴴ := by
              rw [diagonal_mul_diagonal]; rfl
    have hsub : Mᴴ * M - P = U * diagonal (fun i ↦ star (d i) * d i - p i) * Uᴴ := by
      rw [hMM_eq]
      calc U * diagonal (fun i ↦ star (d i) * d i) * Uᴴ - U * diagonal p * Uᴴ
          = (U * diagonal (fun i ↦ star (d i) * d i) - U * diagonal p) * Uᴴ :=
              (Matrix.sub_mul _ _ _).symm
        _ = U * (diagonal (fun i ↦ star (d i) * d i) - diagonal p) * Uᴴ := by
              rw [← Matrix.mul_sub]
        _ = U * diagonal (fun i ↦ star (d i) * d i - p i) * Uᴴ := by
              rw [← diagonal_sub]
    have hdiag_psd : (diagonal (fun i ↦ star (d i) * d i - p i)).PosSemidef := by
      refine PosSemidef.diagonal fun i ↦ ?_
      rcases hd_dich i with h0 | h1
      · simp [p, h0]
      · have hne : d i ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1; linarith
        have hsq : (1 : ℝ) ≤ ‖d i‖ ^ 2 := by nlinarith
        have hval : star (d i) * d i - p i = (((‖d i‖ ^ 2 - 1 : ℝ)) : ℂ) := by
          simp only [p, ite_eq_right hne, RCLike.star_def, Complex.conj_mul',
            Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
        rw [hval]
        change (0 : ℂ) ≤ (((‖d i‖ ^ 2 - 1 : ℝ)) : ℂ)
        rw [Complex.nonneg_iff]
        exact ⟨sub_nonneg.mpr hsq, by simp only [Complex.ofReal_im]⟩
    rw [Matrix.le_iff, hsub]
    exact hdiag_psd.mul_mul_conjTranspose_same U
  exact ⟨P, hP0, hP_proj, hPMP, hPM⟩

/-- Distance bound for nonzero normal matrices whose spectrum lies in
`{0} ∪ {z : ℂ | 1 ≤ ‖z‖}`. -/
theorem inv_two_mul_cos_le_nilpotentDist_of_isStarNormal {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM0 : M ≠ 0) (hM : IsStarNormal M)
    (hspec : spectrum ℂ M ⊆ ({0} : Set ℂ) ∪ {z : ℂ | 1 ≤ ‖z‖}) :
    (2 * Real.cos (Real.pi / (n + 2)))⁻¹ ≤ nilpotentDist M :=
  inv_two_mul_cos_le_nilpotentDist_of_exists_proj hn
    (exists_isStarProjection_mul_eq_of_isStarNormal hM0 hM hspec)

end BlockAndNormal

/-! ### 2. Hilbert-Space Distance Corollary -/

section HilbertCorollary

open ContinuousLinearMap

private noncomputable def isometryOfOrthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {u : Fin n → H} (hu : Orthonormal ℂ u) :
    EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H :=
  { toFun := fun x ↦ ∑ i : Fin n, x.ofLp i • u i
    map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun c x ↦ by simp [Finset.smul_sum, smul_smul]
    norm_map' := fun x ↦ by
      have hsq : ‖∑ i : Fin n, x.ofLp i • u i‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), PiLp.norm_sq_eq_of_L2]
        have hinner : ⟪∑ i : Fin n, x.ofLp i • u i, ∑ j : Fin n, x.ofLp j • u j⟫_ℂ =
            ∑ i : Fin n, star (x.ofLp i) * x.ofLp i := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum]
          have hrow : ∑ j : Fin n, ⟪x.ofLp i • u i, x.ofLp j • u j⟫_ℂ =
              ⟪x.ofLp i • u i, x.ofLp i • u i⟫_ℂ := by
            refine Finset.sum_eq_single i (fun j _ hji ↦ ?_)
              (fun h ↦ absurd (Finset.mem_univ i) h)
            rw [inner_smul_left, inner_smul_right,
              orthonormal_iff_ite.mp hu i j, ite_eq_right hji.symm,
              mul_zero, mul_zero]
          rw [hrow, inner_smul_left, inner_smul_right,
            orthonormal_iff_ite.mp hu i i, ite_eq_left rfl, mul_one, ← RCLike.star_def]
        rw [hinner, RCLike.re_to_complex, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma adjoint_comp_isometryOfOrthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {u : Fin n → H} (hu : Orthonormal ℂ u) :
    ((isometryOfOrthonormal hu).toContinuousLinearMap)† ∘L
      (isometryOfOrthonormal hu).toContinuousLinearMap = 1 := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [comp_apply, adjoint_inner_left, one_apply_eq_self x]
  exact (isometryOfOrthonormal hu).inner_map_map x y

/-- **Hilbert-space distance corollary** (pairwise distance form): if `0 < n` and
`(n : Cardinal) ≤ Module.rank ℂ H`, then the infimum distance between `projSupportedSet H` and
`{N : H →L[ℂ] H | N ^ n = 0}` equals `nilpotentDist Q` for every
`Q ∈ rankProjSet n 1`. -/
theorem sInf_dist_projSupportedSet_pow_eq_nilpotentDist {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (hn : 0 < n)
    (hdim : (n : Cardinal) ≤ Module.rank ℂ H)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q ∈ rankProjSet n 1) :
    sInf ((fun p : (H →L[ℂ] H) × (H →L[ℂ] H) ↦ ‖p.1 - p.2‖) ''
      {p : (H →L[ℂ] H) × (H →L[ℂ] H) | p.1 ∈ projSupportedSet H ∧ p.2 ^ n = 0}) =
    nilpotentDist Q := by
  obtain ⟨v, hv⟩ := Module.le_rank_iff.mp hdim
  let u : Fin n → H := InnerProductSpace.gramSchmidtNormed ℂ v
  have hu : Orthonormal ℂ u := InnerProductSpace.gramSchmidtNormed_orthonormal hv
  let V_li : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H := isometryOfOrthonormal hu
  let V : EuclideanSpace ℂ (Fin n) →L[ℂ] H := V_li.toContinuousLinearMap
  have hVV : V† ∘L V = 1 := adjoint_comp_isometryOfOrthonormal hu
  let Φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) → (H →L[ℂ] H) :=
    fun X ↦ V ∘L X ∘L V†
  have hV_norm_le : ‖V‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖V_li x‖ ≤ 1 * ‖x‖
    rw [V_li.norm_map, one_mul]
  have hVd_norm_le : ‖V†‖ ≤ 1 := by rwa [adjoint.norm_map]
  have hΦ_norm : ∀ X, ‖Φ X‖ ≤ ‖X‖ := fun X ↦ by
    dsimp only [Φ]
    calc ‖V ∘L X ∘L V†‖
        ≤ ‖V‖ * ‖X ∘L V†‖ := opNorm_comp_le _ _
      _ ≤ 1 * (‖X‖ * ‖V†‖) :=
          mul_le_mul hV_norm_le (opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖X‖ * 1) := by gcongr
      _ = ‖X‖ := by ring
  have hΦ_sub : ∀ X Y, Φ (X - Y) = Φ X - Φ Y := fun X Y ↦ by
    dsimp only [Φ]
    rw [sub_comp, comp_sub]
  have hΦ_mul : ∀ X Y, Φ (X * Y) = Φ X * Φ Y := fun X Y ↦ by
    dsimp only [Φ]
    change V ∘L (X ∘L Y) ∘L V† = (V ∘L X ∘L V†) ∘L (V ∘L Y ∘L V†)
    calc V ∘L (X ∘L Y) ∘L V†
        = V ∘L (X * (1 : _ →L[ℂ] _) * Y) ∘L V† := by rw [mul_one]; rfl
      _ = V ∘L (X * (V† ∘L V) * Y) ∘L V† := by rw [hVV]
      _ = (V ∘L X ∘L V†) ∘L (V ∘L Y ∘L V†) := by
          simp only [ContinuousLinearMap.mul_def, comp_assoc]
  have hΦ_pow : ∀ k : ℕ, 0 < k → ∀ X, (Φ X) ^ k = Φ (X ^ k) := by
    intro k hk X
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ (Φ X), pow_succ X, ih (Nat.succ_pos m), hΦ_mul]
  have hΦ_star : ∀ X, star (Φ X) = Φ (star X) := fun X ↦ by
    change (V ∘L X ∘L V†)† = V ∘L X† ∘L V†
    rw [adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc]
  have hPQ_mem : Φ (Matrix.toEuclideanCLM (𝕜 := ℂ) Q) ∈ projSupportedSet H := by
    have hQs : IsStarProjection (Matrix.toEuclideanCLM (𝕜 := ℂ) Q) :=
      Matrix.toEuclideanCLM_isStarProjection_iff.mpr (mem_rankProjSet_iff.mp hQ).1
    have hΦ_proj : IsStarProjection (Φ (Matrix.toEuclideanCLM (𝕜 := ℂ) Q)) := by
      refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
      · rw [← hΦ_mul, hQs.isIdempotentElem.eq]
      · rw [hΦ_star, hQs.isSelfAdjoint.star_eq]
    have hΦ_ne0 : Φ (Matrix.toEuclideanCLM (𝕜 := ℂ) Q) ≠ 0 := by
      intro h0
      have hQ0 : Matrix.toEuclideanCLM (𝕜 := ℂ) Q = 0 := by
        calc Matrix.toEuclideanCLM (𝕜 := ℂ) Q
            = (1 : _ →L[ℂ] _) * Matrix.toEuclideanCLM (𝕜 := ℂ) Q * (1 : _ →L[ℂ] _) := by
                rw [one_mul, mul_one]
          _ = V† ∘L Φ (Matrix.toEuclideanCLM (𝕜 := ℂ) Q) ∘L V := by
                rw [← hVV]; simp only [Φ, ContinuousLinearMap.mul_def, comp_assoc]
          _ = 0 := by rw [h0, zero_comp, comp_zero]
      have hQ0_mat : Q = 0 :=
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective (by simpa using hQ0)
      have hQrk : Q.rank = 1 := (mem_rankProjSet_iff.mp hQ).2
      rw [hQ0_mat, Matrix.rank_zero] at hQrk
      omega
    exact isStarProjection_mem_projSupportedSet hΦ_ne0 hΦ_proj
  let S : Set ℝ := (fun p : (H →L[ℂ] H) × (H →L[ℂ] H) ↦ ‖p.1 - p.2‖) ''
    {p : (H →L[ℂ] H) × (H →L[ℂ] H) | p.1 ∈ projSupportedSet H ∧ p.2 ^ n = 0}
  have hS_ne : S.Nonempty :=
    ⟨‖Φ (Matrix.toEuclideanCLM (𝕜 := ℂ) Q) - 0‖, ⟨Φ (Matrix.toEuclideanCLM (𝕜 := ℂ) Q), 0⟩,
      ⟨hPQ_mem, zero_pow hn.ne'⟩, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨p, _, rfl⟩; exact norm_nonneg _⟩
  refine le_antisymm ?_ ?_
  · rw [nilpotentDist_def]
    refine le_csInf ⟨‖Q - 0‖, 0, IsNilpotent.zero, rfl⟩ ?_
    rintro _ ⟨N, hN, rfl⟩
    have hNn : N ^ n = 0 := (isNilpotent_iff_pow_eq_zero N).mp hN
    have hΦNn : (Φ (Matrix.toEuclideanCLM (𝕜 := ℂ) N)) ^ n = 0 := by
      rw [hΦ_pow n hn, ← map_pow, hNn, map_zero]
      dsimp only [Φ]
      rw [zero_comp, comp_zero]
    refine (csInf_le hS_bdd ⟨⟨Φ (Matrix.toEuclideanCLM (𝕜 := ℂ) Q),
        Φ (Matrix.toEuclideanCLM (𝕜 := ℂ) N)⟩, ⟨hPQ_mem, hΦNn⟩, rfl⟩).trans ?_
    dsimp only
    rw [← hΦ_sub, ← map_sub]
    exact (hΦ_norm _).trans_eq (Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ) (Q - N))
  · refine le_csInf hS_ne ?_
    rintro _ ⟨⟨M, N⟩, ⟨hM, hN⟩, rfl⟩
    exact (nilpotentDist_le_powNilpotentDist_of_mem_projSupportedSet hn hQ hM).trans
      (powNilpotentDist_le_norm_sub hN)

/-- **Hilbert-space distance corollary** (operator-distance infimum form): if `0 < n`,
`(n : Cardinal) ≤ Module.rank ℂ H`, and `Q ∈ rankProjSet n 1`, then
`sInf (powNilpotentDist n '' projSupportedSet H) = nilpotentDist Q`. -/
theorem sInf_powNilpotentDist_projSupportedSet_eq_nilpotentDist {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (hn : 0 < n)
    (hdim : (n : Cardinal) ≤ Module.rank ℂ H)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q ∈ rankProjSet n 1) :
    sInf (powNilpotentDist n '' projSupportedSet H) = nilpotentDist Q := by
  have hpair := sInf_dist_projSupportedSet_pow_eq_nilpotentDist hn hdim hQ
  let S_pair : Set ℝ := (fun p : (H →L[ℂ] H) × (H →L[ℂ] H) ↦ ‖p.1 - p.2‖) ''
    {p : (H →L[ℂ] H) × (H →L[ℂ] H) | p.1 ∈ projSupportedSet H ∧ p.2 ^ n = 0}
  have hS_ne : S_pair.Nonempty := by
    by_contra h_empty
    have h_eq : sInf S_pair = nilpotentDist Q := hpair
    rw [Set.not_nonempty_iff_eq_empty.mp h_empty, Real.sInf_empty] at h_eq
    have hQ_val := nilpotentDist_of_mem_rankProjSet_one hn hQ
    have hθ : 0 < Real.pi / ((n : ℝ) + 2) := div_pos Real.pi_pos (by positivity)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hθ_lt : Real.pi / ((n : ℝ) + 2) < Real.pi / 2 :=
      div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
    have hcos : 0 < Real.cos (Real.pi / ((n : ℝ) + 2)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
    have hpos : 0 < nilpotentDist Q := by rw [hQ_val]; positivity
    linarith
  have hM_ne : (powNilpotentDist n '' projSupportedSet H).Nonempty := by
    obtain ⟨_, ⟨M, N⟩, ⟨hM, _⟩, rfl⟩ := hS_ne
    exact ⟨powNilpotentDist n M, M, hM, rfl⟩
  have hM_bdd : BddBelow (powNilpotentDist n '' projSupportedSet H) :=
    ⟨0, by rintro _ ⟨M', _, rfl⟩; exact powNilpotentDist_nonneg n M'⟩
  refine le_antisymm ?_ ?_
  · rw [← hpair]
    refine le_csInf hS_ne ?_
    rintro _ ⟨⟨M, N⟩, ⟨hM, hN⟩, rfl⟩
    exact (csInf_le hM_bdd ⟨M, hM, rfl⟩).trans (powNilpotentDist_le_norm_sub hN)
  · refine le_csInf hM_ne ?_
    rintro _ ⟨M, hM, rfl⟩
    exact nilpotentDist_le_powNilpotentDist_of_mem_projSupportedSet hn hQ hM

/-- **Hilbert-space distance corollary** (trigonometric form): if `0 < n` and
`(n : Cardinal) ≤ Module.rank ℂ H`, then the infimum distance between `projSupportedSet H` and
`{N : H →L[ℂ] H | N ^ n = 0}` equals `(2 * Real.cos (Real.pi / (n + 2)))⁻¹`. -/
theorem sInf_dist_projSupportedSet_pow_eq_inv_two_mul_cos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (hn : 0 < n)
    (hdim : (n : Cardinal) ≤ Module.rank ℂ H) :
    sInf ((fun p : (H →L[ℂ] H) × (H →L[ℂ] H) ↦ ‖p.1 - p.2‖) ''
      {p : (H →L[ℂ] H) × (H →L[ℂ] H) | p.1 ∈ projSupportedSet H ∧ p.2 ^ n = 0}) =
    (2 * Real.cos (Real.pi / (n + 2)))⁻¹ := by
  obtain ⟨Q, hQ⟩ := nonempty_rankProjSet (n := n) (m := 1) hn
  rw [sInf_dist_projSupportedSet_pow_eq_nilpotentDist hn hdim hQ,
    nilpotentDist_of_mem_rankProjSet_one hn hQ]

end HilbertCorollary

/-! ### 3. Intended-Domain Joint Non-Vacuity Witnesses -/

section Witnesses

section MatrixWitness

open Matrix

/-- Intended-domain witness in $M_3(\mathbb{C})$: there exist a non-normal, non-projection
matrix `M` and a rank-`2` orthogonal projection `P` jointly satisfying `P ≠ 0`,
`IsStarProjection P`, `P * M * P = M`, `P ≤ Mᴴ * M`, `P.rank = 2`, `¬ IsStarNormal M`, `M ≠ P`,
and the rank-`2` trigonometric lower bound `(2 * Real.cos (Real.pi / (3 - 2 + 3)))⁻¹ ≤
nilpotentDist M`. -/
theorem exists_nonNormal_nonProjection_projSupported_fin_three :
    ∃ M P : Matrix (Fin 3) (Fin 3) ℂ,
      P ≠ 0 ∧ IsStarProjection P ∧ P * M * P = M ∧ P ≤ Mᴴ * M ∧
        P.rank = 2 ∧ ¬ IsStarNormal M ∧ M ≠ P ∧
        (2 * Real.cos (Real.pi / (3 - (2 : ℝ) + 3)))⁻¹ ≤ nilpotentDist M := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := of fun i j ↦
    if i = 0 ∧ j = 0 then 2
    else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 1 then 2
    else 0
  let p : Fin 3 → ℂ := fun i ↦ if i.val < 2 then 1 else 0
  let P : Matrix (Fin 3) (Fin 3) ℂ := diagonal p
  have hP0 : P ≠ 0 := by
    intro h0
    have hval := congrFun (congrFun h0 0) 0
    simp [P, p] at hval
  have hP_proj : IsStarProjection P := by
    refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
    · change P * P = P
      dsimp only [P]; rw [diagonal_mul_diagonal]
      congr 1; ext i; fin_cases i <;> simp [p]
    · change Pᴴ = P
      dsimp only [P]; rw [diagonal_conjTranspose]
      congr 1; ext i; fin_cases i <;> simp [p]
  have hPMP : P * M * P = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, p, M, Matrix.mul_apply, Fin.sum_univ_three]
  have hPM : P ≤ Mᴴ * M := by
    rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
    refine ⟨(posSemidef_conjTranspose_mul_self M).isHermitian.sub hP_proj.isHermitian,
      fun x ↦ ?_⟩
    have hsub_eval : star x ⬝ᵥ (Mᴴ * M - P) *ᵥ x =
        2 * ((x 0 + x 1) * star (x 0 + x 1)) + x 0 * star (x 0) + 2 * (x 1 * star (x 1)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply,
        conjTranspose_apply, P, p, M, of_apply, diagonal_apply, Fin.sum_univ_three,
        Fin.isValue, Pi.star_apply]
      norm_num
      ring
    have hsq : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hsub_eval, hsq (x 0 + x 1), hsq (x 0), hsq (x 1), Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      positivity
    · simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
  have hrk : P.rank = 2 := by
    rw [rank_diagonal, Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ p i ≠ 0) =
        Finset.univ.filter (fun i : Fin 3 ↦ i.val < 2) := by
      ext i
      simp only [p, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not]
    rw [hfilt]
    decide
  have hnot_norm : ¬ IsStarNormal M := by
    intro hnorm
    have hcomm : star M * M = M * star M := (@star_comm_self _ _ _ M hnorm).eq
    have h00 := congrFun (congrFun hcomm 0) 0
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply, M,
      of_apply, Fin.sum_univ_three, Fin.isValue] at h00
    norm_num at h00
  have hne : M ≠ P := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [M, P, p] at h00
  exact ⟨M, P, hP0, hP_proj, hPMP, hPM, hrk, hnot_norm, hne,
    inv_two_mul_cos_le_nilpotentDist_of_rank_eq (by norm_num) hP0 hP_proj hPMP hPM hrk⟩

end MatrixWitness

section HilbertWitness

open ContinuousLinearMap

/-- For every `n : ℕ`, `(n : Cardinal) ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2)`. -/
theorem natCast_le_rank_lp_two_complex (n : ℕ) :
    (n : Cardinal) ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  refine Module.le_rank_iff.mpr ?_
  let f : Fin n → ℕ := fun k ↦ k.val
  have hf : Function.Injective f := fun i j h ↦ Fin.ext h
  exact ⟨fun k ↦ lp.single 2 k.val (1 : ℂ),
    (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℂ) (p := 2)).comp f hf⟩

/-- Infinite-dimensional intended-domain witness on `lp (fun _ : ℕ ↦ ℂ) 2`: for every `0 < n`,
the distance between `projSupportedSet (lp (fun _ : ℕ ↦ ℂ) 2)` and `{N | N ^ n = 0}` equals
`(2 * Real.cos (Real.pi / (n + 2)))⁻¹`, and there exists a non-normal, non-idempotent operator
`M ∈ projSupportedSet (lp (fun _ : ℕ ↦ ℂ) 2)` satisfying
`(2 * Real.cos (Real.pi / (n + 2)))⁻¹ ≤ powNilpotentDist n M`. -/
theorem exists_nonNormal_nonProjection_projSupported_lp_two_complex {n : ℕ} (hn : 0 < n) :
    sInf ((fun p : (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ×
          (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ↦ ‖p.1 - p.2‖) ''
        {p | p.1 ∈ projSupportedSet (lp (fun _ : ℕ ↦ ℂ) 2) ∧ p.2 ^ n = 0}) =
      (2 * Real.cos (Real.pi / (n + 2)))⁻¹ ∧
    ∃ M ∈ projSupportedSet (lp (fun _ : ℕ ↦ ℂ) 2), ¬ IsStarNormal M ∧ M * M ≠ M ∧
      (2 * Real.cos (Real.pi / (n + 2)))⁻¹ ≤ powNilpotentDist n M := by
  refine ⟨sInf_dist_projSupportedSet_pow_eq_inv_two_mul_cos hn
    (natCast_le_rank_lp_two_complex n), ?_⟩
  let u : Fin 2 → lp (fun _ : ℕ ↦ ℂ) 2 := fun k ↦ lp.single 2 k.val (1 : ℂ)
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [u]
    · have hij' : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      simp [u, lp.inner_single_left, hij, hij']
  let V_li : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := isometryOfOrthonormal hu
  let V : EuclideanSpace ℂ (Fin 2) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := V_li.toContinuousLinearMap
  have hVV : V† ∘L V = 1 := adjoint_comp_isometryOfOrthonormal hu
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2
    else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 1 then 2
    else 0
  let P₀ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let M_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) M₀
  let P_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) P₀
  let M := V ∘L M_clm ∘L V†
  let P := V ∘L P_clm ∘L V†
  have hP0_mat : P₀ ≠ 0 := one_ne_zero
  have hPM₀ : P₀ ≤ M₀.conjTranspose * M₀ := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨((Matrix.posSemidef_conjTranspose_mul_self M₀).isHermitian.sub
      Matrix.isHermitian_one), fun x ↦ ?_⟩
    have hsub : star x ⬝ᵥ Matrix.mulVec (M₀.conjTranspose * M₀ - P₀) x =
        2 * ((x 0 + x 1) * star (x 0 + x 1)) + x 0 * star (x 0) + 2 * (x 1 * star (x 1)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, P₀, M₀, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two,
        Fin.isValue, Pi.star_apply]
      norm_num
      ring
    have hsq : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hsub, hsq (x 0 + x 1), hsq (x 0), hsq (x 1), Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      positivity
    · simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
  have hΦ_mul : ∀ X Y, (V ∘L X ∘L V†) * (V ∘L Y ∘L V†) = V ∘L (X * Y) ∘L V† := fun X Y ↦ by
    change (V ∘L X ∘L V†) ∘L (V ∘L Y ∘L V†) = V ∘L (X ∘L Y) ∘L V†
    calc (V ∘L X ∘L V†) ∘L (V ∘L Y ∘L V†)
        = V ∘L (X * (V† ∘L V) * Y) ∘L V† := by
            simp only [ContinuousLinearMap.mul_def, comp_assoc]
      _ = V ∘L (X ∘L Y) ∘L V† := by rw [hVV, mul_one]; rfl
  have hΦ_star : ∀ X, star (V ∘L X ∘L V†) = V ∘L star X ∘L V† := fun X ↦ by
    change (V ∘L X ∘L V†)† = V ∘L X† ∘L V†
    rw [adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc]
  have hP_proj : IsStarProjection P := by
    refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
    · dsimp only [P]
      rw [hΦ_mul]
      dsimp only [P_clm, P₀]
      rw [map_one, mul_one]
    · dsimp only [P]
      rw [hΦ_star]
      dsimp only [P_clm, P₀]
      rw [map_one, star_one]
  have hP0 : P ≠ 0 := by
    intro h0
    have h1 : P_clm = 0 := by
      calc P_clm = (1 : _ →L[ℂ] _) * P_clm * (1 : _ →L[ℂ] _) := by rw [one_mul, mul_one]
        _ = V† ∘L P ∘L V := by
              rw [← hVV]; simp only [P, ContinuousLinearMap.mul_def, comp_assoc]
        _ = 0 := by rw [h0, zero_comp, comp_zero]
    have hP0' : P₀ = 0 :=
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective (by simpa [P_clm] using h1)
    exact hP0_mat hP0'
  have hPMP : P * M * P = M := by
    dsimp only [P, M]
    rw [hΦ_mul, hΦ_mul]
    congr 2
    simp [P_clm, P₀]
  have hPM : P ≤ star M * M := by
    have hconj : star M * M - P = V ∘L (star M_clm * M_clm - P_clm) ∘L V† := by
      dsimp only [P]
      rw [hΦ_star, hΦ_mul, ← comp_sub, ← sub_comp]
    have hle_clm : 0 ≤ star M_clm * M_clm - P_clm := by
      rw [sub_nonneg]
      simpa only [P_clm, M_clm, ← map_star, ← map_mul, Matrix.toEuclideanCLM_le_iff,
        Matrix.star_eq_conjTranspose] using hPM₀
    have hA_pos : (star M_clm * M_clm - P_clm).IsPositive :=
      nonneg_iff_isPositive.mp hle_clm
    have hconj_pos : (V ∘L (star M_clm * M_clm - P_clm) ∘L V†).IsPositive := by
      refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
      · have h1 : ⟪(V ∘L (star M_clm * M_clm - P_clm) ∘L V†) x, y⟫_ℂ =
            ⟪(star M_clm * M_clm - P_clm) ((V†) x), (V†) y⟫_ℂ := by
          rw [comp_apply, comp_apply, ← adjoint_inner_right V _ y]
        have h2 : ⟪x, (V ∘L (star M_clm * M_clm - P_clm) ∘L V†) y⟫_ℂ =
            ⟪(V†) x, (star M_clm * M_clm - P_clm) ((V†) y)⟫_ℂ := by
          rw [comp_apply, comp_apply, ← adjoint_inner_left V _ x]
        change ⟪(V ∘L (star M_clm * M_clm - P_clm) ∘L V†) x, y⟫_ℂ =
          ⟪x, (V ∘L (star M_clm * M_clm - P_clm) ∘L V†) y⟫_ℂ
        rw [h1, h2]
        exact hA_pos.1 ((V†) x) ((V†) y)
      · have hx_pos := hA_pos.2 ((V†) x)
        rw [reApplyInnerSelf_apply] at hx_pos ⊢
        rw [comp_apply, comp_apply, ← adjoint_inner_right V _ x]
        exact hx_pos
    rw [← sub_nonneg, hconj, nonneg_iff_isPositive]
    exact hconj_pos
  have hnot_norm : ¬ IsStarNormal M := by
    intro hnorm
    have hconj : star M * M = M * star M := (@star_comm_self _ _ _ M hnorm).eq
    have heq_mat : star M₀ * M₀ = M₀ * star M₀ := by
      apply (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (star M₀ * M₀) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (M₀ * star M₀)
      have hmul : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
          Matrix.toEuclideanCLM (𝕜 := ℂ) (X * Y) =
            Matrix.toEuclideanCLM (𝕜 := ℂ) X * Matrix.toEuclideanCLM (𝕜 := ℂ) Y :=
        fun X Y ↦ map_mul _ X Y
      have hstar : Matrix.toEuclideanCLM (𝕜 := ℂ) (star M₀) = star M_clm := map_star _ M₀
      rw [hmul, hmul, hstar]
      have hconj2 : V† ∘L (star M * M) ∘L V = V† ∘L (M * star M) ∘L V := by rw [hconj]
      rw [hΦ_star, hΦ_mul, hΦ_mul] at hconj2
      calc star M_clm * M_clm
          = (1 : _ →L[ℂ] _) * (star M_clm * M_clm) * (1 : _ →L[ℂ] _) := by
              rw [one_mul, mul_one]
        _ = V† ∘L (V ∘L (star M_clm * M_clm) ∘L V†) ∘L V := by
              rw [← hVV]; simp only [ContinuousLinearMap.mul_def, comp_assoc]
        _ = V† ∘L (V ∘L (M_clm * star M_clm) ∘L V†) ∘L V := hconj2
        _ = (1 : _ →L[ℂ] _) * (M_clm * star M_clm) * (1 : _ →L[ℂ] _) := by
              rw [← hVV]; simp only [ContinuousLinearMap.mul_def, comp_assoc]
        _ = M_clm * star M_clm := by rw [one_mul, mul_one]
    have h00 := congrFun (congrFun heq_mat 0) 0
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, M₀,
      Matrix.of_apply, Fin.sum_univ_two, Fin.isValue] at h00
    norm_num at h00
  have hnot_idem : M * M ≠ M := by
    intro hid
    have heq_mat : M₀ * M₀ = M₀ := by
      apply (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (M₀ * M₀) = M_clm
      have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) (M₀ * M₀) = M_clm * M_clm :=
        map_mul _ M₀ M₀
      rw [hmul]
      have hid2 : V† ∘L (M * M) ∘L V = V† ∘L M ∘L V := by rw [hid]
      rw [hΦ_mul] at hid2
      calc M_clm * M_clm
          = (1 : _ →L[ℂ] _) * (M_clm * M_clm) * (1 : _ →L[ℂ] _) := by
              rw [one_mul, mul_one]
        _ = V† ∘L (V ∘L (M_clm * M_clm) ∘L V†) ∘L V := by
              rw [← hVV]; simp only [ContinuousLinearMap.mul_def, comp_assoc]
        _ = V† ∘L (V ∘L M_clm ∘L V†) ∘L V := hid2
        _ = (1 : _ →L[ℂ] _) * M_clm * (1 : _ →L[ℂ] _) := by
              rw [← hVV]; simp only [ContinuousLinearMap.mul_def, comp_assoc]
        _ = M_clm := by rw [one_mul, mul_one]
    have h00 := congrFun (congrFun heq_mat 0) 0
    simp only [Matrix.mul_apply, M₀, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue] at h00
    norm_num at h00
  have hM_mem : M ∈ projSupportedSet (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨P, hP0, hP_proj, hPMP, hPM⟩
  exact ⟨M, hM_mem, hnot_norm, hnot_idem,
    inv_two_mul_cos_le_powNilpotentDist_of_mem_projSupportedSet hn hM_mem⟩

end HilbertWitness

end Witnesses

end Papers.arxiv_2307_04463
