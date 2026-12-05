module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Algebraic Connectivity
   Characterization of Ensemble Random Hypergraphs", arXiv:2310.08700,
   https://arxiv.org/abs/2310.08700. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08700.TensorOps

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Courant–Fischer Theorem, Isometric Compression, and Single-Tensor Eigenvalue Tail Bound

This module formalizes Section 4.1 (`\label{thm:Courant-Fischer Theorem}`, Equation (32)) and
Section 4.2 (`\label{lma:single RT bound}`, Equation (33)) of Shih-Yu Chang,
*Algebraic Connectivity Characterization of Ensemble Random Hypergraphs*
(`TenConHypergraph_v2.tex`, `arXiv:2310.08700`).

## Main declarations

- **Courant–Fischer variational theorem and isometric compression
  (`\label{thm:Courant-Fischer Theorem}`, Equation (32))**:
  `courantFischer_maxMin`, `courantFischer_minMax`,
  `kthEigenvalue_le_kthEigenvalue_one_conjTranspose_mul_mul`,
  `exists_isometry_kthEigenvalue_one_eq`.
- **Single random tensor `k`-th eigenvalue tail bound (`\label{lma:single RT bound}`,
  Equation (33))**:
  `prob_kthEigenvalue_ge_le`.

## Source correspondence

All references are to `TenConHypergraph_v2.tex`:
- Theorem 1 (`\label{thm:Courant-Fischer Theorem}`, Equation (32)):
  `courantFischer_maxMin`, `courantFischer_minMax`,
  `kthEigenvalue_le_kthEigenvalue_one_conjTranspose_mul_mul`,
  `exists_isometry_kthEigenvalue_one_eq`.
- Lemma 1 (`\label{lma:single RT bound}`, Equation (38)): `prob_kthEigenvalue_ge_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Module NormedSpace ProbabilityTheory Set Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2310_08700

/-! ### 1. Courant–Fischer Theorem and Isometric Compression -/

section CourantFischer

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- **Courant–Fischer max–min theorem (`\label{thm:Courant-Fischer Theorem}`, Equation (32),
`=₁`)**: for a Hermitian tensor `𝒜` and `1 ≤ k ≤ card ι`, `λ_k(𝒜)` equals the supremum over
`k`-dimensional subspaces `S` of the infimum of the Rayleigh form `Re ⟪𝒜 x, x⟫` over unit vectors
in `S`. -/
theorem courantFischer_maxMin {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card ι) :
    kthEigenvalue A k =
      ⨆ S : {S : Submodule 𝕜 (EuclideanSpace 𝕜 ι) // Module.finrank 𝕜 S = k},
        ⨅ x : {x : EuclideanSpace 𝕜 ι // x ∈ (S : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) ∧ ‖x‖ = 1},
          RCLike.re ⟪A.toEuclideanLin (x : EuclideanSpace 𝕜 ι), (x : EuclideanSpace 𝕜 ι)⟫_𝕜 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  rw [kthEigenvalue_of_isHermitian hA hk1 hk2]
  simp only [Nat.add_sub_cancel]
  exact hT.eigenvalues_eq_iSup_iInf_re_inner finrank_euclideanSpace ⟨k', by omega⟩

open scoped Pointwise in
/-- **Courant–Fischer min–max theorem (`\label{thm:Courant-Fischer Theorem}`, Equation (31),
`=_2`)**: for a Hermitian tensor `𝒜` and `1 ≤ k ≤ card ι`, `λ_k(𝒜)` equals the infimum over
`(card ι - k + 1)`-dimensional subspaces `T` of the supremum of the Rayleigh form `Re ⟪𝒜 x, x⟫`
over unit vectors in `T`. -/
theorem courantFischer_minMax {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card ι) :
    kthEigenvalue A k =
      ⨅ T : {T : Submodule 𝕜 (EuclideanSpace 𝕜 ι) //
          Module.finrank 𝕜 T = Fintype.card ι - k + 1},
        ⨆ x : {x : EuclideanSpace 𝕜 ι // x ∈ (T : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) ∧ ‖x‖ = 1},
          RCLike.re ⟪A.toEuclideanLin (x : EuclideanSpace 𝕜 ι), (x : EuclideanSpace 𝕜 ι)⟫_𝕜 := by
  have hneg_cf := courantFischer_maxMin hA.neg (k := Fintype.card ι - k + 1)
    (by omega) (by omega)
  have hneg_eig := IsHermitian.kthEigenvalue_neg hA (k := Fintype.card ι - k + 1)
    (by omega) (by omega)
  have hidx : Fintype.card ι - (Fintype.card ι - k + 1) + 1 = k := by omega
  rw [hidx] at hneg_eig
  have hval : kthEigenvalue A k = -kthEigenvalue (-A) (Fintype.card ι - k + 1) := by linarith
  rw [hval, hneg_cf]
  have hinner (T : {T : Submodule 𝕜 (EuclideanSpace 𝕜 ι) //
      Module.finrank 𝕜 T = Fintype.card ι - k + 1}) :
      (⨅ x : {x : EuclideanSpace 𝕜 ι // x ∈ (T : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) ∧ ‖x‖ = 1},
        RCLike.re ⟪(-A).toEuclideanLin (x : EuclideanSpace 𝕜 ι),
          (x : EuclideanSpace 𝕜 ι)⟫_𝕜) =
      -(⨆ x : {x : EuclideanSpace 𝕜 ι //
          x ∈ (T : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) ∧ ‖x‖ = 1},
        RCLike.re ⟪A.toEuclideanLin (x : EuclideanSpace 𝕜 ι),
          (x : EuclideanSpace 𝕜 ι)⟫_𝕜) := by
    have hpt : ∀ x : {x : EuclideanSpace 𝕜 ι //
        x ∈ (T : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) ∧ ‖x‖ = 1},
        RCLike.re ⟪(-A).toEuclideanLin (x : EuclideanSpace 𝕜 ι), (x : EuclideanSpace 𝕜 ι)⟫_𝕜 =
          -RCLike.re ⟪A.toEuclideanLin (x : EuclideanSpace 𝕜 ι), (x : EuclideanSpace 𝕜 ι)⟫_𝕜 := by
      intro x
      rw [map_neg, LinearMap.neg_apply, inner_neg_left, map_neg]
    simp_rw [hpt]
    have hrange : (Set.range fun x : {x : EuclideanSpace 𝕜 ι //
        x ∈ (T : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) ∧ ‖x‖ = 1} ↦
        -RCLike.re ⟪A.toEuclideanLin (x : EuclideanSpace 𝕜 ι),
          (x : EuclideanSpace 𝕜 ι)⟫_𝕜) =
      -(Set.range fun x : {x : EuclideanSpace 𝕜 ι //
        x ∈ (T : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) ∧ ‖x‖ = 1} ↦
        RCLike.re ⟪A.toEuclideanLin (x : EuclideanSpace 𝕜 ι),
          (x : EuclideanSpace 𝕜 ι)⟫_𝕜) := by
      ext y; simp [neg_eq_iff_eq_neg]
    simp only [iInf, iSup]; rw [hrange, Real.sInf_neg]
  simp_rw [hinner]
  have hrange2 : (Set.range fun S : {T : Submodule 𝕜 (EuclideanSpace 𝕜 ι) //
      Module.finrank 𝕜 T = Fintype.card ι - k + 1} ↦
      -(sSup (Set.range fun x : {x : EuclideanSpace 𝕜 ι //
        x ∈ (S : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) ∧ ‖x‖ = 1} ↦
        RCLike.re ⟪A.toEuclideanLin (x : EuclideanSpace 𝕜 ι),
          (x : EuclideanSpace 𝕜 ι)⟫_𝕜))) =
    -(Set.range fun S : {T : Submodule 𝕜 (EuclideanSpace 𝕜 ι) //
      Module.finrank 𝕜 T = Fintype.card ι - k + 1} ↦
      sSup (Set.range fun x : {x : EuclideanSpace 𝕜 ι //
        x ∈ (S : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) ∧ ‖x‖ = 1} ↦
        RCLike.re ⟪A.toEuclideanLin (x : EuclideanSpace 𝕜 ι),
          (x : EuclideanSpace 𝕜 ι)⟫_𝕜)) := by
    ext y; simp [neg_eq_iff_eq_neg]
  simp only [iInf, iSup]; rw [hrange2, Real.sSup_neg, neg_neg]

private noncomputable def isometryToEuclideanLin {r : Type*} [Fintype r] [DecidableEq r]
    (V : Matrix ι r 𝕜) (hV : Vᴴ * V = 1) :
    EuclideanSpace 𝕜 r →ₗᵢ[𝕜] EuclideanSpace 𝕜 ι where
  toLinearMap := V.toEuclideanLin
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← RCLike.ofReal_inj (K := 𝕜)]
    push_cast
    simp only [← inner_self_eq_norm_sq_to_K, PiLp.inner_apply, RCLike.inner_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, starRingEnd_apply]
    calc ∑ i : ι, (∑ l : r, V i l * x.ofLp l) * star (∑ j : r, V i j * x.ofLp j)
        = ∑ j : r, ∑ l : r, ((Vᴴ * V) j l * x.ofLp l) * star (x.ofLp j) := by
          simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply,
            Matrix.conjTranspose_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : r, x.ofLp j * star (x.ofLp j) := by
          simp [hV, Matrix.one_apply]

/-- **Poincaré isometric compression bound**: if `V : Matrix ι r 𝕜` satisfies `Vᴴ * V = 1` with
`card ι - k + 1 ≤ card r`, then `λ_k(𝒜) ≤ λ_1(Vᴴ ⋆_M 𝒜 ⋆_M V)`. -/
theorem kthEigenvalue_le_kthEigenvalue_one_conjTranspose_mul_mul
    {r : Type*} [Fintype r] [DecidableEq r] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card ι)
    {V : Matrix ι r 𝕜} (hV : Vᴴ * V = 1) (hr : Fintype.card ι - k + 1 ≤ Fintype.card r) :
    kthEigenvalue A k ≤ kthEigenvalue (Vᴴ * A * V) 1 := by
  have hrpos : 1 ≤ Fintype.card r := by omega
  have hr_le : Fintype.card r ≤ Fintype.card ι := by
    have hfr := (isometryToEuclideanLin V hV).toLinearMap.finrank_le_finrank_of_injective
      (isometryToEuclideanLin V hV).injective
    simpa only [finrank_euclideanSpace] using hfr
  have hVAV : (Vᴴ * A * V).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  rw [kthEigenvalue_of_isHermitian hA hk1 hk2, kthEigenvalue_of_isHermitian hVAV le_rfl hrpos]
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hVAV
  have hsub := hT.eigenvalues_le_eigenvalues_of_isometry' hS
    finrank_euclideanSpace finrank_euclideanSpace (isometryToEuclideanLin V hV)
    (fun x ↦ by
      change ⟪(Vᴴ * A * V).toEuclideanLin x, x⟫_𝕜 =
        ⟪A.toEuclideanLin (V.toEuclideanLin x), V.toEuclideanLin x⟫_𝕜
      rw [hS x x, hT _ _, Matrix.inner_toEuclideanLin_toEuclideanLin])
    hr_le ⟨0, hrpos⟩
  have hidx : Fin.cast (Nat.add_sub_of_le hr_le)
      ((⟨0, hrpos⟩ : Fin (Fintype.card r)).addNat (Fintype.card ι - Fintype.card r)) =
      ⟨Fintype.card ι - Fintype.card r, by omega⟩ := by
    ext; simp only [Fin.val_cast, Fin.val_addNat]; omega
  rw [hidx] at hsub
  have hanti : hA.eigenvalues₀ ⟨k - 1, by omega⟩ ≤
      hA.eigenvalues₀ ⟨Fintype.card ι - Fintype.card r, by omega⟩ :=
    hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
  exact hanti.trans hsub

/-- **Exact attainment in Courant–Fischer isometric form**: for Hermitian `𝒜` and `1 ≤ k ≤ card ι`,
there exists an isometric matrix `V : Matrix ι (Fin (card ι - k + 1)) 𝕜` (`Vᴴ * V = 1`) such that
`λ_1(Vᴴ ⋆_M 𝒜 ⋆_M V) = λ_k(𝒜)`. -/
theorem exists_isometry_kthEigenvalue_one_eq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card ι) :
    ∃ V : Matrix ι (Fin (Fintype.card ι - k + 1)) 𝕜,
      Vᴴ * V = 1 ∧ kthEigenvalue (Vᴴ * A * V) 1 = kthEigenvalue A k := by
  let m : ℕ := Fintype.card ι - k + 1
  have hm : 0 < m := by omega
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  let V : Matrix ι (Fin m) 𝕜 := Matrix.of fun i j ↦ b ⟨k - 1 + j.1, by omega⟩ i
  have hVV : Vᴴ * V = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, Matrix.one_apply]
    have horth := b.orthonormal.2 (i := ⟨k - 1 + j₁.1, by omega⟩) (j := ⟨k - 1 + j₂.1, by omega⟩)
    have hinner : ⟪b ⟨k - 1 + j₁.1, by omega⟩, b ⟨k - 1 + j₂.1, by omega⟩⟫_𝕜 =
        ∑ i : ι, star (b ⟨k - 1 + j₁.1, by omega⟩ i) * b ⟨k - 1 + j₂.1, by omega⟩ i := by
      simp only [PiLp.inner_apply, RCLike.inner_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    by_cases hj : j₁ = j₂
    · subst hj
      have hnorm := b.orthonormal.1 ⟨k - 1 + j₁.1, by omega⟩
      rw [← hinner, inner_self_eq_norm_sq_to_K, hnorm, ← RCLike.ofReal_pow, one_pow,
        RCLike.ofReal_one]
      simp
    · have hne : (⟨k - 1 + j₁.1, by omega⟩ : Fin (Fintype.card ι)) ≠
          ⟨k - 1 + j₂.1, by omega⟩ := fun h ↦ hj (Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega))
      rw [← hinner, horth hne, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
  have hVAV : (Vᴴ * A * V).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  refine ⟨V, hVV, le_antisymm ?_
    (kthEigenvalue_le_kthEigenvalue_one_conjTranspose_mul_mul hA hk1 hk2 hVV
      (by simp only [Fintype.card_fin]; omega))⟩
  have hdiag : Vᴴ * A * V =
      Matrix.diagonal (fun j : Fin m ↦ (hA.eigenvalues₀ ⟨k - 1 + j.1, by omega⟩ : 𝕜)) := by
    ext j₁ j₂
    have heig : A *ᵥ (b ⟨k - 1 + j₂.1, by omega⟩).ofLp =
        (hA.eigenvalues₀ ⟨k - 1 + j₂.1, by omega⟩ : 𝕜) •
          (b ⟨k - 1 + j₂.1, by omega⟩).ofLp := by
      have h := congrArg WithLp.ofLp
        (hT.apply_eigenvectorBasis finrank_euclideanSpace ⟨k - 1 + j₂.1, by omega⟩)
      change A *ᵥ (b ⟨k - 1 + j₂.1, by omega⟩).ofLp =
        (hT.eigenvalues finrank_euclideanSpace ⟨k - 1 + j₂.1, by omega⟩ : 𝕜) •
          (b ⟨k - 1 + j₂.1, by omega⟩).ofLp
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using h
    have hmul : ∑ i : ι, star (b ⟨k - 1 + j₁.1, by omega⟩ i) *
        (A *ᵥ (b ⟨k - 1 + j₂.1, by omega⟩).ofLp) i =
        (hA.eigenvalues₀ ⟨k - 1 + j₂.1, by omega⟩ : 𝕜) *
          ⟪b ⟨k - 1 + j₁.1, by omega⟩, b ⟨k - 1 + j₂.1, by omega⟩⟫_𝕜 := by
      simp_rw [heig, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm _ (hA.eigenvalues₀ _ : 𝕜),
        mul_assoc, ← Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    calc (Vᴴ * A * V) j₁ j₂
        = ∑ i : ι, star (b ⟨k - 1 + j₁.1, by omega⟩ i) *
            (A *ᵥ (b ⟨k - 1 + j₂.1, by omega⟩).ofLp) i := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply,
            Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (hA.eigenvalues₀ ⟨k - 1 + j₂.1, by omega⟩ : 𝕜) *
            ⟪b ⟨k - 1 + j₁.1, by omega⟩, b ⟨k - 1 + j₂.1, by omega⟩⟫_𝕜 := hmul
      _ = Matrix.diagonal
            (fun j : Fin m ↦ (hA.eigenvalues₀ ⟨k - 1 + j.1, by omega⟩ : 𝕜)) j₁ j₂ := by
          by_cases hj : j₁ = j₂
          · subst hj
            have hnorm := b.orthonormal.1 ⟨k - 1 + j₁.1, by omega⟩
            rw [inner_self_eq_norm_sq_to_K, hnorm, ← RCLike.ofReal_pow, one_pow,
              RCLike.ofReal_one, mul_one, Matrix.diagonal_apply_eq]
          · have hne : (⟨k - 1 + j₁.1, by omega⟩ : Fin (Fintype.card ι)) ≠
                ⟨k - 1 + j₂.1, by omega⟩ := fun h ↦ hj (Fin.ext (by
              have := congrArg Fin.val h; dsimp at this; omega))
            rw [b.orthonormal.2 hne, mul_zero, Matrix.diagonal_apply_ne _ hj]
  rw [kthEigenvalue_of_isHermitian hVAV le_rfl (by simp [m]),
    kthEigenvalue_of_isHermitian hA hk1 hk2]
  have hmem_spec : hVAV.eigenvalues₀ ⟨0, by simp [m]⟩ ∈ spectrum ℝ (Vᴴ * A * V) := by
    rw [hVAV.spectrum_real_eq_range_eigenvalues]
    exact ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
      ⟨0, by simp [m]⟩, hVAV.eigenvalues_apply_equivOfCardEq _⟩
  have hmem_diag : hVAV.eigenvalues₀ ⟨0, by simp [m]⟩ ∈
      spectrum ℝ (Matrix.diagonal
        (fun j : Fin m ↦ (hA.eigenvalues₀ ⟨k - 1 + j.1, by omega⟩ : 𝕜))) :=
    Eq.subst (motive := fun M ↦ hVAV.eigenvalues₀ ⟨0, by simp [m]⟩ ∈ spectrum ℝ M)
      hdiag hmem_spec
  rw [spectrum.mem_iff] at hmem_diag
  have hnotunit : ¬ IsUnit (Matrix.diagonal fun j : Fin m ↦
      ((hVAV.eigenvalues₀ ⟨0, by simp [m]⟩ : 𝕜) -
        (hA.eigenvalues₀ ⟨k - 1 + j.1, by omega⟩ : 𝕜))) := by
    convert hmem_diag using 2
    ext j₁ j₂
    by_cases hj : j₁ = j₂
    · subst hj; simp [Algebra.algebraMap_eq_smul_one]
    · simp [hj, Algebra.algebraMap_eq_smul_one]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero, not_ne_iff,
    Finset.prod_eq_zero_iff] at hnotunit
  obtain ⟨j, _, hj⟩ := hnotunit
  have heq_val : hVAV.eigenvalues₀ ⟨0, by simp [m]⟩ = hA.eigenvalues₀ ⟨k - 1 + j.1, by omega⟩ :=
    RCLike.ofReal_inj.mp (sub_eq_zero.mp hj)
  rw [heq_val]
  exact hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))

end CourantFischer

/-! ### 2. Single Random Tensor `k`-th Eigenvalue Tail Bound (Lemma 1) -/

section SingleBound

open scoped Matrix.Norms.L2Operator

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Lemma 1 (`\label{lma:single RT bound}`, Equation (33))**: for a measurable bounded symmetric
random tensor `𝒳`, `1 ≤ k ≤ card ι`, `θ : ℝ`, `t > 0`, and any isometric compression
`V : Matrix ι (Fin (card ι - k + 1)) ℝ` (`Vᵀ * V = 1`),
`Pr(λ_k(𝒳) ≥ θ) ≤ e^{-tθ} 𝔼 Tr exp(t Vᵀ ⋆_M 𝒳 ⋆_M V)`. -/
theorem prob_kthEigenvalue_ge_le {X : Ω → Matrix ι ι ℝ} (hXm : AEMeasurable X μ)
    (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm) {B : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ B)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card ι) (θ : ℝ)
    {t : ℝ} (ht : 0 < t)
    {V : Matrix ι (Fin (Fintype.card ι - k + 1)) ℝ} (hV : Vᵀ * V = 1) :
    μ.real {ω | θ ≤ kthEigenvalue (X ω) k} ≤
      Real.exp (-t * θ) *
        ∫ ω, (tensorExp (t • (Vᵀ * X ω * V))).trace ∂μ := by
  let m : ℕ := Fintype.card ι - k + 1
  have hm : 0 < m := by omega
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let Y : Ω → Matrix (Fin m) (Fin m) ℝ := fun ω ↦ Vᵀ * X ω * V
  have hV' : Vᴴ * V = 1 := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV
  have hYm : AEMeasurable Y μ := by
    have hcont : Continuous fun M : Matrix ι ι ℝ ↦ Vᵀ * M * V :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact hcont.measurable.comp_aemeasurable hXm
  have hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm := by
    filter_upwards [hXs] with ω hω
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hω.eq, ← Matrix.mul_assoc]
  have hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ ‖Vᵀ‖ * B * ‖V‖ := by
    filter_upwards [hXb] with ω hω
    calc ‖Vᵀ * X ω * V‖ ≤ ‖Vᵀ * X ω‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Vᵀ‖ * ‖X ω‖) * ‖V‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
          (norm_nonneg _)
      _ ≤ ‖Vᵀ‖ * B * ‖V‖ := by gcongr
  set f : Ω → ℝ := fun ω ↦ (tensorExp (t • Y ω)).trace
  have hcont_f : Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦
      (tensorExp (t • M)).trace := by
    let _ : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℝ) := Matrix.l2OpNormedAlgebraReal
    let +nondep : NormedAlgebra ℚ (Matrix (Fin m) (Fin m) ℝ) :=
      .restrictScalars ℚ ℝ (Matrix (Fin m) (Fin m) ℝ)
    have htr : Continuous (Matrix.trace : Matrix (Fin m) (Fin m) ℝ → ℝ) := by
      change Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦ ∑ i, M i i; fun_prop
    simp only [tensorExp_def]
    exact htr.comp (NormedSpace.exp_continuous.comp (continuous_const_smul t))
  have hf_int : Integrable f μ := by
    let _ : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℝ) := Matrix.l2OpNormedAlgebraReal
    refine Integrable.of_bound (hcont_f.measurable.comp_aemeasurable hYm).aestronglyMeasurable
      ((Fintype.card (Fin m) : ℝ) * Real.exp (t * (‖Vᵀ‖ * B * ‖V‖))) ?_
    filter_upwards [hYs, hYb] with ω hs hb
    have hsym : (t • Y ω).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hs.smul t)
    have hnb : ‖t • Y ω‖ ≤ t * (‖Vᵀ‖ * B * ‖V‖) := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left hb ht.le
    have hexp_norm : ‖tensorExp (t • Y ω)‖ ≤ Real.exp (t * (‖Vᵀ‖ * B * ‖V‖)) := by
      rw [tensorExp_def, ← CFC.real_exp_eq_normedSpace_exp hsym.isSelfAdjoint]
      refine norm_cfc_le (Real.exp_nonneg _) fun x hx ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
      rw [hsym.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
        rw [hsym.l2_opNorm_eq_norm_eigenvalues]
        simpa only [Real.norm_eq_abs] using
          norm_le_pi_norm hsym.eigenvalues i : _ ≤ ‖t • Y ω‖).trans hnb))
    exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
      (mul_le_mul_of_nonneg_left hexp_norm (Nat.cast_nonneg _))
  have hf_nonneg : ∀ᵐ ω ∂μ, 0 ≤ f ω := by
    filter_upwards [hYs] with ω hs
    have hpd := IsHermitian.posDef_tensorExp (Matrix.isHermitian_iff_isSymm.mpr (hs.smul t))
    simpa only [RCLike.re_to_real] using hpd.posSemidef.trace_nonneg
  have hsub : {ω | θ ≤ kthEigenvalue (X ω) k} ⊆
      {ω | Real.exp (t * θ) ≤ f ω} ∪ {ω | ¬ (X ω).IsSymm} := by
    intro ω hω
    by_cases hsy : (X ω).IsSymm
    · left
      dsimp only [Set.mem_ofPred_eq] at hω ⊢
      have hH := Matrix.isHermitian_iff_isSymm.mpr hsy
      have hcf := kthEigenvalue_le_kthEigenvalue_one_conjTranspose_mul_mul hH hk1 hk2 hV'
        (by simp [m])
      have hYeq : Vᴴ * X ω * V = Y ω := by
        simp only [Y, Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [hYeq] at hcf
      have hYs_ω : (Y ω).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          hsy.eq, ← Matrix.mul_assoc]
      have hYH : (Y ω).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hYs_ω
      have hmax : θ ≤ (Y ω).lambdaMax := by
        have h1 := hω.trans hcf
        rwa [kthEigenvalue_one_eq_lambdaMax hYH] at h1
      obtain ⟨i₀, hi₀⟩ := hYH.exists_eigenvalues_eq_lambdaMax
      have htYH : (t • Y ω).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hYH.eq]
      have htr_sum : f ω = ∑ i : Fin m, Real.exp (t * hYH.eigenvalues i) := by
        let _ : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℝ) := Matrix.l2OpNormedAlgebraReal
        dsimp only [f]
        rw [tensorExp_def, ← CFC.real_exp_eq_normedSpace_exp htYH.isSelfAdjoint,
          ← cfc_comp_smul t Real.exp (Y ω) Real.continuous_exp.continuousOn hYH.isSelfAdjoint,
          hYH.trace_cfc]
        rfl
      rw [htr_sum]
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ hmax) ht.le)).trans
        (Finset.single_le_sum (f := fun i : Fin m ↦ Real.exp (t * hYH.eigenvalues i))
          (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))
    · right; exact hsy
  have hnull : μ.real {ω | ¬ (X ω).IsSymm} = 0 := by
    simp [Measure.real, ae_iff.mp hXs]
  have hmeas_le : μ.real {ω | θ ≤ kthEigenvalue (X ω) k} ≤
      μ.real {ω | Real.exp (t * θ) ≤ f ω} := by
    calc μ.real {ω | θ ≤ kthEigenvalue (X ω) k}
        ≤ μ.real ({ω | Real.exp (t * θ) ≤ f ω} ∪ {ω | ¬ (X ω).IsSymm}) :=
          measureReal_mono hsub
      _ ≤ μ.real {ω | Real.exp (t * θ) ≤ f ω} + μ.real {ω | ¬ (X ω).IsSymm} :=
          measureReal_union_le _ _
      _ = μ.real {ω | Real.exp (t * θ) ≤ f ω} := by rw [hnull, add_zero]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int (Real.exp (t * θ))
  have hstep : Real.exp (t * θ) * μ.real {ω | θ ≤ kthEigenvalue (X ω) k} ≤ ∫ ω, f ω ∂μ :=
    (mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le).trans hmarkov
  rw [neg_mul, Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
  exact hstep

end SingleBound

end Papers.arxiv_2310_08700
