module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrii Dmytryshyn, "Versal deformations: A
   tool of linear algebra", arXiv:2312.14910 (v1), https://arxiv.org/abs/2312.14910v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14910.BundleCodim

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Closure Relations of Similarity Orbits and Matrix Bundles

Frobenius-norm closure characterizations for similarity orbits and Jordan bundles, invariance of
Jordan bundle closures under bundle membership via Arnold's miniversal deformation, codimension
monotonicity under closure, and `7 × 7` nilpotent Jordan forms showing that strict orbit and bundle
codimension inequalities do not imply closure containment.

## Main declarations

* `Papers.arxiv_2312_14910.mem_closure_similarityOrbit_iff`,
  `similarityOrbit_subset_closure_iff`, `mem_closure_jordanBundle_iff`,
  `jordanBundle_subset_closure_iff`: Frobenius-norm closure characterizations.
* `arnoldSubmodule_replaceEigenval`, `mem_closure_jordanBundle_of_mem_jordanBundle`,
  `jordanBundle_subset_closure_of_mem_closure`: invariance of `arnoldSubmodule` and bundle closures.
* `orbitCodim_le_of_mem_closure_similarityOrbit`, `bundleCodim_le_of_mem_closure_jordanBundle`,
  `exists_strict_codim_not_mem_closure`: codimension monotonicity and `7 × 7` counterexample.

## Source correspondence

In `MinDef_Andrii.tex` (`arXiv:2312.14910v1`):
* Section 4, lines 921–924: Frobenius-norm orbit/bundle closure criteria.
* Section 4, Theorem 4.1 (`\label{defbun}`, lines 925–965): `arnoldSubmodule_replaceEigenval`,
  `mem_closure_jordanBundle_of_mem_jordanBundle`, `jordanBundle_subset_closure_of_mem_closure`.
* Section 4, line 973: `orbitCodim_le_of_mem_closure_similarityOrbit`,
  `bundleCodim_le_of_mem_closure_jordanBundle`, `exists_strict_codim_not_mem_closure`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Matrix Metric Set Topology
open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_2312_14910

/-! ### Frobenius-Norm Closure Characterizations of Orbits and Bundles -/

section ClosureCharacterizations

private lemma mem_closure_iff_frobenius {n : ℕ}
    (S : Set (Matrix (Fin n) (Fin n) ℂ)) (A : Matrix (Fin n) (Fin n) ℂ) :
    A ∈ closure S ↔ ∀ ε > 0, ∃ Y ∈ S, ‖A - Y‖ < ε := by
  rw [mem_closure_iff_nhds]; refine ⟨fun h ε hε ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨Y, hYU, hYS⟩ := h (Metric.ball A ε) (Metric.ball_mem_nhds A hε)
    exact ⟨Y, hYS, by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hYU⟩
  · obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
    obtain ⟨Y, hYS, hnorm⟩ := h ε hε
    exact ⟨Y, hsub (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hnorm), hYS⟩

private lemma continuous_conj_units {n : ℕ} (S : GL (Fin n) ℂ) :
    Continuous (fun X : Matrix (Fin n) (Fin n) ℂ ↦
      (S⁻¹ : GL (Fin n) ℂ) * X * (S : Matrix (Fin n) (Fin n) ℂ)) :=
  (continuous_const.mul continuous_id).mul continuous_const

private lemma conj_mem_closure_similarityOrbit {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ closure (similarityOrbit B)) (S : GL (Fin n) ℂ) :
    (S⁻¹ : GL (Fin n) ℂ) * A * (S : Matrix (Fin n) (Fin n) ℂ) ∈ closure (similarityOrbit B) := by
  have hsub : (fun X : Matrix (Fin n) (Fin n) ℂ ↦
      (S⁻¹ : GL (Fin n) ℂ) * X * (S : Matrix (Fin n) (Fin n) ℂ)) '' similarityOrbit B ⊆
        similarityOrbit B := by
    rintro _ ⟨Y, hY, rfl⟩; obtain ⟨C, rfl⟩ := mem_similarityOrbit_iff.mp hY
    exact mem_similarityOrbit_iff.mpr ⟨C * S, by simp [Matrix.mul_assoc]⟩
  exact closure_mono hsub
    (image_closure_subset_closure_image (continuous_conj_units S) ⟨A, hA, rfl⟩)

private lemma conj_mem_closure_jordanBundle {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ closure (jordanBundle B)) (S : GL (Fin n) ℂ) :
    (S⁻¹ : GL (Fin n) ℂ) * A * (S : Matrix (Fin n) (Fin n) ℂ) ∈ closure (jordanBundle B) := by
  have hsub : (fun X : Matrix (Fin n) (Fin n) ℂ ↦
      (S⁻¹ : GL (Fin n) ℂ) * X * (S : Matrix (Fin n) (Fin n) ℂ)) '' jordanBundle B ⊆
        jordanBundle B := by
    rintro _ ⟨Y, hY, rfl⟩; exact (conj_mem_jordanBundle_iff S).mpr hY
  exact closure_mono hsub
    (image_closure_subset_closure_image (continuous_conj_units S) ⟨A, hA, rfl⟩)

/-- Frobenius-norm characterization of `A ∈ closure (similarityOrbit B)`: for every `ε > 0`, there
exist `E` with `‖E‖ < ε` and `S ∈ GL (Fin n) ℂ` such that `S⁻¹ * (A + E) * S = B`. -/
theorem mem_closure_similarityOrbit_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ closure (similarityOrbit B) ↔
      ∀ ε > 0, ∃ E : Matrix (Fin n) (Fin n) ℂ, ‖E‖ < ε ∧
        ∃ S : GL (Fin n) ℂ,
          (S⁻¹ : GL (Fin n) ℂ) * (A + E) * (S : Matrix (Fin n) (Fin n) ℂ) = B := by
  rw [mem_closure_iff_frobenius]; refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨Y, hY, hdist⟩ := h ε hε; obtain ⟨C, hC⟩ := mem_similarityOrbit_iff.mp hY
    exact ⟨Y - A, by simpa [norm_sub_rev] using hdist, C⁻¹, by simp [← hC, Matrix.mul_assoc]⟩
  · obtain ⟨E, hE, S, hS⟩ := h ε hε
    exact ⟨A + E, mem_similarityOrbit_iff.mpr ⟨S⁻¹, by simp [← hS, Matrix.mul_assoc]⟩,
      by simpa using hE⟩

/-- `similarityOrbit A ⊆ closure (similarityOrbit B)` holds if and only if
`A ∈ closure (similarityOrbit B)`. -/
theorem similarityOrbit_subset_closure_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} :
    similarityOrbit A ⊆ closure (similarityOrbit B) ↔ A ∈ closure (similarityOrbit B) := by
  refine ⟨fun h ↦ h (self_mem_similarityOrbit A), fun hA Y hY ↦ ?_⟩
  obtain ⟨S, rfl⟩ := mem_similarityOrbit_iff.mp hY; exact conj_mem_closure_similarityOrbit hA S

/-- Frobenius-norm characterization of `A ∈ closure (jordanBundle B)`: for every `ε > 0`, there
exists `E` with `‖E‖ < ε` such that `A + E ∈ jordanBundle B`. -/
theorem mem_closure_jordanBundle_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ closure (jordanBundle B) ↔
      ∀ ε > 0, ∃ E : Matrix (Fin n) (Fin n) ℂ, ‖E‖ < ε ∧ A + E ∈ jordanBundle B := by
  rw [mem_closure_iff_frobenius]; refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨Y, hY, hdist⟩ := h ε hε
    exact ⟨Y - A, by simpa [norm_sub_rev] using hdist, by simpa using hY⟩
  · obtain ⟨E, hE, hAE⟩ := h ε hε; exact ⟨A + E, hAE, by simpa using hE⟩

end ClosureCharacterizations

/-! ### Closure of Matrix Bundles via Miniversal Deformations -/

section BundleClosureInvariance

/-- Replacing the eigenvalues of `J` by any injective tuple `μ` preserves `J.arnoldSubmodule`. -/
theorem arnoldSubmodule_replaceEigenval {K : Type*} [Field K] {n : ℕ}
    (J : JordanForm K n) (μ : Fin J.r → K) (hμ : Function.Injective μ) :
    (J.replaceEigenval μ hμ).arnoldSubmodule = J.arnoldSubmodule := by
  ext D; simp only [JordanForm.mem_arnoldSubmodule_iff, JordanForm.extractBlock_def,
    JordanForm.idxEquiv_def]; rfl

private lemma distinctEigenvalues_add_smul_one {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) :
    (A + c • (1 : Matrix (Fin k) (Fin k) ℂ)).distinctEigenvalues =
      A.distinctEigenvalues.map ⟨(· + c), add_left_injective c⟩ := by
  ext z; simp only [mem_distinctEigenvalues_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
  refine ⟨fun hnot ↦ ⟨z - c, ?_, sub_add_cancel z c⟩, fun ⟨w, hnot, hw⟩ ↦ ?_⟩
  · rwa [show A - (z - c) • (1 : Matrix (Fin k) (Fin k) ℂ) = A + c • 1 - z • 1 by
      rw [sub_smul]; abel]
  · subst hw; rwa [show A + c • (1 : Matrix (Fin k) (Fin k) ℂ) - (w + c) • 1 = A - w • 1 by
      rw [add_smul]; abel]

private lemma rank_blockDiagonal'_sigma {r : ℕ} {m : Fin r → ℕ}
    (B : ∀ i : Fin r, Matrix (Fin (m i)) (Fin (m i)) ℂ) :
    (blockDiagonal' B).rank = ∑ i : Fin r, (B i).rank := by
  let e : ((Σ i : Fin r, Fin (m i)) → ℂ) ≃ₗ[ℂ] (∀ i : Fin r, Fin (m i) → ℂ) :=
    LinearEquiv.piCurry ℂ (fun _ _ ↦ ℂ)
  let φ : (∀ i : Fin r, Fin (m i) → ℂ) →ₗ[ℂ] (∀ i : Fin r, Fin (m i) → ℂ) :=
    LinearMap.pi fun i ↦ (B i).mulVecLin ∘ₗ LinearMap.proj i
  have hcomp : e.toLinearMap ∘ₗ (blockDiagonal' B).mulVecLin = φ ∘ₗ e.toLinearMap := by
    refine LinearMap.ext fun x ↦ funext fun i' ↦ funext fun a' ↦ ?_
    change (blockDiagonal' B *ᵥ x) ⟨i', a'⟩ = (B i' *ᵥ fun c ↦ x ⟨i', c⟩) a'
    simp only [mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i' (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [blockDiagonal'_apply_ne _ _ _ hi.symm, zero_mul])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ i')))]
    simp
  have hrange : LinearMap.range (e.toLinearMap ∘ₗ (blockDiagonal' B).mulVecLin) =
      Submodule.pi Set.univ fun i ↦ LinearMap.range (B i).mulVecLin := by
    rw [hcomp, LinearMap.range_comp_of_range_eq_top _ e.range]
    ext y; simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, forall_true_left, φ]
    exact ⟨fun ⟨x, hx⟩ i ↦ ⟨x i, congrFun hx i⟩,
      fun h ↦ by choose x hx using h; exact ⟨x, funext hx⟩⟩
  let epi : (Submodule.pi Set.univ fun i ↦ LinearMap.range (B i).mulVecLin) ≃ₗ[ℂ]
      ∀ i : Fin r, LinearMap.range (B i).mulVecLin :=
    { toFun y i := ⟨y.1 i, y.2 i trivial⟩, invFun z := ⟨fun i ↦ (z i).1, fun i _ ↦ (z i).2⟩,
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  rw [Matrix.rank, ← e.finrank_map_eq, ← LinearMap.range_comp, hrange, epi.finrank_eq,
    Module.finrank_pi_fintype]; rfl

private lemma rank_blockDiagonal'_sub_smul_pow {r : ℕ} {m : Fin r → ℕ}
    (B : ∀ i : Fin r, Matrix (Fin (m i)) (Fin (m i)) ℂ) (z : ℂ) (d : ℕ) :
    ((blockDiagonal' B - z • (1 : Matrix (Σ i : Fin r, Fin (m i))
        (Σ i : Fin r, Fin (m i)) ℂ)) ^ d).rank =
      ∑ i : Fin r, ((B i - z • (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ)) ^ d).rank := by
  have hblk : (blockDiagonal' B - z • (1 : Matrix (Σ i : Fin r, Fin (m i))
        (Σ i : Fin r, Fin (m i)) ℂ)) ^ d =
      blockDiagonal' fun i : Fin r ↦ (B i - z • (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ)) ^ d := by
    rw [← blockDiagonal'_one, ← blockDiagonal'_smul, ← blockDiagonal'_sub, ← blockDiagonal'_pow]
    rfl
  rw [hblk, rank_blockDiagonal'_sigma]

private lemma ofFn_eq_of_antitone_sum_min_eq {t₁ t₂ : ℕ} {u : Fin t₁ → ℕ} {v : Fin t₂ → ℕ}
    (hu_pos : ∀ j, 0 < u j) (hu_anti : Antitone u)
    (hv_pos : ∀ j, 0 < v j) (hv_anti : Antitone v)
    (hmin : ∀ d : ℕ, ∑ j : Fin t₁, min d (u j) = ∑ j : Fin t₂, min d (v j)) :
    List.ofFn u = List.ofFn v := by
  have hstep {t : ℕ} (w : Fin t → ℕ) (d : ℕ) : ∑ j : Fin t, min (d + 1) (w j) =
      ∑ j : Fin t, min d (w j) + (Finset.univ.filter fun j : Fin t ↦ d < w j).card := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega
  have hcard (d : ℕ) : (Finset.univ.filter fun j : Fin t₁ ↦ d < u j).card =
      (Finset.univ.filter fun j : Fin t₂ ↦ d < v j).card := by
    have h1 := hstep u d; have h2 := hstep v d; have hm0 := hmin d; have hm1 := hmin (d + 1); omega
  have ht : t₁ = t₂ := by
    have hc0 := hcard 0
    rw [Finset.filter_eq_self.mpr fun j _ ↦ hu_pos j,
      Finset.filter_eq_self.mpr fun j _ ↦ hv_pos j] at hc0
    simpa using hc0
  subst ht; congr 1; ext j; by_contra hne
  have hnot_lt {a b : Fin t₁ → ℕ} (ha : Antitone a) (hb : Antitone b)
      (hc : (Finset.univ.filter fun j' : Fin t₁ ↦ a j < a j').card =
        (Finset.univ.filter fun j' : Fin t₁ ↦ a j < b j').card) (hlt : a j < b j) : False := by
    have hsub₁ : (Finset.univ.filter fun j' : Fin t₁ ↦ a j < a j') ⊆ Finset.Iio j :=
      fun j' hj' ↦ by
        rw [Finset.mem_Iio]; by_contra! hge
        exact (lt_irrefl (a j)) (lt_of_lt_of_le (Finset.mem_filter.mp hj').2 (ha hge))
    have hsub₂ : Finset.Iic j ⊆ Finset.univ.filter fun j' : Fin t₁ ↦ a j < b j' := fun j' hj' ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j', lt_of_lt_of_le hlt (hb (Finset.mem_Iic.mp hj'))⟩
    have hle := (Finset.card_le_card hsub₁).trans_eq (Fin.card_Iio j)
    have hge := (Fin.card_Iic j).symm.trans_le (Finset.card_le_card hsub₂)
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hnot_lt hu_anti hv_anti (hcard (u j)) hlt
  · exact hnot_lt hv_anti hu_anti (hcard (v j)).symm hgt

private lemma eigenvalueBlockSizes_eq_of_sub_rank_eq {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (C : Matrix (Fin k) (Fin k) ℂ) (z₁ z₂ : ℂ)
    (hzA : z₁ ∈ A.distinctEigenvalues) (hzC : z₂ ∈ C.distinctEigenvalues)
    (hrank : ∀ d : ℕ, n - ((A - z₁ • 1) ^ d).rank = k - ((C - z₂ • 1) ^ d).rank) :
    A.eigenvalueBlockSizes z₁ = C.eigenvalueBlockSizes z₂ := by
  obtain ⟨J_A, S_A, hS_A⟩ := exists_units_conj_jordanForm_complex A
  obtain ⟨J_C, S_C, hS_C⟩ := exists_units_conj_jordanForm_complex C
  have hz_JA : z₁ ∈ J_A.toMatrix.distinctEigenvalues := by rwa [← hS_A, distinctEigenvalues_conj]
  have hz_JC : z₂ ∈ J_C.toMatrix.distinctEigenvalues := by rwa [← hS_C, distinctEigenvalues_conj]
  rw [distinctEigenvalues_toMatrix, Finset.mem_map] at hz_JA hz_JC
  obtain ⟨i_A, _, hi_A⟩ := hz_JA; obtain ⟨i_C, _, hi_C⟩ := hz_JC
  dsimp only [Function.Embedding.coeFn_mk] at hi_A hi_C
  rw [← eigenvalueBlockSizes_conj S_A A z₁, hS_A, ← hi_A, eigenvalueBlockSizes_toMatrix_eigenval,
    ← eigenvalueBlockSizes_conj S_C C z₂, hS_C, ← hi_C, eigenvalueBlockSizes_toMatrix_eigenval]
  refine ofFn_eq_of_antitone_sum_min_eq (J_A.blockSize_pos i_A) (J_A.antitone_blockSize i_A)
    (J_C.blockSize_pos i_C) (J_C.antitone_blockSize i_C) fun d ↦ ?_
  have hrA : n - ((A - z₁ • 1) ^ d).rank =
      ∑ j : Fin (J_A.numBlocks i_A), min d (J_A.blockSize i_A j) := by
    rw [← rank_conj_sub_smul_pow S_A A z₁ d, hS_A, ← hi_A,
      J_A.sub_rank_toMatrix_sub_smul_pow_eigenval i_A d]
  have hrC : k - ((C - z₂ • 1) ^ d).rank =
      ∑ j : Fin (J_C.numBlocks i_C), min d (J_C.blockSize i_C j) := by
    rw [← rank_conj_sub_smul_pow S_C C z₂ d, hS_C, ← hi_C,
      J_C.sub_rank_toMatrix_sub_smul_pow_eigenval i_C d]
  exact hrA.symm.trans ((hrank d).trans hrC)

private lemma segreCharacteristic_add_smul_one {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) :
    (A + c • (1 : Matrix (Fin k) (Fin k) ℂ)).segreCharacteristic = A.segreCharacteristic := by
  rw [segreCharacteristic_def, segreCharacteristic_def, distinctEigenvalues_add_smul_one,
    Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun w hw ↦ ?_
  dsimp only [Function.comp_apply, Function.Embedding.coeFn_mk]
  have hwA : w ∈ A.distinctEigenvalues := Finset.mem_def.mpr hw
  have hwc : w + c ∈ (A + c • (1 : Matrix (Fin k) (Fin k) ℂ)).distinctEigenvalues := by
    rw [distinctEigenvalues_add_smul_one, Finset.mem_map]; exact ⟨w, hwA, rfl⟩
  refine eigenvalueBlockSizes_eq_of_sub_rank_eq _ A (w + c) w hwc hwA fun d ↦ ?_
  rw [show A + c • (1 : Matrix (Fin k) (Fin k) ℂ) - (w + c) • 1 = A - w • 1 by rw [add_smul]; abel]

private lemma segreCharacteristic_reindex_blockDiagonal'_of_pairwise_disjoint {r : ℕ}
    {m : Fin r → ℕ} (B : ∀ i : Fin r, Matrix (Fin (m i)) (Fin (m i)) ℂ)
    (hdisj : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ →
      Disjoint (B i₁).distinctEigenvalues (B i₂).distinctEigenvalues) :
    ((blockDiagonal' B).reindex finSigmaFinEquiv finSigmaFinEquiv).segreCharacteristic =
      ∑ i : Fin r, (B i).segreCharacteristic := by
  let M := (blockDiagonal' B).reindex finSigmaFinEquiv finSigmaFinEquiv
  have hrank_M (z : ℂ) (d : ℕ) :
      ((M - z • 1) ^ d).rank = ∑ i : Fin r, ((B i - z • 1) ^ d).rank := by
    let φ := reindexAlgEquiv ℂ ℂ (finSigmaFinEquiv (n := m))
    have h1 : (M - z • 1) ^ d = φ ((blockDiagonal' B - z • (1 : Matrix (Σ i : Fin r, Fin (m i))
        (Σ i : Fin r, Fin (m i)) ℂ)) ^ d) := by
      change (φ (blockDiagonal' B) - z • 1) ^ d = _; rw [map_pow, map_sub, map_smul, map_one]
    rw [h1]; exact (rank_reindex _ _ _).trans (rank_blockDiagonal'_sub_smul_pow B z d)
  have hunit_iff_rank {k : ℕ} (C : Matrix (Fin k) (Fin k) ℂ) (z : ℂ) :
      ¬ IsUnit (C - z • 1) ↔ ((C - z • 1) ^ 1).rank < k := by
    rw [pow_one]
    have hle : (C - z • 1).rank ≤ k := (rank_le_card_width _).trans_eq (Fintype.card_fin k)
    rw [← mulVec_injective_iff_isUnit, ← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]
    omega
  have hdisj_set : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r))
      (fun i ↦ (B i).distinctEigenvalues) := fun i _ j _ hij ↦ hdisj i j hij
  have heig_M : M.distinctEigenvalues =
      Finset.univ.disjiUnion (fun i : Fin r ↦ (B i).distinctEigenvalues) hdisj_set := by
    ext z; rw [mem_distinctEigenvalues_iff, hunit_iff_rank, hrank_M z 1, Finset.mem_disjiUnion]
    have hle (i : Fin r) : ((B i - z • 1) ^ 1).rank ≤ m i := by
      rw [pow_one]; exact (rank_le_card_width _).trans_eq (Fintype.card_fin (m i))
    refine ⟨fun hlt ↦ ?_, fun ⟨i, _, hzi⟩ ↦ ?_⟩
    · by_contra! hall
      have heq : ∑ i : Fin r, ((B i - z • 1) ^ 1).rank = ∑ i : Fin r, m i :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hnot := hall i (Finset.mem_univ i)
          rw [mem_distinctEigenvalues_iff, hunit_iff_rank] at hnot; have := hle i; omega
      omega
    · rw [mem_distinctEigenvalues_iff, hunit_iff_rank] at hzi
      exact Finset.sum_lt_sum (fun i' _ ↦ hle i') ⟨i, Finset.mem_univ i, hzi⟩
  have hblk_eq (i : Fin r) {z : ℂ} (hz : z ∈ (B i).distinctEigenvalues) :
      M.eigenvalueBlockSizes z = (B i).eigenvalueBlockSizes z := by
    have hzM : z ∈ M.distinctEigenvalues := by
      rw [heig_M, Finset.mem_disjiUnion]; exact ⟨i, Finset.mem_univ i, hz⟩
    refine eigenvalueBlockSizes_eq_of_sub_rank_eq M (B i) z z hzM hz fun d ↦ ?_
    rw [hrank_M z d]
    have hsplit_sum := (Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)).symm
    have hsplit_rank : ∑ i' : Fin r, ((B i' - z • 1) ^ d).rank =
        ((B i - z • 1) ^ d).rank + ∑ i' ∈ Finset.univ.erase i, m i' := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; congr 1
      refine Finset.sum_congr rfl fun i' hi' ↦ ?_
      have hnot := Finset.disjoint_left.mp (hdisj i i' (Finset.ne_of_mem_erase hi').symm) hz
      have hu := (not_not.mp ((mem_distinctEigenvalues_iff).not.mp hnot)).pow d
      simpa using
        (Matrix.rank_eq_card_iff_mulVec_injective _).mpr (mulVec_injective_iff_isUnit.mpr hu)
    have hle_i : ((B i - z • 1) ^ d).rank ≤ m i :=
      (rank_le_card_width _).trans_eq (Fintype.card_fin (m i))
    omega
  rw [segreCharacteristic_def, heig_M, Finset.disjiUnion_val, Multiset.map_bind]
  change (∑ i : Fin r, (B i).distinctEigenvalues.val.map M.eigenvalueBlockSizes) = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [segreCharacteristic_def]
  exact Multiset.map_congr rfl fun z hz ↦ hblk_eq i (Finset.mem_def.mpr hz)

private lemma continuous_charpoly_coeff {k : ℕ} (j : ℕ) :
    Continuous (fun M : Matrix (Fin k) (Fin k) ℂ ↦ M.charpoly.coeff j) := by
  have hsum {ι : Type} (s : Finset ι) (P : ι → Matrix (Fin k) (Fin k) ℂ → Polynomial ℂ)
      (hP : ∀ i, Continuous (fun M ↦ (P i M).coeff j)) :
      Continuous (fun M ↦ (∑ i ∈ s, P i M).coeff j) := by
    classical
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty, Polynomial.coeff_zero]; exact continuous_const
    | insert a s ha ih => simp_rw [Finset.sum_insert ha, Polynomial.coeff_add]; exact (hP a).add ih
  have hprod (s : Finset (Fin k)) (f : Fin k → Matrix (Fin k) (Fin k) ℂ → Polynomial ℂ)
      (hf : ∀ i d, Continuous (fun M ↦ (f i M).coeff d)) :
      ∀ d, Continuous (fun M ↦ (∏ i ∈ s, f i M).coeff d) := by
    classical
    induction s using Finset.induction with
    | empty => intro d; simp only [Finset.prod_empty]; exact continuous_const
    | insert a s ha ih =>
      intro d; simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      induction Finset.antidiagonal d using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]; exact ((hf a b.1).mul (ih b.2)).add iht
  have hdet (M : Matrix (Fin k) (Fin k) ℂ) : M.charpoly.coeff j = (∑ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin k, charmatrix M (σ i) i).coeff j := by
    rw [Matrix.charpoly, Matrix.det_apply]; simp_rw [Units.smul_def]
  simp_rw [hdet]; refine hsum Finset.univ _ fun σ ↦ ?_
  simp_rw [zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
  refine continuous_const.mul (hprod Finset.univ _ (fun i d ↦ ?_) j)
  by_cases hσ : σ i = i
  · have hcp (M : Matrix (Fin k) (Fin k) ℂ) : (charmatrix M (σ i) i).coeff d =
        (if d = 1 then (1 : ℂ) else 0) - (if d = 0 then M i i else 0) := by
      rw [hσ, charmatrix_apply_eq]; simp [Polynomial.coeff_X, Polynomial.coeff_C, eq_comm]
    simp_rw [hcp]; refine continuous_const.sub ?_; split_ifs
    · exact (continuous_apply i).comp
        (continuous_apply i : Continuous fun M : Matrix (Fin k) (Fin k) ℂ ↦ M i)
    · exact continuous_const
  · have hcp (M : Matrix (Fin k) (Fin k) ℂ) :
        (charmatrix M (σ i) i).coeff d = if d = 0 then -M (σ i) i else 0 := by
      rw [charmatrix_apply_ne _ _ _ hσ]; simp [Polynomial.coeff_C]; split_ifs <;> simp
    simp_rw [hcp]; split_ifs
    · exact ((continuous_apply i).comp
        (continuous_apply (σ i) : Continuous fun M : Matrix (Fin k) (Fin k) ℂ ↦ M (σ i))).neg
    · exact continuous_const

private lemma norm_lt_of_isRoot_charpoly_add {k : ℕ} (N : Matrix (Fin k) (Fin k) ℂ)
    (hN : N.charpoly = Polynomial.X ^ k) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ E : Matrix (Fin k) (Fin k) ℂ, ‖E‖ < δ →
      ∀ z ∈ (N + E).distinctEigenvalues, ‖z‖ < ρ := by
  let r : ℝ := min ρ 1; have hr_pos : 0 < r := lt_min hρ zero_lt_one
  have hr_le : r ≤ ρ := min_le_left ρ 1
  have hcoeff (j : Fin k) : ∃ δj > 0, ∀ E : Matrix (Fin k) (Fin k) ℂ, ‖E‖ < δj →
      ‖(N + E).charpoly.coeff (j : ℕ)‖ < r ^ (k - (j : ℕ)) / ((k : ℝ) + 1) := by
    have hcont : ContinuousAt (fun E : Matrix (Fin k) (Fin k) ℂ ↦
        (N + E).charpoly.coeff (j : ℕ)) 0 :=
      ((continuous_charpoly_coeff (j : ℕ)).comp (continuous_const.add continuous_id)).continuousAt
    have h0 : N.charpoly.coeff (j : ℕ) = 0 := by
      rw [hN, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h j.isLt.ne]
    obtain ⟨δj, hδj, hball⟩ :=
      Metric.continuousAt_iff.mp hcont (r ^ (k - (j : ℕ)) / ((k : ℝ) + 1)) (by positivity)
    exact ⟨δj, hδj, fun E hE ↦ by
      simpa [add_zero, h0, dist_eq_norm] using hball (by simpa [dist_eq_norm] using hE)⟩
  choose δf hδf_pos hδf_lt using hcoeff
  let δ : ℝ := if hk : k = 0 then 1 else Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩) δf
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hk; · exact zero_lt_one
    · exact (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδf_pos j
  refine ⟨δ, hδ_pos, fun E hE z hz ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hcp0 : (N + E).charpoly = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero (Matrix.charpoly_monic _)
        (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
    have hroot := mem_distinctEigenvalues_iff_isRoot.mp hz
    rw [hcp0, Polynomial.IsRoot.def, Polynomial.eval_one] at hroot
    exact absurd hroot one_ne_zero
  · have hδ_le (j : Fin k) : δ ≤ δf j := by
      dsimp only [δ]; split_ifs with hk; · exact absurd hk hk_pos.ne'
      · exact Finset.inf'_le _ (Finset.mem_univ j)
    have hroot : (N + E).charpoly.eval z = 0 := mem_distinctEigenvalues_iff_isRoot.mp hz
    set p : Polynomial ℂ := (N + E).charpoly
    have hp_deg : p.natDegree = k := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    by_contra! hρz
    have hrz : r ≤ ‖z‖ := le_trans hr_le hρz; have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hr_pos hrz
    have hzk_pos : 0 < ‖z‖ ^ k := pow_pos hz_pos k
    have hck : p.coeff k = 1 := hp_deg ▸ (Matrix.charpoly_monic _).coeff_natDegree
    have heval : (∑ j ∈ Finset.range k, p.coeff j * z ^ j) + z ^ k = 0 := by
      have hsum := Polynomial.eval_eq_sum_range' (p := p) (n := k + 1) (by omega) z
      rw [Finset.sum_range_succ, hck, one_mul] at hsum; exact hsum.symm.trans hroot
    have hnorm_le : ‖z‖ ^ k ≤ ∑ j ∈ Finset.range k, ‖z‖ ^ k / ((k : ℝ) + 1) := by
      calc ‖z‖ ^ k = ‖∑ j ∈ Finset.range k, p.coeff j * z ^ j‖ := by
              rw [← norm_pow, eq_neg_of_add_eq_zero_right heval, norm_neg]
        _ ≤ ∑ j ∈ Finset.range k, ‖p.coeff j‖ * ‖z‖ ^ j :=
              (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul, norm_pow])
        _ ≤ ∑ j ∈ Finset.range k, (r ^ (k - j) / ((k : ℝ) + 1)) * ‖z‖ ^ j :=
              Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
                (le_of_lt (hδf_lt ⟨j, Finset.mem_range.mp hj⟩ E
                  (lt_of_lt_of_le hE (hδ_le ⟨j, Finset.mem_range.mp hj⟩))))
                (pow_nonneg hz_pos.le j)
        _ ≤ ∑ j ∈ Finset.range k, ‖z‖ ^ k / ((k : ℝ) + 1) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjk : j < k := Finset.mem_range.mp hj
              have hr_pow := pow_le_pow_left₀ hr_pos.le hrz (k - j)
              calc (r ^ (k - j) / ((k : ℝ) + 1)) * ‖z‖ ^ j
                  ≤ (‖z‖ ^ (k - j) / ((k : ℝ) + 1)) * ‖z‖ ^ j :=
                    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr_pow (by positivity))
                      (pow_nonneg hz_pos.le j)
                _ = ‖z‖ ^ k / ((k : ℝ) + 1) := by
                    rw [div_mul_eq_mul_div, ← pow_add, Nat.sub_add_cancel hjk.le]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hnorm_le
    have hmul : ‖z‖ ^ k * ((k : ℝ) + 1) ≤ (k : ℝ) * ‖z‖ ^ k := by
      have h := mul_le_mul_of_nonneg_right hnorm_le (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      rwa [mul_assoc, div_mul_cancel₀ _ (by positivity : ((k : ℝ) + 1) ≠ 0)] at h
    linarith

private abbrev outerEigenDim {n : ℕ} (J : JordanForm ℂ n) (i : Fin J.r) : ℕ :=
  ∑ j : Fin (J.numBlocks i), J.blockSize i j

private lemma outerEigenDim_pos {n : ℕ} (J : JordanForm ℂ n) (i : Fin J.r) :
    0 < outerEigenDim J i := by
  let j₀ : Fin (J.numBlocks i) := ⟨0, J.numBlocks_pos i⟩
  exact lt_of_lt_of_le (J.blockSize_pos i j₀)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))

private def outerIdxEquiv {n : ℕ} (J : JordanForm ℂ n) :
    (Σ i : Fin J.r, Fin (outerEigenDim J i)) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr J.sum_blockSize)

private lemma outerIdxEquiv_eq_idxEquiv {n : ℕ} (J : JordanForm ℂ n) (i : Fin J.r)
    (j : Fin (J.numBlocks i)) (a : Fin (J.blockSize i j)) :
    outerIdxEquiv J ⟨i, finSigmaFinEquiv ⟨j, a⟩⟩ = J.idxEquiv ⟨i, j, a⟩ := by
  rw [JordanForm.idxEquiv_def]; rfl

private def nilpotentEigenBlock {n : ℕ} (J : JordanForm ℂ n) (i : Fin J.r) :
    Matrix (Fin (outerEigenDim J i)) (Fin (outerEigenDim J i)) ℂ :=
  Matrix.of fun u v ↦ J.toMatrix (outerIdxEquiv J ⟨i, u⟩) (outerIdxEquiv J ⟨i, v⟩) -
    if u = v then J.eigenval i else 0

private lemma charpoly_nilpotentEigenBlock {n : ℕ} (J : JordanForm ℂ n) (i : Fin J.r) :
    (nilpotentEigenBlock J i).charpoly = Polynomial.X ^ outerEigenDim J i := by
  have hut : (nilpotentEigenBlock J i).IsUpperTriangular := fun u v hvu ↦ by
    have hlt_idx : outerIdxEquiv J ⟨i, v⟩ < outerIdxEquiv J ⟨i, u⟩ := by
      have hlt : (v : ℕ) < (u : ℕ) := hvu
      rw [Fin.lt_def, outerIdxEquiv, Equiv.trans_apply, Equiv.trans_apply, finCongr_apply,
        finCongr_apply, Fin.val_cast, Fin.val_cast, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
      dsimp only; omega
    have huv : u ≠ v := fun h ↦ by subst h; exact lt_irrefl _ hvu
    rw [nilpotentEigenBlock, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h huv, sub_zero]
    exact J.isUpperTriangular_toMatrix hlt_idx
  rw [charpoly_of_isUpperTriangular _ hut]
  have hdiag (u : Fin (outerEigenDim J i)) : nilpotentEigenBlock J i u u = 0 := by
    obtain ⟨⟨j, a⟩, hu⟩ := (finSigmaFinEquiv (n := J.blockSize i)).surjective u
    have hidx : outerIdxEquiv J ⟨i, u⟩ = J.idxEquiv ⟨i, j, a⟩ :=
      hu ▸ outerIdxEquiv_eq_idxEquiv J i j a
    simp only [nilpotentEigenBlock, Matrix.of_apply, ↓reduceIte, hidx,
      J.toMatrix_idxEquiv_diag, sub_self]
  simp [hdiag]

private def arnoldDiagBlock {n : ℕ} (J : JordanForm ℂ n)
    (D : Matrix (Fin n) (Fin n) ℂ) (i : Fin J.r) :
    Matrix (Fin (outerEigenDim J i)) (Fin (outerEigenDim J i)) ℂ :=
  Matrix.of fun u v ↦ D (outerIdxEquiv J ⟨i, u⟩) (outerIdxEquiv J ⟨i, v⟩)

private lemma replaceEigenval_add_arnold_eq_reindex {n : ℕ} (J : JordanForm ℂ n)
    (ν : Fin J.r → ℂ) (hν : Function.Injective ν)
    {D : Matrix (Fin n) (Fin n) ℂ} (hD : D ∈ J.arnoldSubmodule) :
    (J.replaceEigenval ν hν).toMatrix + D =
      (blockDiagonal' fun i : Fin J.r ↦
        nilpotentEigenBlock J i + arnoldDiagBlock J D i + ν i • 1).reindex
          (outerIdxEquiv J) (outerIdxEquiv J) := by
  ext x y
  obtain ⟨⟨i₁, u⟩, rfl⟩ := (outerIdxEquiv J).surjective x
  obtain ⟨⟨i₂, v⟩, rfl⟩ := (outerIdxEquiv J).surjective y
  rw [Matrix.add_apply, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  obtain ⟨⟨j₁, a⟩, rfl⟩ := (finSigmaFinEquiv (n := J.blockSize i₁)).surjective u
  obtain ⟨⟨j₂, b⟩, rfl⟩ := (finSigmaFinEquiv (n := J.blockSize i₂)).surjective v
  have hidx1 := outerIdxEquiv_eq_idxEquiv J i₁ j₁ a
  have hidx2 := outerIdxEquiv_eq_idxEquiv J i₂ j₂ b
  let p₁ : (J.replaceEigenval ν hν).BlockIdx := ⟨i₁, j₁, a⟩
  let p₂ : (J.replaceEigenval ν hν).BlockIdx := ⟨i₂, j₂, b⟩
  have hrep_tm : (J.replaceEigenval ν hν).toMatrix (J.idxEquiv ⟨i₁, j₁, a⟩)
      (J.idxEquiv ⟨i₂, j₂, b⟩) = (J.replaceEigenval ν hν).toBlockMatrix p₁ p₂ := by
    have h1 : J.idxEquiv ⟨i₁, j₁, a⟩ = (J.replaceEigenval ν hν).idxEquiv p₁ := by
      rw [JordanForm.idxEquiv_def, JordanForm.idxEquiv_def]; rfl
    have h2 : J.idxEquiv ⟨i₂, j₂, b⟩ = (J.replaceEigenval ν hν).idxEquiv p₂ := by
      rw [JordanForm.idxEquiv_def, JordanForm.idxEquiv_def]; rfl
    rw [h1, h2, (J.replaceEigenval ν hν).toMatrix_idxEquiv_apply]
  by_cases hi : i₁ = i₂
  · subst hi
    rw [blockDiagonal'_apply_eq, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_boole]
    simp only [nilpotentEigenBlock, arnoldDiagBlock, Matrix.of_apply, hidx1, hidx2,
      J.toMatrix_idxEquiv_apply, hrep_tm]
    by_cases hj : (j₁ : ℕ) = (j₂ : ℕ)
    · obtain rfl : j₁ = j₂ := Fin.ext hj
      rw [(J.replaceEigenval ν hν).toBlockMatrix_apply_same i₁ j₁ a b, J.toBlockMatrix_apply_same]
      change upperJordanBlock (J.blockSize i₁ j₁) (ν i₁) a b + _ = _
      rw [upperJordanBlock_apply, upperJordanBlock_apply]
      by_cases hab : a = b
      · subst hab; simp [add_comm]
      · have hne_u : (finSigmaFinEquiv ⟨j₁, a⟩ : Fin (outerEigenDim J i₁)) ≠
            finSigmaFinEquiv ⟨j₁, b⟩ := fun h ↦
          hab (eq_of_heq (Sigma.ext_iff.mp (finSigmaFinEquiv.injective h)).2)
        simp [hab, hne_u]
    · have hne_u : (finSigmaFinEquiv ⟨j₁, a⟩ : Fin (outerEigenDim J i₁)) ≠
          finSigmaFinEquiv ⟨j₂, b⟩ := fun h ↦
        hj (congrArg (fun p : Σ j : Fin (J.numBlocks i₁), Fin (J.blockSize i₁ j) ↦ (p.1 : ℕ))
          (finSigmaFinEquiv.injective h))
      rw [(J.replaceEigenval ν hν).toBlockMatrix_apply_of_ne (fun h ↦ hj h.2),
        J.toBlockMatrix_apply_of_ne (fun h ↦ hj h.2)]; simp [hne_u]
  · rw [blockDiagonal'_apply_ne _ _ _ hi, hidx1, hidx2, hrep_tm,
      (J.replaceEigenval ν hν).toBlockMatrix_apply_of_ne (fun h ↦ hi h.1)]
    have hoff := ((JordanForm.mem_arnoldSubmodule_iff J).mp hD).1 i₁ j₁ i₂ j₂ hi
    have hD0 : D (J.idxEquiv ⟨i₁, j₁, a⟩) (J.idxEquiv ⟨i₂, j₂, b⟩) = 0 := by
      simpa [JordanForm.extractBlock_apply] using congrFun (congrFun hoff a) b
    rw [hD0, add_zero]

private lemma min_sep_radius {r : ℕ} (ν : Fin r → ℂ) (hν : Function.Injective ν) :
    ∃ ρ > 0, ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ →
      Disjoint (Metric.ball (ν i₁) ρ) (Metric.ball (ν i₂) ρ) := by
  let S : Finset (Fin r × Fin r) := Finset.univ.filter fun p : Fin r × Fin r ↦ p.1 ≠ p.2
  by_cases hS : S.Nonempty
  · let dmin : ℝ := S.inf' hS fun p ↦ dist (ν p.1) (ν p.2)
    have hdmin_pos : 0 < dmin :=
      (Finset.lt_inf'_iff hS).mpr fun p hp ↦ dist_pos.mpr (hν.ne (Finset.mem_filter.mp hp).2)
    refine ⟨dmin / 2, half_pos hdmin_pos,
      fun i₁ i₂ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
    rw [Metric.mem_ball] at hz₁ hz₂
    have hle : dmin ≤ dist (ν i₁) (ν i₂) :=
      Finset.inf'_le (f := fun p : Fin r × Fin r ↦ dist (ν p.1) (ν p.2))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i₁, i₂), hne⟩)
    have htri : dist (ν i₁) (ν i₂) ≤ dist z (ν i₁) + dist z (ν i₂) := by
      simpa [dist_comm] using dist_triangle (ν i₁) z (ν i₂)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1, zero_lt_one, fun i₁ i₂ hne ↦ False.elim (Finset.notMem_empty (i₁, i₂) ?_)⟩
    rw [← hS]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ (i₁, i₂), hne⟩

private lemma segreCharacteristic_toMatrix_add_arnold_decomp {n : ℕ} (J : JordanForm ℂ n)
    (μ : Fin J.r → ℂ) (hμ : Function.Injective μ) :
    ∃ η > 0, ∀ {D : Matrix (Fin n) (Fin n) ℂ}, D ∈ J.arnoldSubmodule → ‖D‖ < η →
      (J.toMatrix + D).segreCharacteristic =
        ∑ i : Fin J.r, (nilpotentEigenBlock J i + arnoldDiagBlock J D i).segreCharacteristic ∧
      ((J.replaceEigenval μ hμ).toMatrix + D).segreCharacteristic =
        ∑ i : Fin J.r, (nilpotentEigenBlock J i + arnoldDiagBlock J D i).segreCharacteristic := by
  obtain ⟨ρ₁, hρ₁, hdisj₁⟩ := min_sep_radius J.eigenval J.injective_eigenval
  obtain ⟨ρ₂, hρ₂, hdisj₂⟩ := min_sep_radius μ hμ
  let ρ : ℝ := min ρ₁ ρ₂
  choose δblk hδblk_pos hδblk_lt using fun i : Fin J.r ↦
    norm_lt_of_isRoot_charpoly_add (nilpotentEigenBlock J i) (charpoly_nilpotentEigenBlock J i)
      (lt_min hρ₁ hρ₂ : 0 < ρ)
  have hcont_blk (i : Fin J.r) :
      ∃ ηi > 0, ∀ D : Matrix (Fin n) (Fin n) ℂ, ‖D‖ < ηi → ‖arnoldDiagBlock J D i‖ < δblk i := by
    have hcont : Continuous (fun D : Matrix (Fin n) (Fin n) ℂ ↦ arnoldDiagBlock J D i) := by
      refine continuous_matrix fun u v ↦ ?_
      simp only [arnoldDiagBlock, Matrix.of_apply]
      exact (continuous_apply (outerIdxEquiv J ⟨i, v⟩)).comp
        (continuous_apply (outerIdxEquiv J ⟨i, u⟩) :
          Continuous fun D : Matrix (Fin n) (Fin n) ℂ ↦ D (outerIdxEquiv J ⟨i, u⟩))
    have h0 : arnoldDiagBlock J 0 i = 0 := by ext u v; simp [arnoldDiagBlock]
    obtain ⟨ηi, hηi, hball⟩ :=
      Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (δblk i) (hδblk_pos i)
    refine ⟨ηi, hηi, fun D hD ↦ ?_⟩
    have hd := hball (by rwa [dist_zero_right]); rwa [h0, dist_zero_right] at hd
  choose ηf hηf_pos hηf_lt using hcont_blk
  let η : ℝ := if hr : J.r = 0 then 1 else Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩) ηf
  have hη : 0 < η := by
    dsimp only [η]; split_ifs with hr; · exact zero_lt_one
    · exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ hηf_pos i
  refine ⟨η, hη, fun {D} hD hD_norm ↦ ?_⟩
  have hη_le (i : Fin J.r) : η ≤ ηf i := by
    dsimp only [η]; split_ifs with h0; · exact absurd h0 (Fin.pos i).ne'
    · exact Finset.inf'_le _ (Finset.mem_univ i)
  have hroot_ball (i : Fin J.r) (ν : Fin J.r → ℂ) {z : ℂ}
      (hz : z ∈ (nilpotentEigenBlock J i + arnoldDiagBlock J D i + ν i • 1).distinctEigenvalues) :
      z ∈ Metric.ball (ν i) ρ := by
    rw [distinctEigenvalues_add_smul_one, Finset.mem_map, Function.Embedding.coeFn_mk] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact hδblk_lt i (arnoldDiagBlock J D i) (hηf_lt i D (lt_of_lt_of_le hD_norm (hη_le i))) w hw
  have hsegre_gen (ν : Fin J.r → ℂ) (hν : Function.Injective ν) (ρ' : ℝ) (hρ'_le : ρ ≤ ρ')
      (hsep : ∀ i₁ i₂ : Fin J.r, i₁ ≠ i₂ →
        Disjoint (Metric.ball (ν i₁) ρ') (Metric.ball (ν i₂) ρ')) :
      ((J.replaceEigenval ν hν).toMatrix + D).segreCharacteristic =
        ∑ i : Fin J.r, (nilpotentEigenBlock J i + arnoldDiagBlock J D i).segreCharacteristic := by
    let B : ∀ i : Fin J.r, Matrix (Fin (outerEigenDim J i)) (Fin (outerEigenDim J i)) ℂ :=
      fun i ↦ nilpotentEigenBlock J i + arnoldDiagBlock J D i + ν i • 1
    have hdisj_eig : ∀ i₁ i₂ : Fin J.r, i₁ ≠ i₂ →
        Disjoint (B i₁).distinctEigenvalues (B i₂).distinctEigenvalues := fun i₁ i₂ hne ↦
      Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ Set.disjoint_left.mp (hsep i₁ i₂ hne)
        (Metric.ball_subset_ball hρ'_le (hroot_ball i₁ ν hz₁))
        (Metric.ball_subset_ball hρ'_le (hroot_ball i₂ ν hz₂))
    have hsum_dim : ∑ i : Fin J.r, outerEigenDim J i = n := J.sum_blockSize
    have hconj_re {m₁ m₂ : ℕ} (hm : m₁ = m₂) (M : Matrix (Fin m₁) (Fin m₁) ℂ) :
        (M.reindex (finCongr hm) (finCongr hm)).segreCharacteristic = M.segreCharacteristic := by
      subst hm; simp
    have hre : (blockDiagonal' B).reindex (outerIdxEquiv J) (outerIdxEquiv J) =
        ((blockDiagonal' B).reindex finSigmaFinEquiv finSigmaFinEquiv).reindex
          (finCongr hsum_dim) (finCongr hsum_dim) := by ext x y; rfl
    rw [replaceEigenval_add_arnold_eq_reindex J ν hν hD, hre, hconj_re hsum_dim,
      segreCharacteristic_reindex_blockDiagonal'_of_pairwise_disjoint B hdisj_eig]
    exact Finset.sum_congr rfl fun i _ ↦ segreCharacteristic_add_smul_one _ (ν i)
  have hJ_eq : (J.replaceEigenval J.eigenval J.injective_eigenval).toMatrix = J.toMatrix := by
    ext x y; rfl
  exact ⟨hJ_eq ▸ hsegre_gen J.eigenval J.injective_eigenval ρ₁ (min_le_left ρ₁ ρ₂) hdisj₁,
    hsegre_gen μ hμ ρ₂ (min_le_right ρ₁ ρ₂) hdisj₂⟩

private lemma exists_units_conj_of_isUnit {n : ℕ} {S X Y : Matrix (Fin n) (Fin n) ℂ}
    (hS : IsUnit S) (heq : S⁻¹ * X * S = Y) :
    ∃ U : GL (Fin n) ℂ,
      ((U⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * X *
        (U : Matrix (Fin n) (Fin n) ℂ) = Y := by
  let U : GL (Fin n) ℂ := hS.unit
  have hU_coe : (U : Matrix (Fin n) (Fin n) ℂ) = S := IsUnit.unit_spec hS
  have hU_inv : ((U⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = S⁻¹ :=
    Units.inv_eq_of_mul_eq_one_right (hU_coe ▸ Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hS))
  exact ⟨U, by rwa [hU_inv, hU_coe]⟩

/-- If `A ∈ jordanBundle B` and `B ∈ closure (jordanBundle C)`, then
`A ∈ closure (jordanBundle C)`. -/
theorem mem_closure_jordanBundle_of_mem_jordanBundle {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hAB : A ∈ jordanBundle B) (hBC : B ∈ closure (jordanBundle C)) :
    A ∈ closure (jordanBundle C) := by
  obtain ⟨J, S_B, hS_B⟩ := exists_units_conj_jordanForm_complex B
  have hJ_clos : J.toMatrix ∈ closure (jordanBundle C) :=
    hS_B ▸ conj_mem_closure_jordanBundle hBC S_B
  have hAJ : A ∈ jordanBundle J.toMatrix := by
    rw [mem_jordanBundle_iff, ← hS_B, segreCharacteristic_conj]; exact mem_jordanBundle_iff.mp hAB
  obtain ⟨μ, hμ, P, hP⟩ := exists_replaceEigenval_conj_of_mem_jordanBundle hAJ
  suffices hJ'_clos : (J.replaceEigenval μ hμ).toMatrix ∈ closure (jordanBundle C) by
    have hA_eq : A = ((P⁻¹ : GL (Fin n) ℂ)⁻¹ : GL (Fin n) ℂ) *
        (J.replaceEigenval μ hμ).toMatrix * ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
      rw [← hP]; simp [Matrix.mul_assoc]
    exact hA_eq ▸ conj_mem_closure_jordanBundle hJ'_clos P⁻¹
  obtain ⟨S, D, hD_mem, _, _, hD_an, hD0, _, hev⟩ := exists_analytic_arnoldReduction J
  obtain ⟨η, hη, hdec⟩ := segreCharacteristic_toMatrix_add_arnold_decomp J μ hμ
  rw [mem_closure_jordanBundle_iff] at hJ_clos ⊢; intro ε hε
  obtain ⟨δ₁, hδ₁, hD_ball⟩ :=
    Metric.continuousAt_iff.mp hD_an.continuousAt (min ε η) (lt_min hε hη)
  obtain ⟨δ₂, hδ₂, hev_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  obtain ⟨E, hE_norm, hE_mem⟩ := hJ_clos (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  obtain ⟨hSE_unit, hSE_eq⟩ := hev_ball E (Metric.mem_ball.mpr
    (by simpa [dist_eq_norm] using lt_of_lt_of_le hE_norm (min_le_right δ₁ δ₂)))
  have hDE_norm : ‖D E‖ < min ε η := by
    simpa [hD0, dist_eq_norm] using hD_ball
      (by simpa [dist_eq_norm] using lt_of_lt_of_le hE_norm (min_le_left δ₁ δ₂))
  obtain ⟨U, hU_conj⟩ := exists_units_conj_of_isUnit hSE_unit hSE_eq
  have hJD_mem : J.toMatrix + D E ∈ jordanBundle C :=
    hU_conj ▸ (conj_mem_jordanBundle_iff U).mpr hE_mem
  have hseg := hdec (hD_mem E) (lt_of_lt_of_le hDE_norm (min_le_right ε η))
  refine ⟨D E, lt_of_lt_of_le hDE_norm (min_le_left ε η), ?_⟩
  rw [mem_jordanBundle_iff, hseg.2, ← hseg.1, ← mem_jordanBundle_iff]; exact hJD_mem

/-- If `B ∈ closure (jordanBundle C)`, then `jordanBundle B ⊆ closure (jordanBundle C)`. -/
theorem jordanBundle_subset_closure_of_mem_closure {n : ℕ} {B C : Matrix (Fin n) (Fin n) ℂ}
    (hBC : B ∈ closure (jordanBundle C)) :
    jordanBundle B ⊆ closure (jordanBundle C) :=
  fun _ hAB ↦ mem_closure_jordanBundle_of_mem_jordanBundle hAB hBC

/-- `jordanBundle A ⊆ closure (jordanBundle B)` holds if and only if
`A ∈ closure (jordanBundle B)`. -/
theorem jordanBundle_subset_closure_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} :
    jordanBundle A ⊆ closure (jordanBundle B) ↔ A ∈ closure (jordanBundle B) :=
  ⟨fun h ↦ h (self_mem_jordanBundle A), jordanBundle_subset_closure_of_mem_closure⟩

end BundleClosureInvariance

/-! ### Codimension Monotonicity Under Closure and Non-Sufficiency Counterexample -/

section CodimensionMonotonicity

private lemma eventually_orbitCodim_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∀ᶠ M in 𝓝 A, orbitCodim M ≤ orbitCodim A := by
  let r := Module.finrank ℂ (orbitTangentSpace A)
  let b : Module.Basis (Fin r) ℂ (orbitTangentSpace A) := Module.finBasis ℂ (orbitTangentSpace A)
  let ι : (Fin r → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (orbitTangentSpace A).subtype.comp b.equivFun.symm.toLinearMap
  have hι_inj : Function.Injective ι :=
    (orbitTangentSpace A).injective_subtype.comp b.equivFun.symm.injective
  obtain ⟨q, hq⟩ := (LinearMap.range ι).exists_isCompl
  let π : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin r → ℂ) := LinearMap.linearProjOfIsCompl q ι hι_inj hq
  choose X hX using fun j : Fin r ↦
    mem_orbitTangentSpace_iff.mp (b.equivFun.symm (Pi.single j 1)).2
  let Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin r) (Fin r) ℂ :=
    fun M ↦ Matrix.of fun i j ↦ π (adCommutator M (X j)) i
  have hΦ_cont : Continuous fun M ↦ (Φ M).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
    let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
      { toFun M := π (X j * M - M * X j) i
        map_add' M₁ M₂ := by
          rw [show X j * (M₁ + M₂) - (M₁ + M₂) * X j =
              (X j * M₁ - M₁ * X j) + (X j * M₂ - M₂ * X j) by rw [mul_add, add_mul]; abel,
            map_add, Pi.add_apply]
        map_smul' c M := by
          rw [show X j * (c • M) - (c • M) * X j = c • (X j * M - M * X j) by
              rw [mul_smul_comm, smul_mul_assoc, smul_sub],
            map_smul, Pi.smul_apply, RingHom.id_apply] }
    simpa [Φ, L, adCommutator_apply] using L.continuous_of_finiteDimensional
  have hΦA : Φ A = 1 := by
    ext i j; dsimp only [Φ]
    have hπ : π (b.equivFun.symm (Pi.single j 1)) = Pi.single j 1 :=
      LinearMap.linearProjOfIsCompl_apply_left q ι hι_inj hq (Pi.single j 1)
    rw [Matrix.of_apply, adCommutator_apply, hX j, hπ]; simp [Pi.single_apply, Matrix.one_apply]
  have hdetA : (Φ A).det ≠ 0 := by rw [hΦA, Matrix.det_one]; exact one_ne_zero
  filter_upwards [hΦ_cont.continuousAt.eventually_ne hdetA] with M hdetM
  have hunit : IsUnit (Φ M) := (Matrix.isUnit_iff_isUnit_det (Φ M)).mpr hdetM.isUnit
  let v : Fin r → orbitTangentSpace M := fun j ↦
    ⟨adCommutator M (X j), mem_orbitTangentSpace_iff.mpr ⟨X j, (adCommutator_apply M (X j)).symm⟩⟩
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hmul : (Φ M) *ᵥ c = 0 := by
      ext i
      have hval : (∑ j : Fin r, c j • adCommutator M (X j)) = 0 := by
        simpa [v] using congrArg Subtype.val hc
      have hπ0 : π (∑ j : Fin r, c j • adCommutator M (X j)) i = 0 := by
        rw [hval, map_zero, Pi.zero_apply]
      rw [map_sum] at hπ0; simpa [Φ, mulVec, dotProduct, mul_comm] using hπ0
    have hc0 := (mulVec_injective_iff_isUnit.mpr hunit) (hmul.trans (mulVec_zero (Φ M)).symm)
    exact fun i ↦ congrFun hc0 i
  rw [orbitCodim_def, orbitCodim_def]
  exact Nat.sub_le_sub_left (by simpa [Fintype.card_fin] using hli.fintype_card_le_finrank) (n ^ 2)

/-- If `A ∈ closure (similarityOrbit B)`, then `orbitCodim B ≤ orbitCodim A`. -/
theorem orbitCodim_le_of_mem_closure_similarityOrbit {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (h : A ∈ closure (similarityOrbit B)) :
    orbitCodim B ≤ orbitCodim A := by
  obtain ⟨M, hM_le, hM_orb⟩ := (mem_closure_iff_nhds.mp h) _ (eventually_orbitCodim_le A)
  obtain ⟨C, rfl⟩ := mem_similarityOrbit_iff.mp hM_orb
  exact (orbitCodim_conj C B).symm.trans_le hM_le

private lemma card_distinctEigenvalues_pos_of_pos {m : ℕ} (hm : 0 < m)
    (C : Matrix (Fin m) (Fin m) ℂ) : 1 ≤ C.distinctEigenvalues.card := by
  have hdeg : C.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic C).ne_zero,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr hm.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root C.charpoly hdeg
  exact Finset.Nonempty.card_pos ⟨z, mem_distinctEigenvalues_iff_isRoot.mpr hz⟩

private lemma eventually_card_distinctEigenvalues_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∀ᶠ M in 𝓝 A, A.distinctEigenvalues.card ≤ M.distinctEigenvalues.card := by
  obtain ⟨J, S_A, hS_A⟩ := exists_units_conj_jordanForm_complex A
  have hA_card : A.distinctEigenvalues.card = J.r := by
    rw [← card_distinctEigenvalues_toMatrix J, ← hS_A, distinctEigenvalues_conj]
  suffices hJ : ∀ᶠ M' in 𝓝 J.toMatrix, J.r ≤ M'.distinctEigenvalues.card by
    have hcont : ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℂ ↦
        (S_A⁻¹ : GL (Fin n) ℂ) * M * (S_A : Matrix (Fin n) (Fin n) ℂ)) A :=
      (continuous_conj_units S_A).continuousAt
    rw [ContinuousAt, hS_A] at hcont
    filter_upwards [hcont hJ] with M hM; rwa [hA_card, ← distinctEigenvalues_conj S_A M]
  obtain ⟨S, D, hD_mem, _, _, hD_an, hD0, _, hev⟩ := exists_analytic_arnoldReduction J
  obtain ⟨η, hη, hdec⟩ :=
    segreCharacteristic_toMatrix_add_arnold_decomp J J.eigenval J.injective_eigenval
  have hsub_cont : ContinuousAt (fun M' : Matrix (Fin n) (Fin n) ℂ ↦ M' - J.toMatrix)
      J.toMatrix := (continuous_id.sub continuous_const).continuousAt
  have hD_ball : ∀ᶠ E in 𝓝 (0 : Matrix (Fin n) (Fin n) ℂ), ‖D E‖ < η := by
    filter_upwards [hD_an.continuousAt (Metric.ball_mem_nhds (D 0) hη)] with E hE
    simpa [hD0, Metric.mem_ball, dist_eq_norm] using hE
  rw [ContinuousAt, sub_self J.toMatrix] at hsub_cont
  filter_upwards [hsub_cont (hD_ball.and hev)] with M' ⟨hDE_norm, hSE_unit, hSE_eq⟩
  let E := M' - J.toMatrix
  obtain ⟨U, hM'_eq⟩ := exists_units_conj_of_isUnit hSE_unit
    (by simpa [E, add_sub_cancel] using hSE_eq)
  rw [← distinctEigenvalues_conj U M', hM'_eq, ← card_segreCharacteristic,
    (hdec (hD_mem E) hDE_norm).1, Multiset.card_sum]
  calc J.r = ∑ _ : Fin J.r, 1 := by simp
    _ ≤ ∑ i : Fin J.r,
          (nilpotentEigenBlock J i + arnoldDiagBlock J (D E) i).segreCharacteristic.card :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [card_segreCharacteristic]
          exact card_distinctEigenvalues_pos_of_pos (outerEigenDim_pos J i) _

/-- If `A ∈ closure (jordanBundle B)`, then `bundleCodim B ≤ bundleCodim A`. -/
theorem bundleCodim_le_of_mem_closure_jordanBundle {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (h : A ∈ closure (jordanBundle B)) :
    bundleCodim B ≤ bundleCodim A := by
  have hev : ∀ᶠ M in 𝓝 A, bundleCodim M ≤ bundleCodim A := by
    filter_upwards [eventually_orbitCodim_le A, eventually_card_distinctEigenvalues_le A]
      with M horb heig
    rw [bundleCodim_eq_orbitCodim_sub, bundleCodim_eq_orbitCodim_sub]; omega
  obtain ⟨M, hM_le, hM_bun⟩ := (mem_closure_iff_nhds.mp h) _ hev
  exact (bundleCodim_invariant_of_mem_jordanBundle hM_bun).symm.trans_le hM_le

private def counterexJordanB : JordanForm ℂ 7 where
  r := 1; eigenval _ := 0; injective_eigenval := Function.injective_of_subsingleton _
  numBlocks _ := 3; numBlocks_pos _ := Nat.zero_lt_succ 2; blockSize _ := ![3, 3, 1]
  blockSize_pos i j := by fin_cases i; fin_cases j <;> decide
  antitone_blockSize i a b hab := by fin_cases i; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  sum_blockSize := by decide

private def counterexJordanA : JordanForm ℂ 7 where
  r := 1; eigenval _ := 0; injective_eigenval := Function.injective_of_subsingleton _
  numBlocks _ := 4; numBlocks_pos _ := Nat.zero_lt_succ 3; blockSize _ := ![4, 1, 1, 1]
  blockSize_pos i j := by fin_cases i; fin_cases j <;> decide
  antitone_blockSize i a b hab := by fin_cases i; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  sum_blockSize := by decide

private lemma matrix_eq_zero_of_rank_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hr : M.rank = 0) : M = 0 := by
  have hlin : M.mulVecLin = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr)
  ext i j; simpa [mulVec_single] using congrFun (LinearMap.congr_fun hlin (Pi.single j 1)) i

/-- Strict inequalities `orbitCodim B < orbitCodim A` and `bundleCodim B < bundleCodim A` do not
imply `A ∈ closure (similarityOrbit B)` or `A ∈ closure (jordanBundle B)`. -/
theorem exists_strict_codim_not_mem_closure :
    ∃ A B : Matrix (Fin 7) (Fin 7) ℂ,
      orbitCodim B < orbitCodim A ∧ bundleCodim B < bundleCodim A ∧
        A ∉ closure (similarityOrbit B) ∧ A ∉ closure (jordanBundle B) := by
  let A := counterexJordanA.toMatrix; let B := counterexJordanB.toMatrix
  have horbB : orbitCodim B = 17 := by
    rw [orbitCodim_eq_miniversal_params (isMiniversal_arnoldDeformation counterexJordanB),
      counterexJordanB.finrank_arnoldSubmodule]
    change (∑ _ : Fin 1, ∑ p : Fin 3, ∑ q : Fin 3, min (![3, 3, 1] p) (![3, 3, 1] q)) = 17; decide
  have horbA : orbitCodim A = 19 := by
    rw [orbitCodim_eq_miniversal_params (isMiniversal_arnoldDeformation counterexJordanA),
      counterexJordanA.finrank_arnoldSubmodule]
    change (∑ _ : Fin 1, ∑ p : Fin 4, ∑ q : Fin 4, min (![4, 1, 1, 1] p) (![4, 1, 1, 1] q)) = 19
    decide
  have hbunB : bundleCodim B = 16 := by
    rw [bundleCodim_eq_orbitCodim_sub, horbB, card_distinctEigenvalues_toMatrix]; rfl
  have hbunA : bundleCodim A = 18 := by
    rw [bundleCodim_eq_orbitCodim_sub, horbA, card_distinctEigenvalues_toMatrix]; rfl
  let f : Matrix (Fin 7) (Fin 7) ℂ → Matrix (Fin 7) (Fin 7) ℂ :=
    fun Y ↦ (Y - ((1 / 7 : ℂ) * Y.trace) • 1) ^ 3
  have hf_cont : Continuous f := by
    have htr := (Matrix.traceLinearMap (Fin 7) ℂ ℂ).continuous_of_finiteDimensional
    exact (continuous_id.sub ((continuous_const.mul htr).smul continuous_const)).pow 3
  have hf_bun : ∀ Y ∈ jordanBundle B, f Y = 0 := fun Y hY ↦ by
    obtain ⟨μ, hμ, P, hP⟩ := exists_replaceEigenval_conj_of_mem_jordanBundle hY
    let i0 : Fin counterexJordanB.r := ⟨0, by decide⟩
    let J' := counterexJordanB.replaceEigenval μ hμ
    have hY_eq : Y = (P : Matrix (Fin 7) (Fin 7) ℂ) * J'.toMatrix *
        ((P⁻¹ : GL (Fin 7) ℂ) : Matrix (Fin 7) (Fin 7) ℂ) := by rw [← hP]; simp [Matrix.mul_assoc]
    have htrY : Y.trace = 7 * μ i0 := by
      rw [hY_eq, Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul, J'.trace_toMatrix]
      change (∑ i : Fin 1, ∑ j : Fin 3, (![3, 3, 1] j) • μ i) = 7 * μ (0 : Fin 1)
      simp [Fin.sum_univ_three]; ring
    have hrank0 : ((Y - μ i0 • 1) ^ 3).rank = 0 := by
      rw [← rank_conj_sub_smul_pow P Y (μ i0) 3, hP]
      classical
      rw [J'.rank_toMatrix_sub_smul_pow (μ i0) 3]
      change (∑ i : Fin 1, ∑ j : Fin 3,
        if μ (0 : Fin 1) = μ i then (![3, 3, 1] j) - 3 else ![3, 3, 1] j) = 0
      simp [Fin.sum_univ_three]
    dsimp only [f]; rw [show (1 / 7 : ℂ) * Y.trace = μ i0 by rw [htrY]; ring]
    exact matrix_eq_zero_of_rank_eq_zero hrank0
  have hf_clos : ∀ Y ∈ closure (jordanBundle B), f Y = 0 :=
    (isClosed_eq hf_cont continuous_const).closure_subset_iff.mpr hf_bun
  have hfA_ne : f A ≠ 0 := by
    have htrA : A.trace = 0 := by
      rw [counterexJordanA.trace_toMatrix]
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ smul_zero _
    have hrankA : (f A).rank = 1 := by
      dsimp only [f, A]; rw [htrA, mul_zero]
      classical
      rw [counterexJordanA.rank_toMatrix_sub_smul_pow 0 3]
      change (∑ i : Fin 1, ∑ j : Fin 4,
        if (0 : ℂ) = 0 then (![4, 1, 1, 1] j) - 3 else ![4, 1, 1, 1] j) = 1
      simp [Fin.sum_univ_four]
    exact fun h0 ↦ Nat.one_ne_zero ((Matrix.rank_zero (n := Fin 7) (R := ℂ)).symm.trans
      (h0 ▸ hrankA)).symm
  have hnot_bun : A ∉ closure (jordanBundle B) := fun hmem ↦ hfA_ne (hf_clos A hmem)
  have hnot_orb : A ∉ closure (similarityOrbit B) := fun hmem ↦ hnot_bun
    (closure_mono (similarityOrbit_eq_orbit_conjAct B ▸
      orbit_subset_jordanBundle (self_mem_jordanBundle B)) hmem)
  exact ⟨A, B, by omega, by omega, hnot_orb, hnot_bun⟩

end CodimensionMonotonicity

end Papers.arxiv_2312_14910
