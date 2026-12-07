module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achim Ilchmann, Jonas Kirchhoff, Manuel
   Schaller, "Port-Hamiltonian descriptor systems are relative generically controllable and
   stabilizable", arXiv:2302.05156, https://arxiv.org/abs/2302.05156v2, DOI:
   https://doi.org/10.1007/s00498-024-00392-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import PaperLib.LinearAlgebra.Quaternion.EckartYoung
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2302_05156.Genericity
public import Papers.arxiv_2302_05156.MinorsResultant

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Relative Genericity of Positive Definite Matrices and Port-Hamiltonian Matrix Pairs

Lemmas 3.5–3.10 of Section 3 of `arXiv:2302.05156v2` (Ilchmann, Kirchhoff, and Schaller): Euclidean
openness of positive definite matrices inside Hermitian matrices, relative genericity of definite
matrices in semidefinite cones, unitary SVD block decompositions of Hamiltonian-symmetric pairs
`(E, Q)` (`Eᴴ Q = Qᴴ E`), and relative genericity of full-rank and positive-definite pairs.

## Main declarations

* `exists_isOpen_inter_isHermitian_eq_posDef`, `isOpen_posDef_in_isHermitian`,
  `isRelGenericVS_posDef_in_posSemidef`, `isRelGenericVS_negDef_in_negSemidef` (Lemma 3.5).
* `feasiblePerturbationSubspace`, `conjTranspose_mul_eq_iff_mem_feasiblePerturbationSubspace`,
  `exists_unitary_svd_symmPair`, `exists_counterexample_eq_proof3_unstarred` (Lemma 3.6 and rational
  `3 × 3` counterexample to unstarred `eq:proof3`).
* `isRelGenericVS_rank_right_eq_min_in_symmPairs`, `isRelGenericVS_rank_left_eq_min_in_symmPairs`,
  `isRelGenericVS_rank_conjTranspose_mul_eq_min`, `isRelGenericVS_rank_eq_min_in_posSemidefSlice`,
  `isRelGenericVS_posDef_in_posSemidefPairs` (Lemmas 3.7–3.10).

## Formalization Notes

* In Lemma 3.6 (`eq:proof3` of `arXiv:2302.05156v2`), the display writes unstarred `T E^* Q T` with
  bottom block height `ℓ - k`, whereas `E^* Q ∈ 𝕂^{n × n}` has `n - k` bottom rows and requires
  `T^*` on the left as in `eq:proof8`. `exists_counterexample_eq_proof3_unstarred` refutes unstarred
  `T E^* Q T` for all orthogonal SVD pairs `(P, T)` on a rational rank-`2` pair `E = Q`.
-/

public section
namespace Papers.arxiv_2302_05156
open Matrix Filter Set Topology
open scoped ComplexOrder

/-! ### Coordinate-Free `IsRelGenericVS` Transport and Zariski-Open Criteria -/

/-- Coordinate-free relative genericity is invariant under `ℝ`-linear equivalences. -/
theorem isRelGenericVS_image_linearEquiv_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E ≃ₗ[ℝ] F) {S V : Set E} :
    IsRelGenericVS (L '' S) (L '' V) ↔ IsRelGenericVS S V := by
  rw [isRelGenericVS_iff, isRelGenericVS_iff]
  refine ⟨fun ⟨n, φ, hφ⟩ ↦ ⟨n, L.trans φ, ?_⟩, fun ⟨n, ψ, hψ⟩ ↦ ⟨n, L.symm.trans ψ, ?_⟩⟩
  · have h (T : Set E) : (L.trans φ) '' T = φ '' (L '' T) := by ext; simp
    rwa [h, h]
  · have h (T : Set E) : (L.symm.trans ψ) '' (L '' T) = ψ '' T := by ext; simp
    rwa [h, h]

/-- Transitivity of `IsRelGenericVS` along relative generic subsets (`prop:properties_rel_gen`). -/
theorem isRelGenericVS_iff_of_isRelGenericVS_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S V V' : Set E} (hVV' : V' ⊆ V) (hV' : IsRelGenericVS V' V) :
    IsRelGenericVS S V ↔ IsRelGenericVS S V' := by
  rcases isRelGenericVS_iff.mp hV' with ⟨n, φ, hφ⟩
  rw [isRelGenericVS_iff_of_linearEquiv φ, isRelGenericVS_iff_of_linearEquiv φ]
  exact isRelGeneric_iff_of_isRelGeneric_subset (Set.image_mono hVV') hφ

/-- Zariski-open density criterion for `IsRelGenericVS` (`lem:rel_gen_char`). -/
theorem IsZariskiOpenVS.isRelGenericVS_of_subset_closure {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] {O S V : Set E} (hO : IsZariskiOpenVS O) (hsub : O ∩ V ⊆ S)
    (hdense : V ⊆ closure (O ∩ V)) : IsRelGenericVS S V := by
  let φ := (Module.finBasis ℝ E).equivFun; let h := φ.toContinuousLinearEquiv.toHomeomorph
  rw [isRelGenericVS_iff_of_linearEquiv φ, isRelGeneric_iff]
  refine ⟨φ '' Oᶜ, (isAlgebraicSetVS_iff_of_linearEquiv φ).mp (isZariskiOpenVS_iff.mp hO), ?_, ?_⟩
  · rintro _ ⟨hxS, x, hxV, rfl⟩
    exact ⟨⟨x, fun hxO ↦ hxS ⟨x, hsub ⟨hxO, hxV⟩, rfl⟩, rfl⟩, ⟨x, hxV, rfl⟩⟩
  · have himg : φ '' V ⊆ closure (φ '' (O ∩ V)) :=
      h.image_closure (O ∩ V) ▸ Set.image_mono (f := h) hdense
    have hOc : (φ '' Oᶜ)ᶜ = φ '' O := by rw [Set.image_compl_eq φ.bijective, compl_compl]
    rwa [Set.image_inter φ.injective, ← hOc] at himg

/-! ### Lemma 3.5: Positive/Negative Definite Genericity and Relative Openness -/

private lemma continuous_sum_fin {X α : Type*} [TopologicalSpace X] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] {m : ℕ} {f : Fin m → X → α}
    (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ∑ i : Fin m, f i x := by
  classical
  refine Finset.univ.induction_on continuous_const fun a s has ih ↦ ?_
  have hadd : Continuous fun x ↦ f a x + ∑ i ∈ s, f i x := (hf a).add ih
  simpa only [Finset.sum_insert has] using hadd

/-- Positive definite `ℓ × ℓ` matrices equal an ambient open set intersected with Hermitian ones. -/
theorem exists_isOpen_inter_isHermitian_eq_posDef (𝕜 : Type*) [RCLike 𝕜] (ℓ : ℕ) :
    ∃ U : Set (Matrix (Fin ℓ) (Fin ℓ) 𝕜), IsOpen U ∧
      { M : Matrix (Fin ℓ) (Fin ℓ) 𝕜 | M.PosDef } =
        U ∩ { M : Matrix (Fin ℓ) (Fin ℓ) 𝕜 | M.IsHermitian } := by
  let S1 : Set (EuclideanSpace 𝕜 (Fin ℓ)) := Metric.sphere 0 1
  let q : Matrix (Fin ℓ) (Fin ℓ) 𝕜 × EuclideanSpace 𝕜 (Fin ℓ) → ℝ :=
    fun p ↦ RCLike.re (star p.2.ofLp ⬝ᵥ (p.1 *ᵥ p.2.ofLp))
  have hof : Continuous fun p : Matrix (Fin ℓ) (Fin ℓ) 𝕜 × EuclideanSpace 𝕜 (Fin ℓ) ↦ p.2.ofLp :=
    (PiLp.continuous_ofLp 2 _).comp continuous_snd
  have hq : Continuous q := RCLike.continuous_re.comp <| continuous_sum_fin fun i ↦
    (continuous_star.comp ((continuous_apply i).comp hof)).mul <| continuous_sum_fin fun j ↦
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
        ((continuous_apply j).comp hof)
  have hW : IsOpen { p | 0 < q p } := isOpen_lt continuous_const hq
  let U : Set (Matrix (Fin ℓ) (Fin ℓ) 𝕜) := { M | ∀ x ∈ S1, 0 < q (M, x) }
  refine ⟨U, isOpen_iff_forall_mem_open.mpr fun M₀ hM₀ ↦ ?_, ?_⟩
  · obtain ⟨u, v, huo, _, hM₀u, hS1v, huW⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_sphere 0 1) hW (by rintro ⟨M, x⟩ ⟨rfl, hx⟩; exact hM₀ x hx)
    exact ⟨u, fun M hM x hx ↦ huW ⟨hM, hS1v hx⟩, huo, hM₀u rfl⟩
  · ext M; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, U, q]
    refine ⟨fun hM ↦ ⟨fun x hx ↦ hM.re_dotProduct_pos fun h0 ↦ ?_, hM.isHermitian⟩,
      fun ⟨hU, hHerm⟩ ↦ Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v hv ↦ ?_⟩⟩
    · have hx1 : ‖x‖ = 1 := by simpa [S1] using hx
      simp [(WithLp.ofLp_injective 2) h0] at hx1
    · let x : EuclideanSpace 𝕜 (Fin ℓ) := WithLp.toLp 2 v
      have hx : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ hv (congrArg WithLp.ofLp h0)
      have hu := hU (‖x‖⁻¹ • x) (by simp [S1, norm_smul, inv_mul_cancel₀ hx.ne'])
      have hsc : RCLike.re (star (‖x‖⁻¹ • x).ofLp ⬝ᵥ (M *ᵥ (‖x‖⁻¹ • x).ofLp)) =
          ‖x‖⁻¹ ^ 2 * RCLike.re (star v ⬝ᵥ (M *ᵥ v)) := by
        change RCLike.re (star ((‖x‖⁻¹ : ℝ) • v) ⬝ᵥ (M *ᵥ ((‖x‖⁻¹ : ℝ) • v))) = _
        rw [star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_smul, RCLike.smul_re, sq]
      have hre : 0 < RCLike.re (star v ⬝ᵥ (M *ᵥ v)) := pos_of_mul_pos_right (hsc ▸ hu) (sq_nonneg _)
      have hs : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
        conv_lhs => rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hHerm.eq,
          ← Matrix.dotProduct_mulVec]
      have him : RCLike.im (star v ⬝ᵥ (M *ᵥ v)) = 0 := by
        suffices -RCLike.im (star v ⬝ᵥ (M *ᵥ v)) = RCLike.im (star v ⬝ᵥ (M *ᵥ v)) by linarith
        simpa using congrArg RCLike.im hs
      have heq : star v ⬝ᵥ (M *ᵥ v) = (RCLike.re (star v ⬝ᵥ (M *ᵥ v)) : 𝕜) := by
        simpa [him] using (RCLike.re_add_im (star v ⬝ᵥ (M *ᵥ v))).symm
      exact heq ▸ RCLike.ofReal_pos.mpr hre

/-- Positive definite `ℓ × ℓ` matrices form an open subset of Hermitian `ℓ × ℓ` matrices. -/
theorem isOpen_posDef_in_isHermitian (𝕜 : Type*) [RCLike 𝕜] (ℓ : ℕ) :
    IsOpen { M : { A : Matrix (Fin ℓ) (Fin ℓ) 𝕜 | A.IsHermitian } |
      (M : Matrix (Fin ℓ) (Fin ℓ) 𝕜).PosDef } := by
  obtain ⟨U, hUo, hUeq⟩ := exists_isOpen_inter_isHermitian_eq_posDef 𝕜 ℓ
  have hpre : { M : { A : Matrix (Fin ℓ) (Fin ℓ) 𝕜 | A.IsHermitian } |
      (M : Matrix (Fin ℓ) (Fin ℓ) 𝕜).PosDef } = Subtype.val ⁻¹' U := by
    ext ⟨M, hM⟩; change M ∈ { A | A.PosDef } ↔ M ∈ U
    rw [hUeq]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hM⟩⟩
  exact hpre ▸ hUo.preimage continuous_subtype_val

/-- **Lemma 3.5 (`lem:definite_is_generic`, positive case)**: positive definite matrices are
relative generic in positive semidefinite matrices. -/
theorem isRelGenericVS_posDef_in_posSemidef (𝕜 : Type*) [RCLike 𝕜] (ℓ : ℕ) :
    IsRelGenericVS { M : Matrix (Fin ℓ) (Fin ℓ) 𝕜 | M.PosDef }
      { M : Matrix (Fin ℓ) (Fin ℓ) 𝕜 | M.PosSemidef } := by
  let V : Set (Matrix (Fin ℓ) (Fin ℓ) 𝕜) := { M | M.PosSemidef }
  have hVconv : Convex ℝ V := fun _ hA _ hB _ _ ha hb _ ↦ (hA.smul ha).add (hB.smul hb)
  have h1V : (1 : Matrix (Fin ℓ) (Fin ℓ) 𝕜) ∈ V := Matrix.PosDef.one.posSemidef
  rw [isRelGenericVS_iff_exists_zariskiOpenVS_of_convex hVconv ⟨1, h1V⟩]
  exact ⟨{ M | M.det ≠ 0 }, IsRealPolyMap.id.matrixDet.isZariskiOpenVS_ne_zero,
    ⟨1, by simp, h1V⟩, fun _ ⟨hdet, hpsd⟩ ↦ hpsd.posDef_iff_det_ne_zero.mpr hdet⟩

/-- **Lemma 3.5 (`lem:definite_is_generic`, negative case)**: negative definite matrices are
relative generic in negative semidefinite matrices. -/
theorem isRelGenericVS_negDef_in_negSemidef (𝕜 : Type*) [RCLike 𝕜] (ℓ : ℕ) :
    IsRelGenericVS { M : Matrix (Fin ℓ) (Fin ℓ) 𝕜 | (-M).PosDef }
      { M : Matrix (Fin ℓ) (Fin ℓ) 𝕜 | (-M).PosSemidef } := by
  let L : Matrix (Fin ℓ) (Fin ℓ) 𝕜 ≃ₗ[ℝ] Matrix (Fin ℓ) (Fin ℓ) 𝕜 := LinearEquiv.neg ℝ
  have himg (P : Matrix (Fin ℓ) (Fin ℓ) 𝕜 → Prop) : L '' { M | P M } = { M | P (-M) } := by
    ext M; exact ⟨fun ⟨N, hN, hNM⟩ ↦ by rw [← hNM]; simpa [L] using hN,
      fun hM ↦ ⟨-M, hM, by simp [L]⟩⟩
  rw [← himg Matrix.PosDef, ← himg Matrix.PosSemidef, isRelGenericVS_image_linearEquiv_iff]
  exact isRelGenericVS_posDef_in_posSemidef 𝕜 ℓ

/-! ### Block Partition and Lemma 3.6 (`lem:How_do_feasible_perturbations_look_like`) -/

/-- Canonical index equivalence `Fin k ⊕ Fin (m - k) ≃ Fin m` for `k ≤ m`. -/
def finSplitEquiv {k m : ℕ} (hkm : k ≤ m) : Fin k ⊕ Fin (m - k) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkm))

theorem finSplitEquiv_def {k m : ℕ} (hkm : k ≤ m) :
    finSplitEquiv hkm = finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkm)) := by rfl

section SplitBlocks
variable {R : Type*} {k ℓ m n : ℕ}

/-- `2 × 2` block matrix in `Matrix (Fin ℓ) (Fin n) R` partitioned at `(k, ℓ - k) × (k, n - k)`. -/
def splitBlock2x2 (hkℓ : k ≤ ℓ) (hkn : k ≤ n) (A : Matrix (Fin k) (Fin k) R)
    (B : Matrix (Fin k) (Fin (n - k)) R) (C : Matrix (Fin (ℓ - k)) (Fin k) R)
    (D : Matrix (Fin (ℓ - k)) (Fin (n - k)) R) : Matrix (Fin ℓ) (Fin n) R :=
  Matrix.reindex (finSplitEquiv hkℓ) (finSplitEquiv hkn) (Matrix.fromBlocks A B C D)

theorem splitBlock2x2_def (hkℓ : k ≤ ℓ) (hkn : k ≤ n) (A : Matrix (Fin k) (Fin k) R)
    (B : Matrix (Fin k) (Fin (n - k)) R) (C : Matrix (Fin (ℓ - k)) (Fin k) R)
    (D : Matrix (Fin (ℓ - k)) (Fin (n - k)) R) : splitBlock2x2 hkℓ hkn A B C D =
      Matrix.reindex (finSplitEquiv hkℓ) (finSplitEquiv hkn) (Matrix.fromBlocks A B C D) := by rfl

/-- Top-left `k × k` block of `M : Matrix (Fin ℓ) (Fin n) R`. -/
def topLeftSplitBlock (hkℓ : k ≤ ℓ) (hkn : k ≤ n) (M : Matrix (Fin ℓ) (Fin n) R) :
    Matrix (Fin k) (Fin k) R := (M.submatrix (finSplitEquiv hkℓ) (finSplitEquiv hkn)).toBlocks₁₁

/-- Top-right `k × (n - k)` block of `M : Matrix (Fin ℓ) (Fin n) R`. -/
def topRightSplitBlock (hkℓ : k ≤ ℓ) (hkn : k ≤ n) (M : Matrix (Fin ℓ) (Fin n) R) :
    Matrix (Fin k) (Fin (n - k)) R :=
  (M.submatrix (finSplitEquiv hkℓ) (finSplitEquiv hkn)).toBlocks₁₂

@[simp] lemma topLeftSplitBlock_splitBlock2x2 (hkℓ : k ≤ ℓ) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin k) (Fin (n - k)) R)
    (C : Matrix (Fin (ℓ - k)) (Fin k) R) (D : Matrix (Fin (ℓ - k)) (Fin (n - k)) R) :
    topLeftSplitBlock hkℓ hkn (splitBlock2x2 hkℓ hkn A B C D) = A := by
  ext; simp [topLeftSplitBlock, splitBlock2x2]

@[simp] lemma topRightSplitBlock_splitBlock2x2 (hkℓ : k ≤ ℓ) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin k) (Fin (n - k)) R)
    (C : Matrix (Fin (ℓ - k)) (Fin k) R) (D : Matrix (Fin (ℓ - k)) (Fin (n - k)) R) :
    topRightSplitBlock hkℓ hkn (splitBlock2x2 hkℓ hkn A B C D) = B := by
  ext; simp [topRightSplitBlock, splitBlock2x2]

private lemma eq_splitBlock2x2_blocks (hkℓ : k ≤ ℓ) (hkn : k ≤ n) (M : Matrix (Fin ℓ) (Fin n) R) :
    M = splitBlock2x2 hkℓ hkn (topLeftSplitBlock hkℓ hkn M) (topRightSplitBlock hkℓ hkn M)
      (M.submatrix (finSplitEquiv hkℓ) (finSplitEquiv hkn)).toBlocks₂₁
      (M.submatrix (finSplitEquiv hkℓ) (finSplitEquiv hkn)).toBlocks₂₂ := by
  rw [splitBlock2x2_def, topLeftSplitBlock, topRightSplitBlock, Matrix.fromBlocks_toBlocks]
  ext; simp
private lemma splitBlock2x2_mul [NonUnitalNonAssocSemiring R] (hkℓ : k ≤ ℓ) (hkm : k ≤ m)
    (hkn : k ≤ n) (A₁ : Matrix (Fin k) (Fin k) R) (B₁ : Matrix (Fin k) (Fin (m - k)) R)
    (C₁ : Matrix (Fin (ℓ - k)) (Fin k) R) (D₁ : Matrix (Fin (ℓ - k)) (Fin (m - k)) R)
    (A₂ : Matrix (Fin k) (Fin k) R) (B₂ : Matrix (Fin k) (Fin (n - k)) R)
    (C₂ : Matrix (Fin (m - k)) (Fin k) R) (D₂ : Matrix (Fin (m - k)) (Fin (n - k)) R) :
    splitBlock2x2 hkℓ hkm A₁ B₁ C₁ D₁ * splitBlock2x2 hkm hkn A₂ B₂ C₂ D₂ =
      splitBlock2x2 hkℓ hkn (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  rw [splitBlock2x2_def, splitBlock2x2_def, splitBlock2x2_def, ← Matrix.fromBlocks_multiply]
  simp [Matrix.reindex_apply]
private lemma splitBlock2x2_conjTranspose [Star R] (hkℓ : k ≤ ℓ) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin k) (Fin (n - k)) R)
    (C : Matrix (Fin (ℓ - k)) (Fin k) R) (D : Matrix (Fin (ℓ - k)) (Fin (n - k)) R) :
    (splitBlock2x2 hkℓ hkn A B C D)ᴴ = splitBlock2x2 hkn hkℓ Aᴴ Cᴴ Bᴴ Dᴴ := by
  simp [splitBlock2x2_def, Matrix.fromBlocks_conjTranspose]
private lemma splitBlock2x2_injective (hkℓ : k ≤ ℓ) (hkn : k ≤ n)
    {A₁ A₂ : Matrix (Fin k) (Fin k) R} {B₁ B₂ : Matrix (Fin k) (Fin (n - k)) R}
    {C₁ C₂ : Matrix (Fin (ℓ - k)) (Fin k) R} {D₁ D₂ : Matrix (Fin (ℓ - k)) (Fin (n - k)) R}
    (h : splitBlock2x2 hkℓ hkn A₁ B₁ C₁ D₁ = splitBlock2x2 hkℓ hkn A₂ B₂ C₂ D₂) :
    A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  refine Matrix.fromBlocks_inj.mp ?_
  simpa [splitBlock2x2_def] using
    congrArg (Matrix.reindex (finSplitEquiv hkℓ).symm (finSplitEquiv hkn).symm) h
private lemma rank_splitBlock2x2_zero {𝔽 : Type*} [Field 𝔽] (hkℓ : k ≤ ℓ) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin k) 𝔽) (D : Matrix (Fin (ℓ - k)) (Fin (n - k)) 𝔽) :
    (splitBlock2x2 hkℓ hkn A 0 0 D).rank = A.rank + D.rank := by
  rw [splitBlock2x2_def, Matrix.rank_reindex, Matrix.rank_fromBlocks_zero]
private lemma posSemidef_splitBlock2x2_zero_iff {𝕜 : Type*} [RCLike 𝕜] (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin k) 𝕜) : (splitBlock2x2 hkn hkn A 0 0 0).PosSemidef ↔ A.PosSemidef := by
  let e := finSplitEquiv hkn
  have hsub : (splitBlock2x2 hkn hkn A 0 0 0).PosSemidef ↔
      (Matrix.fromBlocks A (0 : Matrix (Fin k) (Fin (n - k)) 𝕜) 0 0).PosSemidef :=
    ⟨fun h ↦ by simpa [splitBlock2x2_def, e] using h.submatrix e, fun h ↦ h.submatrix e.symm⟩
  rw [hsub, Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hH, hpos⟩ ↦ ⟨?_, fun x ↦ ?_⟩, fun ⟨hH, hpos⟩ ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · exact (Matrix.fromBlocks_inj.mp (by rw [← Matrix.fromBlocks_conjTranspose]; exact hH)).1
  · simpa [dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec] using hpos (Sum.elim x 0)
  · simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hH.eq]
  · have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (_ | _) <;> rfl
    rw [hx]; simpa [dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec] using
      hpos (x ∘ Sum.inl)
end SplitBlocks

/-- Real vector space `V_{Σ_k}` of feasible perturbations in Lemma 3.6. -/
def feasiblePerturbationSubspace {𝕜 : Type*} [RCLike 𝕜] {k ℓ n : ℕ} (hkℓ : k ≤ ℓ) (hkn : k ≤ n)
    (Sigma_k : Matrix (Fin k) (Fin k) 𝕜) : Submodule ℝ (Matrix (Fin ℓ) (Fin n) 𝕜) where
  carrier := { A | topRightSplitBlock hkℓ hkn A = 0 ∧
      Sigma_k * topLeftSplitBlock hkℓ hkn A = (topLeftSplitBlock hkℓ hkn A)ᴴ * Sigma_k }
  add_mem' {A B} hA hB := by
    have hR : topRightSplitBlock hkℓ hkn (A + B) =
        topRightSplitBlock hkℓ hkn A + topRightSplitBlock hkℓ hkn B := by ext; rfl
    have hL : topLeftSplitBlock hkℓ hkn (A + B) =
        topLeftSplitBlock hkℓ hkn A + topLeftSplitBlock hkℓ hkn B := by ext; rfl
    exact ⟨by rw [hR, hA.1, hB.1, add_zero],
      by rw [hL, Matrix.mul_add, Matrix.conjTranspose_add, Matrix.add_mul, hA.2, hB.2]⟩
  zero_mem' := ⟨by ext; rfl, by
    have hL : topLeftSplitBlock hkℓ hkn (0 : Matrix (Fin ℓ) (Fin n) 𝕜) = 0 := by ext; rfl
    simp [hL]⟩
  smul_mem' c {A} hA := by
    have hR : topRightSplitBlock hkℓ hkn (c • A) = c • topRightSplitBlock hkℓ hkn A := by ext; rfl
    have hL : topLeftSplitBlock hkℓ hkn (c • A) = c • topLeftSplitBlock hkℓ hkn A := by ext; rfl
    have hc : (c • topLeftSplitBlock hkℓ hkn A)ᴴ = c • (topLeftSplitBlock hkℓ hkn A)ᴴ := by
      ext; simp
    exact ⟨by rw [hR, hA.1, smul_zero], by rw [hL, hc, Matrix.mul_smul, hA.2, Matrix.smul_mul]⟩

@[simp] lemma mem_feasiblePerturbationSubspace_iff {𝕜 : Type*} [RCLike 𝕜] {k ℓ n : ℕ}
    (hkℓ : k ≤ ℓ) (hkn : k ≤ n) (Sigma_k : Matrix (Fin k) (Fin k) 𝕜)
    {A : Matrix (Fin ℓ) (Fin n) 𝕜} :
    A ∈ feasiblePerturbationSubspace hkℓ hkn Sigma_k ↔ topRightSplitBlock hkℓ hkn A = 0 ∧
      Sigma_k * topLeftSplitBlock hkℓ hkn A = (topLeftSplitBlock hkℓ hkn A)ᴴ * Sigma_k := by rfl

/-- Block-matrix characterization of `feasiblePerturbationSubspace` matching `V_{Σ_k}`. -/
theorem mem_feasiblePerturbationSubspace_iff_exists {𝕜 : Type*} [RCLike 𝕜] {k ℓ n : ℕ}
    (hkℓ : k ≤ ℓ) (hkn : k ≤ n) (Sigma_k : Matrix (Fin k) (Fin k) 𝕜)
    (A : Matrix (Fin ℓ) (Fin n) 𝕜) :
    A ∈ feasiblePerturbationSubspace hkℓ hkn Sigma_k ↔
      ∃ (M : Matrix (Fin k) (Fin k) 𝕜) (H₁ : Matrix (Fin (ℓ - k)) (Fin k) 𝕜)
        (H₂ : Matrix (Fin (ℓ - k)) (Fin (n - k)) 𝕜),
        A = splitBlock2x2 hkℓ hkn M 0 H₁ H₂ ∧ Sigma_k * M = Mᴴ * Sigma_k := by
  rw [mem_feasiblePerturbationSubspace_iff]
  refine ⟨fun ⟨hR, hM⟩ ↦ ⟨topLeftSplitBlock hkℓ hkn A,
    (A.submatrix (finSplitEquiv hkℓ) (finSplitEquiv hkn)).toBlocks₂₁,
    (A.submatrix (finSplitEquiv hkℓ) (finSplitEquiv hkn)).toBlocks₂₂, ?_, hM⟩,
    fun ⟨M, H₁, H₂, hA, hM⟩ ↦ by subst hA; simp [hM]⟩
  conv_lhs => rw [eq_splitBlock2x2_blocks hkℓ hkn A]
  rw [hR]

section UnitaryHelpers
variable {m : ℕ} {R : Type*} [Ring R] [StarRing R]
private lemma unitary_conjTranspose_mul {U : Matrix (Fin m) (Fin m) R}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) R)) : Uᴴ * U = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
private lemma unitary_mul_conjTranspose {U : Matrix (Fin m) (Fin m) R}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) R)) : U * Uᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
private lemma unitary_conjTranspose_mem {U : Matrix (Fin m) (Fin m) R}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) R)) : Uᴴ ∈ unitary (Matrix (Fin m) (Fin m) R) := by
  simpa [star_eq_conjTranspose] using Unitary.star_mem hU
end UnitaryHelpers

private lemma unitary_isUnit {m : ℕ} {R : Type*} [CommRing R] [StarRing R]
    {U : Matrix (Fin m) (Fin m) R} (hU : U ∈ unitary (Matrix (Fin m) (Fin m) R)) : IsUnit U :=
  (Matrix.isUnit_iff_isUnit_det U).mpr <| IsUnit.of_mul_eq_one Uᴴ.det <| by
    rw [← Matrix.det_mul, unitary_mul_conjTranspose hU, Matrix.det_one]
private lemma isUnit_diagonal_of_ne_zero {F : Type*} [Field F] {k : ℕ} {d : Fin k → F}
    (hd : ∀ i, d i ≠ 0) : IsUnit (Matrix.diagonal d) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <| Matrix.det_diagonal (d := d) ▸
    IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i)

section UnitarySVDHelpers
variable {𝕜 : Type*} [RCLike 𝕜] {k ℓ n : ℕ}
private lemma rank_unitary_mul_mul {P : Matrix (Fin ℓ) (Fin ℓ) 𝕜} {T : Matrix (Fin n) (Fin n) 𝕜}
    (hP : P ∈ unitary (Matrix (Fin ℓ) (Fin ℓ) 𝕜)) (hT : T ∈ unitary (Matrix (Fin n) (Fin n) 𝕜))
    (M : Matrix (Fin ℓ) (Fin n) 𝕜) : (P * M * T).rank = M.rank :=
  (Matrix.rank_mul_eq_left_of_isUnit_det T _ ((Matrix.isUnit_iff_isUnit_det T).mp
    (unitary_isUnit hT))).trans <| Matrix.rank_mul_eq_right_of_isUnit_det P M
      ((Matrix.isUnit_iff_isUnit_det P).mp (unitary_isUnit hP))
private lemma unitary_conj_cancel {P : Matrix (Fin ℓ) (Fin ℓ) 𝕜} {T : Matrix (Fin n) (Fin n) 𝕜}
    (hP : P ∈ unitary (Matrix (Fin ℓ) (Fin ℓ) 𝕜)) (hT : T ∈ unitary (Matrix (Fin n) (Fin n) 𝕜))
    (A : Matrix (Fin ℓ) (Fin n) 𝕜) : P * (Pᴴ * A * Tᴴ) * T = A := by
  simp only [← Matrix.mul_assoc, unitary_mul_conjTranspose hP, Matrix.one_mul]
  rw [Matrix.mul_assoc, unitary_conjTranspose_mul hT, Matrix.mul_one]
private lemma conjTranspose_mul_unitary_eq {P : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    (hP : P ∈ unitary (Matrix (Fin ℓ) (Fin ℓ) 𝕜)) (T : Matrix (Fin n) (Fin n) 𝕜)
    (X Y : Matrix (Fin ℓ) (Fin n) 𝕜) : Tᴴ * (Xᴴ * Y) * T = (P * X * T)ᴴ * (P * Y * T) := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Pᴴ P (Y * T), unitary_conjTranspose_mul hP, Matrix.one_mul]
private lemma diagonal_ofReal_conjTranspose (σ : Fin k → ℝ) :
    (Matrix.diagonal fun i : Fin k ↦ (σ i : 𝕜))ᴴ = Matrix.diagonal fun i : Fin k ↦ (σ i : 𝕜) := by
  rw [Matrix.diagonal_conjTranspose]; congr 1; ext; simp
private lemma exists_unitary_svd_splitBlock2x2 (E : Matrix (Fin ℓ) (Fin n) 𝕜) :
    ∃ (hkℓ : E.rank ≤ ℓ) (hkn : E.rank ≤ n)
      (P : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (T : Matrix (Fin n) (Fin n) 𝕜) (σ : Fin E.rank → ℝ),
      P ∈ unitary (Matrix (Fin ℓ) (Fin ℓ) 𝕜) ∧ T ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) ∧
      (∀ i : Fin E.rank, 0 < σ i) ∧
      P * E * T = splitBlock2x2 hkℓ hkn (Matrix.diagonal fun i ↦ (σ i : 𝕜)) 0 0 0 := by
  have hkℓ : E.rank ≤ ℓ := by simpa using E.rank_le_card_height
  have hkn : E.rank ≤ n := by simpa using E.rank_le_card_width
  obtain ⟨U, V, hU, hV, hE⟩ := Matrix.exists_ordered_svd_rclike E
  let sv : ℕ → ℝ := fun r ↦ (Matrix.toEuclideanLin E).singularValues r
  have hsv_pos {r : ℕ} (hr : r < E.rank) : 0 < sv r :=
    lt_of_le_of_ne ((Matrix.toEuclideanLin E).singularValues_nonneg r) fun h0 ↦ by
      have hle := ((Matrix.toEuclideanLin E).singularValues_eq_zero_iff_le_finrank_range).mp h0.symm
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin] at hle; omega
  have hsv_zero {r : ℕ} (hr : E.rank ≤ r) : sv r = 0 := by
    dsimp only [sv]; rwa [(Matrix.toEuclideanLin E).singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  refine ⟨hkℓ, hkn, Uᴴ, V, fun i ↦ sv i, unitary_conjTranspose_mem hU, hV,
    fun i ↦ hsv_pos i.2, ?_⟩
  have hmul : Uᴴ * E * V = Matrix.rectDiagonal ℓ n (fun i : Fin (min ℓ n) ↦ (sv i : 𝕜)) := by
    rw [hE]; simp only [Matrix.mul_assoc]
    rw [unitary_conjTranspose_mul hV, Matrix.mul_one, ← Matrix.mul_assoc,
      unitary_conjTranspose_mul hU, Matrix.one_mul]
  rw [hmul, splitBlock2x2_def]; ext i j
  obtain ⟨i₁ | i₂, rfl⟩ := (finSplitEquiv hkℓ).surjective i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := (finSplitEquiv hkn).surjective j <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  · by_cases hij : i₁ = j₁
    · subst hij; rw [Matrix.rectDiagonal_apply_same ℓ n _ _ _ (by simp [finSplitEquiv])
        (lt_min (by simp [finSplitEquiv]; omega) (by simp [finSplitEquiv]; omega)),
        Matrix.diagonal_apply_eq]; simp [finSplitEquiv]
    · rw [Matrix.rectDiagonal_apply_ne ℓ n _ (by simp [finSplitEquiv, Fin.val_ne_of_ne hij]),
        Matrix.diagonal_apply_ne _ hij]
  · exact Matrix.rectDiagonal_apply_ne ℓ n _ (by simp [finSplitEquiv]; omega)
  · exact Matrix.rectDiagonal_apply_ne ℓ n _ (by simp [finSplitEquiv]; omega)
  · by_cases hij : (i₂ : ℕ) = (j₂ : ℕ)
    · by_cases hlt : E.rank + (i₂ : ℕ) < min ℓ n
      · rw [Matrix.rectDiagonal_apply_same ℓ n _ _ _ (by simp [finSplitEquiv, hij])
          (by simpa [finSplitEquiv] using hlt)]
        simp [finSplitEquiv, hsv_zero (Nat.le_add_right E.rank i₂)]
      · exact Matrix.rectDiagonal_apply_of_ge ℓ n _ (by simp [finSplitEquiv]; omega)
    · exact Matrix.rectDiagonal_apply_ne ℓ n _ (by simp [finSplitEquiv]; omega)
end UnitarySVDHelpers

/-- Characterization of `Eᴴ * Q' = Q'ᴴ * E`, `Tᴴ * (Eᴴ * Q') * T`, rank, and `PosSemidef`. -/
theorem conjTranspose_mul_eq_iff_mem_feasiblePerturbationSubspace {𝕜 : Type*} [RCLike 𝕜]
    {k ℓ n : ℕ} (hkℓ : k ≤ ℓ) (hkn : k ≤ n) {E : Matrix (Fin ℓ) (Fin n) 𝕜}
    {P : Matrix (Fin ℓ) (Fin ℓ) 𝕜} {T : Matrix (Fin n) (Fin n) 𝕜} {σ : Fin k → ℝ}
    (hP : P ∈ unitary (Matrix (Fin ℓ) (Fin ℓ) 𝕜)) (hT : T ∈ unitary (Matrix (Fin n) (Fin n) 𝕜))
    (hσ : ∀ i : Fin k, 0 < σ i)
    (hPET : P * E * T = splitBlock2x2 hkℓ hkn (Matrix.diagonal fun i ↦ (σ i : 𝕜)) 0 0 0)
    (Q' : Matrix (Fin ℓ) (Fin n) 𝕜) :
    let Sigma_k : Matrix (Fin k) (Fin k) 𝕜 := Matrix.diagonal fun i ↦ (σ i : 𝕜)
    let M : Matrix (Fin k) (Fin k) 𝕜 := topLeftSplitBlock hkℓ hkn (P * Q' * T)
    (Eᴴ * Q' = Q'ᴴ * E ↔ P * Q' * T ∈ feasiblePerturbationSubspace hkℓ hkn Sigma_k) ∧
      (Eᴴ * Q' = Q'ᴴ * E → Tᴴ * (Eᴴ * Q') * T = splitBlock2x2 hkn hkn (Sigma_k * M) 0 0 0 ∧
        M.rank = (Eᴴ * Q').rank ∧ ((Eᴴ * Q').PosSemidef ↔ (Sigma_k * M).PosSemidef)) := by
  intro Sigma_k M; let B := topRightSplitBlock hkℓ hkn (P * Q' * T)
  have hPQT := eq_splitBlock2x2_blocks hkℓ hkn (P * Q' * T)
  have hLHS : Tᴴ * (Eᴴ * Q') * T = splitBlock2x2 hkn hkn (Sigma_k * M) (Sigma_k * B) 0 0 := by
    rw [conjTranspose_mul_unitary_eq hP T E Q', hPET, hPQT, splitBlock2x2_conjTranspose,
      splitBlock2x2_mul]
    change splitBlock2x2 hkn hkn (Sigma_kᴴ * M + _) (Sigma_kᴴ * B + _) _ _ = _
    rw [diagonal_ofReal_conjTranspose σ]; simp [Sigma_k]
  have hRHS : Tᴴ * (Q'ᴴ * E) * T = splitBlock2x2 hkn hkn (Mᴴ * Sigma_k) 0 (Bᴴ * Sigma_k) 0 := by
    rw [conjTranspose_mul_unitary_eq hP T Q' E, hPET, hPQT, splitBlock2x2_conjTranspose,
      splitBlock2x2_mul]
    change splitBlock2x2 hkn hkn (Mᴴ * Sigma_k + _) _ (Bᴴ * Sigma_k + _) _ = _; simp
  have hconj_iff : Eᴴ * Q' = Q'ᴴ * E ↔ Tᴴ * (Eᴴ * Q') * T = Tᴴ * (Q'ᴴ * E) * T :=
    ⟨fun h ↦ by rw [h], fun h ↦ by
      simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc T Tᴴ, unitary_mul_conjTranspose hT,
        Matrix.one_mul, Matrix.mul_one] using congrArg (fun X ↦ T * X * Tᴴ) h⟩
  have hmem_iff :
      Eᴴ * Q' = Q'ᴴ * E ↔ P * Q' * T ∈ feasiblePerturbationSubspace hkℓ hkn Sigma_k := by
    rw [hconj_iff, hLHS, hRHS, mem_feasiblePerturbationSubspace_iff]
    refine ⟨fun h ↦ ?_, fun ⟨hB0, hSM⟩ ↦ ?_⟩
    · obtain ⟨h11, h12, _, _⟩ := splitBlock2x2_injective hkn hkn h
      exact ⟨Matrix.ext fun i j ↦ by
        simpa [Sigma_k, Matrix.diagonal_mul, (hσ i).ne'] using congr_fun₂ h12 i j, h11⟩
    · change B = 0 at hB0; change Sigma_k * M = Mᴴ * Sigma_k at hSM; simp [hB0, hSM]
  refine ⟨hmem_iff, fun hsymm ↦ ?_⟩
  obtain ⟨hB0, _⟩ := hmem_iff.mp hsymm; change B = 0 at hB0
  have hT_eq : Tᴴ * (Eᴴ * Q') * T = splitBlock2x2 hkn hkn (Sigma_k * M) 0 0 0 := by
    simpa [hB0] using hLHS
  refine ⟨hT_eq, ?_, ?_⟩
  · have hr1 := rank_unitary_mul_mul (unitary_conjTranspose_mem hT) hT (Eᴴ * Q')
    have hSu : IsUnit Sigma_k := isUnit_diagonal_of_ne_zero fun i ↦
      RCLike.ofReal_ne_zero.mpr (hσ i).ne'
    rwa [hT_eq, rank_splitBlock2x2_zero, Matrix.rank_zero, add_zero,
      Matrix.rank_mul_eq_right_of_isUnit_det Sigma_k M
        ((Matrix.isUnit_iff_isUnit_det Sigma_k).mp hSu)] at hr1
  · rw [← posSemidef_splitBlock2x2_zero_iff hkn (Sigma_k * M), ← hT_eq]
    have hTu : IsUnit Tᴴ := unitary_isUnit (unitary_conjTranspose_mem hT)
    have hconj : Tᴴ * (Eᴴ * Q') * T = Tᴴ * (Eᴴ * Q') * star Tᴴ := by simp [star_eq_conjTranspose]
    exact hconj ▸ hTu.posSemidef_star_right_conjugate_iff.symm

/-- **Lemma 3.6 (`lem:How_do_feasible_perturbations_look_like`)**: unitary SVD block decomposition
of Hamiltonian-symmetric pairs `(E, Q)` with repaired `Tᴴ * (Eᴴ * Q) * T` (`eq:proof8`). -/
theorem exists_unitary_svd_symmPair {𝕜 : Type*} [RCLike 𝕜] {ℓ n : ℕ}
    {E Q : Matrix (Fin ℓ) (Fin n) 𝕜} (hEQ : Eᴴ * Q = Qᴴ * E) :
    ∃ (hkℓ : E.rank ≤ ℓ) (hkn : E.rank ≤ n) (P : Matrix (Fin ℓ) (Fin ℓ) 𝕜)
      (T : Matrix (Fin n) (Fin n) 𝕜) (σ : Fin E.rank → ℝ)
      (Qtilde : Matrix (Fin E.rank) (Fin E.rank) 𝕜) (R₁ : Matrix (Fin (ℓ - E.rank)) (Fin E.rank) 𝕜)
      (R₂ : Matrix (Fin (ℓ - E.rank)) (Fin (n - E.rank)) 𝕜),
      let Sigma_k : Matrix (Fin E.rank) (Fin E.rank) 𝕜 := Matrix.diagonal fun i ↦ (σ i : 𝕜)
      P ∈ unitary (Matrix (Fin ℓ) (Fin ℓ) 𝕜) ∧ T ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) ∧
        (∀ i : Fin E.rank, 0 < σ i) ∧ IsUnit (Matrix.diagonal σ) ∧
        P * E * T = splitBlock2x2 hkℓ hkn Sigma_k 0 0 0 ∧
        P * Q * T = splitBlock2x2 hkℓ hkn Qtilde 0 R₁ R₂ ∧
        Tᴴ * (Eᴴ * Q) * T = splitBlock2x2 hkn hkn (Sigma_k * Qtilde) 0 0 0 ∧
        Sigma_k * Qtilde = Qtildeᴴ * Sigma_k ∧ Qtilde.rank = (Eᴴ * Q).rank ∧
        ((Eᴴ * Q).PosSemidef ↔ (Sigma_k * Qtilde).PosSemidef) := by
  obtain ⟨hkℓ, hkn, P, T, σ, hP, hT, hσ, hPET⟩ := exists_unitary_svd_splitBlock2x2 E
  obtain ⟨hmem_iff, hprops⟩ :=
    conjTranspose_mul_eq_iff_mem_feasiblePerturbationSubspace hkℓ hkn hP hT hσ hPET Q
  obtain ⟨hT_eq, hrank, hpsd⟩ := hprops hEQ; obtain ⟨hB0, hSM⟩ := hmem_iff.mp hEQ
  refine ⟨hkℓ, hkn, P, T, σ, topLeftSplitBlock hkℓ hkn (P * Q * T),
    ((P * Q * T).submatrix (finSplitEquiv hkℓ) (finSplitEquiv hkn)).toBlocks₂₁,
    ((P * Q * T).submatrix (finSplitEquiv hkℓ) (finSplitEquiv hkn)).toBlocks₂₂,
    hP, hT, hσ, isUnit_diagonal_of_ne_zero fun i ↦ (hσ i).ne', hPET, ?_, hT_eq, hSM, hrank, hpsd⟩
  conv_lhs => rw [eq_splitBlock2x2_blocks hkℓ hkn (P * Q * T)]
  rw [hB0]

/-- **Source Discrepancy Counterexample (`eq:proof3` in Lemma 3.6)**: rational `3 × 3` pair `E = Q`
of rank `2` refuting unstarred `T * Eᴴ * Q * T` for every orthogonal SVD pair `(P, T)`. -/
theorem exists_counterexample_eq_proof3_unstarred :
    ∃ E Q : Matrix (Fin 3) (Fin 3) ℝ,
      Eᴴ * Q = Qᴴ * E ∧ (Eᴴ * Q).PosSemidef ∧ E.rank = 2 ∧
        ∀ (P T : Matrix (Fin 3) (Fin 3) ℝ) (σ : Fin 2 → ℝ) (Qtilde : Matrix (Fin 2) (Fin 2) ℝ),
          P ∈ unitary (Matrix (Fin 3) (Fin 3) ℝ) → T ∈ unitary (Matrix (Fin 3) (Fin 3) ℝ) →
          P * E * T =
            splitBlock2x2 (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) (Matrix.diagonal σ) 0 0 0 →
          T * Eᴴ * Q * T ≠ splitBlock2x2 (by decide : 2 ≤ 3) (by decide : 2 ≤ 3)
            (Matrix.diagonal σ * Qtilde) 0 0 0 := by
  have h23 : 2 ≤ 3 := by decide
  let E : Matrix (Fin 3) (Fin 3) ℝ := !![(6 / 5 : ℝ), 0, 8 / 5; 4 / 5, 0, -3 / 5; 0, 0, 0]
  have hEE : Eᴴ * E = !![(52 / 25 : ℝ), 0, 36 / 25; 0, 0, 0; 36 / 25, 0, 73 / 25] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, E] <;> norm_num
  refine ⟨E, E, rfl, Matrix.posSemidef_conjTranspose_mul_self E, le_antisymm ?_ ?_, ?_⟩
  · have hlt : E.rank < 3 := by
      by_contra hge
      have hr3 : E.rank = 3 := le_antisymm (by simpa using E.rank_le_card_height) (not_lt.mp hge)
      have hinj := (Matrix.rank_eq_card_iff_mulVec_injective E).mp (by simpa using hr3)
      exact ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.PosDef.conjTranspose_mul_self E hinj).isUnit).ne_zero
          (by rw [hEE, Matrix.det_fin_three]; norm_num)
    omega
  · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    exact ⟨⟨![0, 1], by decide⟩, ⟨![0, 2], by decide⟩,
      by rw [Matrix.det_fin_two]; simp [E]; norm_num⟩
  · intro P T σ Qtilde hP hT hPET heq3
    have hTTt := unitary_mul_conjTranspose hT; have hTtT := unitary_conjTranspose_mul hT
    have hrow2_zero (j : Fin 3) : (T * (Eᴴ * E)) 2 j = 0 := by
      have hmul : (T * Eᴴ * E * T) * Tᴴ = T * (Eᴴ * E) := by
        simp only [Matrix.mul_assoc]; rw [hTTt, Matrix.mul_one]
      have h2 (c : Fin 3) : splitBlock2x2 h23 h23 (Matrix.diagonal σ * Qtilde) 0 0 0 2 c = 0 := by
        fin_cases c <;> rfl
      rw [← hmul, heq3, Matrix.mul_apply, Fin.sum_univ_three]; simp [h2]
    have hr0 : T 2 0 * (52 / 25) + T 2 2 * (36 / 25) = 0 := by
      have h := hrow2_zero 0; rw [hEE, Matrix.mul_apply, Fin.sum_univ_three] at h; simpa using h
    have hr2 : T 2 0 * (36 / 25) + T 2 2 * (73 / 25) = 0 := by
      have h := hrow2_zero 2; rw [hEE, Matrix.mul_apply, Fin.sum_univ_three] at h; simpa using h
    have ⟨hT20, hT22⟩ : T 2 0 = 0 ∧ T 2 2 = 0 := ⟨by linarith, by linarith⟩
    have hnorm_row2 : T 2 0 * T 2 0 + T 2 1 * T 2 1 + T 2 2 * T 2 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun M ↦ M 2 2) hTTt
    have hnorm_col1 : T 0 1 * T 0 1 + T 1 1 * T 1 1 + T 2 1 * T 2 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun M ↦ M 1 1) hTtT
    rw [hT20, hT22] at hnorm_row2; have hT01 : T 0 1 = 0 := by nlinarith
    have hGram : (Eᴴ * E) * T = T * ((P * E * T)ᴴ * (P * E * T)) := by
      rw [← conjTranspose_mul_unitary_eq hP T E E]; simp only [← Matrix.mul_assoc, hTTt, one_mul]
    have hG01 := congrArg (fun M ↦ M 0 1) hGram
    have hLHS01 : ((Eᴴ * E) * T) 0 1 = 36 / 25 * T 2 1 := by
      rw [hEE, Matrix.mul_apply, Fin.sum_univ_three, hT01]; simp
    have hRHS01 : (T * ((P * E * T)ᴴ * (P * E * T))) 0 1 = 0 := by
      rw [hPET, splitBlock2x2_conjTranspose, splitBlock2x2_mul]
      simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      have hd01 : splitBlock2x2 h23 h23 ((Matrix.diagonal σ)ᴴ * Matrix.diagonal σ) 0 0 0 0 1 = 0 :=
        by
          change ((Matrix.diagonal σ)ᴴ * Matrix.diagonal σ) 0 1 = 0
          rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
          exact Matrix.diagonal_apply_ne _ (by decide)
      have hd21 : splitBlock2x2 h23 h23 ((Matrix.diagonal σ)ᴴ * Matrix.diagonal σ) 0 0 0 2 1 = 0 :=
        rfl
      rw [Matrix.mul_apply, Fin.sum_univ_three, hd01, hd21, hT01]; ring
    rw [hLHS01, hRHS01] at hG01; nlinarith

/-! ### Lemmas 3.7–3.10: Full-Rank and Positive-Definite Genericity of `(E, Q)` -/

private lemma rank_rectDiagonal_ones {𝕜 : Type*} [Field 𝕜] (m n : ℕ) :
    (Matrix.rectDiagonal m n (fun _ : Fin (min m n) ↦ (1 : 𝕜))).rank = min m n := by
  let J : Matrix (Fin m) (Fin n) 𝕜 := Matrix.rectDiagonal m n (fun _ : Fin (min m n) ↦ (1 : 𝕜))
  refine le_antisymm (le_min (by simpa using J.rank_le_card_height)
    (by simpa using J.rank_le_card_width)) (Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ?_)
  refine ⟨Fin.castLEEmb (Nat.min_le_left m n), Fin.castLEEmb (Nat.min_le_right m n), ?_⟩
  have hsub : J.submatrix (Fin.castLEEmb (Nat.min_le_left m n))
      (Fin.castLEEmb (Nat.min_le_right m n)) = 1 := by
    ext i j; simp only [Matrix.submatrix_apply, Fin.coe_castLEEmb, J]
    by_cases hij : i = j
    · subst hij; rw [Matrix.rectDiagonal_apply_same m n _ _ _ rfl i.2, Matrix.one_apply_eq]
    · rw [Matrix.rectDiagonal_apply_ne m n _ (Fin.val_ne_of_ne hij), Matrix.one_apply_ne hij]
  rw [hsub, Matrix.det_one]; exact one_ne_zero

private abbrev MatPair (𝕜 : Type*) (ℓ n : ℕ) :=
  Matrix (Fin ℓ) (Fin n) 𝕜 × Matrix (Fin ℓ) (Fin n) 𝕜
private lemma mem_closure_of_feasiblePerturbation {𝕜 : Type*} [RCLike 𝕜] {k ℓ n : ℕ}
    (hkℓ : k ≤ ℓ) (hkn : k ≤ n) {E Q : Matrix (Fin ℓ) (Fin n) 𝕜}
    {P : Matrix (Fin ℓ) (Fin ℓ) 𝕜} {T : Matrix (Fin n) (Fin n) 𝕜} {σ : Fin k → ℝ}
    (hP : P ∈ unitary (Matrix (Fin ℓ) (Fin ℓ) 𝕜)) (hT : T ∈ unitary (Matrix (Fin n) (Fin n) 𝕜))
    (hσ : ∀ i : Fin k, 0 < σ i)
    (hPET : P * E * T = splitBlock2x2 hkℓ hkn (Matrix.diagonal fun i ↦ (σ i : 𝕜)) 0 0 0)
    (hEQ : Eᴴ * Q = Qᴴ * E) {O' : Set (Matrix (Fin ℓ) (Fin n) 𝕜)} {S : Set (MatPair 𝕜 ℓ n)}
    (hO' : IsZariskiOpenVS O') (hne : (O' ∩ (feasiblePerturbationSubspace hkℓ hkn
      (Matrix.diagonal fun i ↦ (σ i : 𝕜)) : Set _)).Nonempty)
    (hmap : ∀ A ∈ O', A ∈ feasiblePerturbationSubspace hkℓ hkn
      (Matrix.diagonal fun i ↦ (σ i : 𝕜)) → (E, Pᴴ * A * Tᴴ) ∈ S) : (E, Q) ∈ closure S := by
  let V_Sigma := feasiblePerturbationSubspace hkℓ hkn (Matrix.diagonal fun i ↦ (σ i : 𝕜))
  have hrel' : IsRelGenericVS O' (V_Sigma : Set (Matrix (Fin ℓ) (Fin n) 𝕜)) :=
    (isRelGenericVS_iff_exists_zariskiOpenVS_of_convex V_Sigma.convex
      ⟨0, V_Sigma.zero_mem⟩).mpr ⟨O', hO', hne, inter_subset_left⟩
  have hPQT_mem : P * Q * T ∈ closure (O' ∩ (V_Sigma : Set _)) :=
    (isRelDense_iff_subset_closure.mp hrel'.isRelDense) <|
      (conjTranspose_mul_eq_iff_mem_feasiblePerturbationSubspace hkℓ hkn hP hT hσ hPET Q).1.mp hEQ
  let g : Matrix (Fin ℓ) (Fin n) 𝕜 → MatPair 𝕜 ℓ n := fun A ↦ (E, Pᴴ * A * Tᴴ)
  have hg_cont : Continuous g := by fun_prop
  have hg_PQT : g (P * Q * T) = (E, Q) := by
    simpa [g] using unitary_conj_cancel (unitary_conjTranspose_mem hP)
      (unitary_conjTranspose_mem hT) Q
  rw [← hg_PQT]
  exact closure_mono (by rintro _ ⟨A, ⟨hAO, hAV⟩, rfl⟩; exact hmap A hAO hAV)
    (image_closure_subset_closure_image hg_cont ⟨P * Q * T, hPQT_mem, rfl⟩)

/-- **Lemma 3.7(i) (`lem:Hamiltonian_pairs_full_rank_pointwise`)**: `{ (E, Q) | rk Q = min ℓ n }`
is relative generic in `{ (E, Q) | Eᴴ * Q = Qᴴ * E }`. -/
theorem isRelGenericVS_rank_right_eq_min_in_symmPairs (𝕜 : Type*) [RCLike 𝕜] (ℓ n : ℕ) :
    IsRelGenericVS
      { EQ : Matrix (Fin ℓ) (Fin n) 𝕜 × Matrix (Fin ℓ) (Fin n) 𝕜 | EQ.2.rank = min ℓ n }
      { EQ : Matrix (Fin ℓ) (Fin n) 𝕜 × Matrix (Fin ℓ) (Fin n) 𝕜 | EQ.1ᴴ * EQ.2 = EQ.2ᴴ * EQ.1 } :=
  by
    refine (IsRealPolyMap.id (E := MatPair 𝕜 ℓ n)).snd.isZariskiOpenVS_rank_eq_min
      |>.isRelGenericVS_of_subset_closure inter_subset_left fun ⟨E, Q⟩ hEQ ↦ ?_
    obtain ⟨hkℓ, hkn, P, T, σ, hP, hT, hσ, hPET⟩ := exists_unitary_svd_splitBlock2x2 E
    let A' : Matrix (Fin ℓ) (Fin n) 𝕜 := splitBlock2x2 hkℓ hkn 1 0 0
      (Matrix.rectDiagonal (ℓ - E.rank) (n - E.rank)
        fun _ : Fin (min (ℓ - E.rank) (n - E.rank)) ↦ (1 : 𝕜))
    refine mem_closure_of_feasiblePerturbation hkℓ hkn hP hT hσ hPET hEQ
      (O' := { A | A.rank = min ℓ n }) IsRealPolyMap.id.isZariskiOpenVS_rank_eq_min
      ⟨A', ?_, ?_⟩ fun A hAO hAV ↦ ⟨?_, ?_⟩
    · change A'.rank = min ℓ n
      rw [rank_splitBlock2x2_zero, Matrix.rank_one, Fintype.card_fin, rank_rectDiagonal_ones]; omega
    · change A' ∈ feasiblePerturbationSubspace hkℓ hkn _
      rw [mem_feasiblePerturbationSubspace_iff]; simp [A']
    · change (Pᴴ * A * Tᴴ).rank = min ℓ n
      rwa [rank_unitary_mul_mul (unitary_conjTranspose_mem hP) (unitary_conjTranspose_mem hT) A]
    · change Eᴴ * (Pᴴ * A * Tᴴ) = (Pᴴ * A * Tᴴ)ᴴ * E
      rwa [(conjTranspose_mul_eq_iff_mem_feasiblePerturbationSubspace hkℓ hkn hP hT hσ hPET _).1,
        unitary_conj_cancel hP hT A]

/-- **Lemma 3.7(ii) (`lem:Hamiltonian_pairs_full_rank_pointwise`)**: `{ (E, Q) | rk E = min ℓ n }`
is relative generic in `{ (E, Q) | Eᴴ * Q = Qᴴ * E }`. -/
theorem isRelGenericVS_rank_left_eq_min_in_symmPairs (𝕜 : Type*) [RCLike 𝕜] (ℓ n : ℕ) :
    IsRelGenericVS
      { EQ : Matrix (Fin ℓ) (Fin n) 𝕜 × Matrix (Fin ℓ) (Fin n) 𝕜 | EQ.1.rank = min ℓ n }
      { EQ : Matrix (Fin ℓ) (Fin n) 𝕜 × Matrix (Fin ℓ) (Fin n) 𝕜 | EQ.1ᴴ * EQ.2 = EQ.2ᴴ * EQ.1 } :=
  by
    let L := LinearEquiv.prodComm ℝ (Matrix (Fin ℓ) (Fin n) 𝕜) (Matrix (Fin ℓ) (Fin n) 𝕜)
    have hS : L '' { EQ : MatPair 𝕜 ℓ n | EQ.2.rank = min ℓ n } = { EQ | EQ.1.rank = min ℓ n } := by
      ext ⟨E, Q⟩; exact ⟨fun ⟨_, hB, hAB⟩ ↦ by cases hAB; exact hB, fun hE ↦ ⟨(Q, E), hE, rfl⟩⟩
    have hV : L '' { EQ : MatPair 𝕜 ℓ n | EQ.1ᴴ * EQ.2 = EQ.2ᴴ * EQ.1 } =
        { EQ | EQ.1ᴴ * EQ.2 = EQ.2ᴴ * EQ.1 } := by
      ext ⟨E, Q⟩
      exact ⟨fun ⟨_, hAB, heq⟩ ↦ by cases heq; exact hAB.symm, fun hEQ ↦ ⟨(Q, E), hEQ.symm, rfl⟩⟩
    rw [← hS, ← hV, isRelGenericVS_image_linearEquiv_iff]
    exact isRelGenericVS_rank_right_eq_min_in_symmPairs 𝕜 ℓ n

/-- **Lemma 3.8 (`lem:Hamiltonian_function_generically_full_rank`)**:
`{ (E, Q) | rk (Eᴴ * Q) = min ℓ n }` is relative generic in `{ (E, Q) | Eᴴ * Q = Qᴴ * E }`. -/
theorem isRelGenericVS_rank_conjTranspose_mul_eq_min (𝕜 : Type*) [RCLike 𝕜] (ℓ n : ℕ) :
    IsRelGenericVS
      { EQ : Matrix (Fin ℓ) (Fin n) 𝕜 × Matrix (Fin ℓ) (Fin n) 𝕜 | (EQ.1ᴴ * EQ.2).rank = min ℓ n }
      { EQ : Matrix (Fin ℓ) (Fin n) 𝕜 × Matrix (Fin ℓ) (Fin n) 𝕜 | EQ.1ᴴ * EQ.2 = EQ.2ᴴ * EQ.1 } :=
  by
    let V : Set (MatPair 𝕜 ℓ n) := { EQ | EQ.1ᴴ * EQ.2 = EQ.2ᴴ * EQ.1 }
    have hVtilde : IsRelGenericVS ({ EQ : MatPair 𝕜 ℓ n | EQ.1.rank = min ℓ n } ∩ V) V :=
      isRelGenericVS_inter_self_iff.mp (isRelGenericVS_rank_left_eq_min_in_symmPairs 𝕜 ℓ n)
    rw [isRelGenericVS_iff_of_isRelGenericVS_subset inter_subset_right hVtilde]
    let S : Set (MatPair 𝕜 ℓ n) := { EQ | (EQ.1ᴴ * EQ.2).rank = min ℓ n }
    have hS_eq : S = { EQ | min ℓ n ≤ (EQ.1ᴴ * EQ.2).rank } := by
      ext ⟨E, Q⟩; simp only [Set.mem_ofPred_eq, S]
      have hle : (Eᴴ * Q).rank ≤ min ℓ n := (Matrix.rank_mul_le_left Eᴴ Q).trans <| by
        rw [Matrix.rank_conjTranspose_of_field]
        exact le_min (by simpa using E.rank_le_card_height) (by simpa using E.rank_le_card_width)
      exact ⟨fun h ↦ h ▸ le_rfl, fun h ↦ le_antisymm hle h⟩
    let idP := IsRealPolyMap.id (E := MatPair 𝕜 ℓ n)
    have hS_open : IsZariskiOpenVS S :=
      hS_eq ▸ (idP.fst.matrixConjTranspose.matrixMul idP.snd).isZariskiOpenVS_le_rank (min ℓ n)
    refine hS_open.isRelGenericVS_of_subset_closure inter_subset_left fun ⟨E, Q⟩ ⟨hErank, hEQ⟩ ↦ ?_
    obtain ⟨hkℓ, hkn, P, T, σ, hP, hT, hσ, hPET⟩ := exists_unitary_svd_splitBlock2x2 E
    let topL : Matrix (Fin ℓ) (Fin n) 𝕜 →ₗ[ℝ] Matrix (Fin E.rank) (Fin E.rank) 𝕜 :=
      ⟨⟨topLeftSplitBlock hkℓ hkn, fun _ _ ↦ by ext; rfl⟩, fun _ _ ↦ by ext; rfl⟩
    refine mem_closure_of_feasiblePerturbation hkℓ hkn hP hT hσ hPET hEQ
      (O' := { A | (topL A).det ≠ 0 })
      (IsRealPolyMap.of_linearMap topL).matrixDet.isZariskiOpenVS_ne_zero
      ⟨splitBlock2x2 hkℓ hkn 1 0 0 0, ?_, ?_⟩ fun A hAO hAV ↦ ?_
    · change (topLeftSplitBlock hkℓ hkn (splitBlock2x2 hkℓ hkn 1 0 0 0)).det ≠ 0; simp
    · change splitBlock2x2 hkℓ hkn 1 0 0 0 ∈ feasiblePerturbationSubspace hkℓ hkn _
      rw [mem_feasiblePerturbationSubspace_iff]; simp
    · have hPA := unitary_conj_cancel hP hT A
      have hsymm' : Eᴴ * (Pᴴ * A * Tᴴ) = (Pᴴ * A * Tᴴ)ᴴ * E := by
        rwa [(conjTranspose_mul_eq_iff_mem_feasiblePerturbationSubspace hkℓ hkn hP hT hσ hPET _).1,
          hPA]
      obtain ⟨_, hrank_eq, _⟩ := (conjTranspose_mul_eq_iff_mem_feasiblePerturbationSubspace hkℓ hkn
        hP hT hσ hPET (Pᴴ * A * Tᴴ)).2 hsymm'
      refine ⟨?_, hErank, hsymm'⟩; change (Eᴴ * (Pᴴ * A * Tᴴ)).rank = min ℓ n; rw [← hrank_eq, hPA]
      have hrA := Matrix.rank_mul_eq_right_of_det_ne_zero (topLeftSplitBlock hkℓ hkn A)
        (1 : Matrix (Fin E.rank) (Fin E.rank) 𝕜) hAO
      rw [Matrix.mul_one, Matrix.rank_one, Fintype.card_fin] at hrA; exact hrA.trans hErank

/-- **Lemma 3.9 (`lem:semidefinite_Hamiltonian_pair_pointwise_invertible`)**: for fixed `Q`,
`{ E | rk E = min ℓ n }` is relative generic in `V_Q = { E | (Eᴴ * Q).PosSemidef }`. -/
theorem isRelGenericVS_rank_eq_min_in_posSemidefSlice {𝕜 : Type*} [RCLike 𝕜] {ℓ n : ℕ}
    (Q : Matrix (Fin ℓ) (Fin n) 𝕜) :
    IsRelGenericVS { E : Matrix (Fin ℓ) (Fin n) 𝕜 | E.rank = min ℓ n }
      { E : Matrix (Fin ℓ) (Fin n) 𝕜 | (Eᴴ * Q).PosSemidef } := by
  let V_Q : Set (Matrix (Fin ℓ) (Fin n) 𝕜) := { E | (Eᴴ * Q).PosSemidef }
  have hconv : Convex ℝ V_Q := fun E₁ hE₁ E₂ hE₂ a b ha hb _ ↦ by
    change ((a • E₁ + b • E₂)ᴴ * Q).PosSemidef
    have hs (c : ℝ) (M : Matrix (Fin ℓ) (Fin n) 𝕜) : (c • M)ᴴ * Q = c • (Mᴴ * Q) := by
      ext; simp [Matrix.mul_apply, Finset.smul_sum]
    rw [Matrix.conjTranspose_add, Matrix.add_mul, hs, hs]; exact (hE₁.smul ha).add (hE₂.smul hb)
  have h0V : (0 : Matrix (Fin ℓ) (Fin n) 𝕜) ∈ V_Q := by
    change ((0 : Matrix (Fin ℓ) (Fin n) 𝕜)ᴴ * Q).PosSemidef; simp [Matrix.PosSemidef.zero]
  rw [isRelGenericVS_iff_exists_zariskiOpenVS_of_convex hconv ⟨0, h0V⟩]
  refine ⟨{ E | E.rank = min ℓ n }, IsRealPolyMap.id.isZariskiOpenVS_rank_eq_min, ?_,
    inter_subset_left⟩
  obtain ⟨hkℓ, hkn, P, T, σ, hP, hT, hσ, hPQT⟩ := exists_unitary_svd_splitBlock2x2 Q
  let Sigma_k : Matrix (Fin Q.rank) (Fin Q.rank) 𝕜 := Matrix.diagonal fun i ↦ (σ i : 𝕜)
  let M₀ : Matrix (Fin ℓ) (Fin n) 𝕜 := splitBlock2x2 hkℓ hkn Sigma_k 0 0
    (Matrix.rectDiagonal (ℓ - Q.rank) (n - Q.rank)
      fun _ : Fin (min (ℓ - Q.rank) (n - Q.rank)) ↦ (1 : 𝕜))
  refine ⟨Pᴴ * M₀ * Tᴴ, ?_, ?_⟩
  · change (Pᴴ * M₀ * Tᴴ).rank = min ℓ n
    have hSu : IsUnit Sigma_k := isUnit_diagonal_of_ne_zero fun i ↦
      RCLike.ofReal_ne_zero.mpr (hσ i).ne'
    have hrSigma : Sigma_k.rank = Q.rank := by
      simpa using Matrix.rank_mul_eq_right_of_isUnit_det Sigma_k
        (1 : Matrix (Fin Q.rank) (Fin Q.rank) 𝕜) ((Matrix.isUnit_iff_isUnit_det Sigma_k).mp hSu)
    rw [rank_unitary_mul_mul (unitary_conjTranspose_mem hP) (unitary_conjTranspose_mem hT) M₀,
      rank_splitBlock2x2_zero, hrSigma, rank_rectDiagonal_ones]; omega
  · change ((Pᴴ * M₀ * Tᴴ)ᴴ * Q).PosSemidef
    have hTu : IsUnit Tᴴ := unitary_isUnit (unitary_conjTranspose_mem hT)
    rw [← hTu.posSemidef_star_right_conjugate_iff]
    have hconj : Tᴴ * ((Pᴴ * M₀ * Tᴴ)ᴴ * Q) * star Tᴴ = (P * (Pᴴ * M₀ * Tᴴ) * T)ᴴ * (P * Q * T) :=
      by simpa [star_eq_conjTranspose] using conjTranspose_mul_unitary_eq hP T (Pᴴ * M₀ * Tᴴ) Q
    rw [hconj, unitary_conj_cancel hP hT M₀, hPQT, splitBlock2x2_conjTranspose, splitBlock2x2_mul]
    change (splitBlock2x2 hkn hkn (Sigma_kᴴ * Sigma_k + _) _ _ _).PosSemidef
    simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    exact (posSemidef_splitBlock2x2_zero_iff hkn _).mpr
      (Matrix.posSemidef_conjTranspose_mul_self Sigma_k)

/-- Symmetry-annotated formulation of Lemma 3.9 with explicit `Eᴴ * Q = Qᴴ * E`. -/
theorem isRelGenericVS_rank_eq_min_in_symmPosSemidefSlice {𝕜 : Type*} [RCLike 𝕜] {ℓ n : ℕ}
    (Q : Matrix (Fin ℓ) (Fin n) 𝕜) :
    IsRelGenericVS { E : Matrix (Fin ℓ) (Fin n) 𝕜 | E.rank = min ℓ n }
      { E : Matrix (Fin ℓ) (Fin n) 𝕜 | Eᴴ * Q = Qᴴ * E ∧ (Eᴴ * Q).PosSemidef } := by
  have heq : { E : Matrix (Fin ℓ) (Fin n) 𝕜 | Eᴴ * Q = Qᴴ * E ∧ (Eᴴ * Q).PosSemidef } =
      { E : Matrix (Fin ℓ) (Fin n) 𝕜 | (Eᴴ * Q).PosSemidef } := by
    ext E; exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa [Matrix.IsHermitian] using h.isHermitian.symm, h⟩⟩
  rw [heq]; exact isRelGenericVS_rank_eq_min_in_posSemidefSlice Q

/-- **Lemma 3.10 (`lem:HUGE_simplification`)**: for `n ≤ ℓ`, `{ (E, Q) | (Eᴴ * Q).PosDef }` is
relative generic in `{ (E, Q) | (Eᴴ * Q).PosSemidef }`. -/
theorem isRelGenericVS_posDef_in_posSemidefPairs (𝕜 : Type*) [RCLike 𝕜] {ℓ n : ℕ} (hnℓ : n ≤ ℓ) :
    IsRelGenericVS
      { EQ : Matrix (Fin ℓ) (Fin n) 𝕜 × Matrix (Fin ℓ) (Fin n) 𝕜 | (EQ.1ᴴ * EQ.2).PosDef }
      { EQ : Matrix (Fin ℓ) (Fin n) 𝕜 × Matrix (Fin ℓ) (Fin n) 𝕜 | (EQ.1ᴴ * EQ.2).PosSemidef } := by
  let S : Set (MatPair 𝕜 ℓ n) := { EQ | (EQ.1ᴴ * EQ.2).PosDef }
  let V : Set (MatPair 𝕜 ℓ n) := { EQ | (EQ.1ᴴ * EQ.2).PosSemidef }
  let O : Set (MatPair 𝕜 ℓ n) := { EQ | (EQ.1ᴴ * EQ.2).det ≠ 0 }
  have hO : IsZariskiOpenVS O := ((IsRealPolyMap.id (E := MatPair 𝕜 ℓ n)).fst.matrixConjTranspose
    |>.matrixMul IsRealPolyMap.id.snd).matrixDet.isZariskiOpenVS_ne_zero
  have hOV_eq : O ∩ V = S := by
    ext ⟨E, Q⟩; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, O, V, S]
    exact ⟨fun ⟨hdet, hpsd⟩ ↦ hpsd.posDef_iff_det_ne_zero.mpr hdet,
      fun hpd ↦ ⟨hpd.posSemidef.posDef_iff_det_ne_zero.mp hpd, hpd.posSemidef⟩⟩
  refine hO.isRelGenericVS_of_subset_closure hOV_eq.subset ?_; rw [hOV_eq]
  have hfull_closure {H Q : Matrix (Fin ℓ) (Fin n) 𝕜} (hHr : H.rank = min ℓ n)
      (hHQ : (Hᴴ * Q).PosSemidef) : (H, Q) ∈ closure S := by
    have hinj := (Matrix.rank_eq_card_iff_mulVec_injective H).mp (by rw [Fintype.card_fin]; omega)
    let Delta : Matrix (Fin ℓ) (Fin n) 𝕜 := H * (Hᴴ * H)⁻¹
    have hHDelta : Hᴴ * Delta = 1 := by
      dsimp only [Delta]; rw [← Matrix.mul_assoc]
      exact Matrix.mul_nonsing_inv (Hᴴ * H)
        ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.conjTranspose_mul_self H hinj).isUnit)
    refine isClosed_closure.mem_of_tendsto
      (f := fun k : ℕ ↦ (H, Q + (((k : ℝ) + 1)⁻¹ : ℝ) • Delta)) (b := atTop) ?_ ?_
    · have h0 : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ) • Delta) atTop (𝓝 ((0 : ℝ) • Delta)) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).smul_const _
      refine Tendsto.prodMk_nhds tendsto_const_nhds ?_
      simpa using (tendsto_const_nhds (x := Q)).add h0
    · refine Filter.Eventually.of_forall fun k ↦ subset_closure ?_
      change (Hᴴ * (Q + (((k : ℝ) + 1)⁻¹ : ℝ) • Delta)).PosDef
      rw [Matrix.mul_add, Matrix.mul_smul, hHDelta, add_comm]
      exact (Matrix.PosDef.one.smul (inv_pos.mpr (by positivity))).add_posSemidef hHQ
  intro ⟨E, Q⟩ hEQ
  let R_Q := { H : Matrix (Fin ℓ) (Fin n) 𝕜 | H.rank = min ℓ n } ∩ { H | (Hᴴ * Q).PosSemidef }
  have hE_mem : E ∈ closure R_Q :=
    (isRelDense_iff_subset_closure.mp (isRelGenericVS_rank_eq_min_in_posSemidefSlice Q).isRelDense)
      hEQ
  have hcont : Continuous (fun H : Matrix (Fin ℓ) (Fin n) 𝕜 ↦ (H, Q)) := by fun_prop
  exact closure_closure (s := S) ▸ closure_mono
    (by rintro _ ⟨H, ⟨hHr, hHQ⟩, rfl⟩; exact hfull_closure hHr hHQ)
    (image_closure_subset_closure_image hcont ⟨E, hE_mem, rfl⟩)

end Papers.arxiv_2302_05156
