module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, Pete
   Casazza, Sigrid Heineken, Clara Hollomey, Patricia Morillas, Mitra Shamsabadi, "A Survey of
   Fusion Frames in Hilbert Spaces", arXiv:2303.01202 (v1), https://arxiv.org/abs/2303.01202,
   DOI: https://doi.org/10.1007/978-3-031-41130-4_11. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Papers.arxiv_2303_01202.Operators
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Surjective Operators, Orthonormal Fusion Representations, and Parseval Rescaling

Formalization of the second half of Section 5 (`Fusion frames and operators`) of *A Survey of
Fusion Frames in Hilbert Spaces* (`arXiv:2303.01202v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Surjective operators satisfying `U^* U (V_i) ⊆ V_i`
  (`isFusionFrameWithBounds_topologicalClosure_map_of_surjective`) and the `ℓ²(ℕ)` no-go
  counterexample (`example_surjective_image_orthonormalFusionBasis_not_fusionFrame`).
- Representation of fusion frames and fusion Riesz bases via operator images of orthonormal fusion
  bases (`exists_surjective_image_orthonormalFusionBasis_le_of_hilbertBasis`,
  `exists_surjective_image_orthonormalFusionBasis_le`,
  `isOrthonormalFusionBasis_map_invSqrt`, `exists_bijective_image_orthonormalFusionBasis_eq`).
- Finite-dimensional projection-energy trace identity
  (`sum_norm_starProjection_orthonormalBasis_sq`, `tight_fusionFrame_finrank_sum`) and the `𝕜⁴`
  (`ℂ⁴`) counterexample showing that invertible operator rescaling of a fusion frame need never
  admit Parseval weights (`example_fusionFrame_no_invertible_parseval_rescaling`).

## Source correspondence

Corresponds to the second half of Section 5 (`Fusion frames and operators`, `Main.tex:1296-1400`)
of `Main.tex` (`arXiv:2303.01202v1`):
- Proposition 6 (`isFusionFrameWithBounds_topologicalClosure_map_of_surjective`)
- Example 3 (`example_surjective_image_orthonormalFusionBasis_not_fusionFrame`)
- Proposition 7 (`exists_surjective_image_orthonormalFusionBasis_le_of_hilbertBasis`,
  `exists_surjective_image_orthonormalFusionBasis_le`)
- Proposition 8 (`exists_bijective_image_orthonormalFusionBasis_eq`)
- Example 4 (`example_fusionFrame_no_invertible_parseval_rescaling`)
- Unnamed Proposition (`Main.tex:1392-1399`) (`isOrthonormalFusionBasis_map_invSqrt`)

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2303_01202

/-! ### Fusion Frames Under Bounded Surjective Operators -/

section SurjectiveOperators

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma completeSpace_of_hasOrthogonalProjection_rep (U : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] : CompleteSpace ↥U := by
  have hcl : IsClosed (U : Set H) := by
    rw [← U.range_starProjection]
    exact U.isIdempotentElem_starProjection.isClosed_range
  exact hcl.completeSpace_coe

/-- If `(V, v)` is an `(A_V, B_V)`-fusion frame on a nontrivial Hilbert space `H` and
`U : H →L[𝕜] H` is surjective with `U^* U (V_i) ⊆ V_i` for every `i`, then
`(closure(U(V_i)), v_i)` is a fusion frame with bounds
`A_V * (‖U†‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹` and `B_V * ‖U†‖ ^ 2 * ‖U‖ ^ 2`. -/
theorem isFusionFrameWithBounds_topologicalClosure_map_of_surjective [Nontrivial H]
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {A_V B_V : ℝ}
    (hV : IsFusionFrameWithBounds V v A_V B_V) {U : H →L[𝕜] H}
    (hsurj : Function.Surjective U)
    (hinv : ∀ i : I, Submodule.map (U.adjoint.comp U).toLinearMap (V i) ≤ V i)
    [∀ i, ((Submodule.map U.toLinearMap (V i)).topologicalClosure).HasOrthogonalProjection] :
    let hUcl : IsClosed (LinearMap.range U.toLinearMap : Set H) := by
      rw [LinearMap.range_eq_top.mpr hsurj]; exact isClosed_univ
    let Udag : H →L[𝕜] H := U.moorePenrose hUcl
    IsFusionFrameWithBounds
      (fun i ↦ (Submodule.map U.toLinearMap (V i)).topologicalClosure) v
      (A_V * (‖Udag‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹) (B_V * ‖Udag‖ ^ 2 * ‖U‖ ^ 2) := by
  have hUcl : IsClosed (LinearMap.range U.toLinearMap : Set H) := by
    rw [LinearMap.range_eq_top.mpr hsurj]; exact isClosed_univ
  let Udag : H →L[𝕜] H := U.moorePenrose hUcl
  let W : I → Submodule 𝕜 H := fun i ↦ (Submodule.map U.toLinearMap (V i)).topologicalClosure
  have hUUdag : U.comp Udag = 1 := by
    ext f
    rw [comp_apply, one_apply_eq_self]
    have hf : f ∈ LinearMap.range U.toLinearMap := by
      rw [LinearMap.range_eq_top.mpr hsurj]; exact Submodule.mem_top
    exact U.apply_moorePenrose_of_mem_range hUcl hf
  have hUdag_adj : Udag.adjoint.comp U.adjoint = 1 := by
    rw [← adjoint_comp, hUUdag, adjoint_one]
  have hprod_ge_one : 1 ≤ ‖U‖ * ‖Udag‖ := by
    obtain ⟨y, hy⟩ := exists_ne (0 : H)
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hn : 1 * ‖y‖ ≤ (‖U‖ * ‖Udag‖) * ‖y‖ := by
      calc 1 * ‖y‖ = ‖(U.comp Udag) y‖ := by rw [hUUdag, one_apply_eq_self, one_mul]
        _ ≤ ‖U‖ * ‖Udag y‖ := U.le_opNorm _
        _ ≤ ‖U‖ * (‖Udag‖ * ‖y‖) := mul_le_mul_of_nonneg_left (Udag.le_opNorm y) (norm_nonneg _)
        _ = (‖U‖ * ‖Udag‖) * ‖y‖ := by ring
    exact le_of_mul_le_mul_right hn hy_pos
  have hUnorm_pos : 0 < ‖U‖ := by
    by_contra hnp
    have h0 : ‖U‖ = 0 := le_antisymm (not_lt.mp hnp) (norm_nonneg U)
    rw [h0, zero_mul] at hprod_ge_one
    linarith
  have hUdag_pos : 0 < ‖Udag‖ := by
    by_contra hnp
    have h0 : ‖Udag‖ = 0 := le_antisymm (not_lt.mp hnp) (norm_nonneg Udag)
    rw [h0, mul_zero] at hprod_ge_one
    linarith
  have hprod_sq_ge_one : 1 ≤ ‖Udag‖ ^ 2 * ‖U‖ ^ 2 := by
    have hcomm : 1 ≤ ‖Udag‖ * ‖U‖ := by linarith
    calc (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
      _ ≤ (‖Udag‖ * ‖U‖) ^ 2 := pow_le_pow_left₀ zero_le_one hcomm 2
      _ = ‖Udag‖ ^ 2 * ‖U‖ ^ 2 := mul_pow _ _ 2
  have hApos : 0 < A_V * (‖Udag‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹ :=
    mul_pos (mul_pos hV.lower_pos (inv_pos.mpr (sq_pos_of_pos hUdag_pos)))
      (inv_pos.mpr (sq_pos_of_pos hUnorm_pos))
  have hAB : A_V * (‖Udag‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹ ≤ B_V * ‖Udag‖ ^ 2 * ‖U‖ ^ 2 := by
    have hinv_le : (‖Udag‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹ ≤ 1 := by
      rw [← mul_inv]
      exact inv_le_one_of_one_le₀ hprod_sq_ge_one
    calc A_V * (‖Udag‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹
        = A_V * ((‖Udag‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹) := by ring
      _ ≤ A_V * 1 := mul_le_mul_of_nonneg_left hinv_le hV.lower_pos.le
      _ ≤ B_V * 1 := by linarith [hV.le]
      _ ≤ B_V * (‖Udag‖ ^ 2 * ‖U‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_sq_ge_one hV.upper_pos.le
      _ = B_V * ‖Udag‖ ^ 2 * ‖U‖ ^ 2 := by ring
  have hW_proj : ∀ (i : I) (f : H),
      (W i).starProjection f = U ((V i).starProjection (Udag f)) := fun i f ↦ by
    set x := Udag f
    have hUx : U x = f := DFunLike.congr_fun hUUdag f
    have hmemW : U ((V i).starProjection x) ∈ W i :=
      Submodule.le_topologicalClosure (Submodule.map U.toLinearMap (V i))
        ⟨(V i).starProjection x, (V i).starProjection_apply_mem x, rfl⟩
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmemW ?_
    have hx_orth : x - (V i).starProjection x ∈ (V i)ᗮ :=
      (V i).sub_starProjection_mem_orthogonal x
    have hcl_ker : IsClosed {w : H | ⟪f - U ((V i).starProjection x), w⟫_𝕜 = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hmap_sub : ((Submodule.map U.toLinearMap (V i) : Submodule 𝕜 H) : Set H) ⊆
        {w : H | ⟪f - U ((V i).starProjection x), w⟫_𝕜 = 0} := by
      rintro _ ⟨u, hu, rfl⟩
      simp only [Set.mem_ofPred_eq]
      rw [← hUx, ← map_sub, ← U.adjoint_inner_right]
      have hUadjUu : U.adjoint (U u) ∈ V i := hinv i ⟨u, hu, rfl⟩
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal (V i) _).mp hx_orth _ hUadjUu)
    have hW_sub : (W i : Set H) ⊆ {w : H | ⟪f - U ((V i).starProjection x), w⟫_𝕜 = 0} :=
      closure_minimal hmap_sub hcl_ker
    intro w hw
    exact hW_sub hw
  have hV_proj_le : ∀ (i : I) (f : H),
      ‖(V i).starProjection (U.adjoint f)‖ ^ 2 ≤ ‖U‖ ^ 2 * ‖(W i).starProjection f‖ ^ 2 :=
    fun i f ↦ by
      have habs := DFunLike.congr_fun (starProjection_comp_adjoint_eq (V i) U) f
      simp only [comp_apply] at habs
      have hn : ‖(V i).starProjection (U.adjoint f)‖ ≤ ‖U‖ * ‖(W i).starProjection f‖ := by
        calc ‖(V i).starProjection (U.adjoint f)‖
            = ‖(V i).starProjection (U.adjoint ((W i).starProjection f))‖ := by rw [habs]
          _ ≤ ‖U.adjoint ((W i).starProjection f)‖ := norm_starProjection_le_self (V i) _
          _ ≤ ‖U.adjoint‖ * ‖(W i).starProjection f‖ := U.adjoint.le_opNorm _
          _ = ‖U‖ * ‖(W i).starProjection f‖ := by rw [LinearIsometryEquiv.norm_map]
      calc ‖(V i).starProjection (U.adjoint f)‖ ^ 2
          ≤ (‖U‖ * ‖(W i).starProjection f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = ‖U‖ ^ 2 * ‖(W i).starProjection f‖ ^ 2 := mul_pow _ _ 2
  refine isFusionFrameWithBounds_iff.mpr
    ⟨hV.weight_pos, InnerProductSpace.isGFrameWithBounds_iff.mpr
      ⟨hApos, hAB, fun f ↦ ?_⟩⟩
  have hW_term_le : ∀ i : I, ‖FusionFrame.fusionGFamily W v i f‖ ^ 2 ≤
      ‖U‖ ^ 2 * ‖FusionFrame.fusionGFamily V v i (Udag f)‖ ^ 2 := fun i ↦ by
    rw [norm_fusionGFamily_apply_sq_op, norm_fusionGFamily_apply_sq_op, hW_proj i f]
    have hn : ‖U ((V i).starProjection (Udag f))‖ ^ 2 ≤
        ‖U‖ ^ 2 * ‖(V i).starProjection (Udag f)‖ ^ 2 := by
      calc ‖U ((V i).starProjection (Udag f))‖ ^ 2
          ≤ (‖U‖ * ‖(V i).starProjection (Udag f)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (U.le_opNorm _) 2
        _ = ‖U‖ ^ 2 * ‖(V i).starProjection (Udag f)‖ ^ 2 := mul_pow _ _ 2
    calc v i ^ 2 * ‖U ((V i).starProjection (Udag f))‖ ^ 2
        ≤ v i ^ 2 * (‖U‖ ^ 2 * ‖(V i).starProjection (Udag f)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hn (sq_nonneg _)
      _ = ‖U‖ ^ 2 * (v i ^ 2 * ‖(V i).starProjection (Udag f)‖ ^ 2) := by ring
  have hVsumm_dag := hV.isGFrameWithBounds.summable (Udag f)
  have hWsumm : Summable (fun i : I ↦ ‖FusionFrame.fusionGFamily W v i f‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hW_term_le (hVsumm_dag.mul_left _)
  refine ⟨hWsumm, ?_, ?_⟩
  · have hVsumm_adj := hV.isGFrameWithBounds.summable (U.adjoint f)
    have hnorm_f : ‖f‖ ^ 2 ≤ ‖Udag‖ ^ 2 * ‖U.adjoint f‖ ^ 2 := by
      have hf_eq : f = Udag.adjoint (U.adjoint f) :=
        (DFunLike.congr_fun hUdag_adj f).symm
      have hn : ‖f‖ ≤ ‖Udag‖ * ‖U.adjoint f‖ := by
        calc ‖f‖ = ‖Udag.adjoint (U.adjoint f)‖ := by rw [← hf_eq]
          _ ≤ ‖Udag.adjoint‖ * ‖U.adjoint f‖ := Udag.adjoint.le_opNorm _
          _ = ‖Udag‖ * ‖U.adjoint f‖ := by rw [LinearIsometryEquiv.norm_map]
      calc ‖f‖ ^ 2 ≤ (‖Udag‖ * ‖U.adjoint f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = ‖Udag‖ ^ 2 * ‖U.adjoint f‖ ^ 2 := mul_pow _ _ 2
    have hUadj_le : (‖Udag‖ ^ 2)⁻¹ * ‖f‖ ^ 2 ≤ ‖U.adjoint f‖ ^ 2 :=
      (inv_mul_le_iff₀ (sq_pos_of_pos hUdag_pos)).mpr hnorm_f
    have hsum_le : (∑' i, ‖FusionFrame.fusionGFamily V v i (U.adjoint f)‖ ^ 2) ≤
        ‖U‖ ^ 2 * ∑' i, ‖FusionFrame.fusionGFamily W v i f‖ ^ 2 := by
      rw [← tsum_mul_left]
      refine hVsumm_adj.tsum_le_tsum (fun i ↦ ?_) (hWsumm.mul_left _)
      rw [norm_fusionGFamily_apply_sq_op, norm_fusionGFamily_apply_sq_op]
      calc v i ^ 2 * ‖(V i).starProjection (U.adjoint f)‖ ^ 2
          ≤ v i ^ 2 * (‖U‖ ^ 2 * ‖(W i).starProjection f‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hV_proj_le i f) (sq_nonneg _)
        _ = ‖U‖ ^ 2 * (v i ^ 2 * ‖(W i).starProjection f‖ ^ 2) := by ring
    have hstep : A_V * ((‖Udag‖ ^ 2)⁻¹ * ‖f‖ ^ 2) ≤
        ‖U‖ ^ 2 * ∑' i, ‖FusionFrame.fusionGFamily W v i f‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hUadj_le hV.lower_pos.le).trans
        ((hV.isGFrameWithBounds.lower_le (U.adjoint f)).trans hsum_le)
    calc (A_V * (‖Udag‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹) * ‖f‖ ^ 2
        = (‖U‖ ^ 2)⁻¹ * (A_V * ((‖Udag‖ ^ 2)⁻¹ * ‖f‖ ^ 2)) := by ring
      _ ≤ ∑' i, ‖FusionFrame.fusionGFamily W v i f‖ ^ 2 :=
          (inv_mul_le_iff₀ (sq_pos_of_pos hUnorm_pos)).mpr hstep
  · calc (∑' i, ‖FusionFrame.fusionGFamily W v i f‖ ^ 2)
        ≤ ∑' i, ‖U‖ ^ 2 * ‖FusionFrame.fusionGFamily V v i (Udag f)‖ ^ 2 :=
          hWsumm.tsum_le_tsum hW_term_le (hVsumm_dag.mul_left _)
      _ = ‖U‖ ^ 2 * ∑' i, ‖FusionFrame.fusionGFamily V v i (Udag f)‖ ^ 2 := tsum_mul_left
      _ ≤ ‖U‖ ^ 2 * (B_V * ‖Udag f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hV.isGFrameWithBounds.le_upper (Udag f)) (sq_nonneg _)
      _ ≤ ‖U‖ ^ 2 * (B_V * (‖Udag‖ * ‖f‖) ^ 2) := by
          gcongr
          · exact hV.upper_pos.le
          · exact Udag.le_opNorm f
      _ = (B_V * ‖Udag‖ ^ 2 * ‖U‖ ^ 2) * ‖f‖ ^ 2 := by ring

omit [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] in
/-- Concrete counterexample on `ℓ²(ℕ, 𝕜)` showing that the surjective image of an orthonormal
fusion basis `(E_k)_{k ∈ ℕ}` (`E_k = span{e_{2k}, e_{2k+1}}`) under a bounded surjective operator
`U` (`U e_{2k} = 2^{-(k+1)} e_0`, `U e_{2k+1} = e_{k+1}`) yields closed subspaces
`V_k = U(E_k) = span{e_0, e_{k+1}}` such that `(V_k, v_k)` is NOT a fusion frame for ANY choice of
weights `v : ℕ → ℝ`. -/
theorem example_surjective_image_orthonormalFusionBasis_not_fusionFrame :
    ∃ (E : ℕ → Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))
      (hE : ∀ k, (E k).HasOrthogonalProjection)
      (U : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2)
      (hUE : ∀ k, (Submodule.map U.toLinearMap (E k)).HasOrthogonalProjection),
      @IsOrthonormalFusionBasis 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) ℕ _ _ _ E hE ∧
      Function.Surjective U ∧
      (∀ k, (Submodule.map U.toLinearMap (E k)).topologicalClosure =
        Submodule.map U.toLinearMap (E k)) ∧
      ∀ v : ℕ → ℝ,
        ¬ @IsFusionFrame 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) ℕ _ _ _
            (fun k ↦ Submodule.map U.toLinearMap (E k)) hUE v := by
  let e : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := fun n ↦ lp.single 2 n 1
  have he_norm : ∀ n : ℕ, ‖e n‖ = 1 := fun n ↦ by simp [e, lp.norm_single]
  have he_inner : ∀ m n : ℕ, ⟪e m, e n⟫_𝕜 = if m = n then 1 else 0 := fun m n ↦ by
    dsimp only [e]
    rw [lp.inner_single_left]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn]
  let E : ℕ → Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    fun k ↦ Submodule.span 𝕜 {e (2 * k), e (2 * k + 1)}
  have hE_fd : ∀ k : ℕ, FiniteDimensional 𝕜 (E k) := fun k ↦
    FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
  have hE_cl : ∀ k : ℕ, IsClosed ((E k : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :
      Set (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
    fun k ↦ Submodule.isClosed_of_finiteDimensional (E k)
  have hE_comp : ∀ k : ℕ, CompleteSpace ↥(E k) := fun k ↦ (hE_cl k).completeSpace_coe
  have hE : ∀ k : ℕ, (E k).HasOrthogonalProjection := fun _ ↦ inferInstance
  let _ : ∀ k : ℕ, (E k).HasOrthogonalProjection := hE
  have hE_proj : ∀ (k : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2),
      (E k).starProjection x =
        x (2 * k) • e (2 * k) + x (2 * k + 1) • e (2 * k + 1) := fun k x ↦ by
    have hmem : x (2 * k) • e (2 * k) + x (2 * k + 1) • e (2 * k + 1) ∈ E k :=
      Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_
    have h0 : ⟪x - (x (2 * k) • e (2 * k) + x (2 * k + 1) • e (2 * k + 1)), e (2 * k)⟫_𝕜 = 0 := by
      have hx2k : ⟪x, e (2 * k)⟫_𝕜 = star (x (2 * k)) := by
        rw [show e (2 * k) = lp.single (E := fun _ : ℕ ↦ 𝕜) 2 (2 * k) (1 : 𝕜) from rfl,
          lp.inner_single_right, RCLike.inner_apply, one_mul, RCLike.star_def]
      rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, hx2k,
        he_inner (2 * k) (2 * k), he_inner (2 * k + 1) (2 * k)]
      have hne : 2 * k + 1 ≠ 2 * k := by omega
      simp only [hne, ↓reduceIte, mul_one, mul_zero, add_zero, RCLike.star_def, sub_self]
    have h1 : ⟪x - (x (2 * k) • e (2 * k) + x (2 * k + 1) • e (2 * k + 1)),
        e (2 * k + 1)⟫_𝕜 = 0 := by
      have hx2k1 : ⟪x, e (2 * k + 1)⟫_𝕜 = star (x (2 * k + 1)) := by
        rw [show e (2 * k + 1) = lp.single (E := fun _ : ℕ ↦ 𝕜) 2 (2 * k + 1) (1 : 𝕜) from rfl,
          lp.inner_single_right, RCLike.inner_apply, one_mul, RCLike.star_def]
      rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, hx2k1,
        he_inner (2 * k) (2 * k + 1), he_inner (2 * k + 1) (2 * k + 1)]
      have hne : 2 * k ≠ 2 * k + 1 := by omega
      simp only [hne, ↓reduceIte, mul_one, mul_zero, zero_add, RCLike.star_def, sub_self]
    intro w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hw
    rintro _ (rfl | rfl)
    · exact h0
    · exact h1
  have hE_onb : IsOrthonormalFusionBasis E := by
    refine isOrthonormalFusionBasis_iff.mpr ⟨fun j k hjk ↦ ?_, fun x ↦ ?_⟩
    · change Submodule.IsOrtho (E j) (E k)
      rw [Submodule.isOrtho_iff_inner_eq]
      intro u hu w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, zero_add])
        (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
      rintro _ (rfl | rfl) <;>
      · refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hw
        rintro _ (rfl | rfl) <;>
        · rw [he_inner, ite_eq_right_iff]
          intro hEq
          omega
    · have hs := lp.hasSum_single (E := fun _ : ℕ ↦ 𝕜) (p := 2) (by norm_num) x
      let σ : ℕ × Bool ≃ ℕ :=
        { toFun := fun p ↦ cond p.2 (2 * p.1 + 1) (2 * p.1)
          invFun := fun n ↦ (n / 2, decide (n % 2 = 1))
          left_inv := fun ⟨k, b⟩ ↦ by cases b <;> simp; omega
          right_inv := fun n ↦ by
            dsimp only
            by_cases hmod : n % 2 = 1
            · simp [hmod]; omega
            · simp [hmod]; omega }
      have hs_prod := σ.hasSum_iff.mpr hs
      have hs_fst := hs_prod.prod_fiberwise fun k ↦ hasSum_fintype _
      refine hs_fst.congr_fun fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Fintype.sum_bool, hE_proj k x]
      have hsingle_smul : ∀ n : ℕ, x n • e n = lp.single 2 n (x n) := fun n ↦ by
        ext m
        simp only [e, lp.coeFn_smul, lp.coeFn_single, Pi.smul_apply, smul_eq_mul]
        by_cases hmn : m = n
        · subst hmn; simp
        · simp [Pi.single_eq_of_ne hmn]
      rw [hsingle_smul (2 * k), hsingle_smul (2 * k + 1), add_comm]
      rfl
  have ha_summ : Summable (fun k : ℕ ↦ ‖((((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : 𝕜))‖ ^ 2) := by
    have hgeom : Summable (fun k : ℕ ↦ ((4 : ℝ)⁻¹) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine (hgeom.mul_left ((4 : ℝ)⁻¹)).congr fun k ↦ ?_
    rw [RCLike.norm_ofReal, abs_of_pos (by positivity), ← pow_mul, mul_comm (k + 1) 2, pow_mul]
    norm_num [pow_succ']
  let a_lp : lp (fun _ : ℕ ↦ 𝕜) 2 := InnerProductSpace.lpOfSummableNormSq ha_summ
  have ha_apply : ∀ k : ℕ, a_lp k = (((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : 𝕜) := fun k ↦
    InnerProductSpace.lpOfSummableNormSq_apply ha_summ k
  have heven_summ : ∀ x : lp (fun _ : ℕ ↦ 𝕜) 2, Summable (fun k : ℕ ↦ ‖x (2 * k)‖ ^ 2) :=
    fun x ↦ (InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp (lp.memℓp x)).comp_injective
      (fun _ _ h ↦ by omega)
  let evenCLM : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ InnerProductSpace.lpOfSummableNormSq (heven_summ x)
        map_add' := fun x y ↦ lp.ext <| funext fun k ↦ by
          rw [InnerProductSpace.lpOfSummableNormSq_apply, lp.coeFn_add, Pi.add_apply,
            lp.coeFn_add, Pi.add_apply, InnerProductSpace.lpOfSummableNormSq_apply,
            InnerProductSpace.lpOfSummableNormSq_apply]
        map_smul' := fun c x ↦ by
          ext k; simp [InnerProductSpace.lpOfSummableNormSq_apply, Pi.smul_apply] }
      1 fun x ↦ by
        rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x)]
        refine Real.sqrt_le_sqrt ?_
        have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
        have hn1 := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity)
          (InnerProductSpace.lpOfSummableNormSq (heven_summ x))
        have hn2 := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
        rw [h2, Real.rpow_two] at hn1 hn2
        have htsum1 : ‖InnerProductSpace.lpOfSummableNormSq (heven_summ x)‖ ^ 2 =
            ∑' k : ℕ, ‖x (2 * k)‖ ^ 2 :=
          hn1.trans (tsum_congr fun k ↦ (Real.rpow_two _).trans
            (congrArg (fun z : 𝕜 ↦ ‖z‖ ^ 2)
              (InnerProductSpace.lpOfSummableNormSq_apply (heven_summ x) k)))
        have htsum2 : (∑' i : ℕ, ‖x i‖ ^ 2) = ‖x‖ ^ 2 :=
          (tsum_congr fun i ↦ (Real.rpow_two _).symm).trans hn2.symm
        change ‖InnerProductSpace.lpOfSummableNormSq (heven_summ x)‖ ^ 2 ≤ ‖x‖ ^ 2
        rw [htsum1, ← htsum2]
        exact (heven_summ x).tsum_le_tsum_of_inj (fun k ↦ 2 * k)
          (fun _ _ h ↦ by dsimp only at h; omega)
          (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl)
          (InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp (lp.memℓp x))
  have hodd_summ : ∀ x : lp (fun _ : ℕ ↦ 𝕜) 2,
      Summable (fun n : ℕ ↦ ‖(Nat.casesOn n 0 fun k ↦ x (2 * k + 1) : 𝕜)‖ ^ 2) := fun x ↦ by
    have hs : Summable (fun k : ℕ ↦ ‖x (2 * k + 1)‖ ^ 2) :=
      (InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp (lp.memℓp x)).comp_injective
        (fun _ _ h ↦ by omega)
    rw [← summable_nat_add_iff 1]
    exact hs
  let oddShiftCLM : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ InnerProductSpace.lpOfSummableNormSq (hodd_summ x)
        map_add' := fun x y ↦ lp.ext <| funext fun n ↦ by
          rw [InnerProductSpace.lpOfSummableNormSq_apply,
            lp.coeFn_add (InnerProductSpace.lpOfSummableNormSq _)
              (InnerProductSpace.lpOfSummableNormSq _),
            Pi.add_apply, InnerProductSpace.lpOfSummableNormSq_apply,
            InnerProductSpace.lpOfSummableNormSq_apply]
          cases n
          · exact (add_zero 0).symm
          · exact congrFun (lp.coeFn_add x y) _
        map_smul' := fun c x ↦ by
          ext n; cases n <;> simp [InnerProductSpace.lpOfSummableNormSq_apply, Pi.smul_apply] }
      1 fun x ↦ by
        rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x)]
        refine Real.sqrt_le_sqrt ?_
        have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
        have hn1 := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity)
          (InnerProductSpace.lpOfSummableNormSq (hodd_summ x))
        have hn2 := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
        rw [h2, Real.rpow_two] at hn1 hn2
        have htsum1 : ‖InnerProductSpace.lpOfSummableNormSq (hodd_summ x)‖ ^ 2 =
            ∑' n : ℕ, ‖(Nat.casesOn n 0 fun k ↦ x (2 * k + 1) : 𝕜)‖ ^ 2 :=
          hn1.trans (tsum_congr fun n ↦ (Real.rpow_two _).trans
            (congrArg (fun z : 𝕜 ↦ ‖z‖ ^ 2)
              (InnerProductSpace.lpOfSummableNormSq_apply (hodd_summ x) n)))
        have htsum2 : (∑' i : ℕ, ‖x i‖ ^ 2) = ‖x‖ ^ 2 :=
          (tsum_congr fun i ↦ (Real.rpow_two _).symm).trans hn2.symm
        change ‖InnerProductSpace.lpOfSummableNormSq (hodd_summ x)‖ ^ 2 ≤ ‖x‖ ^ 2
        rw [htsum1, ← htsum2, (hodd_summ x).tsum_eq_zero_add]
        have hrec0 : ‖(Nat.casesOn (0 : ℕ) 0 fun k ↦ x (2 * k + 1) : 𝕜)‖ ^ 2 = 0 := by
          rw [show (Nat.casesOn (0 : ℕ) 0 fun k ↦ x (2 * k + 1) : 𝕜) = 0 from rfl,
            norm_zero, zero_pow two_ne_zero]
        rw [hrec0, zero_add]
        exact ((InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp (lp.memℓp x)).comp_injective
          (fun _ _ h ↦ by omega)).tsum_le_tsum_of_inj (fun k ↦ 2 * k + 1)
          (fun _ _ h ↦ by dsimp only at h; omega) (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl)
          (InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp (lp.memℓp x))
  let single0CLM : 𝕜 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    LinearMap.mkContinuous
      { toFun := fun c ↦ lp.single 2 0 c
        map_add' := fun a b ↦ by ext n; simp
        map_smul' := fun c a ↦ by
          ext n
          by_cases hn : n = 0
          · subst hn; simp
          · simp [Pi.single_eq_of_ne hn] }
      1 fun c ↦ by simp [lp.norm_single]
  let U : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    single0CLM.comp ((innerSL 𝕜 a_lp).comp evenCLM) + oddShiftCLM
  have hUe_even : ∀ k : ℕ, U (e (2 * k)) = (((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : 𝕜) • e 0 := fun k ↦ by
    have hev : evenCLM (e (2 * k)) = lp.single 2 k 1 := by
      ext m
      change (InnerProductSpace.lpOfSummableNormSq (heven_summ (e (2 * k)))) m =
        (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k (1 : 𝕜)) m
      rw [InnerProductSpace.lpOfSummableNormSq_apply]
      simp only [e, lp.coeFn_single]
      by_cases hmk : m = k
      · subst hmk; simp
      · have hne : 2 * m ≠ 2 * k := by omega
        simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hmk]
    have hodd0 : oddShiftCLM (e (2 * k)) = 0 := by
      ext n
      change (InnerProductSpace.lpOfSummableNormSq (hodd_summ (e (2 * k)))) n = 0
      rw [InnerProductSpace.lpOfSummableNormSq_apply]
      cases n with
      | zero => rfl
      | succ m =>
        have hne : 2 * m + 1 ≠ 2 * k := by omega
        simp [e, Pi.single_eq_of_ne hne]
    ext n
    simp only [U, add_apply, comp_apply, hodd0, add_zero, hev, innerSL_apply_apply]
    have hinn : ⟪a_lp, lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k (1 : 𝕜)⟫_𝕜 =
        (((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : 𝕜) := by
      rw [lp.inner_single_right, ha_apply k, RCLike.inner_apply,
        RCLike.conj_ofReal, one_mul]
    rw [hinn]
    change (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 (((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : 𝕜)) n =
      ((((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : 𝕜) • e 0) n
    simp only [e, lp.coeFn_smul, lp.coeFn_single, Pi.smul_apply, smul_eq_mul]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp [Pi.single_eq_of_ne hn0]
  have hUe_odd : ∀ k : ℕ, U (e (2 * k + 1)) = e (k + 1) := fun k ↦ by
    have hev0 : evenCLM (e (2 * k + 1)) = 0 := by
      ext m
      change (InnerProductSpace.lpOfSummableNormSq (heven_summ (e (2 * k + 1)))) m = 0
      rw [InnerProductSpace.lpOfSummableNormSq_apply]
      have hne : 2 * m ≠ 2 * k + 1 := by omega
      simp [e, Pi.single_eq_of_ne hne]
    have hodd1 : oddShiftCLM (e (2 * k + 1)) = e (k + 1) := by
      ext n
      change (InnerProductSpace.lpOfSummableNormSq (hodd_summ (e (2 * k + 1)))) n =
        (e (k + 1)) n
      rw [InnerProductSpace.lpOfSummableNormSq_apply]
      cases n with
      | zero => simp [e]
      | succ m =>
        simp only [e, lp.coeFn_single]
        by_cases hmk : m = k
        · subst hmk; simp
        · have hne1 : 2 * m + 1 ≠ 2 * k + 1 := by omega
          have hne2 : m + 1 ≠ k + 1 := by omega
          simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    simp [U, hev0, hodd1]
  have hU_surj : Function.Surjective U := fun y ↦ by
    let xodd_fun : ℕ → 𝕜 := fun n ↦ if n % 2 = 1 then y (n / 2 + 1) else 0
    have hxodd_summ : Summable (fun n : ℕ ↦ ‖xodd_fun n‖ ^ 2) := by
      have hy_summ : Summable (fun m : ℕ ↦ ‖y m‖ ^ 2) :=
        InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp (lp.memℓp y)
      let σ : ℕ × Bool ≃ ℕ :=
        { toFun := fun p ↦ cond p.2 (2 * p.1 + 1) (2 * p.1)
          invFun := fun n ↦ (n / 2, decide (n % 2 = 1))
          left_inv := fun ⟨k, b⟩ ↦ by cases b <;> simp; omega
          right_inv := fun n ↦ by
            dsimp only
            by_cases hmod : n % 2 = 1
            · simp [hmod]; omega
            · simp [hmod]; omega }
      rw [← σ.summable_iff]
      refine (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr
        ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
      have hfib : (fun k : ℕ ↦ ∑' b : Bool, ‖xodd_fun (σ (k, b))‖ ^ 2) =
          fun k : ℕ ↦ ‖y (k + 1)‖ ^ 2 := funext fun k ↦ by
        rw [tsum_fintype, Fintype.sum_bool]
        have h1 : (2 * k + 1) % 2 = 1 := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        have h3 : (2 * k) % 2 = 0 := by omega
        simp [σ, xodd_fun, h1, h2, h3]
      rw [hfib]
      exact hy_summ.comp_injective Nat.succ_injective
    let x : lp (fun _ : ℕ ↦ 𝕜) 2 :=
      ((2 : 𝕜) * y 0) • e 0 + InnerProductSpace.lpOfSummableNormSq hxodd_summ
    refine ⟨x, ?_⟩
    let x1 : lp (fun _ : ℕ ↦ 𝕜) 2 := InnerProductSpace.lpOfSummableNormSq hxodd_summ
    have hev_x1 : evenCLM x1 = 0 := by
      ext k
      change (InnerProductSpace.lpOfSummableNormSq (heven_summ x1)) k = 0
      rw [InnerProductSpace.lpOfSummableNormSq_apply,
        InnerProductSpace.lpOfSummableNormSq_apply]
      have hmod : (2 * k) % 2 = 0 := by omega
      simp [xodd_fun, hmod]
    have hodd_x1 : oddShiftCLM x1 = y - y 0 • e 0 := by
      ext n
      change (InnerProductSpace.lpOfSummableNormSq (hodd_summ x1)) n = (y - y 0 • e 0) n
      rw [InnerProductSpace.lpOfSummableNormSq_apply, lp.coeFn_sub, Pi.sub_apply,
        lp.coeFn_smul, Pi.smul_apply]
      cases n with
      | zero =>
        simp [e]
      | succ k =>
        change x1 (2 * k + 1) = y (k + 1) - y 0 • e 0 (k + 1)
        rw [InnerProductSpace.lpOfSummableNormSq_apply]
        have h1 : (2 * k + 1) % 2 = 1 := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp [xodd_fun, h1, h2, e]
    have hUx1 : U x1 = y - y 0 • e 0 := by
      simp [U, hev_x1, hodd_x1]
    have hUe0 : U (((2 : 𝕜) * y 0) • e 0) = y 0 • e 0 := by
      rw [map_smul, show e 0 = e (2 * 0) from rfl, hUe_even 0, smul_smul]
      congr 1
      simp only [zero_add, pow_one, RCLike.ofReal_inv, RCLike.ofReal_ofNat]
      field_simp [two_ne_zero]
    change U (((2 : 𝕜) * y 0) • e 0 + x1) = y
    rw [map_add, hUe0, hUx1, add_sub_cancel]
  let V : ℕ → Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := fun k ↦ Submodule.map U.toLinearMap (E k)
  have hV_eq : ∀ k : ℕ, V k = Submodule.span 𝕜 {e 0, e (k + 1)} := fun k ↦ by
    dsimp only [V, E]
    rw [Submodule.map_span, Set.image_insert_eq, Set.image_singleton]
    change Submodule.span 𝕜 {U (e (2 * k)), U (e (2 * k + 1))} =
      Submodule.span 𝕜 {e 0, e (k + 1)}
    rw [hUe_even k, hUe_odd k]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · have hc_ne : (((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : 𝕜) ≠ 0 := by
          exact_mod_cast (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (k + 1)).ne'
        have hmem := Submodule.smul_mem
          (Submodule.span 𝕜 {(((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : 𝕜) • e 0, e (k + 1)})
          (((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : 𝕜)⁻¹
          (Submodule.subset_span (Set.mem_insert _ _))
        rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hmem
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hV_cl : ∀ k : ℕ, IsClosed ((V k : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :
      Set (lp (fun _ : ℕ ↦ 𝕜) 2)) := fun k ↦ by
    rw [hV_eq k]
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 {e 0, e (k + 1)}) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
    exact Submodule.isClosed_of_finiteDimensional _
  have hV_comp : ∀ k : ℕ, CompleteSpace ↥(V k) := fun k ↦ (hV_cl k).completeSpace_coe
  have hUE : ∀ k : ℕ, (V k).HasOrthogonalProjection := fun _ ↦ inferInstance
  let _ : ∀ k : ℕ, (V k).HasOrthogonalProjection := hUE
  have hV_tc : ∀ k : ℕ, (V k).topologicalClosure = V k := fun k ↦
    SetLike.ext' (hV_cl k).closure_eq
  refine ⟨E, hE, U, hUE, hE_onb, hU_surj, hV_tc, fun v hFF ↦ ?_⟩
  obtain ⟨A, B, hFFb⟩ := isFusionFrame_iff.mp hFF
  have hA : 0 < A := hFFb.lower_pos
  have he0_summ := hFFb.isGFrameWithBounds.summable (e 0)
  have hv_summ : Summable (fun k : ℕ ↦ v k ^ 2) := by
    refine he0_summ.congr fun k ↦ ?_
    have he0_mem : e 0 ∈ V k := by
      rw [hV_eq k]; exact Submodule.subset_span (Set.mem_insert _ _)
    have hp : (V k).starProjection (e 0) = e 0 :=
      (V k).starProjection_eq_self_iff.mpr he0_mem
    rw [norm_fusionGFamily_apply_sq_op, hp, he_norm 0, one_pow, mul_one]
  have hv_ge : ∀ k : ℕ, A ≤ v k ^ 2 := fun k ↦ by
    have hlow := hFFb.isGFrameWithBounds.lower_le (e (k + 1))
    rw [he_norm (k + 1), one_pow, mul_one] at hlow
    have hsingle_sum : HasSum
        (fun l : ℕ ↦ ‖FusionFrame.fusionGFamily V v l (e (k + 1))‖ ^ 2)
        (v k ^ 2) := by
      have hs0 := hasSum_single
        (f := fun l : ℕ ↦ ‖FusionFrame.fusionGFamily V v l (e (k + 1))‖ ^ 2) k
        fun l hlk ↦ by
          rw [norm_fusionGFamily_apply_sq_op]
          have horth : e (k + 1) ∈ (V l)ᗮ := by
            rw [hV_eq l, Submodule.mem_orthogonal]
            intro w hw
            refine Submodule.span_induction ?_ (by simp)
              (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, zero_add])
              (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw
            rintro _ (rfl | rfl)
            · rw [he_inner, ite_eq_right_iff]; intro h0; omega
            · rw [he_inner, ite_eq_right_iff]; intro hlk'; omega
          have hp0 : (V l).starProjection (e (k + 1)) = 0 :=
            (V l).starProjection_apply_eq_zero_iff.mpr horth
          simp [hp0]
      have hself : ‖FusionFrame.fusionGFamily V v k (e (k + 1))‖ ^ 2 = v k ^ 2 := by
        rw [norm_fusionGFamily_apply_sq_op]
        have hmem : e (k + 1) ∈ V k := by
          rw [hV_eq k]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
        have hp : (V k).starProjection (e (k + 1)) = e (k + 1) :=
          (V k).starProjection_eq_self_iff.mpr hmem
        rw [hp, he_norm (k + 1), one_pow, mul_one]
      simpa only [hself] using hs0
    rwa [hsingle_sum.tsum_eq] at hlow
  have hle0 : A ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hv_summ.tendsto_atTop_zero
      (Eventually.of_forall hv_ge)
  linarith

end SurjectiveOperators

/-! ### Operator-Image Representations and Parseval Rescaling Counterexample -/

section OperatorImageRepresentations

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Given local orthonormal bases `bw i : HilbertBasis (J i) 𝕜 ↥(V i)` of a fusion frame `(V, v)`
and `[Nonempty (HilbertBasis (Σ i, J i) 𝕜 H)]`, there exist an orthonormal fusion basis `E` and a
bounded surjective operator `U : H →L[𝕜] H` with `U(E_i) ⊆ V_i` for every `i ∈ I`. -/
theorem exists_surjective_image_orthonormalFusionBasis_le_of_hilbertBasis
    {J : I → Type*} {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) (bw : ∀ i, HilbertBasis (J i) 𝕜 ↥(V i))
    [Nonempty (HilbertBasis (Σ i, J i) 𝕜 H)] :
    ∃ (E : I → Submodule 𝕜 H) (hE : ∀ i, (E i).HasOrthogonalProjection) (U : H →L[𝕜] H),
      @IsOrthonormalFusionBasis 𝕜 H I _ _ _ E hE ∧
      Function.Surjective U ∧
      ∀ i : I, Submodule.map U.toLinearMap (E i) ≤ V i := by
  classical
  have : ∀ i, CompleteSpace ↥(V i) := fun i ↦ completeSpace_of_hasOrthogonalProjection_rep (V i)
  obtain ⟨A_V, B_V, hVb⟩ := isFusionFrame_iff.mp hV
  have hglob : InnerProductSpace.IsHilbertFrame 𝕜
      (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (bw p.1 p.2 : H)) (1 * A_V) (1 * B_V) :=
    isHilbertFrame_weightedSigma_of_isFusionFrameWithBounds hVb zero_lt_one le_rfl
      (fun i ↦ InnerProductSpace.isParsevalFrame_iff.mp (bw i).isParsevalFrame)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  obtain ⟨U, ψ, hU_surj, hUψ⟩ := (sequences_char_frame
    (fun p : Σ i, J i ↦ (v p.1 : 𝕜) • (bw p.1 p.2 : H))).mp ⟨_, _, hglob⟩
  let E : I → Submodule 𝕜 H :=
    fun i ↦ (Submodule.span 𝕜 (Set.range (fun j : J i ↦ ψ ⟨i, j⟩))).topologicalClosure
  have hE : ∀ i, (E i).HasOrthogonalProjection := fun _ ↦ inferInstance
  have hE_onb : @IsOrthonormalFusionBasis 𝕜 H I _ _ _ E hE := by
    refine isOrthonormalFusionBasis_iff.mpr ⟨fun i k hik ↦ ?_, fun f ↦ ?_⟩
    · change Submodule.IsOrtho (E i) (E k)
      rw [Submodule.isOrtho_iff_inner_eq]
      intro u hu w hw
      have hspan_ortho : ∀ x ∈ Submodule.span 𝕜 (Set.range (fun j : J i ↦ ψ ⟨i, j⟩)),
          ∀ y ∈ Submodule.span 𝕜 (Set.range (fun l : J k ↦ ψ ⟨k, l⟩)), ⟪x, y⟫_𝕜 = 0 := by
        intro x hx y hy
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, zero_add])
          (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hx
        rintro _ ⟨j, rfl⟩
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hy
        rintro _ ⟨l, rfl⟩
        exact ψ.orthonormal.2 fun h ↦ hik (Sigma.mk.inj h).1
      have h1 : ∀ x ∈ Submodule.span 𝕜 (Set.range (fun j : J i ↦ ψ ⟨i, j⟩)), ⟪x, w⟫_𝕜 = 0 := by
        intro x hx
        have hcl : IsClosed {z : H | ⟪x, z⟫_𝕜 = 0} :=
          isClosed_eq (continuous_const.inner continuous_id) continuous_const
        exact closure_minimal (fun z hz ↦ hspan_ortho x hx z hz) hcl hw
      have hcl2 : IsClosed {z : H | ⟪z, w⟫_𝕜 = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      exact closure_minimal (fun x hx ↦ h1 x hx) hcl2 hu
    · have hrep := ψ.hasSum_repr f
      have hfib : ∀ i : I, HasSum (fun j : J i ↦ (ψ.repr f ⟨i, j⟩) • ψ ⟨i, j⟩)
          ((E i).starProjection f) := fun i ↦ by
        have hs_sub := ((E i).starProjection).hasSum hrep
        have hproj_p : ∀ p : Σ m, J m,
            (E i).starProjection ((ψ.repr f p) • ψ p) =
              if p.1 = i then (ψ.repr f p) • ψ p else 0 := fun ⟨m, j⟩ ↦ by
          set cmj : 𝕜 := ψ.repr f ⟨m, j⟩
          by_cases hmi : m = i
          · subst hmi
            have hmem : cmj • ψ ⟨m, j⟩ ∈ E m :=
              (E m).smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩))
            simp only [↓reduceIte, (E m).starProjection_eq_self_iff.mpr hmem]
          · have horth : cmj • ψ ⟨m, j⟩ ∈ (E i)ᗮ := by
              rw [Submodule.mem_orthogonal]
              intro u hu
              have hcl : IsClosed {z : H | ⟪z, cmj • ψ ⟨m, j⟩⟫_𝕜 = 0} :=
                isClosed_eq (continuous_id.inner continuous_const) continuous_const
              refine closure_minimal ?_ hcl hu
              intro z hz
              change ⟪z, cmj • ψ ⟨m, j⟩⟫_𝕜 = 0
              refine Submodule.span_induction ?_ (by simp)
                (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, zero_add])
                (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hz
              rintro _ ⟨l, rfl⟩
              rw [inner_smul_right, ψ.orthonormal.2 (fun h ↦ hmi (Sigma.mk.inj h).1.symm),
                mul_zero]
            simp only [hmi, ↓reduceIte, (E i).starProjection_apply_eq_zero_iff.mpr horth]
        simp_rw [hproj_p] at hs_sub
        have hinj : Function.Injective (fun j : J i ↦ (⟨i, j⟩ : Σ m, J m)) :=
          fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
        have hs_emb := (hinj.hasSum_iff ?_).mpr hs_sub
        · exact hs_emb.congr_fun fun j ↦ by simp
        · rintro ⟨m, j⟩ hnot
          have hmi : m ≠ i := fun h ↦ by subst h; exact hnot ⟨j, rfl⟩
          simp [hmi]
      exact hrep.sigma hfib
  refine ⟨E, hE, U, hE_onb, hU_surj, fun i ↦ ?_⟩
  have hle1 := map_topologicalClosure_span_le U (fun j : J i ↦ ψ ⟨i, j⟩)
  refine hle1.trans ?_
  have hVcl : IsClosed ((V i : Submodule 𝕜 H) : Set H) := by
    rw [← (V i).range_starProjection]
    exact (V i).isIdempotentElem_starProjection.isClosed_range
  refine Submodule.topologicalClosure_minimal _ ?_ hVcl
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  change U (ψ ⟨i, j⟩) ∈ V i
  rw [← hUψ ⟨i, j⟩]
  exact (V i).smul_mem _ (bw i j).2

private lemma exists_surjective_image_orthonormalFusionBasis_le_of_basis
    {ι : Type*} [FiniteDimensional 𝕜 H]
    {V : I → Submodule 𝕜 H} (b : Module.Basis ι 𝕜 H)
    (hb_mem : ∀ x : ι, ∃ i : I, b x ∈ V i) :
    ∃ (E : I → Submodule 𝕜 H) (hE : ∀ i, (E i).HasOrthogonalProjection) (U : H →L[𝕜] H),
      @IsOrthonormalFusionBasis 𝕜 H I _ _ _ E hE ∧
      Function.Surjective U ∧
      ∀ i : I, Submodule.map U.toLinearMap (E i) ≤ V i := by
  classical
  have hfin_ι : Finite ι := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 𝕜 H)
  have := Fintype.ofFinite ι
  let σ : Fin (Module.finrank 𝕜 H) ≃ ι :=
    (finCongr (Module.finrank_eq_card_basis b)).trans (Fintype.equivFin ι).symm
  let ψ : OrthonormalBasis ι 𝕜 H := (stdOrthonormalBasis 𝕜 H).reindex σ
  choose idx hidx using hb_mem
  let E : I → Submodule 𝕜 H :=
    fun i ↦ Submodule.span 𝕜 (Set.range fun x : {x : ι // idx x = i} ↦ ψ x.1)
  have hE_cl : ∀ i, IsClosed ((E i : Submodule 𝕜 H) : Set H) :=
    fun i ↦ Submodule.isClosed_of_finiteDimensional (E i)
  have hE_comp : ∀ i, CompleteSpace ↥(E i) := fun i ↦ (hE_cl i).completeSpace_coe
  have hE : ∀ i, (E i).HasOrthogonalProjection := fun _ ↦ inferInstance
  let eU : H ≃L[𝕜] H := (ψ.toBasis.equiv b (Equiv.refl ι)).toContinuousLinearEquiv
  let U : H →L[𝕜] H := (eU : H →L[𝕜] H)
  have hUψ : ∀ x : ι, U (ψ x) = b x := fun x ↦ by
    change (ψ.toBasis.equiv b (Equiv.refl ι)) (ψ x) = b x
    rw [← ψ.coe_toBasis, Module.Basis.equiv_apply, Equiv.refl_apply]
  have hE_onb : @IsOrthonormalFusionBasis 𝕜 H I _ _ _ E hE := by
    refine isOrthonormalFusionBasis_iff.mpr ⟨fun i k hik ↦ ?_, fun f ↦ ?_⟩
    · change Submodule.IsOrtho (E i) (E k)
      rw [Submodule.isOrtho_iff_inner_eq]
      intro u hu w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, zero_add])
        (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
      rintro _ ⟨⟨x, rfl⟩, rfl⟩
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hw
      rintro _ ⟨⟨y, rfl⟩, rfl⟩
      exact ψ.orthonormal.2 fun hxy ↦ hik (congrArg idx hxy)
    · let P : I → H → H := fun i g ↦ ∑ x : ι, if idx x = i then ψ.repr g x • ψ x else 0
      have hproj : ∀ i : I, (E i).starProjection f = P i f := fun i ↦ by
        refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun y hy ↦ ?_
        · refine Submodule.sum_mem (E i) fun x _ ↦ ?_
          by_cases hx : idx x = i
          · simp only [hx, ↓reduceIte]
            exact (E i).smul_mem _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
          · simp only [hx, ↓reduceIte]
            exact (E i).zero_mem
        · have hsub : f - P i f = ∑ x : ι, if idx x = i then 0 else ψ.repr f x • ψ x := by
            calc f - P i f
                = (∑ x : ι, ψ.repr f x • ψ x) -
                    ∑ x : ι, (if idx x = i then ψ.repr f x • ψ x else 0) := by
                  rw [ψ.sum_repr f]
              _ = ∑ x : ι, (ψ.repr f x • ψ x -
                    if idx x = i then ψ.repr f x • ψ x else 0) := by
                  rw [← Finset.sum_sub_distrib]
              _ = ∑ x : ι, if idx x = i then 0 else ψ.repr f x • ψ x := by
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  by_cases hx : idx x = i <;> simp [hx]
          rw [hsub]
          refine Submodule.span_induction ?_ (by simp)
            (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
            (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hy
          rintro _ ⟨⟨z, hz⟩, rfl⟩
          rw [sum_inner]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          by_cases hx : idx x = i
          · simp [hx]
          · simp only [hx, ↓reduceIte, inner_smul_left]
            rw [ψ.orthonormal.2 (fun hxz ↦ hx (by rw [hxz]; exact hz)), mul_zero]
      simp_rw [hproj]
      let S : Finset I := Finset.univ.image idx
      have houtside : ∀ i ∉ S, P i f = 0 := fun i hi ↦
        Finset.sum_eq_zero fun x _ ↦ by
          have hx : idx x ≠ i := fun h ↦ hi (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, h⟩)
          simp [hx]
      have hsum_S : ∑ i ∈ S, P i f = f := by
        calc ∑ i ∈ S, P i f
            = ∑ x : ι, ∑ i ∈ S, (if idx x = i then ψ.repr f x • ψ x else 0) := Finset.sum_comm
          _ = ∑ x : ι, ψ.repr f x • ψ x := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              have hmem : idx x ∈ S := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
              simp [Finset.sum_ite_eq, hmem]
          _ = f := ψ.sum_repr f
      simpa only [hsum_S] using hasSum_sum_of_ne_finset_zero houtside
  refine ⟨E, hE, U, hE_onb, eU.surjective, fun i ↦ ?_⟩
  rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
  rintro _ ⟨⟨x, rfl⟩, rfl⟩
  change U (ψ x) ∈ V (idx x)
  rw [hUψ x]
  exact hidx x

/-- On any separable Hilbert space `H` with countable index type `I`, every fusion frame
`(V, v)` satisfies `U(E_i) ⊆ V_i` for some orthonormal fusion basis `E` and bounded surjective
operator `U : H →L[𝕜] H`. -/
theorem exists_surjective_image_orthonormalFusionBasis_le
    [SeparableSpace H] [Countable I]
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] (hne : ∀ i, V i ≠ ⊥)
    {v : I → ℝ} (hV : IsFusionFrame V v) :
    ∃ (E : I → Submodule 𝕜 H) (hE : ∀ i, (E i).HasOrthogonalProjection) (U : H →L[𝕜] H),
      @IsOrthonormalFusionBasis 𝕜 H I _ _ _ E hE ∧
      Function.Surjective U ∧
      ∀ i : I, Submodule.map U.toLinearMap (E i) ≤ V i := by
  by_cases hH : FiniteDimensional 𝕜 H
  · have hsup_top : (⨆ i : I, V i) = ⊤ := by
      have hcl : (⨆ i : I, V i).topologicalClosure = ⨆ i : I, V i :=
        SetLike.ext' (Submodule.isClosed_of_finiteDimensional _).closure_eq
      rw [← hcl]
      exact hV.closure_iSup_eq_top
    have hspan_top : (⊤ : Submodule 𝕜 H) ≤ Submodule.span 𝕜 (⋃ i : I, (V i : Set H)) := by
      rw [← hsup_top]
      exact iSup_le fun i x hx ↦ Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, hx⟩)
    let b := Module.Basis.ofSpan hspan_top
    refine exists_surjective_image_orthonormalFusionBasis_le_of_basis b fun x ↦ ?_
    exact Set.mem_iUnion.mp (Module.Basis.ofSpan_subset hspan_top ⟨x, rfl⟩)
  have : ∀ i, CompleteSpace ↥(V i) := fun i ↦ completeSpace_of_hasOrthogonalProjection_rep (V i)
  choose w bw hbw using fun i ↦ exists_hilbertBasis 𝕜 ↥(V i)
  have hw_ne : ∀ i, Nonempty (w i) := fun i ↦ by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    apply hne i
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hrep := (bw i).hasSum_repr ⟨x, hx⟩
    exact congrArg Subtype.val (hrep.unique hasSum_empty)
  have hw_disc : ∀ i, DiscreteTopology (w i) := fun i ↦ by
    refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
    have hball : ({x} : Set (w i)) = Metric.ball x 1 := by
      ext y
      simp only [Set.mem_singleton_iff, Metric.mem_ball]
      refine ⟨fun h ↦ by subst h; simp, fun hdist ↦ ?_⟩
      by_contra hyx
      have hy_eq : (y : ↥(V i)) = bw i y := (congr_fun (hbw i) y).symm
      have hx_eq : (x : ↥(V i)) = bw i x := (congr_fun (hbw i) x).symm
      have hsq : dist y x ^ 2 = 2 := by
        rw [Subtype.dist_eq, dist_eq_norm, hy_eq, hx_eq,
          norm_sub_sq (𝕜 := 𝕜) (bw i y) (bw i x), (bw i).orthonormal.1 y,
          (bw i).orthonormal.1 x, (bw i).orthonormal.2 hyx]
        norm_num
      have hlt : dist y x ^ 2 < 1 := by
        calc dist y x ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hdist dist_nonneg two_ne_zero
          _ = 1 := one_pow 2
      linarith
    rw [hball]
    exact Metric.isOpen_ball
  have hw_sep : ∀ i, SeparableSpace (w i) := fun i ↦ by
    obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense H
    have hVi_sep : SeparableSpace ↥(V i) := by
      refine ⟨⟨(V i).orthogonalProjectionOnto '' s, hs_count.image _, fun u ↦ ?_⟩⟩
      have hu : (V i).orthogonalProjectionOnto (u : H) = u :=
        Subtype.ext ((V i).starProjection_eq_self_iff.mpr u.2)
      rw [← hu]
      exact image_closure_subset_closure_image ((V i).orthogonalProjectionOnto).continuous
        (Set.mem_image_of_mem _ (hs_dense (u : H)))
    infer_instance
  have hw_count : ∀ i, Countable (w i) := fun i ↦
    (@TopologicalSpace.separableSpace_iff_countable (w i) _ (hw_disc i)).mp (hw_sep i)
  have hsig_count : Countable (Σ i, w i) := inferInstance
  have hsig_inf : Infinite (Σ i, w i) := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have hfin_I : Finite I :=
      Finite.of_injective (fun i : I ↦ (⟨i, Classical.choice (hw_ne i)⟩ : Σ k, w k))
        fun _ _ h ↦ (Sigma.mk.inj h).1
    have hfin_w : ∀ i : I, Finite (w i) := fun i ↦
      Finite.of_injective (fun x : w i ↦ (⟨i, x⟩ : Σ k, w k))
        fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
    have hfd_V : ∀ i : I, FiniteDimensional 𝕜 ↥(V i) := fun i ↦ by
      have := Fintype.ofFinite (w i)
      have hspan_top : Submodule.span 𝕜 (Set.range (bw i)) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hsum : ∑ j : w i, (bw i).repr x j • bw i j = x :=
          (hasSum_fintype _).unique ((bw i).hasSum_repr x)
        rw [← hsum]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hfd_span : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range (bw i))) :=
        FiniteDimensional.span_of_finite 𝕜 (Set.finite_range (bw i))
      have : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 ↥(V i)) := hspan_top ▸ hfd_span
      exact Module.Finite.equiv Submodule.topEquiv
    have := Fintype.ofFinite I
    have hsup_eq : ⨆ i : I, V i = Finset.univ.sup V := by
      simp [Finset.sup_univ_eq_iSup]
    have hfd_sup : FiniteDimensional 𝕜 ↥(⨆ i : I, V i) := by
      rw [hsup_eq]
      refine Finset.sup_induction (p := fun S : Submodule 𝕜 H ↦ FiniteDimensional 𝕜 ↥S)
        (by infer_instance) (fun S₁ S₂ hS₁ hS₂ ↦ inferInstance) fun i _ ↦ hfd_V i
    have hcl_sup : (⨆ i : I, V i).topologicalClosure = ⨆ i : I, V i :=
      SetLike.ext' (Submodule.isClosed_of_finiteDimensional _).closure_eq
    have htop : (⨆ i : I, V i) = ⊤ := by
      rw [← hcl_sup]
      exact hV.closure_iSup_eq_top
    have : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 H) := htop ▸ hfd_sup
    exact hH (Module.Finite.equiv Submodule.topEquiv)
  have hHB : Nonempty (HilbertBasis (Σ i, w i) 𝕜 H) :=
    nonempty_hilbertBasis_of_separable_not_finiteDimensional (I := Σ i, w i) hH
  exact exists_surjective_image_orthonormalFusionBasis_le_of_hilbertBasis hV bw

/-- If `(V, v)` is a fusion Riesz basis for `H`, then `(S_V⁻¹/²(V_i))_{i ∈ I}` is an orthonormal
fusion basis for `H`. -/
theorem isOrthonormalFusionBasis_map_invSqrt
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hRB : IsFusionRieszBasis V v)
    [∀ i, (Submodule.map ((fusionFrameCLM V v).invSqrt).toLinearMap
      (V i)).HasOrthogonalProjection] :
    IsOrthonormalFusionBasis
      (fun i ↦ Submodule.map ((fusionFrameCLM V v).invSqrt).toLinearMap (V i)) := by
  have : ∀ i, CompleteSpace ↥(V i) := fun i ↦ completeSpace_of_hasOrthogonalProjection_rep (V i)
  obtain ⟨α, β, hRBb⟩ := isFusionRieszBasis_iff.mp hRB
  have hne := (isFusionRieszBasisWithBounds_iff.mp hRBb).2.2.1
  have hVb : IsFusionFrameWithBounds V v α β :=
    (isFusionRieszBasisWithBounds_iff_isFusionFrameWithBounds hRB α β).mp hRBb
  let S : H →L[𝕜] H := fusionFrameCLM V v
  have hS_strict : IsStrictlyPositive S :=
    ContinuousLinearMap.isStrictlyPositive_of_lowerFormBoundOn
      (isSelfAdjoint_fusionFrameCLM V v) hVb.lower_pos
      ((S.lowerFormBoundOn_iff ⊤ α).mpr fun x _ ↦ by
        rw [show S = fusionFrameCLM V v from rfl, fusionFrameCLM_def,
          InnerProductSpace.re_inner_gFrameCLM_self hVb.isGFrameWithBounds.isGBessel]
        exact hVb.isGFrameWithBounds.lower_le x)
  choose J_loc b_loc _ using fun i ↦ exists_hilbertBasis 𝕜 ↥(V i)
  let φ_loc : ∀ i : I, ↥(J_loc i) → ↥(V i) := fun i ↦ b_loc i
  have hSys : IsFusionFrameSystem V v φ_loc := isFusionFrameSystem_iff.mpr
    ⟨hRB.isFusionFrame, 1, 1, zero_lt_one, le_rfl,
      fun i ↦ ⟨1, 1, le_rfl, le_rfl,
        InnerProductSpace.isParsevalFrame_iff.mp (b_loc i).isParsevalFrame⟩⟩
  have hRB_loc : ∀ i, ∃ αᵢ βᵢ, InnerProductSpace.IsRieszBasis 𝕜 (φ_loc i) αᵢ βᵢ :=
    fun i ↦ ⟨1, 1, (b_loc i).isRieszBasis⟩
  have h35 : IsFusionRieszBasis V v ↔
      Pairwise (fun i k ↦ Submodule.IsOrtho
        ((V i).map ((fusionFrameEquiv hSys.isFusionFrame).symm : H →L[𝕜] H).toLinearMap) (V k)) :=
    (fusion_riesz_system_tfae hne hSys hRB_loc).out 3 5
  have h5 := h35.mp hRB
  let eS := fusionFrameEquiv hSys.isFusionFrame
  have hinv_sq : ∀ x : H, S.invSqrt (S.invSqrt x) = eS.symm x := fun x ↦ by
    apply eS.injective
    rw [eS.apply_symm_apply, fusionFrameEquiv_apply]
    exact DFunLike.congr_fun (ContinuousLinearMap.self_comp_invSqrt_comp_invSqrt hS_strict) x
  let E : I → Submodule 𝕜 H := fun i ↦ Submodule.map (S.invSqrt).toLinearMap (V i)
  have hE_ortho : Pairwise (fun i k ↦ Submodule.IsOrtho (E i) (E k)) := fun i k hik ↦ by
    dsimp only
    rw [Submodule.isOrtho_iff_inner_eq]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
    change ⟪S.invSqrt u, S.invSqrt w⟫_𝕜 = 0
    rw [← (S.invSqrt).adjoint_inner_right u (S.invSqrt w), ContinuousLinearMap.adjoint_invSqrt,
      hinv_sq w]
    have hw_map : eS.symm w ∈ (V k).map (eS.symm : H →L[𝕜] H).toLinearMap := ⟨w, hw, rfl⟩
    exact inner_eq_zero_symm.mp (Submodule.isOrtho_iff_inner_eq.mp (h5 (Ne.symm hik)) _ hw_map u hu)
  refine isOrthonormalFusionBasis_iff.mpr ⟨hE_ortho, fun g ↦ ?_⟩
  let p : I → H := fun i ↦ (v i ^ 2 : 𝕜) • S.invSqrt ((V i).starProjection (S.invSqrt g))
  have hp_mem : ∀ i : I, p i ∈ E i := fun i ↦
    (E i).smul_mem _ ⟨(V i).starProjection (S.invSqrt g), (V i).starProjection_apply_mem _, rfl⟩
  have hHasSum_p : HasSum p g := by
    let h : H := CFC.sqrt S g
    have heS_h : eS.symm h = S.invSqrt g := by
      rw [← hinv_sq h]
      dsimp only [h]
      rw [ContinuousLinearMap.invSqrt_apply_cfcSqrt hS_strict]
    have hs0 := hSys.isFusionFrame.hasSum_starProjection_symm h
    change HasSum (fun i ↦ (v i ^ 2 : 𝕜) • (V i).starProjection (eS.symm h)) h at hs0
    rw [heS_h] at hs0
    have hs1 := (S.invSqrt).hasSum hs0
    have hinv_h : S.invSqrt h = g := ContinuousLinearMap.invSqrt_apply_cfcSqrt hS_strict g
    rw [hinv_h] at hs1
    refine hs1.congr_fun fun i ↦ ?_
    dsimp only [p]
    rw [map_smul]
  have hp_eq : ∀ i : I, (E i).starProjection g = p i := fun i ↦ by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hp_mem i) fun z hz ↦ ?_
    have hs_z := (innerSL 𝕜 z).hasSum hHasSum_p
    have hs_single := hasSum_single (f := fun k : I ↦ (innerSL 𝕜 z) (p k)) i fun k hki ↦ by
      rw [innerSL_apply_apply]
      exact Submodule.isOrtho_iff_inner_eq.mp (hE_ortho (Ne.symm hki)) z hz (p k) (hp_mem k)
    have heq_inner : ⟪z, g⟫_𝕜 = ⟪z, p i⟫_𝕜 := hs_z.unique hs_single
    rw [inner_sub_left, ← inner_conj_symm g z, ← inner_conj_symm (p i) z, heq_inner, sub_self]
  exact hHasSum_p.congr_fun fun i ↦ hp_eq i

/-- Every fusion Riesz basis `(V, v)` is the image `V_i = U(E_i)` of an orthonormal fusion basis
`E` under a bounded bijective operator `U : H →L[𝕜] H` (`U = S_V^{1/2}`). -/
theorem exists_bijective_image_orthonormalFusionBasis_eq
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hRB : IsFusionRieszBasis V v) :
    ∃ (E : I → Submodule 𝕜 H) (hE : ∀ i, (E i).HasOrthogonalProjection) (U : H →L[𝕜] H),
      @IsOrthonormalFusionBasis 𝕜 H I _ _ _ E hE ∧
      Function.Bijective U ∧
      ∀ i : I, V i = Submodule.map U.toLinearMap (E i) := by
  let alg : Algebra ℝ (H →L[𝕜] H) := ContinuousLinearMap.realAlgebra
  have hst : @IsScalarTower ℝ 𝕜 (H →L[𝕜] H) _ _ alg.toSMul :=
    ContinuousLinearMap.realIsScalarTower
  obtain ⟨α, β, hRBb⟩ := isFusionRieszBasis_iff.mp hRB
  have hVb : IsFusionFrameWithBounds V v α β :=
    (isFusionRieszBasisWithBounds_iff_isFusionFrameWithBounds hRB α β).mp hRBb
  let S : H →L[𝕜] H := fusionFrameCLM V v
  have hS_strict : IsStrictlyPositive S :=
    ContinuousLinearMap.isStrictlyPositive_of_lowerFormBoundOn
      (isSelfAdjoint_fusionFrameCLM V v) hVb.lower_pos
      ((S.lowerFormBoundOn_iff ⊤ α).mpr fun x _ ↦ by
        rw [show S = fusionFrameCLM V v from rfl, fusionFrameCLM_def,
          InnerProductSpace.re_inner_gFrameCLM_self hVb.isGFrameWithBounds.isGBessel]
        exact hVb.isGFrameWithBounds.lower_le x)
  let eqv : H ≃L[𝕜] H := @ContinuousLinearMap.cfcSqrtEquiv 𝕜 H _ _ _ _ alg hst S hS_strict
  let U : H →L[𝕜] H := (eqv : H →L[𝕜] H)
  let Uinv : H →L[𝕜] H := @ContinuousLinearMap.invSqrt 𝕜 H _ _ _ _ alg hst S
  have hUinv_eq : (eqv.symm : H →L[𝕜] H) = Uinv := by
    ext x
    exact @ContinuousLinearMap.cfcSqrtEquiv_symm_apply 𝕜 H _ _ _ _ alg hst S hS_strict x
  have hUinv_bij : Function.Bijective Uinv := hUinv_eq ▸ eqv.symm.bijective
  let E : I → Submodule 𝕜 H := fun i ↦ Submodule.map Uinv.toLinearMap (V i)
  have hE : ∀ i, (E i).HasOrthogonalProjection :=
    fun i ↦ hasOrthogonalProjection_map_of_bijective (V i) hUinv_bij
  have hE_onb : @IsOrthonormalFusionBasis 𝕜 H I _ _ _ E hE :=
    @isOrthonormalFusionBasis_map_invSqrt 𝕜 H I _ _ _ _ alg hst V _ v hRB hE
  refine ⟨E, hE, U, hE_onb, eqv.bijective, fun i ↦ ?_⟩
  ext x
  simp only [E, Submodule.mem_map, coe_coe]
  constructor
  · intro hx
    refine ⟨Uinv x, ⟨x, hx, rfl⟩, ?_⟩
    change eqv (Uinv x) = x
    rw [← hUinv_eq]
    exact eqv.apply_symm_apply x
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    change eqv (Uinv w) ∈ V i
    rw [← hUinv_eq]
    exact (eqv.apply_symm_apply w).symm ▸ hw

omit [CompleteSpace H] in
/-- For any finite-dimensional Hilbert space `H`, closed subspace `W`, and orthonormal basis `b` of
`H` indexed by `ι` (`[Fintype ι]`), `∑ m, ‖W.starProjection (b m)‖ ^ 2 = Module.finrank 𝕜 W`. -/
theorem sum_norm_starProjection_orthonormalBasis_sq [FiniteDimensional 𝕜 H]
    (W : Submodule 𝕜 H) [W.HasOrthogonalProjection] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 H) :
    (∑ m : ι, ‖W.starProjection (b m)‖ ^ 2) = (Module.finrank 𝕜 W : ℝ) := by
  let c := stdOrthonormalBasis 𝕜 ↥W
  have hproj_sq : ∀ x : H,
      ‖W.starProjection x‖ ^ 2 = ∑ r : Fin (Module.finrank 𝕜 ↥W), ‖⟪(c r : H), x⟫_𝕜‖ ^ 2 :=
    fun x ↦ by
      rw [← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.norm_coe,
        ← c.sum_sq_norm_inner_right (W.orthogonalProjectionOnto x)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [W.inner_orthogonalProjectionOnto_eq_of_mem_left (c r) x]
  simp_rw [hproj_sq]
  rw [Finset.sum_comm]
  have hcol : ∀ r : Fin (Module.finrank 𝕜 ↥W),
      (∑ m : ι, ‖⟪(c r : H), b m⟫_𝕜‖ ^ 2) = 1 := fun r ↦ by
    have hsymm : (∑ m : ι, ‖⟪(c r : H), b m⟫_𝕜‖ ^ 2) = ∑ m : ι, ‖⟪b m, (c r : H)⟫_𝕜‖ ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ by rw [norm_inner_symm]
    rw [hsymm, b.sum_sq_norm_inner_right, Submodule.norm_coe, c.orthonormal.1 r, one_pow]
  simp_rw [hcol]
  simp

omit [CompleteSpace H] in
/-- Dimension-trace identity for tight fusion frames in finite-dimensional Hilbert spaces: if
`(V, v)` is an `A_V`-tight fusion frame on a finite-dimensional Hilbert space `H` over a finite
index type `I`, then `∑ i, v i ^ 2 * finrank 𝕜 (V i) = finrank 𝕜 H * A_V`. -/
theorem tight_fusionFrame_finrank_sum [FiniteDimensional 𝕜 H] [Fintype I]
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {A_V : ℝ}
    (hV : IsTightFusionFrameWithBound V v A_V) :
    (∑ i : I, v i ^ 2 * (Module.finrank 𝕜 (V i) : ℝ)) = (Module.finrank 𝕜 H : ℝ) * A_V := by
  let b := stdOrthonormalBasis 𝕜 H
  have hVb := hV.isFusionFrameWithBounds
  have htight : ∀ x : H,
      (∑ i : I, v i ^ 2 * ‖(V i).starProjection x‖ ^ 2) = A_V * ‖x‖ ^ 2 := fun x ↦ by
    have h1 := hVb.isGFrameWithBounds.lower_le x
    have h2 := hVb.isGFrameWithBounds.le_upper x
    rw [tsum_fintype] at h1 h2
    simp_rw [norm_fusionGFamily_apply_sq_op] at h1 h2
    exact le_antisymm h2 h1
  have hsum_b : (∑ m : Fin (Module.finrank 𝕜 H),
      ∑ i : I, v i ^ 2 * ‖(V i).starProjection (b m)‖ ^ 2) =
      (Module.finrank 𝕜 H : ℝ) * A_V := by
    have hbm : ∀ m : Fin (Module.finrank 𝕜 H),
        (∑ i : I, v i ^ 2 * ‖(V i).starProjection (b m)‖ ^ 2) = A_V := fun m ↦ by
      rw [htight (b m), b.orthonormal.1 m, one_pow, mul_one]
    simp_rw [hbm]
    simp
  rw [← hsum_b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, sum_norm_starProjection_orthonormalBasis_sq (V i) b]

private abbrev Euc4 (𝕜 : Type*) := EuclideanSpace 𝕜 (Fin 4)

omit [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] in
/-- Counterexample in `EuclideanSpace 𝕜 (Fin 4)` (in particular `ℂ⁴`) showing that a fusion frame
`(V_i, 1)_{i : Fin 3}` (`V_0 = span{e_0, e_1}`, `V_1 = span{e_0, e_2}`, `V_2 = span{e_3}`) has the
property that for EVERY invertible operator `U` on `EuclideanSpace 𝕜 (Fin 4)` and EVERY choice of
weights `w : Fin 3 → ℝ`, `(U(V_i), w_i)` is NEVER a Parseval fusion frame (in particular,
`(S_V⁻¹/²(V_i), w_i)` is never Parseval). -/
theorem example_fusionFrame_no_invertible_parseval_rescaling :
    let H₄ := EuclideanSpace 𝕜 (Fin 4)
    let e : Fin 4 → H₄ := EuclideanSpace.basisFun (Fin 4) 𝕜
    let V : Fin 3 → Submodule 𝕜 H₄ :=
      ![Submodule.span 𝕜 {e 0, e 1}, Submodule.span 𝕜 {e 0, e 2}, Submodule.span 𝕜 {e 3}]
    IsFusionFrameWithBounds V (fun _ ↦ 1) 1 2 ∧
      ∀ (U : H₄ →L[𝕜] H₄), Function.Bijective U → ∀ (w : Fin 3 → ℝ),
        ¬ IsParsevalFusionFrame (fun i ↦ Submodule.map U.toLinearMap (V i)) w := by
  dsimp only
  let e : Fin 4 → Euc4 𝕜 := EuclideanSpace.basisFun (Fin 4) 𝕜
  let V₀ : Submodule 𝕜 (Euc4 𝕜) := Submodule.span 𝕜 {e 0, e 1}
  let V₁ : Submodule 𝕜 (Euc4 𝕜) := Submodule.span 𝕜 {e 0, e 2}
  let V₂ : Submodule 𝕜 (Euc4 𝕜) := Submodule.span 𝕜 {e 3}
  let V : Fin 3 → Submodule 𝕜 (Euc4 𝕜) := ![V₀, V₁, V₂]
  have he_apply : ∀ (j k : Fin 4), e j k = if k = j then 1 else 0 := fun j k ↦ by
    simp [e, EuclideanSpace.basisFun_apply]
  have hnorm_sq : ∀ x : Euc4 𝕜,
      ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_four]
  have hproj₀ : ∀ x : Euc4 𝕜, ‖V₀.starProjection x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := fun x ↦ by
    let p : Euc4 𝕜 := x 0 • e 0 + x 1 • e 1
    have hp_mem : p ∈ V₀ := Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hp_coord : ∀ k : Fin 4, p k =
        if k = 0 then x 0 else if k = 1 then x 1 else 0 := fun k ↦ by
      fin_cases k <;> simp [p, he_apply]
    have hp_eq : V₀.starProjection x = p := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem ?_
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hw
      rintro _ (rfl | rfl) <;>
      · rw [PiLp.inner_apply, Fin.sum_univ_four]
        simp [hp_coord, he_apply]
    rw [hp_eq, hnorm_sq p]
    simp [hp_coord]
  have hproj₁ : ∀ x : Euc4 𝕜, ‖V₁.starProjection x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 2‖ ^ 2 := fun x ↦ by
    let p : Euc4 𝕜 := x 0 • e 0 + x 2 • e 2
    have hp_mem : p ∈ V₁ := Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hp_coord : ∀ k : Fin 4, p k =
        if k = 0 then x 0 else if k = 2 then x 2 else 0 := fun k ↦ by
      fin_cases k <;> simp [p, he_apply]
    have hp_eq : V₁.starProjection x = p := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem ?_
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hw
      rintro _ (rfl | rfl) <;>
      · rw [PiLp.inner_apply, Fin.sum_univ_four]
        simp [hp_coord, he_apply]
    rw [hp_eq, hnorm_sq p]
    simp [hp_coord]
  have hproj₂ : ∀ x : Euc4 𝕜, ‖V₂.starProjection x‖ ^ 2 = ‖x 3‖ ^ 2 := fun x ↦ by
    let p : Euc4 𝕜 := x 3 • e 3
    have hp_mem : p ∈ V₂ := Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have hp_coord : ∀ k : Fin 4, p k = if k = 3 then x 3 else 0 := fun k ↦ by
      fin_cases k <;> simp [p, he_apply]
    have hp_eq : V₂.starProjection x = p := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem ?_
      intro w hw
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      rw [inner_smul_right, PiLp.inner_apply, Fin.sum_univ_four]
      simp [hp_coord, he_apply]
    rw [hp_eq, hnorm_sq p]
    simp [hp_coord]
  have hFF : IsFusionFrameWithBounds V (fun _ ↦ 1) 1 2 := by
    refine isFusionFrameWithBounds_iff.mpr
      ⟨fun _ ↦ zero_lt_one, InnerProductSpace.isGFrameWithBounds_iff.mpr
        ⟨zero_lt_one, by norm_num, fun x ↦ ⟨(hasSum_fintype _).summable, ?_, ?_⟩⟩⟩
    · rw [tsum_fintype, Fin.sum_univ_three]
      simp only [norm_fusionGFamily_apply_sq_op, one_pow, one_mul, V, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hproj₀ x, hproj₁ x, hproj₂ x, hnorm_sq x]
      nlinarith [sq_nonneg ‖x 0‖]
    · rw [tsum_fintype, Fin.sum_univ_three]
      simp only [norm_fusionGFamily_apply_sq_op, one_pow, one_mul, V, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hproj₀ x, hproj₁ x, hproj₂ x, hnorm_sq x]
      nlinarith [sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖, sq_nonneg ‖x 3‖]
  refine ⟨hFF, fun U hbij w hPars ↦ ?_⟩
  let eqvU : Euc4 𝕜 ≃L[𝕜] Euc4 𝕜 := boundedInverseEquiv U hbij
  let W : Fin 3 → Submodule 𝕜 (Euc4 𝕜) := fun i ↦ Submodule.map U.toLinearMap (V i)
  have hdim_map : ∀ S : Submodule 𝕜 (Euc4 𝕜),
      Module.finrank 𝕜 (Submodule.map U.toLinearMap S) = Module.finrank 𝕜 S := fun S ↦ by
    have hmap_eq : Submodule.map U.toLinearMap S =
        Submodule.map eqvU.toLinearEquiv.toLinearMap S := by
      ext z
      simp only [Submodule.mem_map, coe_coe, LinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_toLinearEquiv, eqvU, boundedInverseEquiv_apply, iff_self]
    rw [hmap_eq]
    exact LinearEquiv.finrank_map_eq eqvU.toLinearEquiv S
  have hdim_V₀ : Module.finrank 𝕜 V₀ = 2 := by
    have hli : LinearIndependent 𝕜 ![e 0, e 1] := by
      rw [show ![e 0, e 1] = e ∘ ![0, 1] from funext fun i ↦ by fin_cases i <;> rfl]
      exact (EuclideanSpace.basisFun (Fin 4) 𝕜).orthonormal.linearIndependent.comp ![0, 1]
        (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    have hV₀_eq : V₀ = Submodule.span 𝕜 (Set.range ![e 0, e 1]) := by
      dsimp only [V₀]; congr 1; ext z; simp [or_comm]
    rw [hV₀_eq, finrank_span_eq_card hli, Fintype.card_fin]
  have hdim_V₁ : Module.finrank 𝕜 V₁ = 2 := by
    have hli : LinearIndependent 𝕜 ![e 0, e 2] := by
      rw [show ![e 0, e 2] = e ∘ ![0, 2] from funext fun i ↦ by fin_cases i <;> rfl]
      exact (EuclideanSpace.basisFun (Fin 4) 𝕜).orthonormal.linearIndependent.comp ![0, 2]
        (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    have hV₁_eq : V₁ = Submodule.span 𝕜 (Set.range ![e 0, e 2]) := by
      dsimp only [V₁]; congr 1; ext z; simp [or_comm]
    rw [hV₁_eq, finrank_span_eq_card hli, Fintype.card_fin]
  have hdim_V₂ : Module.finrank 𝕜 V₂ = 1 := by
    have he3_ne : e 3 ≠ 0 := (EuclideanSpace.basisFun (Fin 4) 𝕜).orthonormal.ne_zero 3
    exact finrank_span_singleton he3_ne
  have htrace := tight_fusionFrame_finrank_sum
    (isTightFusionFrameWithBound_iff.mpr (isParsevalFusionFrame_iff.mp hPars))
  rw [Fin.sum_univ_three, finrank_euclideanSpace_fin] at htrace
  change w 0 ^ 2 * (Module.finrank 𝕜 ↥(Submodule.map U.toLinearMap V₀) : ℝ) +
      w 1 ^ 2 * (Module.finrank 𝕜 ↥(Submodule.map U.toLinearMap V₁) : ℝ) +
      w 2 ^ 2 * (Module.finrank 𝕜 ↥(Submodule.map U.toLinearMap V₂) : ℝ) = (4 : ℕ) * 1 at htrace
  rw [hdim_map V₀, hdim_map V₁, hdim_map V₂, hdim_V₀, hdim_V₁, hdim_V₂] at htrace
  push_cast at htrace
  have hPb : IsFusionFrameWithBounds W w 1 1 := isParsevalFusionFrame_iff.mp hPars
  have hu0_ne : U (e 0) ≠ 0 := fun h0 ↦
    (EuclideanSpace.basisFun (Fin 4) 𝕜).orthonormal.ne_zero 0 (hbij.1 (h0.trans (map_zero U).symm))
  have hu0_pos : 0 < ‖U (e 0)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0_ne)
  have hu0_W0 : U (e 0) ∈ W 0 := ⟨e 0, Submodule.subset_span (by simp), rfl⟩
  have hu0_W1 : U (e 0) ∈ W 1 := ⟨e 0, Submodule.subset_span (by simp), rfl⟩
  have hu0_upp := hPb.isGFrameWithBounds.le_upper (U (e 0))
  rw [tsum_fintype, Fin.sum_univ_three] at hu0_upp
  simp only [norm_fusionGFamily_apply_sq_op, one_mul,
    (W 0).starProjection_eq_self_iff.mpr hu0_W0,
    (W 1).starProjection_eq_self_iff.mpr hu0_W1] at hu0_upp
  have hw01_mul : (w 0 ^ 2 + w 1 ^ 2) * ‖U (e 0)‖ ^ 2 ≤ 1 * ‖U (e 0)‖ ^ 2 := by
    nlinarith [sq_nonneg (w 2 * ‖(W 2).starProjection (U (e 0))‖)]
  have hw01_le : w 0 ^ 2 + w 1 ^ 2 ≤ 1 := le_of_mul_le_mul_right hw01_mul hu0_pos
  have hu3_ne : U (e 3) ≠ 0 := fun h0 ↦
    (EuclideanSpace.basisFun (Fin 4) 𝕜).orthonormal.ne_zero 3 (hbij.1 (h0.trans (map_zero U).symm))
  have hu3_pos : 0 < ‖U (e 3)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu3_ne)
  have hu3_W2 : U (e 3) ∈ W 2 := ⟨e 3, Submodule.subset_span (by simp), rfl⟩
  have hu3_upp := hPb.isGFrameWithBounds.le_upper (U (e 3))
  rw [tsum_fintype, Fin.sum_univ_three] at hu3_upp
  simp only [norm_fusionGFamily_apply_sq_op, one_mul,
    (W 2).starProjection_eq_self_iff.mpr hu3_W2] at hu3_upp
  have hw2_mul : w 2 ^ 2 * ‖U (e 3)‖ ^ 2 ≤ 1 * ‖U (e 3)‖ ^ 2 := by
    nlinarith [sq_nonneg (w 0 * ‖(W 0).starProjection (U (e 3))‖),
      sq_nonneg (w 1 * ‖(W 1).starProjection (U (e 3))‖)]
  have hw2_le : w 2 ^ 2 ≤ 1 := le_of_mul_le_mul_right hw2_mul hu3_pos
  linarith

end OperatorImageRepresentations

end Papers.arxiv_2303_01202
