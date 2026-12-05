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

public import Papers.arxiv_2303_01202.ClassicalFrames
public import Papers.arxiv_2303_01202.FusionOperators
public import Papers.arxiv_2303_01202.HilbertDirectSums
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Fusion Riesz Bases, Orthonormal Fusion Bases, and Minimal Subspaces

Formalization of the first half of Section 4 (`Other notions in fusion frame theory`) of
*A Survey of Fusion Frames in Hilbert Spaces* (`arXiv:2303.01202v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

- Synthesis and analysis operator characterizations of fusion Riesz bases and coincidence of
  fusion Riesz basis bounds with fusion frame bounds (`isFusionRieszBasis_tfae`,
  `IsFusionRieszBasisWithBounds.isFusionFrameWithBounds`,
  `isFusionRieszBasisWithBounds_iff_isFusionFrameWithBounds`).
- Semi-normalization of fusion Riesz basis weights and stability under semi-normalized weight
  scaling (`IsFusionRieszBasisWithBounds.isSemiNormalizedWeights`,
  `IsFusionRieszBasisWithBounds.mul_semiNormalized`, `isFusionRieszBasis_mul_weights_iff`).
- Equivalence between orthonormal fusion bases and unit-weight Parseval fusion frames
  (`isOrthonormalFusionBasis_iff_isParsevalFusionFrame_one`).
- Minimal subspace families vs. minimal local Riesz basis sequences: unconditional `(ii) ⇒ (i)`
  (`isMinimalSubspaceFamily_of_isMinimalFamily`), sharp closed-sum equivalence
  (`isMinimalSubspaceFamily_iff_isMinimalFamily_of_isClosed_sup`), unconditional finite-dimensional
  subspace corollary (`isMinimalSubspaceFamily_iff_isMinimalFamily_of_finiteDimensional`), and
  infinite-dimensional `ℓ²(ℕ, 𝕜)` counterexample to `(i) ⇒ (ii)` without closedness of `V_0 + V_1`
  (`exists_minimalSubspaceFamily_orthonormalBasis_not_isMinimalFamily`).

## Source correspondence

Corresponds to `Main.tex:947-1064` of `Main.tex`
(`arXiv:2303.01202v1`):
- Definition `\ref{DefFRB}` (`IsFusionRieszBasisWithBounds`, `IsFusionRieszBasis`,
  `IsOrthonormalFusionBasis`, `IsRieszDecomposition`, `IsMinimalSubspaceFamily` in `Defs.lean`)
- Theorem `\ref{fusionrieszbasischar}` (`Main.tex:974-996`)
- Lemma `\ref{weightsFRB}` (`Main.tex:1000-1014`)
- Theorem `\ref{chaONB}` (`Main.tex:1019-1031`)
- Proposition `\ref{minimalcha}` (`Main.tex:1035-1064`)

## Formalization Notes

- In Proposition `\ref{minimalcha}` (`Main.tex:1035-1064`), implication `(ii) ⇒ (i)` holds
  unconditionally for arbitrary closed subspaces and local Riesz bases
  (`isMinimalSubspaceFamily_of_isMinimalFamily`), whereas `(i) ⇒ (ii)` requires closedness of the
  sum `V_k + closure(span_{i ≠ k} V_i)` in infinite dimensions: on `ℓ²(ℕ, 𝕜)`, two closed
  subspaces `V_0, V_1` with `V_0 ∩ V_1 = {0}` and non-closed sum admit local orthonormal bases
  whose union is not minimal (`exists_minimalSubspaceFamily_orthonormalBasis_not_isMinimalFamily`).
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2303_01202

/-! ### Operator Characterization of Fusion Riesz Bases (`Theorem \ref{fusionrieszbasischar}`) -/

section FusionRieszChar

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma completeSpace_of_hasOrthogonalProjection_rb (U : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] : CompleteSpace ↥U := by
  have hcl : IsClosed (U : Set H) := by
    rw [← U.range_starProjection]
    exact U.isIdempotentElem_starProjection.isClosed_range
  exact hcl.completeSpace_coe

omit [CompleteSpace H] in
private lemma isClosed_subspaceDirectSumSubmodule (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] :
    IsClosed ((subspaceDirectSumSubmodule V : Submodule 𝕜 (AmbientDirectSum H I)) :
      Set (AmbientDirectSum H I)) := by
  refine (isClosed_directSumSubmodule_iff V).mpr fun i ↦ ?_
  rw [← (V i).range_starProjection]
  exact (V i).isIdempotentElem_starProjection.isClosed_range

omit [CompleteSpace H] in
private lemma mem_orthogonal_subspaceDirectSumSubmodule_iff (V : I → Submodule 𝕜 H)
    (f : AmbientDirectSum H I) :
    f ∈ (subspaceDirectSumSubmodule V)ᗮ ↔ ∀ i, (f : I → H) i ∈ (V i)ᗮ := by
  change f ∈ (directSumSubmodule V)ᗮ ↔ _
  rw [orthogonal_directSumSubmodule V, mem_directSumSubmodule_iff]

omit [CompleteSpace H] in
private lemma orthogonal_subspaceDirectSum_le_ker_synthesis
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {D : AmbientDirectSum H I →L[𝕜] H} (hD : IsFusionSynthesisOp V v D) :
    (subspaceDirectSumSubmodule V)ᗮ ≤ LinearMap.ker D.toLinearMap := by
  intro f hf
  rw [mem_orthogonal_subspaceDirectSumSubmodule_iff] at hf
  rw [LinearMap.mem_ker, coe_coe]
  have hs := isFusionSynthesisOp_iff.mp hD f
  have h0 : (fun i ↦ (v i : 𝕜) • (V i).starProjection ((f : I → H) i)) = fun _ ↦ (0 : H) :=
    funext fun i ↦ by rw [(V i).starProjection_apply_eq_zero_iff.mpr (hf i), smul_zero]
  rw [h0] at hs
  exact hs.unique hasSum_zero

omit [CompleteSpace H] in
private lemma memℓp_norm_sq_tsum_rb (c : AmbientDirectSum H I) :
    Summable (fun i ↦ ‖(c : I → H) i‖ ^ 2) ∧ ‖c‖ ^ 2 = ∑' i, ‖(c : I → H) i‖ ^ 2 := by
  have hs : Summable (fun i ↦ ‖(c : I → H) i‖ ^ 2) :=
    InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp c.2
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hnorm := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c
  rw [h2] at hnorm
  simpa only [Real.rpow_two] using And.intro hs hnorm

/-- Every `(α, β)`-fusion Riesz basis is an `(α, β)`-fusion frame with synthesis kernel equal to
`(K_V^2)ᗮ`. -/
theorem IsFusionRieszBasisWithBounds.isFusionFrameWithBounds_and_ker
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {α β : ℝ}
    (hRB : IsFusionRieszBasisWithBounds V v α β) :
    IsFusionFrameWithBounds V v α β ∧
      LinearMap.ker (fusionSynthesisCLM V v).toLinearMap = (subspaceDirectSumSubmodule V)ᗮ := by
  classical
  obtain ⟨hα, hαβ, _, hv, hcomp, hfin⟩ := isFusionRieszBasisWithBounds_iff.mp hRB
  have hβ : 0 < β := hα.trans_le hαβ
  have hfin_proj : ∀ (s : Finset I) (g : AmbientDirectSum H I),
      α * (∑ i ∈ s, ‖(V i).starProjection ((g : I → H) i)‖ ^ 2) ≤
        ‖∑ i ∈ s, (v i : 𝕜) • (V i).starProjection ((g : I → H) i)‖ ^ 2 ∧
      ‖∑ i ∈ s, (v i : 𝕜) • (V i).starProjection ((g : I → H) i)‖ ^ 2 ≤
        β * (∑ i ∈ s, ‖(V i).starProjection ((g : I → H) i)‖ ^ 2) := fun s g ↦ by
    simpa only [Submodule.coe_orthogonalProjectionOnto_apply, ← Submodule.norm_coe] using
      hfin s (fun i ↦ (V i).orthogonalProjectionOnto ((g : I → H) i))
  have hsumm_syn : ∀ g : AmbientDirectSum H I,
      Summable (fun i ↦ (v i : 𝕜) • (V i).starProjection ((g : I → H) i)) := fun g ↦ by
    have hg_sum := (memℓp_norm_sq_tsum_rb g).1
    rw [summable_iff_vanishing]
    intro U hU
    rw [Metric.mem_nhds_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU
    have hδ : 0 < ε ^ 2 / β := div_pos (sq_pos_of_pos hε) hβ
    obtain ⟨s, hs⟩ := (summable_iff_vanishing.mp hg_sum) (Metric.ball 0 (ε ^ 2 / β))
      (Metric.ball_mem_nhds 0 hδ)
    refine ⟨s, fun t hts ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have ht_real : dist (∑ i ∈ t, ‖(g : I → H) i‖ ^ 2) 0 < ε ^ 2 / β := hs t hts
    rw [dist_zero_right, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at ht_real
    have hproj_le : ∑ i ∈ t, ‖(V i).starProjection ((g : I → H) i)‖ ^ 2 ≤
        ∑ i ∈ t, ‖(g : I → H) i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) ((V i).norm_starProjection_apply_le _) 2
    have hsq_lt : ‖∑ i ∈ t, (v i : 𝕜) • (V i).starProjection ((g : I → H) i)‖ ^ 2 < ε ^ 2 := by
      calc ‖∑ i ∈ t, (v i : 𝕜) • (V i).starProjection ((g : I → H) i)‖ ^ 2
          ≤ β * ∑ i ∈ t, ‖(V i).starProjection ((g : I → H) i)‖ ^ 2 := (hfin_proj t g).2
        _ ≤ β * ∑ i ∈ t, ‖(g : I → H) i‖ ^ 2 := mul_le_mul_of_nonneg_left hproj_le hβ.le
        _ < β * (ε ^ 2 / β) := mul_lt_mul_of_pos_left ht_real hβ
        _ = ε ^ 2 := mul_div_cancel₀ _ hβ.ne'
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
  let Dlin : AmbientDirectSum H I →ₗ[𝕜] H :=
    { toFun := fun g ↦ ∑' i, (v i : 𝕜) • (V i).starProjection ((g : I → H) i)
      map_add' := fun f g ↦ by
        have hfg : (fun i ↦ (v i : 𝕜) • (V i).starProjection (((f + g : AmbientDirectSum H I) :
            I → H) i)) =
            fun i ↦ (v i : 𝕜) • (V i).starProjection ((f : I → H) i) +
              (v i : 𝕜) • (V i).starProjection ((g : I → H) i) := funext fun i ↦ by
          simp [map_add, smul_add]
        rw [hfg, (hsumm_syn f).tsum_add (hsumm_syn g)]
      map_smul' := fun c f ↦ by
        have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
        rw [RingHom.id_apply]
        have hcf : (fun i ↦ (v i : 𝕜) • (V i).starProjection (((c • f : AmbientDirectSum H I) :
            I → H) i)) =
            fun i ↦ c • ((v i : 𝕜) • (V i).starProjection ((f : I → H) i)) := funext fun i ↦ by
          rw [lp.coeFn_smul, Pi.smul_apply, map_smul, smul_comm]
        rw [hcf, (hsumm_syn f).tsum_const_smul c] }
  have hD_sq : ∀ g : AmbientDirectSum H I, ‖Dlin g‖ ^ 2 ≤ β * ‖g‖ ^ 2 := fun g ↦ by
    have hhs : Tendsto (fun s : Finset I ↦ ∑ i ∈ s,
        (v i : 𝕜) • (V i).starProjection ((g : I → H) i)) atTop (𝓝 (Dlin g)) :=
      (hsumm_syn g).hasSum
    have ht_sq : Tendsto (fun s : Finset I ↦
        ‖∑ i ∈ s, (v i : 𝕜) • (V i).starProjection ((g : I → H) i)‖ ^ 2) atTop
        (𝓝 (‖Dlin g‖ ^ 2)) := (hhs.norm).pow 2
    refine le_of_tendsto ht_sq (Eventually.of_forall fun s ↦ ?_)
    have hg_sum := memℓp_norm_sq_tsum_rb g
    have hle1 : ∑ i ∈ s, ‖(V i).starProjection ((g : I → H) i)‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      rw [hg_sum.2]
      exact (Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) ((V i).norm_starProjection_apply_le _) 2).trans
        (hg_sum.1.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
    exact (hfin_proj s g).2.trans (mul_le_mul_of_nonneg_left hle1 hβ.le)
  let D : AmbientDirectSum H I →L[𝕜] H := Dlin.mkContinuous (Real.sqrt β) fun g ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (Dlin g)),
      ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg β) (norm_nonneg g))]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt hβ.le]
    exact hD_sq g
  have hD_op : IsFusionSynthesisOp V v D := isFusionSynthesisOp_iff.mpr fun g ↦ (hsumm_syn g).hasSum
  have hKV_bounds : ∀ f ∈ subspaceDirectSumSubmodule V,
      α * ‖f‖ ^ 2 ≤ ‖D f‖ ^ 2 ∧ ‖D f‖ ^ 2 ≤ β * ‖f‖ ^ 2 := fun f hf ↦ by
    have hf_proj : ∀ i, (V i).starProjection ((f : I → H) i) = (f : I → H) i := fun i ↦
      (V i).starProjection_eq_self_iff.mpr (mem_directSumSubmodule_iff.mp hf i)
    have hf_sum := memℓp_norm_sq_tsum_rb f
    have ht_norm : Tendsto (fun s : Finset I ↦ ∑ i ∈ s, ‖(f : I → H) i‖ ^ 2) atTop
        (𝓝 (‖f‖ ^ 2)) := by
      rw [hf_sum.2]
      exact hf_sum.1.hasSum
    have ht_D : Tendsto (fun s : Finset I ↦
        ‖∑ i ∈ s, (v i : 𝕜) • (V i).starProjection ((f : I → H) i)‖ ^ 2) atTop
        (𝓝 (‖D f‖ ^ 2)) := (((hsumm_syn f).hasSum).norm).pow 2
    refine ⟨le_of_tendsto_of_tendsto (ht_norm.const_mul α) ht_D (Eventually.of_forall fun s ↦ ?_),
      hD_sq f⟩
    simpa only [hf_proj] using (hfin_proj s f).1
  have hKV_closed : IsClosed ((subspaceDirectSumSubmodule V :
      Submodule 𝕜 (AmbientDirectSum H I)) : Set (AmbientDirectSum H I)) :=
    isClosed_subspaceDirectSumSubmodule V
  have : CompleteSpace ↥(subspaceDirectSumSubmodule V) := hKV_closed.completeSpace_coe
  have hker_eq : LinearMap.ker D.toLinearMap = (subspaceDirectSumSubmodule V)ᗮ := by
    refine le_antisymm ?_ (orthogonal_subspaceDirectSum_le_ker_synthesis hD_op)
    intro g hg
    rw [LinearMap.mem_ker, coe_coe] at hg
    set KV := subspaceDirectSumSubmodule V
    have hsplit : g = (KV.starProjection g : AmbientDirectSum H I) + (g - KV.starProjection g) := by
      abel
    have hperp : g - KV.starProjection g ∈ KVᗮ := KV.sub_starProjection_mem_orthogonal g
    have hD_perp : D (g - KV.starProjection g) = 0 :=
      orthogonal_subspaceDirectSum_le_ker_synthesis hD_op hperp
    have hD_p : D (KV.starProjection g) = 0 := by
      have h1 : D g = D (KV.starProjection g) + D (g - KV.starProjection g) := by
        conv_lhs => rw [hsplit]
        exact map_add D _ _
      rw [hg, hD_perp, add_zero] at h1
      exact h1.symm
    have hlow := (hKV_bounds (KV.starProjection g) (KV.starProjection_apply_mem g)).1
    rw [hD_p, norm_zero, zero_pow two_ne_zero] at hlow
    have hp0 : (KV.starProjection g : AmbientDirectSum H I) = 0 := by
      have hsq0 : ‖(KV.starProjection g : AmbientDirectSum H I)‖ ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right hlow hα
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
    simpa only [hp0, sub_zero] using hperp
  have hker_orth : (LinearMap.ker D.toLinearMap)ᗮ = subspaceDirectSumSubmodule V := by
    rw [hker_eq]
    exact Submodule.orthogonal_orthogonal _
  have hFF : IsFusionFrameWithBounds V v α β :=
    (isFusionFrameWithBounds_iff_complete_and_synthesis_ker_orthogonal hα hαβ hv).mpr
      ⟨hcomp, D, hD_op, fun f hf ↦ hKV_bounds f (hker_orth ▸ hf)⟩
  have hD_eq : D = fusionSynthesisCLM V v :=
    hFF.isFusionFrame.isBesselFusionSeq.eq_fusionSynthesisCLM hD_op
  exact ⟨hFF, hD_eq ▸ hker_eq⟩

/-- Every `(α, β)`-fusion Riesz basis is an `(α, β)`-fusion frame. -/
theorem IsFusionRieszBasisWithBounds.isFusionFrameWithBounds
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {α β : ℝ}
    (hRB : IsFusionRieszBasisWithBounds V v α β) :
    IsFusionFrameWithBounds V v α β :=
  hRB.isFusionFrameWithBounds_and_ker.1

/-- Every fusion Riesz basis is a fusion frame. -/
theorem IsFusionRieszBasis.isFusionFrame
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hRB : IsFusionRieszBasis V v) : IsFusionFrame V v := by
  obtain ⟨α, β, h⟩ := isFusionRieszBasis_iff.mp hRB
  exact h.isFusionFrameWithBounds.isFusionFrame

/-- Under `∀ i, V i ≠ ⊥`, `(V, v)` is an `(α, β)`-fusion Riesz basis if and only if it is an
`(α, β)`-fusion frame with `ker(D_V) = (K_V^2)ᗮ`. -/
theorem isFusionRieszBasisWithBounds_iff_isFusionFrameWithBounds_and_ker
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] (hne : ∀ i, V i ≠ ⊥)
    {v : I → ℝ} {α β : ℝ} :
    IsFusionRieszBasisWithBounds V v α β ↔
      IsFusionFrameWithBounds V v α β ∧
        LinearMap.ker (fusionSynthesisCLM V v).toLinearMap = (subspaceDirectSumSubmodule V)ᗮ := by
  classical
  refine ⟨fun hRB ↦ hRB.isFusionFrameWithBounds_and_ker, fun ⟨hFF, hker⟩ ↦ ?_⟩
  have hα := hFF.lower_pos
  have hαβ := hFF.le
  have hv := hFF.weight_pos
  obtain ⟨hcomp, D, hD, hbounds⟩ :=
    (isFusionFrameWithBounds_iff_complete_and_synthesis_ker_orthogonal hα hαβ hv).mp hFF
  have hDeq : D = fusionSynthesisCLM V v :=
    hFF.isFusionFrame.isBesselFusionSeq.eq_fusionSynthesisCLM hD
  subst hDeq
  have hKV_closed : IsClosed ((subspaceDirectSumSubmodule V :
      Submodule 𝕜 (AmbientDirectSum H I)) : Set (AmbientDirectSum H I)) :=
    isClosed_subspaceDirectSumSubmodule V
  have : CompleteSpace ↥(subspaceDirectSumSubmodule V) := hKV_closed.completeSpace_coe
  have hker_orth : (LinearMap.ker (fusionSynthesisCLM V v).toLinearMap)ᗮ =
      subspaceDirectSumSubmodule V := by
    rw [hker]
    exact Submodule.orthogonal_orthogonal _
  rw [isFusionRieszBasisWithBounds_iff]
  refine ⟨hα, hαβ, hne, hv, hcomp, fun s f ↦ ?_⟩
  let g : AmbientDirectSum H I :=
    ∑ i ∈ s, coordAdjointCLM 𝕜 (fun _ : I ↦ H) i (f i : H)
  have hg_mem : g ∈ subspaceDirectSumSubmodule V := by
    refine Submodule.sum_mem _ fun i _ ↦ mem_directSumSubmodule_iff.mpr fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; rw [coordAdjointCLM_apply_self]; exact (f j).2
    · rw [coordAdjointCLM_apply_ne _ _ _ _ hji]; exact (V j).zero_mem
  have hg_norm : ‖g‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
    have hn := norm_sum_coordAdjointCLM_sq (𝕜 := 𝕜) (V := fun _ : I ↦ H) s fun i ↦ (f i : H)
    simpa only [Submodule.norm_coe] using hn
  have hDg : fusionSynthesisCLM V v g = ∑ i ∈ s, (v i : 𝕜) • (f i : H) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs_i := isFusionSynthesisOp_iff.mp hD (coordAdjointCLM 𝕜 (fun _ : I ↦ H) i (f i : H))
    have hsingle := hasSum_single
      (f := fun j : I ↦ (v j : 𝕜) • (V j).starProjection
        ((coordAdjointCLM 𝕜 (fun _ : I ↦ H) i (f i : H) : I → H) j))
      i fun j hj ↦ by
        rw [coordAdjointCLM_apply_ne _ _ _ _ hj, map_zero, smul_zero]
    rw [coordAdjointCLM_apply_self, (V i).starProjection_eq_self_iff.mpr (f i).2] at hsingle
    exact hs_i.unique hsingle
  have hb := hbounds g (hker_orth.symm ▸ hg_mem)
  rwa [hg_norm, hDg] at hb

/-- Coincidence of fusion Riesz basis bounds and fusion frame bounds: if `(V, v)` is a fusion Riesz
basis, `(α, β)` are fusion Riesz basis bounds if and only if they are fusion frame bounds. -/
theorem isFusionRieszBasisWithBounds_iff_isFusionFrameWithBounds
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hRB : IsFusionRieszBasis V v) (α β : ℝ) :
    IsFusionRieszBasisWithBounds V v α β ↔ IsFusionFrameWithBounds V v α β := by
  obtain ⟨α₀, β₀, hRB₀⟩ := isFusionRieszBasis_iff.mp hRB
  have hne := (isFusionRieszBasisWithBounds_iff.mp hRB₀).2.2.1
  have hker := hRB₀.isFusionFrameWithBounds_and_ker.2
  rw [isFusionRieszBasisWithBounds_iff_isFusionFrameWithBounds_and_ker hne]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hker⟩⟩

/-- Operator characterization of fusion Riesz bases: assuming `V_i ≠ ⊥` and `0 < v_i`, `(V, v)` is
a fusion Riesz basis if and only if `D_V` is bounded with `range(D_V) = ⊤` and
`ker(D_V) = (K_V^2)ᗮ`, if and only if `C_V` is bounded with `range(C_V) = K_V^2` and
`ker(C_V) = ⊥`. -/
theorem isFusionRieszBasis_tfae
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] (hne : ∀ i, V i ≠ ⊥)
    {v : I → ℝ} (hv : ∀ i, 0 < v i) :
    List.TFAE
      [ IsFusionRieszBasis V v,
        ∃ D : AmbientDirectSum H I →L[𝕜] H,
          IsFusionSynthesisOp V v D ∧ LinearMap.range D.toLinearMap = ⊤ ∧
            LinearMap.ker D.toLinearMap = (subspaceDirectSumSubmodule V)ᗮ,
        ∃ C : H →L[𝕜] AmbientDirectSum H I,
          IsFusionAnalysisOp V v C ∧
            LinearMap.range C.toLinearMap = subspaceDirectSumSubmodule V ∧
            LinearMap.ker C.toLinearMap = ⊥ ] := by
  have hKV_closed : IsClosed ((subspaceDirectSumSubmodule V :
      Submodule 𝕜 (AmbientDirectSum H I)) : Set (AmbientDirectSum H I)) :=
    isClosed_subspaceDirectSumSubmodule V
  have : CompleteSpace ↥(subspaceDirectSumSubmodule V) := hKV_closed.completeSpace_coe
  tfae_have 1 → 2 := fun hRB ↦ by
    obtain ⟨α, β, hRBb⟩ := isFusionRieszBasis_iff.mp hRB
    obtain ⟨hFF, hker⟩ := hRBb.isFusionFrameWithBounds_and_ker
    have h12 : IsFusionFrame V v ↔
        ∃ D : AmbientDirectSum H I →L[𝕜] H, IsFusionSynthesisOp V v D ∧ Function.Surjective D :=
      (isFusionFrame_tfae (V := V) (v := v) hv).out 1 2
    obtain ⟨D, hD, hsurj⟩ := h12.mp hFF.isFusionFrame
    have hDeq : D = fusionSynthesisCLM V v :=
      hFF.isFusionFrame.isBesselFusionSeq.eq_fusionSynthesisCLM hD
    subst hDeq
    exact ⟨fusionSynthesisCLM V v, hD, LinearMap.range_eq_top.mpr hsurj, hker⟩
  tfae_have 2 → 3 := fun ⟨D, hD, hDrng, hDker⟩ ↦ by
    have hDcl : IsClosed (LinearMap.range D.toLinearMap : Set H) := by
      rw [hDrng]; exact isClosed_univ
    have hCker : LinearMap.ker D.adjoint.toLinearMap = ⊥ := by
      rw [← D.orthogonal_range, hDrng, Submodule.top_orthogonal_eq_bot]
    have hCrng : LinearMap.range D.adjoint.toLinearMap = subspaceDirectSumSubmodule V := by
      rw [D.range_adjoint_eq_orthogonal_ker_of_isClosed_range hDcl, hDker]
      exact Submodule.orthogonal_orthogonal _
    exact ⟨D.adjoint, hD.adjoint_isFusionAnalysisOp, hCrng, hCker⟩
  tfae_have 3 → 2 := fun ⟨C, hC, hCrng, hCker⟩ ↦ by
    have hCcl : IsClosed (LinearMap.range C.toLinearMap : Set (AmbientDirectSum H I)) := by
      rw [hCrng]; exact hKV_closed
    have hDrng : LinearMap.range C.adjoint.toLinearMap = ⊤ := by
      rw [C.range_adjoint_eq_orthogonal_ker_of_isClosed_range hCcl, hCker,
        Submodule.bot_orthogonal_eq_top]
    have hDker : LinearMap.ker C.adjoint.toLinearMap = (subspaceDirectSumSubmodule V)ᗮ := by
      rw [← C.orthogonal_range, hCrng]
    exact ⟨C.adjoint, hC.adjoint_isFusionSynthesisOp, hDrng, hDker⟩
  tfae_have 2 → 1 := fun ⟨D, hD, hDrng, hDker⟩ ↦ by
    have h21 : (∃ D' : AmbientDirectSum H I →L[𝕜] H,
        IsFusionSynthesisOp V v D' ∧ Function.Surjective D') ↔ IsFusionFrame V v :=
      (isFusionFrame_tfae (V := V) (v := v) hv).out 2 1
    have hFF : IsFusionFrame V v := h21.mp ⟨D, hD, LinearMap.range_eq_top.mp hDrng⟩
    obtain ⟨α, β, hFFb⟩ := isFusionFrame_iff.mp hFF
    have hDeq : D = fusionSynthesisCLM V v := hFF.isBesselFusionSeq.eq_fusionSynthesisCLM hD
    rw [hDeq] at hDker
    exact isFusionRieszBasis_iff.mpr ⟨α, β,
      (isFusionRieszBasisWithBounds_iff_isFusionFrameWithBounds_and_ker hne).mpr ⟨hFFb, hDker⟩⟩
  tfae_finish

end FusionRieszChar

/-! ### Semi-Normalization of Fusion Riesz Basis Weights (`Lemma \ref{weightsFRB}`) -/

section WeightsFRB

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- For an `(α, β)`-fusion Riesz basis `(V, v)`, every weight satisfies `√α ≤ v_i ≤ √β`. -/
theorem IsFusionRieszBasisWithBounds.sqrt_le_weight_and_le_sqrt
    {V : I → Submodule 𝕜 H} {v : I → ℝ} {α β : ℝ}
    (hRB : IsFusionRieszBasisWithBounds V v α β) (i : I) :
    Real.sqrt α ≤ v i ∧ v i ≤ Real.sqrt β := by
  classical
  obtain ⟨hα, _, hne, hv, _, hfin⟩ := isFusionRieszBasisWithBounds_iff.mp hRB
  obtain ⟨g, hgmem, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne i)
  have hgnorm : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
  let f : ∀ j, ↥(V j) := fun j ↦ if h : j = i then ⟨g, h ▸ hgmem⟩ else 0
  have hb := hfin ({i} : Finset I) f
  simp only [Finset.sum_singleton, f, ↓reduceDIte, norm_smul,
    RCLike.norm_ofReal, mul_pow, sq_abs] at hb
  have hlow : α ≤ v i ^ 2 := le_of_mul_le_mul_right hb.1 hgnorm
  have hupp : v i ^ 2 ≤ β := le_of_mul_le_mul_right hb.2 hgnorm
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (hv i).le]
    exact Real.sqrt_le_sqrt hlow
  · rw [← Real.sqrt_sq (hv i).le]
    exact Real.sqrt_le_sqrt hupp

/-- The weights of an `(α, β)`-fusion Riesz basis are semi-normalized with constants `(√α, √β)`. -/
theorem IsFusionRieszBasisWithBounds.isSemiNormalizedWeights
    {V : I → Submodule 𝕜 H} {v : I → ℝ} {α β : ℝ}
    (hRB : IsFusionRieszBasisWithBounds V v α β) :
    IsSemiNormalizedWeights v (Real.sqrt α) (Real.sqrt β) := by
  obtain ⟨hα, hαβ, _⟩ := isFusionRieszBasisWithBounds_iff.mp hRB
  exact isSemiNormalizedWeights_iff.mpr
    ⟨Real.sqrt_pos.mpr hα, Real.sqrt_le_sqrt hαβ, fun i ↦ hRB.sqrt_le_weight_and_le_sqrt i⟩

/-- Quantitative weight-scaling stability: scaling an `(α, β)`-fusion Riesz basis by
semi-normalized weights `m ≤ w_i ≤ M` produces an `(m² α, M² β)`-fusion Riesz basis. -/
theorem IsFusionRieszBasisWithBounds.mul_semiNormalized
    {V : I → Submodule 𝕜 H} {v w : I → ℝ} {α β m M : ℝ}
    (hRB : IsFusionRieszBasisWithBounds V v α β) (hw : IsSemiNormalizedWeights w m M) :
    IsFusionRieszBasisWithBounds V (fun i ↦ v i * w i) (m ^ 2 * α) (M ^ 2 * β) := by
  obtain ⟨hα, hαβ, hne, hv, hcomp, hfin⟩ := isFusionRieszBasisWithBounds_iff.mp hRB
  obtain ⟨hm, hmM, hwb⟩ := isSemiNormalizedWeights_iff.mp hw
  have hM : 0 < M := hm.trans_le hmM
  rw [isFusionRieszBasisWithBounds_iff]
  refine ⟨mul_pos (sq_pos_of_pos hm) hα,
    mul_le_mul (pow_le_pow_left₀ hm.le hmM 2) hαβ hα.le (sq_nonneg M), hne,
    fun i ↦ mul_pos (hv i) (hm.trans_le (hwb i).1), hcomp, fun s f ↦ ?_⟩
  let fw : ∀ i, ↥(V i) := fun i ↦ (w i : 𝕜) • f i
  have hfw := hfin s fw
  have hvec : (∑ i ∈ s, ((v i * w i : ℝ) : 𝕜) • (f i : H)) =
      ∑ i ∈ s, (v i : 𝕜) • (fw i : H) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp [fw, smul_smul, RCLike.ofReal_mul]
  rw [hvec]
  have hlow_sum : m ^ 2 * (∑ i ∈ s, ‖f i‖ ^ 2) ≤ ∑ i ∈ s, ‖fw i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le (hwb i).1 2) (sq_nonneg _)
  have hupp_sum : (∑ i ∈ s, ‖fw i‖ ^ 2) ≤ M ^ 2 * (∑ i ∈ s, ‖f i‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hm.le.trans (hwb i).1) (hwb i).2 2) (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · calc (m ^ 2 * α) * (∑ i ∈ s, ‖f i‖ ^ 2)
        = α * (m ^ 2 * ∑ i ∈ s, ‖f i‖ ^ 2) := by ring
      _ ≤ α * (∑ i ∈ s, ‖fw i‖ ^ 2) := mul_le_mul_of_nonneg_left hlow_sum hα.le
      _ ≤ ‖∑ i ∈ s, (v i : 𝕜) • (fw i : H)‖ ^ 2 := hfw.1
  · calc ‖∑ i ∈ s, (v i : 𝕜) • (fw i : H)‖ ^ 2
        ≤ β * (∑ i ∈ s, ‖fw i‖ ^ 2) := hfw.2
      _ ≤ β * (M ^ 2 * ∑ i ∈ s, ‖f i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hupp_sum (hα.trans_le hαβ).le
      _ = (M ^ 2 * β) * (∑ i ∈ s, ‖f i‖ ^ 2) := by ring

/-- For semi-normalized weights `(w_i)`, `(V, v)` is a fusion Riesz basis if and only if
`(V, v * w)` is a fusion Riesz basis. -/
theorem isFusionRieszBasis_mul_weights_iff
    {V : I → Submodule 𝕜 H} {v w : I → ℝ} {m M : ℝ}
    (hw : IsSemiNormalizedWeights w m M) :
    IsFusionRieszBasis V v ↔ IsFusionRieszBasis V (fun i ↦ v i * w i) := by
  obtain ⟨hm, hmM, hwb⟩ := isSemiNormalizedWeights_iff.mp hw
  have hinv : IsSemiNormalizedWeights (fun i ↦ (w i)⁻¹) M⁻¹ m⁻¹ :=
    isSemiNormalizedWeights_iff.mpr ⟨inv_pos.mpr (hm.trans_le hmM), inv_anti₀ hm hmM, fun i ↦
      ⟨inv_anti₀ (hm.trans_le (hwb i).1) (hwb i).2, inv_anti₀ hm (hwb i).1⟩⟩
  rw [isFusionRieszBasis_iff, isFusionRieszBasis_iff]
  refine ⟨fun ⟨α, β, h⟩ ↦ ⟨_, _, h.mul_semiNormalized hw⟩, fun ⟨α, β, h⟩ ↦ ?_⟩
  have hres := h.mul_semiNormalized hinv
  have hfun : (fun i ↦ v i * w i * (w i)⁻¹) = v := funext fun i ↦ by
    have hwi : w i ≠ 0 := (hm.trans_le (hwb i).1).ne'
    field_simp [hwi]
  rw [hfun] at hres
  exact ⟨_, _, hres⟩

end WeightsFRB

/-! ### Orthonormal Fusion Bases -/

section OrthonormalFusionBasis

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- `(V_i)_{i ∈ I}` is an orthonormal fusion basis if and only if `(V_i, 1)_{i ∈ I}` is a Parseval
fusion frame. -/
theorem isOrthonormalFusionBasis_iff_isParsevalFusionFrame_one
    (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection] :
    IsOrthonormalFusionBasis V ↔ IsParsevalFusionFrame V (fun _ ↦ 1) := by
  classical
  refine ⟨fun hONB ↦ ?_, fun hP ↦ ?_⟩
  · obtain ⟨_, hsum⟩ := isOrthonormalFusionBasis_iff.mp hONB
    rw [isParsevalFusionFrame_iff, isFusionFrameWithBounds_iff,
      InnerProductSpace.isGFrameWithBounds_iff]
    refine ⟨fun _ ↦ zero_lt_one, zero_lt_one, le_rfl, fun f ↦ ?_⟩
    have hs := (RCLike.reCLM (K := 𝕜)).hasSum ((innerSL 𝕜 f).hasSum (hsum f))
    rw [RCLike.reCLM_apply, innerSL_apply_apply, inner_self_eq_norm_sq] at hs
    have hterm : (fun i ↦ RCLike.re ((innerSL 𝕜 f) ((V i).starProjection f))) =
        fun i ↦ ‖FusionFrame.fusionGFamily V (fun _ ↦ 1) i f‖ ^ 2 := funext fun i ↦ by
      rw [innerSL_apply_apply, inner_re_symm,
        (V i).re_inner_starProjection_eq_normSq f, ← Submodule.norm_coe,
        Submodule.coe_orthogonalProjectionOnto_apply, FusionFrame.fusionGFamily_apply,
        RCLike.ofReal_one, one_smul]
    rw [hterm] at hs
    exact ⟨hs.summable, by rw [hs.tsum_eq, one_mul], by rw [hs.tsum_eq, one_mul]⟩
  · refine isOrthonormalFusionBasis_iff.mpr ⟨fun i j hij ↦ ?_, fun f ↦ ?_⟩
    · change Submodule.IsOrtho (V i) (V j)
      rw [Submodule.isOrtho_iff_inner_eq]
      intro u hu w hw
      have hPb := isParsevalFusionFrame_iff.mp hP
      have hts : (∑' k : I, ‖(V k).starProjection u‖ ^ 2) = ‖u‖ ^ 2 := by
        have h1 := hPb.isGFrameWithBounds.lower_le u
        have h2 := hPb.isGFrameWithBounds.le_upper u
        have hf : (fun k : I ↦ ‖FusionFrame.fusionGFamily V (fun _ ↦ 1) k u‖ ^ 2) =
            fun k : I ↦ ‖(V k).starProjection u‖ ^ 2 := funext fun k ↦ by
          rw [FusionFrame.fusionGFamily_apply, RCLike.ofReal_one, one_smul]
        rw [hf, one_mul] at h1 h2
        exact le_antisymm h2 h1
      have hsumm : Summable (fun k : I ↦ ‖(V k).starProjection u‖ ^ 2) := by
        simpa only [FusionFrame.fusionGFamily_apply, RCLike.ofReal_one, one_smul] using
          hPb.isGFrameWithBounds.summable u
      have hpair := hsumm.sum_le_tsum ({i, j} : Finset I) fun _ _ ↦ sq_nonneg _
      rw [Finset.sum_pair hij, hts, (V i).starProjection_eq_self_iff.mpr hu] at hpair
      have hj0 : ‖(V j).starProjection u‖ ^ 2 ≤ 0 := by linarith
      have hproj0 : (V j).starProjection u = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hj0 (sq_nonneg _)))
      have hu_orth : u ∈ (V j)ᗮ := (V j).starProjection_apply_eq_zero_iff.mp hproj0
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal (V j) u).mp hu_orth w hw)
    · simpa only [one_pow, RCLike.ofReal_one, one_smul] using hP.hasSum_reconstruction f

end OrthonormalFusionBasis

/-! ### Minimal Subspace Families (`Proposition \ref{minimalcha}`) -/

section MinimalSubspaces

variable {𝕜 H I : Type*} {J : I → Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

omit [CompleteSpace H] in
private lemma closure_iSup_eq_closure_span_local_frames
    (V : I → Submodule 𝕜 H)
    (φ : ∀ i, J i → ↥(V i))
    (hdense : ∀ i, Dense (Submodule.span 𝕜 (Set.range (φ i)) : Set ↥(V i)))
    (P : I → Prop) :
    (⨆ i : {i : I // P i}, V i.1).topologicalClosure =
      (Submodule.span 𝕜 (Set.range fun q : Σ i : {i : I // P i}, J i.1 ↦
        (φ q.1.1 q.2 : H))).topologicalClosure := by
  set S := (Submodule.span 𝕜
    (Set.range fun q : Σ i : {i : I // P i}, J i.1 ↦ (φ q.1.1 q.2 : H))).topologicalClosure
  have hS_closed : IsClosed (S : Set H) := Submodule.isClosed_topologicalClosure _
  refine le_antisymm ?_ ?_
  · have hle1 : (⨆ i : {i : I // P i}, V i.1) ≤ S := by
      refine iSup_le fun ⟨i, hi⟩ u hu ↦ ?_
      have hcl_sub : closure (Submodule.span 𝕜 (Set.range (φ i)) : Set ↥(V i)) = Set.univ :=
        (hdense i).closure_eq
      have hu_mem : (⟨u, hu⟩ : ↥(V i)) ∈
          closure (Submodule.span 𝕜 (Set.range (φ i)) : Set ↥(V i)) := by
        rw [hcl_sub]; trivial
      have himg : u ∈ closure ((V i).subtypeL ''
          (Submodule.span 𝕜 (Set.range (φ i)) : Set ↥(V i))) :=
        image_closure_subset_closure_image (V i).subtypeL.continuous ⟨⟨u, hu⟩, hu_mem, rfl⟩
      refine closure_mono ?_ himg
      rintro _ ⟨w, hw, rfl⟩
      refine Submodule.span_induction ?_ (Submodule.zero_mem _)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hw
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨⟨⟨i, hi⟩, j⟩, rfl⟩
    exact Submodule.topologicalClosure_minimal _ hle1 hS_closed
  · have hle2 : Submodule.span 𝕜
        (Set.range fun q : Σ i : {i : I // P i}, J i.1 ↦ (φ q.1.1 q.2 : H)) ≤
        (⨆ i : {i : I // P i}, V i.1).topologicalClosure := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨⟨i, hi⟩, j⟩, rfl⟩
      exact Submodule.le_topologicalClosure _ (le_iSup (fun x : {i : I // P i} ↦ V x.1) ⟨i, hi⟩
        (φ i j).2)
    exact Submodule.topologicalClosure_minimal _ hle2 (Submodule.isClosed_topologicalClosure _)

/-- If `(φ_{ij})` is a Riesz basis for `V_i` for every `i` and `(φ_{ij})_{i, j}` is minimal in
`H`, then `(V_i)_{i ∈ I}` is minimal. -/
theorem isMinimalSubspaceFamily_of_isMinimalFamily
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {φ : ∀ i, J i → ↥(V i)}
    (hφ : ∀ i, ∃ αᵢ βᵢ, InnerProductSpace.IsRieszBasis 𝕜 (φ i) αᵢ βᵢ)
    (hmin : InnerProductSpace.IsMinimalFamily 𝕜 (fun q : Σ i, J i ↦ (φ q.1 q.2 : H))) :
    IsMinimalSubspaceFamily V := by
  classical
  choose αᵢ βᵢ hRB using hφ
  rw [isMinimalSubspaceFamily_iff]
  intro k
  rw [eq_bot_iff]
  rintro g ⟨hgV, hgW⟩
  by_contra hg0
  rw [Submodule.mem_bot] at hg0
  have : CompleteSpace ↥(V k) := completeSpace_of_hasOrthogonalProjection_rb (V k)
  have hf_k := (hRB k).isHilbertFrame
  have hrep := hf_k.hasSum_dualFamily_inner ⟨g, hgV⟩
  have hrepH := ((V k).subtypeL).hasSum hrep
  simp only [Submodule.subtypeL_apply, Submodule.coe_smul] at hrepH
  have hex_m : ∃ m : J k, ⟪hf_k.dualFamily m, (⟨g, hgV⟩ : ↥(V k))⟫_𝕜 ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : HasSum (fun j : J k ↦
        ⟪hf_k.dualFamily j, (⟨g, hgV⟩ : ↥(V k))⟫_𝕜 • (φ k j : H)) 0 := by
      simp only [hall, zero_smul]
      exact hasSum_zero
    exact hg0 (hrepH.unique h0)
  obtain ⟨m, hm⟩ := hex_m
  let c : J k → 𝕜 := fun j ↦ ⟪hf_k.dualFamily j, (⟨g, hgV⟩ : ↥(V k))⟫_𝕜
  have hsub := ({m} : Finset (J k)).hasSum_iff_compl.mp hrepH
  rw [Finset.sum_singleton] at hsub
  set Target := (Submodule.span 𝕜
    ((fun q : Σ i, J i ↦ (φ q.1 q.2 : H)) '' {q | q ≠ ⟨k, m⟩})).topologicalClosure
  have hW_le : (⨆ i : {i : I // i ≠ k}, V i.1).topologicalClosure ≤ Target := by
    rw [closure_iSup_eq_closure_span_local_frames V φ
      (fun i ↦ (InnerProductSpace.isRieszBasis_iff.mp (hRB i)).2) (fun i ↦ i ≠ k)]
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro _ ⟨⟨⟨i, hik⟩, j⟩, rfl⟩
    exact ⟨⟨i, j⟩, fun h ↦ hik (congrArg Sigma.fst h), rfl⟩
  have hg_mem : g ∈ Target := hW_le hgW
  have htail_mem : g - c m • (φ k m : H) ∈ Target := by
    have hT_closed : IsClosed (Target : Set H) := Submodule.isClosed_topologicalClosure _
    refine hT_closed.mem_of_tendsto hsub
      (Eventually.of_forall fun s ↦ Target.sum_mem fun j _ ↦ ?_)
    refine Target.smul_mem (c j.1) (Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨⟨k, j.1⟩, ?_, rfl⟩))
    intro h
    have hjm : j.1 = m := eq_of_heq (Sigma.mk.inj h).2
    exact j.2 (Finset.mem_singleton.mpr hjm)
  have hcm_mem : c m • (φ k m : H) ∈ Target := by
    have h1 : c m • (φ k m : H) = g - (g - c m • (φ k m : H)) := by abel
    rw [h1]
    exact Target.sub_mem hg_mem htail_mem
  have hφ_mem : (φ k m : H) ∈ Target := by
    have h1 := Target.smul_mem (c m)⁻¹ hcm_mem
    rwa [smul_smul, inv_mul_cancel₀ hm, one_smul] at h1
  exact InnerProductSpace.isMinimalFamily_iff.mp hmin ⟨k, m⟩ hφ_mem

omit [CompleteSpace H] in
/-- Rescaling every vector of a family by a nonzero scalar preserves `IsMinimalFamily`. -/
theorem isMinimalFamily_smul_iff {ι : Type*} (φ : ι → H) {c : ι → 𝕜} (hc : ∀ i, c i ≠ 0) :
    InnerProductSpace.IsMinimalFamily 𝕜 (fun i ↦ c i • φ i) ↔
      InnerProductSpace.IsMinimalFamily 𝕜 φ := by
  have hspan : ∀ k : ι, Submodule.span 𝕜 ((fun i ↦ c i • φ i) '' {j | j ≠ k}) =
      Submodule.span 𝕜 (φ '' {j | j ≠ k}) := fun k ↦ by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, hj, rfl⟩
      exact Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rintro _ ⟨j, hj, rfl⟩
      have h1 : φ j = (c j)⁻¹ • (c j • φ j) := by rw [smul_smul, inv_mul_cancel₀ (hc j), one_smul]
      rw [h1]
      exact Submodule.smul_mem _ (c j)⁻¹ (Submodule.subset_span ⟨j, hj, rfl⟩)
  simp only [InnerProductSpace.isMinimalFamily_iff, hspan]
  refine forall_congr' fun k ↦ not_congr ⟨fun h ↦ ?_, fun h ↦ Submodule.smul_mem _ (c k) h⟩
  simpa only [smul_smul, inv_mul_cancel₀ (hc k), one_smul] using Submodule.smul_mem _ (c k)⁻¹ h

/-- When the algebraic sum `V_k ⊔ (⨆_{i ≠ k} V_i).topologicalClosure` is closed in `H` for every
`k ∈ I`, `(V_i)_{i ∈ I}` is minimal if and only if `(φ_{ij})_{i, j}` is minimal in `H`. -/
theorem isMinimalSubspaceFamily_iff_isMinimalFamily_of_isClosed_sup
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {φ : ∀ i, J i → ↥(V i)}
    (hφ : ∀ i, ∃ αᵢ βᵢ, InnerProductSpace.IsRieszBasis 𝕜 (φ i) αᵢ βᵢ)
    (hcl : ∀ k : I, IsClosed
      (((V k ⊔ (⨆ i : {i : I // i ≠ k}, V i.1).topologicalClosure : Submodule 𝕜 H) : Set H))) :
    IsMinimalSubspaceFamily V ↔
      InnerProductSpace.IsMinimalFamily 𝕜 (fun q : Σ i, J i ↦ (φ q.1 q.2 : H)) := by
  classical
  refine ⟨fun hminV ↦ InnerProductSpace.isMinimalFamily_iff.mpr fun ⟨k, l⟩ hmem ↦ ?_,
    isMinimalSubspaceFamily_of_isMinimalFamily hφ⟩
  choose αᵢ βᵢ hRB using hφ
  set Wk : Submodule 𝕜 H := (⨆ i : {i : I // i ≠ k}, V i.1).topologicalClosure
  set Sk : Submodule 𝕜 H := V k ⊔ Wk
  have : CompleteSpace ↥(V k) := completeSpace_of_hasOrthogonalProjection_rb (V k)
  have : CompleteSpace ↥Wk := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : CompleteSpace ↥Sk := (hcl k).completeSpace_coe
  let Φ : (↥(V k) × ↥Wk) →L[𝕜] ↥Sk :=
    (((V k).subtypeL.comp (ContinuousLinearMap.fst 𝕜 ↥(V k) ↥Wk)) +
      (Wk.subtypeL.comp (ContinuousLinearMap.snd 𝕜 ↥(V k) ↥Wk))).codRestrict Sk fun p ↦
        Submodule.add_mem_sup p.1.2 p.2.2
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ heq
    have hval : (u₁ : H) + (w₁ : H) = (u₂ : H) + (w₂ : H) := congrArg Subtype.val heq
    have hsub : (u₁ : H) - (u₂ : H) = (w₂ : H) - (w₁ : H) := by
      calc (u₁ : H) - (u₂ : H) = ((u₁ : H) + (w₁ : H)) - (u₂ : H) - (w₁ : H) := by abel
        _ = ((u₂ : H) + (w₂ : H)) - (u₂ : H) - (w₁ : H) := by rw [hval]
        _ = (w₂ : H) - (w₁ : H) := by abel
    have hmem_inf : (u₁ : H) - (u₂ : H) ∈ V k ⊓ Wk :=
      ⟨(V k).sub_mem u₁.2 u₂.2, hsub ▸ Wk.sub_mem w₂.2 w₁.2⟩
    rw [isMinimalSubspaceFamily_iff.mp hminV k, Submodule.mem_bot] at hmem_inf
    have hu : u₁ = u₂ := Subtype.ext (sub_eq_zero.mp hmem_inf)
    have hw : w₁ = w₂ := (Subtype.ext (sub_eq_zero.mp (hsub.symm.trans hmem_inf))).symm
    exact Prod.ext hu hw
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨z, hz⟩
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨(⟨u, hu⟩, ⟨w, hw⟩), rfl⟩
  let eΦ := ContinuousLinearEquiv.ofBijective Φ
    (LinearMap.ker_eq_bot.mpr hΦ_inj) (LinearMap.range_eq_top.mpr hΦ_surj)
  let P₁ : ↥Sk →L[𝕜] ↥(V k) := (ContinuousLinearMap.fst 𝕜 ↥(V k) ↥Wk).comp
    (eΦ.symm : ↥Sk →L[𝕜] ↥(V k) × ↥Wk)
  have hP₁_Vk : ∀ u : ↥(V k), P₁ ⟨(u : H), Submodule.mem_sup_left u.2⟩ = u := fun u ↦ by
    have he : eΦ (u, 0) = ⟨(u : H), Submodule.mem_sup_left u.2⟩ := by ext; simp [eΦ, Φ]
    change (eΦ.symm ⟨(u : H), Submodule.mem_sup_left u.2⟩).1 = u
    rw [← he, eΦ.symm_apply_apply]
  have hP₁_Wk : ∀ w : ↥Wk, P₁ ⟨(w : H), Submodule.mem_sup_right w.2⟩ = 0 := fun w ↦ by
    have he : eΦ (0, w) = ⟨(w : H), Submodule.mem_sup_right w.2⟩ := by ext; simp [eΦ, Φ]
    change (eΦ.symm ⟨(w : H), Submodule.mem_sup_right w.2⟩).1 = 0
    rw [← he, eΦ.symm_apply_apply]
  set LocSpan := (Submodule.span 𝕜 (φ k '' {j : J k | j ≠ l})).topologicalClosure
  let TargetH : Submodule 𝕜 H :=
    (Submodule.map Sk.subtypeL.toLinearMap (LocSpan.comap P₁.toLinearMap))
  have hTargetH_closed : IsClosed (TargetH : Set H) := by
    have hLoc_closed : IsClosed (LocSpan : Set ↥(V k)) := Submodule.isClosed_topologicalClosure _
    have hpre : IsClosed ((LocSpan.comap P₁.toLinearMap : Submodule 𝕜 ↥Sk) : Set ↥Sk) :=
      hLoc_closed.preimage P₁.continuous
    have himg : (TargetH : Set H) =
        Subtype.val '' ((LocSpan.comap P₁.toLinearMap : Submodule 𝕜 ↥Sk) : Set ↥Sk) := rfl
    rw [himg]
    exact IsClosed.isClosedEmbedding_subtypeVal (hcl k) |>.isClosedMap _ hpre
  have hgen : ((fun q : Σ i, J i ↦ (φ q.1 q.2 : H)) '' {q | q ≠ ⟨k, l⟩}) ⊆ (TargetH : Set H) := by
    rintro _ ⟨⟨i, j⟩, hij, rfl⟩
    by_cases hik : i = k
    · subst hik
      have hjl : j ≠ l := fun h ↦ hij (by subst h; rfl)
      refine ⟨⟨(φ i j : H), Submodule.mem_sup_left (φ i j).2⟩, ?_, rfl⟩
      change P₁ ⟨(φ i j : H), Submodule.mem_sup_left (φ i j).2⟩ ∈ LocSpan
      rw [hP₁_Vk (φ i j)]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, hjl, rfl⟩)
    · have hw : (φ i j : H) ∈ Wk :=
        Submodule.le_topologicalClosure _ (le_iSup (fun x : {i : I // i ≠ k} ↦ V x.1) ⟨i, hik⟩
          (φ i j).2)
      refine ⟨⟨(φ i j : H), Submodule.mem_sup_right hw⟩, ?_, rfl⟩
      change P₁ ⟨(φ i j : H), Submodule.mem_sup_right hw⟩ ∈ LocSpan
      rw [hP₁_Wk ⟨(φ i j : H), hw⟩]
      exact LocSpan.zero_mem
  have hmem_T : (φ k l : H) ∈ TargetH :=
    closure_minimal (Submodule.span_le.mpr hgen) hTargetH_closed hmem
  obtain ⟨⟨z, hz⟩, hzP, hval⟩ := hmem_T
  have hz_eq : (⟨z, hz⟩ : ↥Sk) = ⟨(φ k l : H), Submodule.mem_sup_left (φ k l).2⟩ :=
    Subtype.ext hval
  change P₁ ⟨z, hz⟩ ∈ LocSpan at hzP
  rw [hz_eq, hP₁_Vk (φ k l)] at hzP
  have hmin_loc := (InnerProductSpace.isRieszBasis_iff_isHilbertFrame_and_isMinimalFamily.mp
    (hRB k)).2
  exact InnerProductSpace.isMinimalFamily_iff.mp hmin_loc l hzP

private lemma isClosed_sup_of_finiteDimensional_left (U W : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 ↥U] [W.HasOrthogonalProjection] :
    IsClosed ((U ⊔ W : Submodule 𝕜 H) : Set H) := by
  have : CompleteSpace ↥Wᗮ := (Submodule.isClosed_orthogonal W).completeSpace_coe
  let Q : H →L[𝕜] H := Wᗮ.starProjection
  have hfd_map : FiniteDimensional 𝕜 ↥(U.map Q.toLinearMap) := inferInstance
  have hcl_map : IsClosed ((U.map Q.toLinearMap : Submodule 𝕜 H) : Set H) :=
    Submodule.isClosed_of_finiteDimensional _
  have heq : ((U ⊔ W : Submodule 𝕜 H) : Set H) =
      Q ⁻¹' ((U.map Q.toLinearMap : Submodule 𝕜 H) : Set H) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, Submodule.mem_map, coe_coe]
    refine ⟨fun hx ↦ ?_, fun ⟨u, hu, hQu⟩ ↦ ?_⟩
    · obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨u, hu, ?_⟩
      have hQw : Q w = 0 := Wᗮ.starProjection_apply_eq_zero_iff.mpr
        (Submodule.le_orthogonal_orthogonal W hw)
      rw [map_add, hQw, add_zero]
    · have hsub_mem : x - u ∈ W := by
        have hQ0 : Q (x - u) = 0 := by rw [map_sub, hQu, sub_self]
        have hmem_oo : x - u ∈ Wᗮᗮ := Wᗮ.starProjection_apply_eq_zero_iff.mp hQ0
        have hclW : IsClosed (W : Set H) := by
          rw [← W.range_starProjection]
          exact W.isIdempotentElem_starProjection.isClosed_range
        rwa [Submodule.orthogonal_orthogonal_eq_closure,
          hclW.submodule_topologicalClosure_eq] at hmem_oo
      have hsplit : x = u + (x - u) := by abel
      rw [hsplit]
      exact Submodule.add_mem_sup hu hsub_mem
  rw [heq]
  exact hcl_map.preimage Q.continuous

/-- Unconditional finite-dimensional subspace corollary: if each subspace `V_k` is
finite-dimensional (while `H` and `I` may be infinite), `(V_i)_{i ∈ I}` is minimal if and only if
`(φ_{ij})_{i, j}` is minimal in `H`. -/
theorem isMinimalSubspaceFamily_iff_isMinimalFamily_of_finiteDimensional
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] [∀ i, FiniteDimensional 𝕜 ↥(V i)]
    {φ : ∀ i, J i → ↥(V i)}
    (hφ : ∀ i, ∃ αᵢ βᵢ, InnerProductSpace.IsRieszBasis 𝕜 (φ i) αᵢ βᵢ) :
    IsMinimalSubspaceFamily V ↔
      InnerProductSpace.IsMinimalFamily 𝕜 (fun q : Σ i, J i ↦ (φ q.1 q.2 : H)) :=
  isMinimalSubspaceFamily_iff_isMinimalFamily_of_isClosed_sup hφ fun k ↦ by
    let Wk := (⨆ i : {i : I // i ≠ k}, V i.1).topologicalClosure
    have : CompleteSpace ↥Wk := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    exact isClosed_sup_of_finiteDimensional_left (V k) Wk

end MinimalSubspaces

section MinimalCounterexample

variable {𝕜 : Type*} [RCLike 𝕜]

local instance instFactOneLeTwoRB : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable (𝕜) in
private def minEvenSubmodule : Submodule 𝕜 (AmbientDirectSum 𝕜 ℕ) where
  carrier := {f : AmbientDirectSum 𝕜 ℕ | ∀ n : ℕ, (f : ℕ → 𝕜) (2 * n + 1) = 0}
  zero_mem' _ := rfl
  add_mem' {f g} hf hg n := by simp [hf n, hg n]
  smul_mem' c {f} hf n := by simp [hf n]

private lemma mem_minEvenSubmodule_iff {f : AmbientDirectSum 𝕜 ℕ} :
    f ∈ minEvenSubmodule 𝕜 ↔ ∀ n : ℕ, (f : ℕ → 𝕜) (2 * n + 1) = 0 := Iff.rfl

private lemma isClosed_minEvenSubmodule :
    IsClosed (minEvenSubmodule 𝕜 : Set (AmbientDirectSum 𝕜 ℕ)) := by
  have heq : (minEvenSubmodule 𝕜 : Set (AmbientDirectSum 𝕜 ℕ)) =
      ⋂ n : ℕ, {f : AmbientDirectSum 𝕜 ℕ | (f : ℕ → 𝕜) (2 * n + 1) = 0} := by
    ext f; simp [mem_minEvenSubmodule_iff]
  rw [heq]
  exact isClosed_iInter fun n ↦
    isClosed_eq (lp.lipschitzWith_one_eval 2 (2 * n + 1)).continuous continuous_const

variable (𝕜) in
private def minGraphRaw (n : ℕ) : AmbientDirectSum 𝕜 ℕ :=
  lp.single 2 (2 * n) (1 : 𝕜) +
    (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) • lp.single 2 (2 * n + 1) (1 : 𝕜)

private lemma norm_minGraphRaw_pos (n : ℕ) : 0 < ‖minGraphRaw 𝕜 n‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hev : (minGraphRaw 𝕜 n : ℕ → 𝕜) (2 * n) = 0 := by rw [h0]; rfl
  rw [minGraphRaw, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    lp.coeFn_single, lp.coeFn_single, Pi.single_eq_same,
    Pi.single_eq_of_ne (by omega : 2 * n ≠ 2 * n + 1), mul_zero, add_zero] at hev
  exact one_ne_zero hev

variable (𝕜) in
private def minGraphVec (n : ℕ) : AmbientDirectSum 𝕜 ℕ :=
  (‖minGraphRaw 𝕜 n‖⁻¹ : 𝕜) • minGraphRaw 𝕜 n

private lemma orthonormal_minGraphVec : Orthonormal 𝕜 (minGraphVec 𝕜) := by
  refine ⟨fun n ↦ ?_, fun n m hnm ↦ ?_⟩
  · rw [minGraphVec, norm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos (norm_minGraphRaw_pos n), inv_mul_cancel₀ (norm_minGraphRaw_pos n).ne']
  · have hraw : ⟪minGraphRaw 𝕜 n, minGraphRaw 𝕜 m⟫_𝕜 = 0 := by
      have h1 : 2 * n ≠ 2 * m := by omega
      have h2 : 2 * n ≠ 2 * m + 1 := by omega
      have h3 : 2 * n + 1 ≠ 2 * m := by omega
      have h4 : 2 * n + 1 ≠ 2 * m + 1 := by omega
      rw [minGraphRaw, minGraphRaw, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      simp only [lp.inner_single_left, lp.coeFn_single]
      rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
        Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]
      simp
    change ⟪minGraphVec 𝕜 n, minGraphVec 𝕜 m⟫_𝕜 = 0
    rw [minGraphVec, minGraphVec, inner_smul_left, inner_smul_right, hraw, mul_zero, mul_zero]

private lemma coord_eq_of_inner_minGraphVec_eq_zero {x : AmbientDirectSum 𝕜 ℕ} {n : ℕ}
    (h0 : ⟪minGraphVec 𝕜 n, x⟫_𝕜 = 0) :
    (x : ℕ → 𝕜) (2 * n) + (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) * (x : ℕ → 𝕜) (2 * n + 1) = 0 := by
  rw [minGraphVec, inner_smul_left, RCLike.conj_inv, RCLike.conj_ofReal] at h0
  have hinv0 : ((‖minGraphRaw 𝕜 n‖ : 𝕜))⁻¹ ≠ 0 :=
    inv_ne_zero (RCLike.ofReal_ne_zero.mpr (norm_minGraphRaw_pos (𝕜 := 𝕜) n).ne')
  have hb0 : ⟪minGraphRaw 𝕜 n, x⟫_𝕜 = 0 := (mul_eq_zero.mp h0).resolve_left hinv0
  rw [minGraphRaw, inner_add_left, inner_smul_left, RCLike.conj_ofReal,
    lp.inner_single_left, lp.inner_single_left] at hb0
  simpa using hb0

variable (𝕜) in
private def minGraphSubmodule : Submodule 𝕜 (AmbientDirectSum 𝕜 ℕ) :=
  (Submodule.span 𝕜 (Set.range (minGraphVec 𝕜))).topologicalClosure

private lemma isClosed_minGraphSubmodule :
    IsClosed (minGraphSubmodule 𝕜 : Set (AmbientDirectSum 𝕜 ℕ)) :=
  Submodule.isClosed_topologicalClosure _

private lemma minEven_inf_minGraph_eq_bot :
    minEvenSubmodule 𝕜 ⊓ minGraphSubmodule 𝕜 = ⊥ := by
  let GraphRel : Submodule 𝕜 (AmbientDirectSum 𝕜 ℕ) :=
    { carrier := {f : AmbientDirectSum 𝕜 ℕ |
        ∀ n : ℕ, (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) * (f : ℕ → 𝕜) (2 * n) =
          (f : ℕ → 𝕜) (2 * n + 1)}
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun {f g} hf hg n ↦ by
        change (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) *
          ((f : ℕ → 𝕜) (2 * n) + (g : ℕ → 𝕜) (2 * n)) =
          (f : ℕ → 𝕜) (2 * n + 1) + (g : ℕ → 𝕜) (2 * n + 1)
        rw [mul_add, hf n, hg n]
      smul_mem' := fun c {f} hf n ↦ by
        change (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) * ((c • f : AmbientDirectSum 𝕜 ℕ) : ℕ → 𝕜) (2 * n) =
          ((c • f : AmbientDirectSum 𝕜 ℕ) : ℕ → 𝕜) (2 * n + 1)
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_comm _ c, mul_assoc, hf n] }
  have hGraph_closed : IsClosed (GraphRel : Set (AmbientDirectSum 𝕜 ℕ)) := by
    have heq : (GraphRel : Set (AmbientDirectSum 𝕜 ℕ)) =
        ⋂ n : ℕ, {f : AmbientDirectSum 𝕜 ℕ |
          (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) * (f : ℕ → 𝕜) (2 * n) = (f : ℕ → 𝕜) (2 * n + 1)} := by
      ext f
      change (∀ n : ℕ, (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) * (f : ℕ → 𝕜) (2 * n) =
        (f : ℕ → 𝕜) (2 * n + 1)) ↔ _
      simp
    rw [heq]
    exact isClosed_iInter fun n ↦
      isClosed_eq (continuous_const.mul (lp.lipschitzWith_one_eval 2 (2 * n)).continuous)
        (lp.lipschitzWith_one_eval 2 (2 * n + 1)).continuous
  have hV₁_le : minGraphSubmodule 𝕜 ≤ GraphRel := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hGraph_closed
    rintro _ ⟨n, rfl⟩ m
    rw [minGraphVec, minGraphRaw]
    simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      lp.coeFn_single, Pi.single_apply]
    by_cases hmn : m = n
    · subst hmn
      have h1 : ¬ (2 * m = 2 * m + 1) := by omega
      have h2 : ¬ (2 * m + 1 = 2 * m) := by omega
      simp only [↓reduceIte, h1, h2, mul_zero, add_zero, zero_add, mul_one]
      ring
    · have h1 : 2 * m ≠ 2 * n := by omega
      have h2 : 2 * m ≠ 2 * n + 1 := by omega
      have h3 : 2 * m + 1 ≠ 2 * n := by omega
      have h4 : 2 * m + 1 ≠ 2 * n + 1 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, mul_zero, add_zero]
  rw [eq_bot_iff]
  rintro f ⟨hf0, hf1⟩
  rw [Submodule.mem_bot]
  have hfg := hV₁_le hf1
  ext k
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · have hrel : (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) * (f : ℕ → 𝕜) (2 * n) = 0 := by
      rw [hfg n, hf0 n]
    have hr0 : (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (pow_ne_zero n (by norm_num : (1 / 2 : ℝ) ≠ 0))
    simpa using (mul_eq_zero.mp hrel).resolve_left hr0
  · exact hf0 n

variable (𝕜) in
private lemma summable_minWitnessFun :
    Summable (fun m : ℕ ↦ ‖(if Even m then (((1 / 2 : ℝ) ^ (m / 2) : ℝ) : 𝕜) else 0)‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  by_cases hm : Even m
  · obtain ⟨n, rfl⟩ := hm
    have hev : Even (n + n) := ⟨n, rfl⟩
    have h2n : n + n = 2 * n := by omega
    have hdiv : (n + n) / 2 = n := by omega
    simp only [hev, ↓reduceIte, hdiv, RCLike.norm_ofReal, sq_abs]
    rw [h2n, pow_mul']
  · simp only [hm, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

variable (𝕜) in
private def minWitnessRaw : AmbientDirectSum 𝕜 ℕ :=
  InnerProductSpace.lpOfSummableNormSq (summable_minWitnessFun 𝕜)

private lemma norm_minWitnessRaw_pos : 0 < ‖minWitnessRaw 𝕜‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hev : (minWitnessRaw 𝕜 : ℕ → 𝕜) 0 = 0 := by rw [h0]; rfl
  simp [minWitnessRaw] at hev

variable (𝕜) in
private def minWitnessVec : AmbientDirectSum 𝕜 ℕ :=
  (‖minWitnessRaw 𝕜‖⁻¹ : 𝕜) • minWitnessRaw 𝕜

private lemma norm_minWitnessVec : ‖minWitnessVec 𝕜‖ = 1 := by
  rw [minWitnessVec, norm_smul, norm_inv, RCLike.norm_ofReal,
    abs_of_pos norm_minWitnessRaw_pos, inv_mul_cancel₀ norm_minWitnessRaw_pos.ne']

private lemma minWitnessVec_mem_even : minWitnessVec 𝕜 ∈ minEvenSubmodule 𝕜 := fun n ↦ by
  have hno : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
  rw [minWitnessVec, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, minWitnessRaw]
  simp [hno]

private lemma exists_scale_minWitnessVec :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      ⟪(lp.single 2 (2 * n) (1 : 𝕜) : AmbientDirectSum 𝕜 ℕ), minWitnessVec 𝕜⟫_𝕜 =
        (c : 𝕜) * (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) := by
  refine ⟨‖minWitnessRaw 𝕜‖⁻¹, inv_pos.mpr norm_minWitnessRaw_pos, fun n ↦ ?_⟩
  rw [lp.inner_single_left]
  have hev : Even (2 * n) := even_two_mul n
  have hdiv : 2 * n / 2 = n := Nat.mul_div_cancel_left n two_pos
  simp [minWitnessVec, minWitnessRaw, hev, hdiv]

private lemma isRieszBasis_subtype_range {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (f : ι → E) (horth : Orthonormal 𝕜 f)
    (hdns : ⊤ ≤ (Submodule.span 𝕜 (Set.range f)).topologicalClosure) :
    InnerProductSpace.IsRieszBasis 𝕜 (Subtype.val : ↥(Set.range f) → E) 1 1 := by
  have ho : Orthonormal 𝕜 (Subtype.val : ↥(Set.range f) → E) :=
    ⟨by rintro ⟨_, q, rfl⟩; exact horth.1 q, by
      rintro ⟨_, q₁, rfl⟩ ⟨_, q₂, rfl⟩ hne
      exact horth.2 fun hq ↦ hne (Subtype.ext (congrArg f hq))⟩
  have hd : ⊤ ≤
      (Submodule.span 𝕜 (Set.range (Subtype.val : ↥(Set.range f) → E))).topologicalClosure := by
    rwa [Subtype.range_coe]
  let hb := HilbertBasis.mk ho hd
  simpa only [hb, HilbertBasis.coe_mk] using hb.isRieszBasis

/-- Infinite-dimensional Hilbert-space counterexample: on `H = ℓ²(ℕ, 𝕜)`, there exist two closed
subspaces `V 0, V 1` with `V 0 ⊓ V 1 = ⊥` (hence `IsMinimalSubspaceFamily V`) and local
orthonormal bases `φ 0, φ 1` (hence `(1, 1)`-Riesz bases) whose combined family `(φ_{ij})` is NOT
minimal in `H`. -/
theorem exists_minimalSubspaceFamily_orthonormalBasis_not_isMinimalFamily :
    ∃ (V : Fin 2 → Submodule 𝕜 (AmbientDirectSum 𝕜 ℕ)) (_ : ∀ i, (V i).HasOrthogonalProjection)
      (S : ∀ i, Set ↥(V i)) (φ : ∀ i, ↥(S i) → ↥(V i)),
      IsMinimalSubspaceFamily V ∧
      (∀ i, InnerProductSpace.IsRieszBasis 𝕜 (φ i) 1 1) ∧
      ¬ InnerProductSpace.IsMinimalFamily 𝕜 (fun q : Σ i, ↥(S i) ↦
        (φ q.1 q.2 : AmbientDirectSum 𝕜 ℕ)) := by
  have hV₀_comp : CompleteSpace ↥(minEvenSubmodule 𝕜) :=
    isClosed_minEvenSubmodule.completeSpace_coe
  have hV₁_comp : CompleteSpace ↥(minGraphSubmodule 𝕜) :=
    isClosed_minGraphSubmodule.completeSpace_coe
  let V : Fin 2 → Submodule 𝕜 (AmbientDirectSum 𝕜 ℕ) := ![minEvenSubmodule 𝕜, minGraphSubmodule 𝕜]
  have hV_comp : ∀ i : Fin 2, CompleteSpace ↥(V i) := fun i ↦ by
    fin_cases i
    · exact hV₀_comp
    · exact hV₁_comp
  have hP : ∀ i : Fin 2, (V i).HasOrthogonalProjection := fun _ ↦ inferInstance
  have hminV : IsMinimalSubspaceFamily V := by
    rw [isMinimalSubspaceFamily_iff]
    intro k
    fin_cases k
    · have hsup_le : (⨆ i : {i : Fin 2 // i ≠ 0}, V i.1) ≤ minGraphSubmodule 𝕜 := by
        refine iSup_le fun ⟨i, hi⟩ ↦ ?_
        fin_cases i
        · exact (hi rfl).elim
        · exact le_rfl
      have hle : (⨆ i : {i : Fin 2 // i ≠ 0}, V i.1).topologicalClosure ≤ minGraphSubmodule 𝕜 :=
        Submodule.topologicalClosure_minimal _ hsup_le isClosed_minGraphSubmodule
      exact eq_bot_mono (inf_le_inf_left (minEvenSubmodule 𝕜) hle) minEven_inf_minGraph_eq_bot
    · have hsup_le : (⨆ i : {i : Fin 2 // i ≠ 1}, V i.1) ≤ minEvenSubmodule 𝕜 := by
        refine iSup_le fun ⟨i, hi⟩ ↦ ?_
        fin_cases i
        · exact le_rfl
        · exact (hi rfl).elim
      have hle : (⨆ i : {i : Fin 2 // i ≠ 1}, V i.1).topologicalClosure ≤ minEvenSubmodule 𝕜 :=
        Submodule.topologicalClosure_minimal _ hsup_le isClosed_minEvenSubmodule
      have hbot := minEven_inf_minGraph_eq_bot (𝕜 := 𝕜)
      rw [inf_comm] at hbot
      exact eq_bot_mono (inf_le_inf_left (minGraphSubmodule 𝕜) hle) hbot
  let w₀ : ↥(minEvenSubmodule 𝕜) := ⟨minWitnessVec 𝕜, minWitnessVec_mem_even⟩
  have hw₀_norm : ‖w₀‖ = 1 := norm_minWitnessVec
  let U₀ : Submodule 𝕜 ↥(minEvenSubmodule 𝕜) := (𝕜 ∙ w₀)ᗮ
  have : CompleteSpace ↥U₀ := (Submodule.isClosed_orthogonal (𝕜 ∙ w₀)).completeSpace_coe
  obtain ⟨κ, u₀, _⟩ := exists_hilbertBasis 𝕜 ↥U₀
  let φ₀ : Sum Unit κ → ↥(minEvenSubmodule 𝕜) := Sum.elim (fun _ ↦ w₀) (fun k ↦ (u₀ k : _))
  have hφ₀_orth : Orthonormal 𝕜 φ₀ := by
    refine ⟨fun q ↦ ?_, fun q₁ q₂ hne ↦ ?_⟩
    · cases q with
      | inl _ => exact hw₀_norm
      | inr k => exact u₀.orthonormal.1 k
    · cases q₁ with
      | inl u1 =>
        cases q₂ with
        | inl u2 => exact (hne (congrArg Sum.inl (Subsingleton.elim u1 u2))).elim
        | inr k2 =>
          exact (Submodule.mem_orthogonal (𝕜 ∙ w₀) (u₀ k2 : _)).mp (u₀ k2).2 w₀
            (Submodule.mem_span_singleton_self w₀)
      | inr k1 =>
        cases q₂ with
        | inl _ =>
          exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal (𝕜 ∙ w₀) (u₀ k1 : _)).mp
            (u₀ k1).2 w₀ (Submodule.mem_span_singleton_self w₀))
        | inr k2 =>
          exact u₀.orthonormal.2 fun h ↦ hne (congrArg Sum.inr h)
  have hφ₀_dense : ⊤ ≤ (Submodule.span 𝕜 (Set.range φ₀)).topologicalClosure := by
    rintro v -
    have hv_sub : v - ⟪w₀, v⟫_𝕜 • w₀ ∈ U₀ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
      rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        hw₀_norm, RCLike.ofReal_one, one_pow, mul_one, sub_self, mul_zero]
    let vU : ↥U₀ := ⟨v - ⟪w₀, v⟫_𝕜 • w₀, hv_sub⟩
    have hrep := (U₀.subtypeL).hasSum (u₀.hasSum_repr vU)
    set C₀ := (Submodule.span 𝕜 (Set.range φ₀)).topologicalClosure
    have hC₀_closed : IsClosed (C₀ : Set ↥(minEvenSubmodule 𝕜)) :=
      Submodule.isClosed_topologicalClosure _
    have hvU_mem : (vU : ↥(minEvenSubmodule 𝕜)) ∈ C₀ :=
      hC₀_closed.mem_of_tendsto hrep (Eventually.of_forall fun s ↦
        C₀.sum_mem fun k _ ↦ by
          rw [map_smul]
          exact C₀.smul_mem _
            (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨Sum.inr k, rfl⟩)))
    have hw₀_mem : w₀ ∈ C₀ :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨Sum.inl (), rfl⟩)
    have hsplit : v = ⟪w₀, v⟫_𝕜 • w₀ + (vU : ↥(minEvenSubmodule 𝕜)) := by simp [vU]
    rw [hsplit]
    exact C₀.add_mem (C₀.smul_mem _ hw₀_mem) hvU_mem
  let φ₁ : ℕ → ↥(minGraphSubmodule 𝕜) := fun n ↦ ⟨minGraphVec 𝕜 n,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩
  have hφ₁_orth : Orthonormal 𝕜 φ₁ :=
    ⟨fun n ↦ orthonormal_minGraphVec.1 n, fun _ _ hne ↦ orthonormal_minGraphVec.2 hne⟩
  have hφ₁_dense : ⊤ ≤ (Submodule.span 𝕜 (Set.range φ₁)).topologicalClosure := by
    rintro ⟨z, hz⟩ -
    set C₁ := (Submodule.span 𝕜 (Set.range φ₁)).topologicalClosure
    have hC₁_closed : IsClosed (C₁ : Set ↥(minGraphSubmodule 𝕜)) :=
      Submodule.isClosed_topologicalClosure _
    have hC₁_H : IsClosed ((Submodule.map (minGraphSubmodule 𝕜).subtypeL.toLinearMap C₁ :
        Submodule 𝕜 (AmbientDirectSum 𝕜 ℕ)) : Set (AmbientDirectSum 𝕜 ℕ)) := by
      have himg : ((Submodule.map (minGraphSubmodule 𝕜).subtypeL.toLinearMap C₁ :
          Submodule 𝕜 (AmbientDirectSum 𝕜 ℕ)) : Set (AmbientDirectSum 𝕜 ℕ)) =
          Subtype.val '' (C₁ : Set ↥(minGraphSubmodule 𝕜)) := rfl
      rw [himg]
      exact (IsClosed.isClosedEmbedding_subtypeVal isClosed_minGraphSubmodule).isClosedMap _
        hC₁_closed
    have hgen : Set.range (minGraphVec 𝕜) ⊆
        ((Submodule.map (minGraphSubmodule 𝕜).subtypeL.toLinearMap C₁ :
          Submodule 𝕜 (AmbientDirectSum 𝕜 ℕ)) : Set (AmbientDirectSum 𝕜 ℕ)) := by
      rintro _ ⟨n, rfl⟩
      exact ⟨φ₁ n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩), rfl⟩
    have hz_map : z ∈ Submodule.map (minGraphSubmodule 𝕜).subtypeL.toLinearMap C₁ :=
      closure_minimal (Submodule.span_le.mpr hgen) hC₁_H hz
    obtain ⟨u, hu, hval⟩ := hz_map
    have hu_eq : u = ⟨z, hz⟩ := Subtype.ext hval
    exact hu_eq ▸ hu
  let S : ∀ i : Fin 2, Set ↥(V i) := fun i ↦
    Fin.cases (motive := fun i ↦ Set ↥(V i)) (Set.range φ₀)
      (fun j ↦ Fin.cases (Set.range φ₁) (fun k ↦ k.elim0) j) i
  let φ : ∀ i : Fin 2, ↥(S i) → ↥(V i) := fun i x ↦ (x : ↥(V i))
  have hRB_all : ∀ i : Fin 2, InnerProductSpace.IsRieszBasis 𝕜 (φ i) 1 1 := fun i ↦ by
    fin_cases i
    · exact isRieszBasis_subtype_range φ₀ hφ₀_orth hφ₀_dense
    · exact isRieszBasis_subtype_range φ₁ hφ₁_orth hφ₁_dense
  refine ⟨V, hP, S, φ, hminV, hRB_all, ?_⟩
  intro hmin_glob
  let q₀ : Σ i : Fin 2, ↥(S i) := ⟨0, ⟨w₀, ⟨Sum.inl (), rfl⟩⟩⟩
  set SpanRest := Submodule.span 𝕜
    ((fun q : Σ i, ↥(S i) ↦ (φ q.1 q.2 : AmbientDirectSum 𝕜 ℕ)) '' {q | q ≠ q₀})
  obtain ⟨c, hc_pos, hwc⟩ := exists_scale_minWitnessVec (𝕜 := 𝕜)
  have hw_in_closure : minWitnessVec 𝕜 ∈ SpanRest.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro x hx
    have hx_orth : ∀ q : Σ i, ↥(S i), q ≠ q₀ → ⟪(φ q.1 q.2 : AmbientDirectSum 𝕜 ℕ), x⟫_𝕜 = 0 :=
      fun q hq ↦ (Submodule.mem_orthogonal SpanRest x).mp hx _
        (Submodule.subset_span ⟨q, hq, rfl⟩)
    have hx_b : ∀ n : ℕ,
        (x : ℕ → 𝕜) (2 * n) + (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) * (x : ℕ → 𝕜) (2 * n + 1) = 0 :=
      fun n ↦ by
        let qn : Σ i : Fin 2, ↥(S i) := ⟨1, ⟨φ₁ n, ⟨n, rfl⟩⟩⟩
        exact coord_eq_of_inner_minGraphVec_eq_zero
          (hx_orth qn (fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (congrArg Sigma.fst h)))
    have hx_even : ∀ n : ℕ, (x : ℕ → 𝕜) (2 * n) =
        (c : 𝕜) * (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) * ⟪minWitnessVec 𝕜, x⟫_𝕜 := fun n ↦ by
      let e2n : AmbientDirectSum 𝕜 ℕ := lp.single 2 (2 * n) (1 : 𝕜)
      have he2n_V₀ : e2n ∈ minEvenSubmodule 𝕜 := fun m ↦ by
        have hne : 2 * m + 1 ≠ 2 * n := by omega
        rw [lp.coeFn_single, Pi.single_eq_of_ne hne]
      let vₙ : ↥(minEvenSubmodule 𝕜) := ⟨e2n, he2n_V₀⟩
      have hv_orth : vₙ - ⟪w₀, vₙ⟫_𝕜 • w₀ ∈ U₀ := by
        rw [Submodule.mem_orthogonal]
        intro z hz
        rcases Submodule.mem_span_singleton.mp hz with ⟨a, rfl⟩
        rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
          hw₀_norm, RCLike.ofReal_one, one_pow, mul_one, sub_self, mul_zero]
      let uₙ : ↥U₀ := ⟨vₙ - ⟪w₀, vₙ⟫_𝕜 • w₀, hv_orth⟩
      have hu_span : ((uₙ : ↥(minEvenSubmodule 𝕜)) : AmbientDirectSum 𝕜 ℕ) ∈
          SpanRest.topologicalClosure := by
        have hrep := ((minEvenSubmodule 𝕜).subtypeL.comp U₀.subtypeL).hasSum (u₀.hasSum_repr uₙ)
        have hSR_closed : IsClosed (SpanRest.topologicalClosure : Set (AmbientDirectSum 𝕜 ℕ)) :=
          Submodule.isClosed_topologicalClosure _
        refine hSR_closed.mem_of_tendsto hrep
          (Eventually.of_forall fun s ↦ SpanRest.topologicalClosure.sum_mem fun k _ ↦ ?_)
        rw [map_smul]
        let qk : Σ i : Fin 2, ↥(S i) := ⟨0, ⟨φ₀ (Sum.inr k), ⟨Sum.inr k, rfl⟩⟩⟩
        refine SpanRest.topologicalClosure.smul_mem _ (Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨qk, ?_, rfl⟩))
        intro h
        have hval : (u₀ k : ↥(minEvenSubmodule 𝕜)) = w₀ := by
          have := congrArg
            (fun p : Σ i : Fin 2, ↥(S i) ↦ ((p.2 : ↥(V p.1)) : AmbientDirectSum 𝕜 ℕ)) h
          exact Subtype.ext this
        have h0 := (Submodule.mem_orthogonal (𝕜 ∙ w₀) (u₀ k : _)).mp (u₀ k).2 w₀
          (Submodule.mem_span_singleton_self w₀)
        rw [hval, inner_self_eq_zero] at h0
        have hn1 : ‖w₀‖ = 0 := by rw [h0, norm_zero]
        linarith
      have h0 : ⟪((uₙ : ↥(minEvenSubmodule 𝕜)) : AmbientDirectSum 𝕜 ℕ), x⟫_𝕜 = 0 := by
        have hcl_orth : IsClosed {u : AmbientDirectSum 𝕜 ℕ | ⟪u, x⟫_𝕜 = 0} :=
          isClosed_eq (continuous_id.inner continuous_const) continuous_const
        exact closure_minimal
          (fun z hz ↦ (Submodule.mem_orthogonal SpanRest x).mp hx z hz)
          hcl_orth hu_span
      have hval : ((uₙ : ↥(minEvenSubmodule 𝕜)) : AmbientDirectSum 𝕜 ℕ) =
          e2n - ⟪minWitnessVec 𝕜, e2n⟫_𝕜 • minWitnessVec 𝕜 := rfl
      rw [hval, inner_sub_left, inner_smul_left, inner_conj_symm e2n (minWitnessVec 𝕜),
        sub_eq_zero] at h0
      have he_x : ⟪e2n, x⟫_𝕜 = (x : ℕ → 𝕜) (2 * n) := by
        dsimp only [e2n]; rw [lp.inner_single_left]; simp
      rw [he_x, hwc n] at h0
      exact h0
    have hx_odd : ∀ n : ℕ, (x : ℕ → 𝕜) (2 * n + 1) = -((c : 𝕜) * ⟪minWitnessVec 𝕜, x⟫_𝕜) :=
      fun n ↦ by
        have hb_n := hx_b n
        rw [hx_even n] at hb_n
        have hr0 : (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) ≠ 0 :=
          RCLike.ofReal_ne_zero.mpr (pow_ne_zero n (by norm_num : (1 / 2 : ℝ) ≠ 0))
        apply mul_left_cancel₀ hr0
        calc (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) * (x : ℕ → 𝕜) (2 * n + 1)
            = -((c : 𝕜) * (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) * ⟪minWitnessVec 𝕜, x⟫_𝕜) :=
              eq_neg_of_add_eq_zero_right hb_n
          _ = (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) * -((c : 𝕜) * ⟪minWitnessVec 𝕜, x⟫_𝕜) := by ring
    have hx_sum : Summable (fun n : ℕ ↦ ‖(x : ℕ → 𝕜) (2 * n + 1)‖ ^ 2) :=
      (InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp x.2).comp_injective
        fun a b h ↦ by omega
    have hconst0 : ‖-((c : 𝕜) * ⟪minWitnessVec 𝕜, x⟫_𝕜)‖ ^ 2 = 0 := by
      have hfun : (fun n : ℕ ↦ ‖(x : ℕ → 𝕜) (2 * n + 1)‖ ^ 2) =
          fun _ : ℕ ↦ ‖-((c : 𝕜) * ⟪minWitnessVec 𝕜, x⟫_𝕜)‖ ^ 2 :=
        funext fun n ↦ by rw [hx_odd n]
      rw [hfun] at hx_sum
      exact tendsto_nhds_unique tendsto_const_nhds hx_sum.tendsto_atTop_zero
    have hprod0 : (c : 𝕜) * ⟪minWitnessVec 𝕜, x⟫_𝕜 = 0 :=
      neg_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hconst0))
    have hc0 : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hc_pos.ne'
    exact inner_eq_zero_symm.mp ((mul_eq_zero.mp hprod0).resolve_left hc0)
  exact InnerProductSpace.isMinimalFamily_iff.mp hmin_glob q₀ hw_in_closure

end MinimalCounterexample

end Papers.arxiv_2303_01202
