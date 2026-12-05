module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, "On the
   relation of the frame-related operators of fusion frame systems", arXiv:2303.15129 (v1),
   https://arxiv.org/abs/2303.15129v1, DOI: https://doi.org/10.1007/s43670-023-00049-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15129.Basic
public import Papers.arxiv_2303_15129.OperatorIdentities

/-!
# Tightness Converses, Range-Orthogonality Repairs, and Counterexamples for Fusion Frame Systems

Formalization of Section 4.2 Corollary 4.12 of Lukas Köhldorfer and Peter
Balazs, *On the relation of the frame-related operators of fusion frame systems*,
`arXiv:2303.15129v1` (`main_arxiv.tex`, lines 861–877), proved
under standard Lean axioms over any `RCLike` scalar field `𝕜` and index types `ι` and `J i`.

## Main declarations

* Complete boundedness of local difference families: `isCompletelyBounded_id_sub_localFrame`,
  `isCompletelyBounded_smul_id_sub_localFrame`,
  `isCompletelyBounded_per_index_id_sub_localFrame_abs`,
  `isCompletelyBounded_per_index_id_sub_localFrame`.
* Sharp range-orthogonality and quadratic-form identities on `\mathrm{ran}(C_V)`:
  `orthogonal_range_fusionAnalysisCLM`, `mapsTo_id_sub_localFrame_range_orthogonal`,
  `inner_id_sub_localFrame_eq_zero_on_range`, `mapsTo_smul_id_sub_localFrame_range_orthogonal`,
  `inner_smul_id_sub_localFrame_eq_zero_on_range`,
  `mapsTo_per_index_id_sub_localFrame_range_orthogonal`,
  `inner_per_index_id_sub_localFrame_eq_zero_on_range`.
* Unconditional local tightness converses for fusion Riesz bases:
  `isParsevalFrame_of_isFusionRieszBasis_of_frameOperator_eq`,
  `isTightFrame_of_isFusionRieszBasis_of_frameOperator_eq_smul`,
  `isTightFrame_per_index_of_isFusionRieszBasis_of_frameOperator_eq`.
* Unconditional local tightness converses at the extremal common system bounds:
  `blockDiag_smul_id_sub_localFrame_eq_zero_of_lowerBound`,
  `blockDiag_smul_id_sub_localFrame_eq_zero_of_upperBound`.
* Concrete counterexample on `EuclideanSpace ℂ (Fin 2)`:
  `exists_fusionFrameSystem_frameOperator_eq_not_zero_on_range`.

## Source correspondence

Cites `main_arxiv.tex` (Section 4.2, Corollary 4.12
`\label{structuresB}`, lines 861–877):
* Part (1) (`S_{vφ} = S_V`): `isCompletelyBounded_id_sub_localFrame`,
  `mapsTo_id_sub_localFrame_range_orthogonal`, `inner_id_sub_localFrame_eq_zero_on_range`,
  `isParsevalFrame_of_isFusionRieszBasis_of_frameOperator_eq`.
* Part (2) (`S_{vφ} = A · S_V`): `isCompletelyBounded_smul_id_sub_localFrame`,
  `mapsTo_smul_id_sub_localFrame_range_orthogonal`,
  `inner_smul_id_sub_localFrame_eq_zero_on_range`,
  `isTightFrame_of_isFusionRieszBasis_of_frameOperator_eq_smul`,
  `blockDiag_smul_id_sub_localFrame_eq_zero_of_lowerBound`,
  `blockDiag_smul_id_sub_localFrame_eq_zero_of_upperBound`.
* Part (3) (`S_{vφ} = S_W` with `W = (V_i, √A_i v_i)`):
  `isCompletelyBounded_per_index_id_sub_localFrame_abs`,
  `isCompletelyBounded_per_index_id_sub_localFrame`,
  `mapsTo_per_index_id_sub_localFrame_range_orthogonal`,
  `inner_per_index_id_sub_localFrame_eq_zero_on_range`,
  `isTightFrame_per_index_of_isFusionRieszBasis_of_frameOperator_eq`.

## Formalization Notes

In `arXiv:2303.15129v1`, the first sentence of each item in Corollary 4.12 (`\label{structuresB}`,
lines 864–866) concludes from `⟨⊕ (I_{V_i} - S_{φ^{(i)}}) y, y⟩ = 0` for all `y ∈ \mathrm{ran}(C_V)`
and self-adjointness on the ambient Hilbert direct sum `(⊕ V_i)_{ℓ²}` that the block diagonal
difference vanishes on `\mathrm{ran}(C_V)`. When `\mathrm{ran}(C_V)` is a proper subspace of
`(⊕ V_i)_{ℓ²}` and the local summands have mixed signs, `\mathrm{ran}(C_V)` need not be invariant
under the block diagonal difference, so only its compression to `\mathrm{ran}(C_V)` vanishes: the
operator maps `\mathrm{ran}(C_V)` into `\mathrm{ran}(C_V)ᗮ = \ker(D_V)`. See
`README.md#formalization-notes`.

* `exists_fusionFrameSystem_frameOperator_eq_not_zero_on_range` constructs a fusion frame system
  on `EuclideanSpace ℂ (Fin 2)` satisfying `S_{vφ} = S_V = S_W` for which both
  `⊕ (I_{V_i} - S_{φ^{(i)}})` and `⊕ (A_i I_{V_i} - S_{φ^{(i)}})` are nonzero on
  `\mathrm{ran}(C_V)`.
* `mapsTo_id_sub_localFrame_range_orthogonal`, `mapsTo_smul_id_sub_localFrame_range_orthogonal`,
  and `mapsTo_per_index_id_sub_localFrame_range_orthogonal` prove the sharp range-orthogonality
  repairs, while all fusion Riesz basis converses hold unconditionally and
  `blockDiag_smul_id_sub_localFrame_eq_zero_of_lowerBound` /
  `blockDiag_smul_id_sub_localFrame_eq_zero_of_upperBound` show that at the extremal common bounds
  `A, B` of the system (`main_arxiv.tex`, line 824) positive semidefiniteness forces the block
  diagonal difference to vanish everywhere without assuming a fusion Riesz basis.
-/

public section

open Filter Set InnerProductSpace PaperLib.InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate lp Topology

namespace Papers.arxiv_2303_15129

section CompleteBoundedness
variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ}
  {J : ι → Type*} {φ : ∀ i, J i → V i}

/-- Complete boundedness of `i ↦ id - S_{φ^{(i)}}` in any fusion frame system. -/
theorem isCompletelyBounded_id_sub_localFrame (h : IsFusionFrameSystem V v φ) :
    IsCompletelyBounded (fun i ↦ ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i)) :=
  isCompletelyBounded_id.sub (isCompletelyBounded_localFrame h)

/-- Complete boundedness of `i ↦ c • id - S_{φ^{(i)}}` in any fusion frame system. -/
theorem isCompletelyBounded_smul_id_sub_localFrame (h : IsFusionFrameSystem V v φ) (c : ℝ) :
    IsCompletelyBounded
      (fun i ↦ (c : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i)) :=
  (isCompletelyBounded_id.smul (c : 𝕜)).sub (isCompletelyBounded_localFrame h)

omit [∀ i, CompleteSpace (V i)] in
private lemma isCompletelyBounded_per_index_smul_id {A_i : ι → ℝ}
    (hA_bdd : BddAbove (Set.range fun i ↦ |A_i i|)) :
    IsCompletelyBounded (fun i ↦ (A_i i : 𝕜) • ContinuousLinearMap.id 𝕜 (V i)) := by
  rw [isCompletelyBounded_iff_exists_nonneg]; obtain ⟨M, hM⟩ := hA_bdd
  refine ⟨max M 0, le_max_right M 0, fun i ↦ ?_⟩
  have hi : |A_i i| ≤ max M 0 := (hM ⟨i, rfl⟩).trans (le_max_left M 0)
  rw [norm_smul, RCLike.norm_ofReal]
  exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans
    (by linarith)

/-- Complete boundedness of `i ↦ A_i • id - S_{φ^{(i)}}` when `|A_i|` is bounded above. -/
theorem isCompletelyBounded_per_index_id_sub_localFrame_abs (h : IsFusionFrameSystem V v φ)
    {A_i : ι → ℝ} (hA_bdd : BddAbove (Set.range fun i ↦ |A_i i|)) :
    IsCompletelyBounded
      (fun i ↦ (A_i i : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i)) :=
  (isCompletelyBounded_per_index_smul_id hA_bdd).sub (isCompletelyBounded_localFrame h)

/-- Complete boundedness of `i ↦ A_i • id - S_{φ^{(i)}}` for nonnegative bounded scalars `A_i`. -/
theorem isCompletelyBounded_per_index_id_sub_localFrame (h : IsFusionFrameSystem V v φ)
    {A_i : ι → ℝ} (hA_nonneg : ∀ i, 0 ≤ A_i i) (hA_bdd : BddAbove (Set.range A_i)) :
    IsCompletelyBounded
      (fun i ↦ (A_i i : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i)) :=
  isCompletelyBounded_per_index_id_sub_localFrame_abs h <| by
    rwa [show (fun i ↦ |A_i i|) = A_i from funext fun i ↦ abs_of_nonneg (hA_nonneg i)]
end CompleteBoundedness

section RangeOrthogonalityAndConverses
variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ}
  {J : ι → Type*} {φ : ∀ i, J i → V i}

private lemma frameOperatorCLM_eq_gFrameCLM_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {κ : Type*} (ψ : κ → E) :
    frameOperatorCLM 𝕜 ψ = gFrameCLM (scalarGFamily 𝕜 ψ) := by
  rw [frameOperatorCLM_def, frameSynthesisCLM_def, frameAnalysisCLM_def, ← gFrameCLM_def]

private lemma fusionFrameCLM_eq_gFrameCLM_local (w : ι → ℝ) :
    fusionFrameCLM V w = gFrameCLM (fusionGFamily V w) := by
  rw [fusionFrameCLM_def, fusionSynthesisCLM_def, fusionAnalysisCLM_def, ← gFrameCLM_def]

/-- The orthogonal complement of `ran(C_V)` in the Hilbert direct sum equals `ker(D_V)`. -/
theorem orthogonal_range_fusionAnalysisCLM :
    (LinearMap.range (fusionAnalysisCLM V v).toLinearMap)ᗮ =
      LinearMap.ker (fusionSynthesisCLM V v).toLinearMap := by
  rw [(fusionAnalysisCLM V v).orthogonal_range, adjoint_fusionAnalysisCLM]

private lemma smul_fusionFrame_sub_globalFrame (h : IsFusionFrameSystem V v φ) (c : ℝ) :
    (c : 𝕜) • fusionFrameCLM V v - frameOperatorCLM 𝕜 (globalFrame V v φ) =
      (fusionSynthesisCLM V v).comp ((blockDiagCLM
        (fun i ↦ (c : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
        (isCompletelyBounded_smul_id_sub_localFrame h c)).comp (fusionAnalysisCLM V v)) := by
  have hblk : blockDiagCLM
      (fun i ↦ (c : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
      (isCompletelyBounded_smul_id_sub_localFrame h c) =
      (c : 𝕜) • ContinuousLinearMap.id 𝕜 (lp (fun i ↦ V i) 2) - localFrameBlockCLM h :=
    ContinuousLinearMap.ext fun g ↦ lp.ext <| funext fun i ↦ by
      rw [blockDiagCLM_apply, sub_apply, smul_apply, id_apply, sub_apply, smul_apply, id_apply,
        lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, localFrameBlockCLM_apply]
  rw [hblk, sub_comp, smul_comp, id_comp, comp_sub, comp_smul, ← fusionFrameCLM_def,
    ← frameOperatorCLM_globalFrame h]

private lemma fusionFrame_sub_globalFrame (h : IsFusionFrameSystem V v φ) :
    fusionFrameCLM V v - frameOperatorCLM 𝕜 (globalFrame V v φ) =
      (fusionSynthesisCLM V v).comp ((blockDiagCLM
        (fun i ↦ ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
        (isCompletelyBounded_id_sub_localFrame h)).comp (fusionAnalysisCLM V v)) := by
  have h1 := smul_fusionFrame_sub_globalFrame h 1
  have hcongr : blockDiagCLM
      (fun i ↦ ((1 : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
      (isCompletelyBounded_smul_id_sub_localFrame h 1) =
      blockDiagCLM (fun i ↦ ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
      (isCompletelyBounded_id_sub_localFrame h) :=
    blockDiagCLM_congr (funext fun i ↦ by rw [RCLike.ofReal_one, one_smul]) _ _
  simpa only [RCLike.ofReal_one, one_smul, hcongr] using h1

omit [CompleteSpace H] in
private lemma isGBessel_sqrtWeight_of_bddAbove (h : IsFusionFrameSystem V v φ)
    {A_i : ι → ℝ} (hA_nonneg : ∀ i, 0 ≤ A_i i) (hA_bdd : BddAbove (Set.range A_i)) :
    IsGBessel (fusionGFamily V (fun i ↦ Real.sqrt (A_i i) * v i)) := by
  obtain ⟨_, B_V, hV⟩ := isFusionFrame_iff.mp h.isFusionFrame; obtain ⟨M, hM⟩ := hA_bdd
  refine isGBessel_iff.mpr ⟨max M 0 * B_V, isGBesselWithBound_iff.mpr
    ⟨mul_nonneg (le_max_right M 0) hV.upper_pos.le, fun f ↦ ?_⟩⟩
  have hle : ∀ i, ‖fusionGFamily V (fun i ↦ Real.sqrt (A_i i) * v i) i f‖ ^ 2 ≤
      max M 0 * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) := fun i ↦ by
    rw [norm_fusionGFamily_apply_sq, mul_pow, Real.sq_sqrt (hA_nonneg i), mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hM ⟨i, rfl⟩).trans (le_max_left M 0)) (by positivity)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle
    ((hV.summable f).mul_left (max M 0))
  refine ⟨hsum, (hsum.tsum_le_tsum hle ((hV.summable f).mul_left (max M 0))).trans ?_⟩
  rw [tsum_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hV.le_upper f) (le_max_right M 0)

private lemma per_index_fusionFrame_sub_globalFrame (h : IsFusionFrameSystem V v φ)
    {A_i : ι → ℝ} (hA_nonneg : ∀ i, 0 ≤ A_i i) (hA_bdd : BddAbove (Set.range A_i)) :
    fusionFrameCLM V (fun i ↦ Real.sqrt (A_i i) * v i) -
        frameOperatorCLM 𝕜 (globalFrame V v φ) =
      (fusionSynthesisCLM V v).comp ((blockDiagCLM
        (fun i ↦ (A_i i : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
        (isCompletelyBounded_per_index_id_sub_localFrame h hA_nonneg hA_bdd)).comp
        (fusionAnalysisCLM V v)) := by
  have hA_abs : BddAbove (Set.range fun i ↦ |A_i i|) := by
    rwa [show (fun i ↦ |A_i i|) = A_i from funext fun i ↦ abs_of_nonneg (hA_nonneg i)]
  have hcbA := isCompletelyBounded_per_index_smul_id (𝕜 := 𝕜) (V := V) hA_abs
  have hblk : blockDiagCLM
      (fun i ↦ (A_i i : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
      (isCompletelyBounded_per_index_id_sub_localFrame h hA_nonneg hA_bdd) =
      blockDiagCLM (fun i ↦ (A_i i : 𝕜) • ContinuousLinearMap.id 𝕜 (V i)) hcbA -
        localFrameBlockCLM h :=
    ContinuousLinearMap.ext fun g ↦ lp.ext <| funext fun i ↦ by simp
  have hW_eq : fusionFrameCLM V (fun i ↦ Real.sqrt (A_i i) * v i) =
      (fusionSynthesisCLM V v).comp
        ((blockDiagCLM (fun i ↦ (A_i i : 𝕜) • ContinuousLinearMap.id 𝕜 (V i)) hcbA).comp
          (fusionAnalysisCLM V v)) := ContinuousLinearMap.ext fun f ↦ by
    have hs1 := hasSum_gFrameCLM (isGBessel_sqrtWeight_of_bddAbove h hA_nonneg hA_bdd) f
    rw [← fusionFrameCLM_eq_gFrameCLM_local] at hs1
    have hs2 := hasSum_fusionSynthesisCLM h.isFusionFrame.isBesselFusionSequence
      (blockDiagCLM (fun i ↦ (A_i i : 𝕜) • ContinuousLinearMap.id 𝕜 (V i)) hcbA
        (fusionAnalysisCLM V v f))
    have hterm : (fun i ↦ (fusionGFamily V (fun j ↦ Real.sqrt (A_i j) * v j) i).adjoint
        (fusionGFamily V (fun j ↦ Real.sqrt (A_i j) * v j) i f)) =
        fun i ↦ (v i : 𝕜) • (((blockDiagCLM
          (fun j ↦ (A_i j : 𝕜) • ContinuousLinearMap.id 𝕜 (V j)) hcbA
          (fusionAnalysisCLM V v f)) i : V i) : H) := funext fun i ↦ by
      rw [adjoint_fusionGFamily_apply, fusionGFamily_apply, blockDiagCLM_apply,
        fusionAnalysisCLM_apply h.isFusionFrame.isBesselFusionSequence, smul_apply, id_apply,
        Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
        Submodule.coe_orthogonalProjectionOnto_apply, smul_smul, smul_smul, smul_smul,
        ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
      have hsq := Real.mul_self_sqrt (hA_nonneg i)
      exact congrArg (· • (V i).starProjection f)
        (congrArg (algebraMap ℝ 𝕜) (by linear_combination (v i ^ 2) * hsq))
    rw [hterm] at hs1; simpa only [comp_apply] using hs1.unique hs2
  rw [hblk, sub_comp, comp_sub, ← hW_eq, ← frameOperatorCLM_globalFrame h]

/-- If `S_{vφ} = S_V`, then `⊕ᵢ (id - S_{φ^{(i)}})` maps `ran(C_V)` into `ran(C_V)ᗮ = ker(D_V)`. -/
theorem mapsTo_id_sub_localFrame_range_orthogonal (h : IsFusionFrameSystem V v φ)
    (hS : frameOperatorCLM 𝕜 (globalFrame V v φ) = fusionFrameCLM V v) :
    Set.MapsTo
      (blockDiagCLM (fun i ↦ ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
        (isCompletelyBounded_id_sub_localFrame h))
      (LinearMap.range (fusionAnalysisCLM V v).toLinearMap)
      (LinearMap.range (fusionAnalysisCLM V v).toLinearMap)ᗮ := by
  rintro _ ⟨f, rfl⟩
  rw [SetLike.mem_coe, orthogonal_range_fusionAnalysisCLM, LinearMap.mem_ker, coe_coe]
  have hzero : (fusionFrameCLM V v - frameOperatorCLM 𝕜 (globalFrame V v φ)) f = 0 := by
    rw [hS, sub_self, zero_apply]
  rwa [fusionFrame_sub_globalFrame h, comp_apply, comp_apply] at hzero

/-- If `S_{vφ} = S_V`, the inner product `⟪⊕ᵢ (id - S_{φ^{(i)}}) y, z⟫` vanishes on `ran(C_V)`. -/
theorem inner_id_sub_localFrame_eq_zero_on_range (h : IsFusionFrameSystem V v φ)
    (hS : frameOperatorCLM 𝕜 (globalFrame V v φ) = fusionFrameCLM V v)
    {y z : lp (fun i ↦ V i) 2} (hy : y ∈ LinearMap.range (fusionAnalysisCLM V v).toLinearMap)
    (hz : z ∈ LinearMap.range (fusionAnalysisCLM V v).toLinearMap) :
    ⟪blockDiagCLM (fun i ↦ ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
        (isCompletelyBounded_id_sub_localFrame h) y, z⟫_𝕜 = 0 :=
  inner_eq_zero_symm.mpr (mapsTo_id_sub_localFrame_range_orthogonal h hS hy z hz)

/-- If `S_{vφ} = c • S_V`, then `⊕ᵢ (c • id - S_{φ^{(i)}})` maps `ran(C_V)` into
`ran(C_V)ᗮ = ker(D_V)`. -/
theorem mapsTo_smul_id_sub_localFrame_range_orthogonal (h : IsFusionFrameSystem V v φ)
    {c : ℝ} (hS : frameOperatorCLM 𝕜 (globalFrame V v φ) = (c : 𝕜) • fusionFrameCLM V v) :
    Set.MapsTo
      (blockDiagCLM (fun i ↦ (c : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
        (isCompletelyBounded_smul_id_sub_localFrame h c))
      (LinearMap.range (fusionAnalysisCLM V v).toLinearMap)
      (LinearMap.range (fusionAnalysisCLM V v).toLinearMap)ᗮ := by
  rintro _ ⟨f, rfl⟩
  rw [SetLike.mem_coe, orthogonal_range_fusionAnalysisCLM, LinearMap.mem_ker, coe_coe]
  have hzero : ((c : 𝕜) • fusionFrameCLM V v - frameOperatorCLM 𝕜 (globalFrame V v φ)) f = 0 := by
    rw [hS, sub_self, zero_apply]
  rwa [smul_fusionFrame_sub_globalFrame h c, comp_apply, comp_apply] at hzero

/-- If `S_{vφ} = c • S_V`, the inner product `⟪⊕ᵢ (c • id - S_{φ^{(i)}}) y, z⟫` vanishes on
`ran(C_V)`. -/
theorem inner_smul_id_sub_localFrame_eq_zero_on_range (h : IsFusionFrameSystem V v φ)
    {c : ℝ} (hS : frameOperatorCLM 𝕜 (globalFrame V v φ) = (c : 𝕜) • fusionFrameCLM V v)
    {y z : lp (fun i ↦ V i) 2} (hy : y ∈ LinearMap.range (fusionAnalysisCLM V v).toLinearMap)
    (hz : z ∈ LinearMap.range (fusionAnalysisCLM V v).toLinearMap) :
    ⟪blockDiagCLM (fun i ↦ (c : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
        (isCompletelyBounded_smul_id_sub_localFrame h c) y, z⟫_𝕜 = 0 :=
  inner_eq_zero_symm.mpr (mapsTo_smul_id_sub_localFrame_range_orthogonal h hS hy z hz)

/-- If `S_{vφ} = S_W` for `W = (V_i, √A_i v_i)` with `0 ≤ A_i` and `BddAbove (range A_i)`, then
`⊕ᵢ (A_i • id - S_{φ^{(i)}})` maps `ran(C_V)` into `ran(C_V)ᗮ = ker(D_V)`. -/
theorem mapsTo_per_index_id_sub_localFrame_range_orthogonal (h : IsFusionFrameSystem V v φ)
    {A_i : ι → ℝ} (hA_nonneg : ∀ i, 0 ≤ A_i i) (hA_bdd : BddAbove (Set.range A_i))
    (hS : frameOperatorCLM 𝕜 (globalFrame V v φ) =
      fusionFrameCLM V (fun i ↦ Real.sqrt (A_i i) * v i)) :
    Set.MapsTo
      (blockDiagCLM
        (fun i ↦ (A_i i : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
        (isCompletelyBounded_per_index_id_sub_localFrame h hA_nonneg hA_bdd))
      (LinearMap.range (fusionAnalysisCLM V v).toLinearMap)
      (LinearMap.range (fusionAnalysisCLM V v).toLinearMap)ᗮ := by
  rintro _ ⟨f, rfl⟩
  rw [SetLike.mem_coe, orthogonal_range_fusionAnalysisCLM, LinearMap.mem_ker, coe_coe]
  have hzero : (fusionFrameCLM V (fun i ↦ Real.sqrt (A_i i) * v i) -
      frameOperatorCLM 𝕜 (globalFrame V v φ)) f = 0 := by rw [hS, sub_self, zero_apply]
  rwa [per_index_fusionFrame_sub_globalFrame h hA_nonneg hA_bdd, comp_apply, comp_apply] at hzero

/-- If `S_{vφ} = S_W` for `W = (V_i, √A_i v_i)` with `0 ≤ A_i` and `BddAbove (range A_i)`, the
inner product `⟪⊕ᵢ (A_i • id - S_{φ^{(i)}}) y, z⟫` vanishes on `ran(C_V)`. -/
theorem inner_per_index_id_sub_localFrame_eq_zero_on_range (h : IsFusionFrameSystem V v φ)
    {A_i : ι → ℝ} (hA_nonneg : ∀ i, 0 ≤ A_i i) (hA_bdd : BddAbove (Set.range A_i))
    (hS : frameOperatorCLM 𝕜 (globalFrame V v φ) =
      fusionFrameCLM V (fun i ↦ Real.sqrt (A_i i) * v i))
    {y z : lp (fun i ↦ V i) 2} (hy : y ∈ LinearMap.range (fusionAnalysisCLM V v).toLinearMap)
    (hz : z ∈ LinearMap.range (fusionAnalysisCLM V v).toLinearMap) :
    ⟪blockDiagCLM
        (fun i ↦ (A_i i : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
        (isCompletelyBounded_per_index_id_sub_localFrame h hA_nonneg hA_bdd) y, z⟫_𝕜 = 0 :=
  inner_eq_zero_symm.mpr
    (mapsTo_per_index_id_sub_localFrame_range_orthogonal h hA_nonneg hA_bdd hS hy z hz)

/-- If `(V, v)` is a fusion Riesz basis and `S_{vφ} = A₀ • S_V` (`0 < A₀`), then
`⊕ᵢ (A₀ • id - S_{φ^{(i)}}) = 0` and every local frame `φ i` is `A₀`-tight. -/
theorem isTightFrame_of_isFusionRieszBasis_of_frameOperator_eq_smul
    (h : IsFusionFrameSystem V v φ) (hR : IsFusionRieszBasis V v) {A₀ : ℝ} (hA₀ : 0 < A₀)
    (hS : frameOperatorCLM 𝕜 (globalFrame V v φ) = (A₀ : 𝕜) • fusionFrameCLM V v) :
    blockDiagCLM (fun i ↦ (A₀ : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
        (isCompletelyBounded_smul_id_sub_localFrame h A₀) = 0 ∧
      ∀ i, IsTightFrame 𝕜 (φ i) A₀ := by
  classical
  have hblk : blockDiagCLM
      (fun i ↦ (A₀ : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
      (isCompletelyBounded_smul_id_sub_localFrame h A₀) = 0 := ContinuousLinearMap.ext fun y ↦ by
    have hy : y ∈ LinearMap.range (fusionAnalysisCLM V v).toLinearMap :=
      ⟨(fusionAnalysisEquiv hR).symm y, by
        rw [coe_coe, ← fusionAnalysisEquiv_apply hR, (fusionAnalysisEquiv hR).apply_symm_apply]⟩
    have hmem := mapsTo_smul_id_sub_localFrame_range_orthogonal h hS hy
    rw [SetLike.mem_coe, orthogonal_range_fusionAnalysisCLM, LinearMap.mem_ker, coe_coe,
      ← fusionSynthesisEquiv_apply hR] at hmem
    exact (fusionSynthesisEquiv hR).injective (by simpa using hmem)
  refine ⟨hblk, fun i ↦ (isTightFrame_iff_frameOperator_eq_smul
    (h.exists_localFrame_bounds i) hA₀).mpr (ContinuousLinearMap.ext fun x ↦ ?_)⟩
  have hx := congrArg (fun g : lp (fun j ↦ V j) 2 ↦ g i)
    (DFunLike.congr_fun hblk (lp.single 2 i x))
  simp only [blockDiagCLM_single, lp.single_apply_self, zero_apply, lp.coeFn_zero, Pi.zero_apply,
    sub_apply, sub_eq_zero] at hx
  exact hx.symm

/-- If `(V, v)` is a fusion Riesz basis and `S_{vφ} = S_V`, then `⊕ᵢ (id - S_{φ^{(i)}}) = 0` and
every local frame `φ i` is Parseval. -/
theorem isParsevalFrame_of_isFusionRieszBasis_of_frameOperator_eq
    (h : IsFusionFrameSystem V v φ) (hR : IsFusionRieszBasis V v)
    (hS : frameOperatorCLM 𝕜 (globalFrame V v φ) = fusionFrameCLM V v) :
    blockDiagCLM (fun i ↦ ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
        (isCompletelyBounded_id_sub_localFrame h) = 0 ∧
      ∀ i, IsParsevalFrame 𝕜 (φ i) := by
  have hS1 : frameOperatorCLM 𝕜 (globalFrame V v φ) = ((1 : ℝ) : 𝕜) • fusionFrameCLM V v := by
    rwa [RCLike.ofReal_one, one_smul]
  obtain ⟨hblk1, htight1⟩ :=
    isTightFrame_of_isFusionRieszBasis_of_frameOperator_eq_smul h hR zero_lt_one hS1
  have hcongr : blockDiagCLM (fun i ↦ ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
      (isCompletelyBounded_id_sub_localFrame h) = blockDiagCLM
        (fun i ↦ ((1 : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
        (isCompletelyBounded_smul_id_sub_localFrame h 1) :=
    blockDiagCLM_congr (funext fun i ↦ by rw [RCLike.ofReal_one, one_smul]) _ _
  exact ⟨hcongr.trans hblk1, fun i ↦ isParsevalFrame_iff.mpr (isTightFrame_iff.mp (htight1 i))⟩

/-- If `(V, v)` is a fusion Riesz basis and `S_{vφ} = S_W` for `W = (V_i, √A_i v_i)` with
`∀ i, 0 < A_i`, then `A_i • id - S_{φ^{(i)}} = 0` and `φ i` is `A_i`-tight for every `i`. -/
theorem isTightFrame_per_index_of_isFusionRieszBasis_of_frameOperator_eq
    (h : IsFusionFrameSystem V v φ) (hR : IsFusionRieszBasis V v)
    {A_i : ι → ℝ} (hA : ∀ i, 0 < A_i i)
    (hS : frameOperatorCLM 𝕜 (globalFrame V v φ) =
      fusionFrameCLM V (fun i ↦ Real.sqrt (A_i i) * v i)) :
    (∀ i, (A_i i : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i) = 0) ∧
      ∀ i, IsTightFrame 𝕜 (φ i) (A_i i) := by
  classical
  let w : ι → ℝ := fun i ↦ Real.sqrt (A_i i) * v i
  have hw_pos : ∀ i, 0 < w i := fun i ↦ mul_pos (Real.sqrt_pos.mpr (hA i)) (h.weight_pos i)
  have hUnit : IsUnit (fusionFrameCLM V w) := by
    rw [← hS, frameOperatorCLM_eq_gFrameCLM_local]
    exact isGFrame_iff_isUnit_gFrameCLM.mp
      (isGFrame_scalarGFamily_iff.mpr h.exists_isHilbertFrame_globalFrame)
  have hW : IsFusionFrame V w := (isFusionFrame_iff_isUnit_fusionFrameCLM hw_pos).mpr hUnit
  have hbi := (isFusionRieszBasis_iff_starProjection_ringInverse h.isFusionFrame).mp hR
  have hdiff : ∀ i, (A_i i : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) -
      frameOperatorCLM 𝕜 (φ i) = 0 := fun i ↦ ContinuousLinearMap.ext fun g ↦ by
    let f₀ : H := ((v i ^ 2 : ℝ) : 𝕜) • Ring.inverse (fusionFrameCLM V v) (g : H)
    have hproj : ∀ j : ι, (V j).starProjection f₀ = if j = i then (g : H) else 0 := fun j ↦ by
      have hbij := DFunLike.congr_fun (hbi j i) (g : H)
      simp only [smul_apply, comp_apply, Submodule.starProjection_eq_self_iff.mpr g.2] at hbij
      dsimp only [f₀]; rw [map_smul]
      rcases eq_or_ne j i with rfl | hji
      · simpa only [↓reduceIte, Submodule.starProjection_eq_self_iff.mpr g.2] using hbij
      · have h0 : ((v j ^ 2 : ℝ) : 𝕜) •
            (V j).starProjection (Ring.inverse (fusionFrameCLM V v) (g : H)) = 0 := by
          simpa only [hji, ↓reduceIte, zero_apply] using hbij
        have hvj : ((v j ^ 2 : ℝ) : 𝕜) ≠ 0 :=
          RCLike.ofReal_ne_zero.mpr (pow_ne_zero 2 (h.weight_pos j).ne')
        simp only [hji, ↓reduceIte, smul_eq_zero.mp h0 |>.resolve_left hvj, smul_zero]
    have horth : ∀ j : ι, (V j).orthogonalProjectionOnto f₀ =
        if hji : j = i then hji ▸ g else 0 := fun j ↦ Subtype.ext <| by
      rw [Submodule.coe_orthogonalProjectionOnto_apply, hproj j]
      split_ifs with hji <;> [subst hji; skip] <;> rfl
    have hsW := hasSum_fusionFrameCLM hW.isBesselFusionSequence f₀
    have hsW_term : (fun j ↦ ((w j ^ 2 : ℝ) : 𝕜) • (V j).starProjection f₀) =
        fun j ↦ if j = i then ((w i ^ 2 : ℝ) : 𝕜) • (g : H) else 0 := funext fun j ↦ by
      rw [hproj j]; split_ifs with hji
      · subst hji; rfl
      · rw [smul_zero]
    rw [hsW_term] at hsW
    have hSW_eq := hsW.unique (hasSum_ite_eq i (((w i ^ 2 : ℝ) : 𝕜) • (g : H)))
    have hsG := hasSum_fusionSynthesisCLM h.isFusionFrame.isBesselFusionSequence
      (localFrameBlockCLM h (fusionAnalysisCLM V v f₀))
    rw [show fusionSynthesisCLM V v (localFrameBlockCLM h (fusionAnalysisCLM V v f₀)) =
        frameOperatorCLM 𝕜 (globalFrame V v φ) f₀ by
      rw [frameOperatorCLM_globalFrame h, comp_apply, comp_apply]] at hsG
    have hsG_term : (fun j ↦ (v j : 𝕜) •
        ((localFrameBlockCLM h (fusionAnalysisCLM V v f₀) j : V j) : H)) =
        fun j ↦ if j = i then ((v i ^ 2 : ℝ) : 𝕜) • (frameOperatorCLM 𝕜 (φ i) g : H) else 0 :=
      funext fun j ↦ by
        rw [localFrameBlockCLM_apply,
          fusionAnalysisCLM_apply h.isFusionFrame.isBesselFusionSequence, horth j]
        split_ifs with hji
        · subst hji; rw [map_smul, Submodule.coe_smul_of_tower, smul_smul, ← RCLike.ofReal_mul, sq]
        · rw [smul_zero, map_zero, ZeroMemClass.coe_zero, smul_zero]
    rw [hsG_term] at hsG
    have hSG_eq := hsG.unique
      (hasSum_ite_eq i (((v i ^ 2 : ℝ) : 𝕜) • (frameOperatorCLM 𝕜 (φ i) g : H)))
    have heqH : ((v i ^ 2 : ℝ) : 𝕜) • (frameOperatorCLM 𝕜 (φ i) g : H) =
        ((v i ^ 2 : ℝ) : 𝕜) • ((A_i i : 𝕜) • (g : H)) := by
      rw [← hSG_eq, hS, hSW_eq]
      have hw_sq : w i ^ 2 = v i ^ 2 * A_i i := by
        dsimp only [w]; rw [mul_pow, Real.sq_sqrt (hA i).le, mul_comm]
      rw [hw_sq, RCLike.ofReal_mul, mul_smul]
    have hvi_ne : ((v i ^ 2 : ℝ) : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (pow_ne_zero 2 (h.weight_pos i).ne')
    have hval : frameOperatorCLM 𝕜 (φ i) g = (A_i i : 𝕜) • g :=
      Subtype.ext (smul_right_injective H hvi_ne heqH)
    simp [hval]
  exact ⟨hdiff, fun i ↦ (isTightFrame_iff_frameOperator_eq_smul
    (h.exists_localFrame_bounds i) (hA i)).mpr (sub_eq_zero.mp (hdiff i)).symm⟩

private lemma hasSum_localFrame_diff_on_subspace {A B c : ℝ}
    (h : IsFusionFrameSystemWithBounds V v φ A B)
    (hS : frameOperatorCLM 𝕜 (globalFrame V v φ) = (c : 𝕜) • fusionFrameCLM V v)
    (i₀ : ι) (g : V i₀) :
    let y : lp (fun i ↦ V i) 2 := fusionAnalysisCLM V v (g : H)
    HasSum (fun i ↦ c * ‖y i‖ ^ 2 - ∑' j, ‖⟪φ i j, y i⟫_𝕜‖ ^ 2) 0 ∧
      (c * ‖y i₀‖ ^ 2 - ∑' j, ‖⟪φ i₀ j, y i₀⟫_𝕜‖ ^ 2) =
        v i₀ ^ 2 * (c * ‖g‖ ^ 2 - ∑' j, ‖⟪φ i₀ j, g⟫_𝕜‖ ^ 2) := by
  intro y
  have hy : y ∈ LinearMap.range (fusionAnalysisCLM V v).toLinearMap := ⟨(g : H), rfl⟩
  have hinner := inner_smul_id_sub_localFrame_eq_zero_on_range h.isFusionFrameSystem hS hy hy
  set T := blockDiagCLM
    (fun i ↦ (c : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
    (isCompletelyBounded_smul_id_sub_localFrame h.isFusionFrameSystem c)
  have hs_inner : HasSum (fun i ↦ ⟪T y i, y i⟫_𝕜) 0 := by
    rw [← hinner, lp.inner_eq_tsum]; exact (lp.summable_inner (T y) y).hasSum
  have hs_re : HasSum (fun i ↦ RCLike.re ⟪T y i, y i⟫_𝕜) 0 := by
    simpa using RCLike.reCLM.hasSum hs_inner
  have hterm_eq : (fun i ↦ RCLike.re ⟪T y i, y i⟫_𝕜) =
      fun i ↦ c * ‖y i‖ ^ 2 - ∑' j, ‖⟪φ i j, y i⟫_𝕜‖ ^ 2 := funext fun i ↦ by
    have hre_frame : RCLike.re ⟪frameOperatorCLM 𝕜 (φ i) (y i), y i⟫_𝕜 =
        ∑' j, ‖⟪φ i j, y i⟫_𝕜‖ ^ 2 := by
      rw [frameOperatorCLM_eq_isBesselFamily_frameCLM (h.localFrame i).isBesselFamily,
        (h.localFrame i).isBesselFamily.re_inner_frameCLM_self]
    have hre_smul : RCLike.re ⟪(c : 𝕜) • y i, y i⟫_𝕜 = c * ‖y i‖ ^ 2 := by
      rw [inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
        ← RCLike.ofReal_mul, RCLike.ofReal_re]
    simp only [T, blockDiagCLM_apply, sub_apply, smul_apply, id_apply, inner_sub_left, map_sub,
      hre_smul, hre_frame]
  rw [hterm_eq] at hs_re; refine ⟨hs_re, ?_⟩
  have hyi₀ : y i₀ = (v i₀ : 𝕜) • g := by
    dsimp only [y]; rw [fusionAnalysisCLM_apply h.isFusionFrame.isBesselFusionSequence]
    exact congrArg ((v i₀ : 𝕜) • ·) (Subtype.ext <| by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_eq_self_iff.mpr g.2)
  have hpt : (fun j ↦ ‖⟪φ i₀ j, (v i₀ : 𝕜) • g⟫_𝕜‖ ^ 2) =
      fun j ↦ v i₀ ^ 2 * ‖⟪φ i₀ j, g⟫_𝕜‖ ^ 2 := funext fun j ↦ by
    rw [inner_smul_right, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
  rw [hyi₀, hpt, tsum_mul_left, norm_smul, mul_pow, RCLike.norm_ofReal, sq_abs]; ring

/-- If `h : IsFusionFrameSystemWithBounds V v φ A B` satisfies `S_{vφ} = A • S_V` at the common
local lower bound `A`, then `⊕ᵢ (A • id - S_{φ^{(i)}}) = 0` and every `φ i` is `A`-tight without
assuming a fusion Riesz basis. -/
theorem blockDiag_smul_id_sub_localFrame_eq_zero_of_lowerBound {A B : ℝ}
    (h : IsFusionFrameSystemWithBounds V v φ A B)
    (hS : frameOperatorCLM 𝕜 (globalFrame V v φ) = (A : 𝕜) • fusionFrameCLM V v) :
    blockDiagCLM (fun i ↦ (A : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
        (isCompletelyBounded_smul_id_sub_localFrame h.isFusionFrameSystem A) = 0 ∧
      ∀ i, IsTightFrame 𝕜 (φ i) A := by
  have hTight : ∀ i, IsTightFrame 𝕜 (φ i) A := fun i₀ ↦ by
    rw [isTightFrame_iff, isHilbertFrame_iff]
    refine ⟨h.lower_pos, le_rfl, fun g ↦ ?_⟩
    obtain ⟨_, _, hloc₀⟩ := isHilbertFrame_iff.mp (h.localFrame i₀)
    refine ⟨(hloc₀ g).1, (hloc₀ g).2.1, ?_⟩
    obtain ⟨hs, hi₀⟩ := hasSum_localFrame_diff_on_subspace h hS i₀ g
    have hs_neg : HasSum (fun i ↦ (∑' j, ‖⟪φ i j, fusionAnalysisCLM V v (g : H) i⟫_𝕜‖ ^ 2) -
        A * ‖fusionAnalysisCLM V v (g : H) i‖ ^ 2) 0 := by
      simpa only [neg_sub, neg_zero] using hs.neg
    have hi₀_le := le_hasSum hs_neg i₀ fun i _ ↦
      sub_nonneg.mpr ((isHilbertFrame_iff.mp (h.localFrame i)).2.2 _).2.1
    nlinarith [sq_pos_of_pos (h.weight_pos i₀)]
  refine ⟨ContinuousLinearMap.ext fun g ↦ lp.ext <| funext fun i ↦ ?_, hTight⟩
  have hSi := (isTightFrame_iff_frameOperator_eq_smul ⟨A, B, h.localFrame i⟩ h.lower_pos).mp
    (hTight i)
  simp [hSi]

/-- If `h : IsFusionFrameSystemWithBounds V v φ A B` satisfies `S_{vφ} = B • S_V` at the common
local upper bound `B`, then `⊕ᵢ (B • id - S_{φ^{(i)}}) = 0` and every `φ i` is `B`-tight without
assuming a fusion Riesz basis. -/
theorem blockDiag_smul_id_sub_localFrame_eq_zero_of_upperBound {A B : ℝ}
    (h : IsFusionFrameSystemWithBounds V v φ A B)
    (hS : frameOperatorCLM 𝕜 (globalFrame V v φ) = (B : 𝕜) • fusionFrameCLM V v) :
    blockDiagCLM (fun i ↦ (B : 𝕜) • ContinuousLinearMap.id 𝕜 (V i) - frameOperatorCLM 𝕜 (φ i))
        (isCompletelyBounded_smul_id_sub_localFrame h.isFusionFrameSystem B) = 0 ∧
      ∀ i, IsTightFrame 𝕜 (φ i) B := by
  have hTight : ∀ i, IsTightFrame 𝕜 (φ i) B := fun i₀ ↦ by
    rw [isTightFrame_iff, isHilbertFrame_iff]
    refine ⟨h.upper_pos, le_rfl, fun g ↦ ?_⟩
    obtain ⟨_, _, hloc₀⟩ := isHilbertFrame_iff.mp (h.localFrame i₀)
    refine ⟨(hloc₀ g).1, ?_, (hloc₀ g).2.2⟩
    obtain ⟨hs, hi₀⟩ := hasSum_localFrame_diff_on_subspace h hS i₀ g
    have hi₀_le := le_hasSum hs i₀ fun i _ ↦
      sub_nonneg.mpr ((isHilbertFrame_iff.mp (h.localFrame i)).2.2 _).2.2
    nlinarith [sq_pos_of_pos (h.weight_pos i₀)]
  refine ⟨ContinuousLinearMap.ext fun g ↦ lp.ext <| funext fun i ↦ ?_, hTight⟩
  have hSi := (isTightFrame_iff_frameOperator_eq_smul ⟨A, B, h.localFrame i⟩ h.upper_pos).mp
    (hTight i)
  simp [hSi]
end RangeOrthogonalityAndConverses

section Counterexample

private lemma isTightFrame_sqrt_smul_of_isParsevalFrame {E κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {b : κ → E}
    (hb : IsParsevalFrame ℂ b) {c : ℝ} (hc : 0 < c) :
    IsTightFrame ℂ (fun j ↦ ((Real.sqrt c : ℝ) : ℂ) • b j) c := by
  rw [isTightFrame_iff, isHilbertFrame_iff]
  obtain ⟨_, _, hbf⟩ := isHilbertFrame_iff.mp (isParsevalFrame_iff.mp hb)
  refine ⟨hc, le_rfl, fun g ↦ ?_⟩
  have hpt : (fun j ↦ ‖⟪((Real.sqrt c : ℝ) : ℂ) • b j, g⟫_ℂ‖ ^ 2) =
      fun j ↦ c * ‖⟪b j, g⟫_ℂ‖ ^ 2 := funext fun j ↦ by
    rw [inner_smul_left, norm_mul, mul_pow, RCLike.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc.le]
  have hsum_b : (∑' j, ‖⟪b j, g⟫_ℂ‖ ^ 2) = ‖g‖ ^ 2 :=
    le_antisymm (by simpa using (hbf g).2.2) (by simpa using (hbf g).2.1)
  rw [hpt]; refine ⟨((hbf g).1).mul_left c, ?_, ?_⟩ <;> rw [tsum_mul_left, hsum_b]

/-- There exists a fusion frame system `(V, v, φ)` on `EuclideanSpace ℂ (Fin 2)` with common
bounds `(1 / 2, 3 / 2)` where `φ 0` is `(3 / 2)`-tight and `φ 1` is `(1 / 2)`-tight, such that
`S_{vφ} = S_V = (1 : ℂ) • S_V` and `S_{vφ} = S_W` for `A_i = (5 / 4, 3 / 4)`, yet neither
`⊕ᵢ (id - S_{φ^{(i)}})` nor `⊕ᵢ (A_i • id - S_{φ^{(i)}})` vanishes on `ran(C_V)` and `φ 0` is not
Parseval. -/
theorem exists_fusionFrameSystem_frameOperator_eq_not_zero_on_range :
    ∃ (V : Fin 2 → Submodule ℂ (EuclideanSpace ℂ (Fin 2)))
      (_ : ∀ i, CompleteSpace (V i)) (v : Fin 2 → ℝ) (J : Fin 2 → Type)
      (φ : ∀ i, J i → V i) (hSysB : IsFusionFrameSystemWithBounds V v φ (1 / 2) (3 / 2)),
      IsTightFrame ℂ (φ 0) (3 / 2) ∧ IsTightFrame ℂ (φ 1) (1 / 2) ∧
      frameOperatorCLM ℂ (globalFrame V v φ) = fusionFrameCLM V v ∧
      frameOperatorCLM ℂ (globalFrame V v φ) = (1 : ℂ) • fusionFrameCLM V v ∧
      (∃ y ∈ LinearMap.range (fusionAnalysisCLM V v).toLinearMap,
        blockDiagCLM (fun i ↦ ContinuousLinearMap.id ℂ (V i) - frameOperatorCLM ℂ (φ i))
          (isCompletelyBounded_id_sub_localFrame hSysB.isFusionFrameSystem) y ≠ 0) ∧
      ¬ IsParsevalFrame ℂ (φ 0) ∧
      let A_i : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 / 4 else 3 / 4
      (∀ i, 0 < A_i i) ∧
        frameOperatorCLM ℂ (globalFrame V v φ) =
          fusionFrameCLM V (fun i ↦ Real.sqrt (A_i i) * v i) ∧
        ∃ y ∈ LinearMap.range (fusionAnalysisCLM V v).toLinearMap,
          blockDiagCLM
            (fun i ↦ (A_i i : ℂ) • ContinuousLinearMap.id ℂ (V i) - frameOperatorCLM ℂ (φ i))
            (isCompletelyBounded_per_index_id_sub_localFrame_abs hSysB.isFusionFrameSystem
              (Set.finite_range _).bddAbove) y ≠ 0 := by
  let H := EuclideanSpace ℂ (Fin 2)
  let V : Fin 2 → Submodule ℂ H := fun _ ↦ ⊤
  let v : Fin 2 → ℝ := fun _ ↦ 1
  let eTop : (⊤ : Submodule ℂ H) ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofTop H ⊤ rfl
  let b : Fin 2 → (⊤ : Submodule ℂ H) := fun j ↦ eTop.symm (EuclideanSpace.basisFun (Fin 2) ℂ j)
  let φ : ∀ i, (fun _ : Fin 2 ↦ Fin 2) i → V i := fun i j ↦
    if i = 0 then ((Real.sqrt (3 / 2) : ℝ) : ℂ) • b j else ((Real.sqrt (1 / 2) : ℝ) : ℂ) • b j
  have hV_tight : IsTightFusionFrameWithBound V v 2 :=
    isTightFusionFrameWithBound_iff.mpr <| isFusionFrameWithBounds_iff.mpr
      ⟨fun _ ↦ zero_lt_one, by norm_num, le_rfl, fun f ↦ by
        have hsum : (∑' i : Fin 2, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) = 2 * ‖f‖ ^ 2 := by
          rw [tsum_fintype, Fin.sum_univ_two]
          simp only [V, v, Submodule.starProjection_top, id_apply, one_pow, one_mul]; ring
        exact ⟨Summable.of_finite, hsum.ge, hsum.le⟩⟩
  have hV : IsFusionFrame V v := hV_tight.isFusionFrame
  have hSV : fusionFrameCLM V v = ((2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H :=
    (hV.isTightFusionFrameWithBound_iff_fusionFrameCLM_eq_smul (by norm_num)).mp hV_tight
  have hb_parseval : IsParsevalFrame ℂ b := by
    rw [isParsevalFrame_iff, ← isHilbertFrame_map_linearIsometryEquiv_iff (e := eTop),
      show (fun j ↦ eTop (b j)) = (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis from
        funext fun j ↦ by simp [b]]
    exact isParsevalFrame_iff.mp (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis.isParsevalFrame
  have hφ0 : IsTightFrame ℂ (φ 0) (3 / 2) := by
    simpa only [φ, Fin.isValue, ↓reduceIte] using
      isTightFrame_sqrt_smul_of_isParsevalFrame hb_parseval (by norm_num)
  have hφ1 : IsTightFrame ℂ (φ 1) (1 / 2) := by
    simpa only [φ, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte] using
      isTightFrame_sqrt_smul_of_isParsevalFrame hb_parseval (by norm_num)
  have hSysB : IsFusionFrameSystemWithBounds V v φ (1 / 2) (3 / 2) :=
    isFusionFrameSystemWithBounds_iff.mpr ⟨hV, by norm_num, by norm_num, fun i ↦ by
      fin_cases i
      · exact IsHilbertFrame.mono (isTightFrame_iff.mp hφ0) (by norm_num) (by norm_num) le_rfl
      · exact IsHilbertFrame.mono (isTightFrame_iff.mp hφ1) (by norm_num) le_rfl (by norm_num)⟩
  let hSys : IsFusionFrameSystem V v φ := hSysB.isFusionFrameSystem
  have hS0 : frameOperatorCLM ℂ (φ 0) = ((3 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (V 0) :=
    (isTightFrame_iff_frameOperator_eq_smul (hSys.exists_localFrame_bounds 0)
      (show (0 : ℝ) < 3 / 2 by norm_num)).mp hφ0
  have hS1 : frameOperatorCLM ℂ (φ 1) = ((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (V 1) :=
    (isTightFrame_iff_frameOperator_eq_smul (hSys.exists_localFrame_bounds 1)
      (show (0 : ℝ) < 1 / 2 by norm_num)).mp hφ1
  have hSg : frameOperatorCLM ℂ (globalFrame V v φ) =
      ((2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H := ContinuousLinearMap.ext fun f ↦ by
    have hs := hasSum_fusionSynthesisCLM hV.isBesselFusionSequence
      (localFrameBlockCLM hSys (fusionAnalysisCLM V v f))
    rw [show fusionSynthesisCLM V v (localFrameBlockCLM hSys (fusionAnalysisCLM V v f)) =
        frameOperatorCLM ℂ (globalFrame V v φ) f by
      rw [frameOperatorCLM_globalFrame hSys, comp_apply, comp_apply]] at hs
    rw [← hs.tsum_eq, tsum_fintype, Fin.sum_univ_two]
    simp only [Fin.isValue, localFrameBlockCLM_apply,
      fusionAnalysisCLM_apply hV.isBesselFusionSequence, hS0, hS1, v, V, RCLike.ofReal_one,
      one_smul, smul_apply, id_apply, Submodule.coe_smul_of_tower,
      Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_top]
    rw [← add_smul]; congr 1; norm_num
  have hSg_eq_SV : frameOperatorCLM ℂ (globalFrame V v φ) = fusionFrameCLM V v :=
    hSg.trans hSV.symm
  let e₀ : H := EuclideanSpace.basisFun (Fin 2) ℂ 0
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)
  let y₀ : lp (fun i ↦ V i) 2 := fusionAnalysisCLM V v e₀
  have hy₀_mem : y₀ ∈ LinearMap.range (fusionAnalysisCLM V v).toLinearMap := ⟨e₀, rfl⟩
  have hy₀_zero : ((y₀ 0 : V 0) : H) = e₀ := by
    dsimp only [y₀]
    rw [fusionAnalysisCLM_apply hV.isBesselFusionSequence, Submodule.coe_smul_of_tower,
      Submodule.coe_orthogonalProjectionOnto_apply]
    simp [V, v, Submodule.starProjection_top]
  have hne_part1 : blockDiagCLM (fun i ↦ ContinuousLinearMap.id ℂ (V i) - frameOperatorCLM ℂ (φ i))
      (isCompletelyBounded_id_sub_localFrame hSys) y₀ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun x : V 0 ↦ (x : H))
      (congrArg (fun z : lp (fun i ↦ V i) 2 ↦ z 0) h0)
    simp only [Fin.isValue, blockDiagCLM_apply, sub_apply, id_apply, hS0, smul_apply,
      lp.coeFn_zero, Pi.zero_apply, AddSubgroupClass.coe_sub, Submodule.coe_smul_of_tower,
      ZeroMemClass.coe_zero, hy₀_zero] at hc
    have hc' : ((-1 / 2 : ℂ)) • e₀ = 0 := by
      have hsub : (1 : ℂ) • e₀ - ((3 / 2 : ℝ) : ℂ) • e₀ = 0 := by simpa using hc
      rw [← sub_smul] at hsub; convert hsub using 2; norm_num
    exact he₀_ne ((smul_eq_zero.mp hc').resolve_left (by norm_num))
  have hnot_parseval : ¬ IsParsevalFrame ℂ (φ 0) := fun hp ↦ by
    have hb0_norm : ‖b 0‖ = 1 := by simpa only [b, LinearIsometryEquiv.norm_map] using he₀_norm
    have hupper := ((isHilbertFrame_iff.mp (isParsevalFrame_iff.mp hp)).2.2 (b 0)).2.2
    have hlower := ((isHilbertFrame_iff.mp (isTightFrame_iff.mp hφ0)).2.2 (b 0)).2.1
    rw [hb0_norm, one_pow, mul_one] at hupper hlower; linarith
  let A_i : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 / 4 else 3 / 4
  have hA_pos : ∀ i, 0 < A_i i := fun i ↦ by fin_cases i <;> norm_num [A_i]
  have hW_tight : IsTightFusionFrameWithBound V (fun i ↦ Real.sqrt (A_i i) * v i) 2 :=
    isTightFusionFrameWithBound_iff.mpr <| isFusionFrameWithBounds_iff.mpr
      ⟨fun i ↦ mul_pos (Real.sqrt_pos.mpr (hA_pos i)) zero_lt_one, by norm_num, le_rfl, fun f ↦ by
        have hsum : (∑' i : Fin 2, (Real.sqrt (A_i i) * v i) ^ 2 * ‖(V i).starProjection f‖ ^ 2) =
            2 * ‖f‖ ^ 2 := by
          rw [tsum_fintype, Fin.sum_univ_two]
          simp only [Fin.isValue, V, v, A_i, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
            Submodule.starProjection_top, id_apply, mul_one,
            Real.sq_sqrt (show (0 : ℝ) ≤ 5 / 4 by norm_num),
            Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 4 by norm_num)]; ring
        exact ⟨Summable.of_finite, hsum.ge, hsum.le⟩⟩
  have hSW : fusionFrameCLM V (fun i ↦ Real.sqrt (A_i i) * v i) =
      ((2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H :=
    (hW_tight.isFusionFrame.isTightFusionFrameWithBound_iff_fusionFrameCLM_eq_smul
      (by norm_num)).mp hW_tight
  have hne_part3 : blockDiagCLM
      (fun i ↦ (A_i i : ℂ) • ContinuousLinearMap.id ℂ (V i) - frameOperatorCLM ℂ (φ i))
      (isCompletelyBounded_per_index_id_sub_localFrame_abs hSys (Set.finite_range _).bddAbove)
      y₀ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun x : V 0 ↦ (x : H))
      (congrArg (fun z : lp (fun i ↦ V i) 2 ↦ z 0) h0)
    simp only [Fin.isValue, blockDiagCLM_apply, sub_apply, smul_apply, id_apply, hS0,
      lp.coeFn_zero, Pi.zero_apply, AddSubgroupClass.coe_sub, Submodule.coe_smul_of_tower,
      ZeroMemClass.coe_zero, hy₀_zero, A_i, ↓reduceIte] at hc
    rw [← sub_smul] at hc
    exact he₀_ne ((smul_eq_zero.mp hc).resolve_left (by norm_num))
  exact ⟨V, inferInstance, v, fun _ ↦ Fin 2, φ, hSysB, hφ0, hφ1, hSg_eq_SV, by simp [hSg_eq_SV],
    ⟨y₀, hy₀_mem, hne_part1⟩, hnot_parseval, hA_pos, hSg.trans hSW.symm, ⟨y₀, hy₀_mem, hne_part3⟩⟩

end Counterexample

end Papers.arxiv_2303_15129

end
