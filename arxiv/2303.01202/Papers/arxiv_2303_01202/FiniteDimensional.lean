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
public import Papers.arxiv_2303_01202.OperatorRepresentations
public import Papers.arxiv_2303_01202.SpecialDuals
import PaperLib.Analysis.InnerProductSpace.BlockOperator
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Finite Fusion Frames, Condition Numbers, and the Frame Algorithm

Formalization of Section 7 (`Finite fusion frames`) and the mathematical formulations of Section 8
(`Reproducible research implementations`) of *A Survey of Fusion Frames in Hilbert Spaces*
(`arXiv:2303.01202v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- Two-subspace orthogonal decomposition `(U, Uᗮ)` on general Hilbert spaces:
  `orthogonalPairSubspaces`, `isOrthonormalFusionBasis_orthogonalPairSubspaces`,
  `isParsevalFusionFrame_orthogonalPairSubspaces`.
- Finite-index Bessel fusion sequences, unit-sphere minimum energy, and finite-dimensional
  characterizations of fusion frames and fusion Riesz bases:
  `isBesselFusionSeq_of_fintype`, `finiteFusionEnergy`,
  `exists_isMinOn_unitSphere_finiteFusionEnergy`, `isFusionFrame_iff_iSup_eq_top`,
  `isFusionFrame_iff_of_pos_weights`, `isFusionRieszBasis_iff_ne_bot_and_iSup_and_sum_finrank`,
  `isFusionRieszBasis_iff_iSup_and_sum_finrank_of_ne_bot`,
  `exists_iSup_eq_top_sum_finrank_eq_not_isFusionRieszBasis`.
- Self-adjoint idempotent operator characterization and Parseval dimension-trace specialization:
  `hasOrthogonalProjection_range_of_idempotent`,
  `starProjection_range_eq_of_idempotent_selfAdjoint`,
  `fusionFrameCLM_range_eq_sum`, `isFusionFrame_range_iff_isStrictlyPositive_sum`,
  `parseval_fusionFrame_finrank_sum`.
- Optimal fusion frame bounds and spectral condition number of `S_V`:
  `optimalLowerFusionBound`, `optimalUpperFusionBound`, `spectralConditionNumber`,
  `isFusionFrameWithBounds_optimal`, `optimalLowerFusionBound_eq_min_eigenvalue`,
  `optimalUpperFusionBound_eq_max_eigenvalue`, `spectralConditionNumber_fusionFrameCLM`.
- Richardson iteration (`frame algorithm`) for inverting `S_V` on general complete Hilbert spaces:
  `fusionFrameIter`, `sub_fusionFrameIter_eq_pow`, `opNorm_one_sub_relax_fusionFrameCLM_le`,
  `norm_sub_fusionFrameIter_le`, `tendsto_norm_sub_fusionFrameIter`, `tendsto_fusionFrameIter`.
- Section 8 mathematical formulations: local canonical-dual orthogonal projection formula
  (`hasSum_localCanonicalDual_starProjection`), explicit `ℝ³` two-plane projection example
  (`example_r3_uniformFusionFrameSystem_projections`), and region-selected mixed frame systems
  (`isFusionFrameSystem_regionSubfamily_iff`).

## Source correspondence

Corresponds to `Main.tex:2593-3050` (Sections 7–8) of `Main.tex`
(`arXiv:2303.01202v1`):
- Two-subspace `(V, Vᗮ)` example (`Main.tex:2601`)
- Eq. `\eqref{lower}` and Proposition `\ref{finite1}` (`Main.tex:2613-2631`)
- Remark (b) on self-adjoint idempotents (`Main.tex:2640`)
- Tight fusion frame dimension-trace proposition (`Main.tex:2645-2653`, proved as
  `tight_fusionFrame_finrank_sum` in `OperatorRepresentations` with Parseval corollary here)
- Lemma `\ref{num1}` (`Main.tex:2664-2670`)
- Lemma `\ref{num2}` (`Main.tex:2675-2703`)
- Eq. `\eqref{eq:proj}`, Figure `\ref{fig_projection}` `ℝ³` calculation, and
  Eq. `\eqref{eq:fusiontf1}` (`Main.tex:2849-2990`).

## Formalization Notes

- In Proposition `\ref{finite1}`(ii) (`Main.tex:2629`), Definition `\ref{DefFRB}` requires each
  subspace in a fusion Riesz basis to be non-trivial (`V_i ≠ {0}`), whereas adjoining a zero
  subspace `V_2 = {0}` preserves both `span ⋃_i V_i = H^L` and `∑_i dim(V_i) = L` while violating
  `V_i ≠ {0}` (`exists_iSup_eq_top_sum_finrank_eq_not_isFusionRieszBasis`). We prove both the
  unconditional characterization `isFusionRieszBasis_iff_ne_bot_and_iSup_and_sum_finrank` and the
  specialization `isFusionRieszBasis_iff_iSup_and_sum_finrank_of_ne_bot` under `∀ i, V i ≠ ⊥`.
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2303_01202

/-! ### Orthogonal Complement Pair on General Hilbert Spaces -/

section OrthogonalPair

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Two-element family `(U, Uᗮ)` indexed by `Fin 2` (`0 ↦ U`, `1 ↦ Uᗮ`). -/
@[expose]
def orthogonalPairSubspaces (U : Submodule 𝕜 H) : Fin 2 → Submodule 𝕜 H :=
  Fin.cases U (fun _ ↦ Uᗮ)

/-- Evaluation of `orthogonalPairSubspaces` at `0`. -/
@[simp] theorem orthogonalPairSubspaces_zero (U : Submodule 𝕜 H) :
    orthogonalPairSubspaces U 0 = U := rfl

/-- Evaluation of `orthogonalPairSubspaces` at `1`. -/
@[simp] theorem orthogonalPairSubspaces_one (U : Submodule 𝕜 H) :
    orthogonalPairSubspaces U 1 = Uᗮ := rfl

/-- Orthogonal projection instance for each component of `(U, Uᗮ)` on a complete Hilbert space. -/
instance instHasOrthogonalProjectionOrthogonalPair [CompleteSpace H] (U : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] :
    ∀ i : Fin 2, (orthogonalPairSubspaces U i).HasOrthogonalProjection := fun i ↦ by
  fin_cases i
  · change U.HasOrthogonalProjection
    exact inferInstance
  · change Uᗮ.HasOrthogonalProjection
    have : CompleteSpace ↥Uᗮ := (Submodule.isClosed_orthogonal U).completeSpace_coe
    exact inferInstance

/-- On any complete Hilbert space `H`, `(U, Uᗮ)` forms an orthonormal fusion basis. -/
theorem isOrthonormalFusionBasis_orthogonalPairSubspaces [CompleteSpace H]
    (U : Submodule 𝕜 H) [U.HasOrthogonalProjection] :
    IsOrthonormalFusionBasis (orthogonalPairSubspaces U) := by
  refine isOrthonormalFusionBasis_iff.mpr ⟨fun i j hij ↦ ?_, fun f ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact U.isOrtho_orthogonal_right
    · exact U.isOrtho_orthogonal_right.symm
    · exact (hij rfl).elim
  · have h := hasSum_fintype (fun i ↦ (orthogonalPairSubspaces U i).starProjection f)
    have heq : (orthogonalPairSubspaces U 0).starProjection f +
        (orthogonalPairSubspaces U 1).starProjection f = f :=
      U.starProjection_add_starProjection_orthogonal f
    rwa [Fin.sum_univ_two, heq] at h

/-- On any complete Hilbert space `H`, `(U, Uᗮ)` with unit weights `1` is a Parseval fusion
frame. -/
theorem isParsevalFusionFrame_orthogonalPairSubspaces [CompleteSpace H]
    (U : Submodule 𝕜 H) [U.HasOrthogonalProjection] :
    IsParsevalFusionFrame (orthogonalPairSubspaces U) (fun _ ↦ 1) := by
  refine isParsevalFusionFrame_iff.mpr (isFusionFrameWithBounds_iff.mpr
    ⟨fun _ ↦ zero_lt_one, InnerProductSpace.isGFrameWithBounds_iff.mpr
      ⟨zero_lt_one, le_rfl, fun f ↦ ⟨(hasSum_fintype _).summable, ?_, ?_⟩⟩⟩)
  · have hsum : (∑' i : Fin 2, ‖FusionFrame.fusionGFamily (orthogonalPairSubspaces U)
        (fun _ ↦ 1) i f‖ ^ 2) = ‖f‖ ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_two]
      simp only [FusionFrame.fusionGFamily_apply, RCLike.ofReal_one, one_smul]
      change ‖U.starProjection f‖ ^ 2 + ‖Uᗮ.starProjection f‖ ^ 2 = ‖f‖ ^ 2
      have horth : ⟪U.starProjection f, Uᗮ.starProjection f⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal U (Uᗮ.starProjection f)).mp
          (Uᗮ.starProjection_apply_mem f) _ (U.starProjection_apply_mem f)
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (U.starProjection f) (Uᗮ.starProjection f) horth
      rw [U.starProjection_add_starProjection_orthogonal f] at hpyth
      linarith
    linarith
  · have hsum : (∑' i : Fin 2, ‖FusionFrame.fusionGFamily (orthogonalPairSubspaces U)
        (fun _ ↦ 1) i f‖ ^ 2) = ‖f‖ ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_two]
      simp only [FusionFrame.fusionGFamily_apply, RCLike.ofReal_one, one_smul]
      change ‖U.starProjection f‖ ^ 2 + ‖Uᗮ.starProjection f‖ ^ 2 = ‖f‖ ^ 2
      have horth : ⟪U.starProjection f, Uᗮ.starProjection f⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal U (Uᗮ.starProjection f)).mp
          (Uᗮ.starProjection_apply_mem f) _ (U.starProjection_apply_mem f)
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (U.starProjection f) (Uᗮ.starProjection f) horth
      rw [U.starProjection_add_starProjection_orthogonal f] at hpyth
      linarith
    linarith

end OrthogonalPair

/-! ### Finite-Dimensional Characterizations of Fusion Frames and Fusion Riesz Bases -/

section FiniteDimensionalCharacterizations

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Weighted projection energy `∑ i, v_i ^ 2 * ‖π_{V_i} f‖ ^ 2` of a finitely indexed family. -/
@[expose]
def finiteFusionEnergy [Fintype I] (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) (f : H) : ℝ :=
  ∑ i : I, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2

/-- Definitional formula for `finiteFusionEnergy`. -/
@[simp] theorem finiteFusionEnergy_apply [Fintype I] (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) (f : H) :
    finiteFusionEnergy V v f = ∑ i : I, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 := rfl

private lemma continuous_sum_univ_fd {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦
    Finset.induction_on s continuous_const fun i s hi ih ↦ by
      have hadd : (fun x ↦ ∑ j ∈ insert i s, f j x) = f i + fun x ↦ ∑ j ∈ s, f j x :=
        funext fun x ↦ Finset.sum_insert hi
      rw [hadd]; exact (hf i).add ih
  exact this Finset.univ

/-- Continuity of `finiteFusionEnergy`. -/
theorem continuous_finiteFusionEnergy [Fintype I] (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) :
    Continuous (finiteFusionEnergy V v) :=
  continuous_sum_univ_fd fun i ↦
    continuous_const.mul (((V i).starProjection.continuous.norm).pow 2)

private lemma finiteFusionEnergy_smul [Fintype I] (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) (c : 𝕜) (f : H) :
    finiteFusionEnergy V v (c • f) = ‖c‖ ^ 2 * finiteFusionEnergy V v f := by
  simp only [finiteFusionEnergy_apply, map_smul, norm_smul, mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Every finitely indexed subspace family with positive weights `v_i > 0` is a Bessel fusion
sequence with bound `max 1 (∑ i, v_i ^ 2)`. -/
theorem isBesselFusionSeq_of_fintype [Finite I] (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} (hv : ∀ i, 0 < v i) :
    IsBesselFusionSeq V v := by
  cases nonempty_fintype I
  refine isBesselFusionSeq_iff.mpr ⟨max 1 (∑ i : I, v i ^ 2), isBesselFusionSeqWithBound_iff.mpr
    ⟨lt_max_of_lt_left zero_lt_one, hv,
      InnerProductSpace.isGBesselWithBound_iff.mpr ⟨(lt_max_of_lt_left zero_lt_one).le,
        fun f ↦ ⟨(hasSum_fintype _).summable, ?_⟩⟩⟩⟩
  rw [tsum_fintype]
  have hle1 : (∑ i : I, ‖FusionFrame.fusionGFamily V v i f‖ ^ 2) ≤
      (∑ i : I, v i ^ 2) * ‖f‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [FusionFrame.fusionGFamily_apply, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((V i).norm_starProjection_apply_le f) 2)
      (sq_nonneg (v i))
  exact hle1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖f‖))

/-- On a nontrivial finite-dimensional Hilbert space, `finiteFusionEnergy V v` attains its minimum
on the compact unit sphere `Metric.sphere (0 : H) 1`. -/
theorem exists_isMinOn_unitSphere_finiteFusionEnergy [FiniteDimensional 𝕜 H] [Nontrivial H]
    [Fintype I] (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) :
    ∃ u₀ ∈ Metric.sphere (0 : H) 1,
      IsMinOn (finiteFusionEnergy V v) (Metric.sphere (0 : H) 1) u₀ := by
  have : ProperSpace H := FiniteDimensional.proper_rclike 𝕜 H
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hne : (Metric.sphere (0 : H) 1).Nonempty := by
    refine ⟨(‖x‖⁻¹ : 𝕜) • x, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
  exact (isCompact_sphere (0 : H) 1).exists_isMinOn hne
    (continuous_finiteFusionEnergy V v).continuousOn

private lemma topologicalClosure_eq_self_of_finiteDimensional [FiniteDimensional 𝕜 H]
    (W : Submodule 𝕜 H) : W.topologicalClosure = W :=
  SetLike.ext' (Submodule.isClosed_of_finiteDimensional W).closure_eq

/-- On a finite-dimensional Hilbert space `H` over a finite index set `I` with positive weights
`v_i > 0`, `(V, v)` is a fusion frame for `H` if and only if `⨆ i, V i = ⊤`. -/
theorem isFusionFrame_iff_iSup_eq_top [FiniteDimensional 𝕜 H] [Finite I]
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hv : ∀ i, 0 < v i) :
    IsFusionFrame V v ↔ ⨆ i, V i = ⊤ := by
  cases nonempty_fintype I
  have : CompleteSpace H := FiniteDimensional.completeSpace 𝕜 H
  refine ⟨fun hV ↦ ?_, fun hsup ↦ ?_⟩
  · have hcl := hV.closure_iSup_eq_top
    rwa [topologicalClosure_eq_self_of_finiteDimensional] at hcl
  · by_cases hnt : Nontrivial H
    · obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := exists_isMinOn_unitSphere_finiteFusionEnergy V v
      have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
      set A := finiteFusionEnergy V v u₀
      have hA_nonneg : 0 ≤ A :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hA_ne : A ≠ 0 := fun hA0 ↦ by
        have hall0 : ∀ i : I, v i ^ 2 * ‖(V i).starProjection u₀‖ ^ 2 = 0 := fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun j _ ↦ mul_nonneg (sq_nonneg (v j)) (sq_nonneg _))).mp hA0 i (Finset.mem_univ i)
        have horth_i : ∀ i : I, V i ≤ (𝕜 ∙ u₀)ᗮ := fun i w hw ↦ by
          have hp0 : (V i).starProjection u₀ = 0 := by
            have hsq0 := (mul_eq_zero.mp (hall0 i)).resolve_left (pow_ne_zero 2 (hv i).ne')
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
          have hu_orth : u₀ ∈ (V i)ᗮ := (V i).starProjection_apply_eq_zero_iff.mp hp0
          rw [Submodule.mem_orthogonal]
          intro z hz
          rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
          rw [inner_smul_left,
            inner_eq_zero_symm.mp ((Submodule.mem_orthogonal (V i) u₀).mp hu_orth w hw), mul_zero]
        have htop_le : (⊤ : Submodule 𝕜 H) ≤ (𝕜 ∙ u₀)ᗮ := hsup ▸ iSup_le horth_i
        have hu₀_orth := (Submodule.mem_orthogonal (𝕜 ∙ u₀) u₀).mp
          (htop_le Submodule.mem_top) u₀ (Submodule.mem_span_singleton_self u₀)
        have hu₀_zero : u₀ = 0 := inner_self_eq_zero.mp hu₀_orth
        rw [hu₀_zero, norm_zero] at hu₀_norm
        exact zero_ne_one hu₀_norm
      have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg hA_ne.symm
      set B := max A (∑ i : I, v i ^ 2)
      refine isFusionFrame_iff.mpr ⟨A, B, isFusionFrameWithBounds_iff.mpr ⟨hv,
        InnerProductSpace.isGFrameWithBounds_iff.mpr
          ⟨hA_pos, le_max_left _ _, fun f ↦ ⟨(hasSum_fintype _).summable, ?_, ?_⟩⟩⟩⟩
      · rw [tsum_fintype]
        have heq : (∑ i : I, ‖FusionFrame.fusionGFamily V v i f‖ ^ 2) = finiteFusionEnergy V v f :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [FusionFrame.fusionGFamily_apply, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
        rw [heq]
        by_cases hf : f = 0
        · simp [hf, finiteFusionEnergy]
        · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
          let u : H := (‖f‖⁻¹ : 𝕜) • f
          have hu_sp : u ∈ Metric.sphere (0 : H) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal,
              abs_of_pos hf_pos, inv_mul_cancel₀ hf_pos.ne']
          have hmin_u : A ≤ finiteFusionEnergy V v u := isMinOn_iff.mp hu₀_min u hu_sp
          rw [finiteFusionEnergy_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hf_pos,
            inv_pow] at hmin_u
          have hmul := mul_le_mul_of_nonneg_right hmin_u (sq_nonneg ‖f‖)
          rwa [inv_mul_eq_div, div_mul_cancel₀ _ (pow_ne_zero 2 hf_pos.ne')] at hmul
      · rw [tsum_fintype]
        have hle1 : (∑ i : I, ‖FusionFrame.fusionGFamily V v i f‖ ^ 2) ≤
            (∑ i : I, v i ^ 2) * ‖f‖ ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [FusionFrame.fusionGFamily_apply, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) ((V i).norm_starProjection_apply_le f) 2)
            (sq_nonneg (v i))
        exact hle1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖f‖))
    · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
      refine isFusionFrame_iff.mpr ⟨1, 1, isFusionFrameWithBounds_iff.mpr ⟨hv,
        InnerProductSpace.isGFrameWithBounds_iff.mpr
          ⟨zero_lt_one, le_rfl, fun f ↦ ⟨(hasSum_fintype _).summable, ?_, ?_⟩⟩⟩⟩ <;>
      · rw [Subsingleton.elim f 0]
        simp

/-- Weight independence of the fusion frame property in finite dimension for positive weights. -/
theorem isFusionFrame_iff_of_pos_weights [FiniteDimensional 𝕜 H] [Finite I]
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v w : I → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    IsFusionFrame V v ↔ IsFusionFrame V w := by
  rw [isFusionFrame_iff_iSup_eq_top hv, isFusionFrame_iff_iSup_eq_top hw]

/-- Unconditional finite-dimensional characterization of fusion Riesz bases: for `v_i > 0`,
`(V, v)` is a fusion Riesz basis for `H` if and only if every `V_i` is non-trivial (`V_i ≠ ⊥`),
`⨆ i, V i = ⊤`, and `∑ i, finrank 𝕜 (V i) = finrank 𝕜 H`. -/
theorem isFusionRieszBasis_iff_ne_bot_and_iSup_and_sum_finrank [FiniteDimensional 𝕜 H] [Fintype I]
    {V : I → Submodule 𝕜 H} {v : I → ℝ} (hv : ∀ i, 0 < v i) :
    IsFusionRieszBasis V v ↔
      (∀ i, V i ≠ ⊥) ∧ ⨆ i, V i = ⊤ ∧
        (∑ i : I, Module.finrank 𝕜 ↥(V i)) = Module.finrank 𝕜 H := by
  let L : (Π i : I, ↥(V i)) →ₗ[𝕜] H :=
    { toFun := fun f ↦ ∑ i : I, (v i : 𝕜) • (f i : H)
      map_add' := fun f g ↦ by simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_comm] }
  have hrng_L : LinearMap.range L = ⨆ i : I, V i := by
    refine le_antisymm ?_ (iSup_le fun i x hx ↦ ?_)
    · rintro _ ⟨f, rfl⟩
      exact Submodule.sum_mem (⨆ j : I, V j) fun i _ ↦
        le_iSup V i ((V i).smul_mem _ (f i).2)
    · classical
      let f : Π j : I, ↥(V j) := Pi.single i ⟨((v i)⁻¹ : 𝕜) • x, (V i).smul_mem _ hx⟩
      refine ⟨f, ?_⟩
      change (∑ j : I, (v j : 𝕜) • (f j : H)) = x
      rw [Fintype.sum_eq_single i fun j hji ↦ by simp [f, Pi.single_eq_of_ne hji]]
      simp only [f, Pi.single_eq_same, Submodule.coe_mk, smul_smul]
      have hv0 : (v i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hv i).ne'
      rw [mul_inv_cancel₀ hv0, one_smul]
  have hdim_pi : Module.finrank 𝕜 (Π i : I, ↥(V i)) = ∑ i : I, Module.finrank 𝕜 ↥(V i) :=
    Module.finrank_pi_fintype 𝕜
  refine ⟨fun hRB ↦ ?_, fun ⟨hne, hsup, hdim⟩ ↦ ?_⟩
  · obtain ⟨α, β, hRBb⟩ := isFusionRieszBasis_iff.mp hRB
    obtain ⟨hα, _, hne, _, hcl, hineq⟩ := isFusionRieszBasisWithBounds_iff.mp hRBb
    rw [topologicalClosure_eq_self_of_finiteDimensional] at hcl
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro f hf
      rw [Submodule.mem_bot]
      have hlow := (hineq Finset.univ f).1
      change α * (∑ i : I, ‖f i‖ ^ 2) ≤ ‖L f‖ ^ 2 at hlow
      rw [LinearMap.mem_ker.mp hf, norm_zero, zero_pow two_ne_zero] at hlow
      have hsum0 : (∑ i : I, ‖f i‖ ^ 2) = 0 :=
        le_antisymm (by nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖f i‖])
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ext i
      have hi0 : ‖f i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
    have hsurj : Function.Surjective L :=
      LinearMap.range_eq_top.mp (hrng_L.trans hcl)
    have heq := (LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).finrank_eq
    exact ⟨hne, hcl, hdim_pi ▸ heq⟩
  · have hrng_top : LinearMap.range L = ⊤ := hrng_L.trans hsup
    have hker_bot : LinearMap.ker L = ⊥ :=
      (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank (hdim_pi.trans hdim)).mpr
        hrng_top
    let eqv_pi : PiLp 2 (fun i : I ↦ ↥(V i)) ≃ₗ[𝕜] Π i : I, ↥(V i) :=
      WithLp.linearEquiv 2 𝕜 (Π i : I, ↥(V i))
    obtain ⟨eL, heL⟩ : ∃ eL : PiLp 2 (fun i : I ↦ ↥(V i)) ≃L[𝕜] H,
        ∀ x, eL x = L (eqv_pi x) :=
      ⟨(eqv_pi.trans (LinearEquiv.ofBijective L
        ⟨LinearMap.ker_eq_bot.mp hker_bot,
          LinearMap.range_eq_top.mp hrng_top⟩)).toContinuousLinearEquiv, fun _ ↦ rfl⟩
    set M_inv := max 1 ‖(eL.symm : H →L[𝕜] PiLp 2 (fun i : I ↦ ↥(V i)))‖
    have hMinv_pos : 0 < M_inv := lt_max_of_lt_left zero_lt_one
    set α := M_inv⁻¹ ^ 2
    set β := max 1 (‖(eL : PiLp 2 (fun i : I ↦ ↥(V i)) →L[𝕜] H)‖ ^ 2)
    have hα_pos : 0 < α := sq_pos_of_pos (inv_pos.mpr hMinv_pos)
    have hα_le_one : α ≤ 1 := by
      have h1 : M_inv⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
      nlinarith [inv_nonneg.mpr hMinv_pos.le]
    refine isFusionRieszBasis_iff.mpr ⟨α, β, isFusionRieszBasisWithBounds_iff.mpr
      ⟨hα_pos, hα_le_one.trans (le_max_left _ _), hne, hv,
        by rw [topologicalClosure_eq_self_of_finiteDimensional]; exact hsup, fun s f ↦ ?_⟩⟩
    classical
    let g : PiLp 2 (fun i : I ↦ ↥(V i)) :=
      (WithLp.equiv 2 (Π i : I, ↥(V i))).symm (fun i ↦ if i ∈ s then f i else 0)
    have hg_norm_sq : ‖g‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [g, WithLp.equiv_symm_apply]
      rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ by simp [his]]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    have heL_g : eL g = ∑ i ∈ s, (v i : 𝕜) • (f i : H) := by
      rw [heL g]
      change (∑ i : I, (v i : 𝕜) • ((if i ∈ s then f i else 0 : ↥(V i)) : H)) =
        ∑ i ∈ s, (v i : 𝕜) • (f i : H)
      rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ by simp [his]]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    refine ⟨?_, ?_⟩
    · have h1 : ‖g‖ ≤ M_inv * ‖eL g‖ := by
        calc ‖g‖ = ‖eL.symm (eL g)‖ := by rw [eL.symm_apply_apply]
          _ ≤ ‖(eL.symm : H →L[𝕜] PiLp 2 (fun i : I ↦ ↥(V i)))‖ * ‖eL g‖ :=
            (eL.symm : H →L[𝕜] PiLp 2 (fun i : I ↦ ↥(V i))).le_opNorm (eL g)
          _ ≤ M_inv * ‖eL g‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      have hsq : ‖g‖ ^ 2 ≤ M_inv ^ 2 * ‖eL g‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg g) h1 2
        rwa [mul_pow] at this
      rw [← hg_norm_sq, ← heL_g]
      have hmul := mul_le_mul_of_nonneg_left hsq hα_pos.le
      have hcancel : α * M_inv ^ 2 = 1 := by
        dsimp only [α]
        rw [← mul_pow, inv_mul_cancel₀ hMinv_pos.ne', one_pow]
      rwa [← mul_assoc, hcancel, one_mul] at hmul
    · have h2 : ‖eL g‖ ^ 2 ≤ ‖(eL : PiLp 2 (fun i : I ↦ ↥(V i)) →L[𝕜] H)‖ ^ 2 * ‖g‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _)
          ((eL : PiLp 2 (fun i : I ↦ ↥(V i)) →L[𝕜] H).le_opNorm g) 2
        rwa [mul_pow] at this
      rw [← hg_norm_sq, ← heL_g]
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖g‖))

/-- Specialization of `isFusionRieszBasis_iff_ne_bot_and_iSup_and_sum_finrank` to families of
non-trivial subspaces `V_i ≠ ⊥`. -/
theorem isFusionRieszBasis_iff_iSup_and_sum_finrank_of_ne_bot [FiniteDimensional 𝕜 H] [Fintype I]
    {V : I → Submodule 𝕜 H} {v : I → ℝ} (hv : ∀ i, 0 < v i) (hne : ∀ i, V i ≠ ⊥) :
    IsFusionRieszBasis V v ↔
      ⨆ i, V i = ⊤ ∧ (∑ i : I, Module.finrank 𝕜 ↥(V i)) = Module.finrank 𝕜 H := by
  rw [isFusionRieszBasis_iff_ne_bot_and_iSup_and_sum_finrank hv, and_iff_right hne]

omit [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] in
/-- Counterexample showing that `∀ i, V_i ≠ ⊥` cannot be omitted in the finite-dimensional fusion
Riesz basis characterization: on `EuclideanSpace 𝕜 (Fin 1)`, `V = ![⊤, ⊥]` with unit weights
satisfies `⨆ i, V i = ⊤` and `∑ i, finrank (V i) = finrank (EuclideanSpace 𝕜 (Fin 1))`, yet is
not a fusion Riesz basis because `V 1 = ⊥`. -/
theorem exists_iSup_eq_top_sum_finrank_eq_not_isFusionRieszBasis :
    ∃ (V : Fin 2 → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 1))) (v : Fin 2 → ℝ),
      (∀ i, 0 < v i) ∧
      ⨆ i, V i = ⊤ ∧
      (∑ i : Fin 2, Module.finrank 𝕜 ↥(V i)) = Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin 1)) ∧
      ¬ IsFusionRieszBasis V v := by
  let V : Fin 2 → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 1)) := ![⊤, ⊥]
  refine ⟨V, fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    exact le_iSup V 0
  · rw [Fin.sum_univ_two]
    change Module.finrank 𝕜 ↥(⊤ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 1))) +
        Module.finrank 𝕜 ↥(⊥ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 1))) =
      Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin 1))
    rw [finrank_top, finrank_bot, add_zero]
  · intro hRB
    obtain ⟨_, _, hRBb⟩ := isFusionRieszBasis_iff.mp hRB
    exact (isFusionRieszBasisWithBounds_iff.mp hRBb).2.2.1 1 rfl

end FiniteDimensionalCharacterizations

/-! ### Self-Adjoint Idempotents and Dimension-Trace Identity -/

section IdempotentProjectionsAndTrace

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The range of a bounded idempotent operator on a complete Hilbert space is closed and hence
admits an orthogonal projection. -/
theorem hasOrthogonalProjection_range_of_idempotent [CompleteSpace H]
    {P : H →L[𝕜] H} (hP_idem : IsIdempotentElem P) :
    (LinearMap.range P.toLinearMap).HasOrthogonalProjection :=
  have hcl : IsClosed ((LinearMap.range P.toLinearMap : Submodule 𝕜 H) : Set H) :=
    hP_idem.isClosed_range
  have : CompleteSpace ↥(LinearMap.range P.toLinearMap) := hcl.completeSpace_coe
  inferInstance

/-- If `P : H →L[𝕜] H` is self-adjoint and idempotent (`P * P = P`), then `P` equals the orthogonal
projection onto its range `LinearMap.range P.toLinearMap`. -/
theorem starProjection_range_eq_of_idempotent_selfAdjoint [CompleteSpace H]
    {P : H →L[𝕜] H} (hP_idem : IsIdempotentElem P) (hP_sa : IsSelfAdjoint P) :
    have := hasOrthogonalProjection_range_of_idempotent hP_idem
    (LinearMap.range P.toLinearMap).starProjection = P := by
  have := hasOrthogonalProjection_range_of_idempotent hP_idem
  ext x
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨x, rfl⟩ fun y ⟨z, hz⟩ ↦ ?_
  subst hz
  change ⟪x - P x, P z⟫_𝕜 = 0
  rw [← P.adjoint_inner_left, hP_sa.adjoint_eq, map_sub]
  have hP2 : P (P x) = P x := DFunLike.congr_fun hP_idem.eq x
  rw [hP2, sub_self, inner_zero_left]

/-- For a finite family of self-adjoint idempotents `P : I → (H →L[𝕜] H)` and positive weights `v`,
the fusion frame operator of `V_i = range P_i` equals `∑ i, (v_i ^ 2) • P_i`. -/
theorem fusionFrameCLM_range_eq_sum [CompleteSpace H] [Fintype I]
    {P : I → H →L[𝕜] H} (hP_idem : ∀ i, IsIdempotentElem (P i))
    (hP_sa : ∀ i, IsSelfAdjoint (P i)) {v : I → ℝ} (hv : ∀ i, 0 < v i) :
    let _ : ∀ i, (LinearMap.range (P i).toLinearMap).HasOrthogonalProjection :=
      fun i ↦ hasOrthogonalProjection_range_of_idempotent (hP_idem i)
    fusionFrameCLM (fun i ↦ LinearMap.range (P i).toLinearMap) v =
      ∑ i : I, ((v i : 𝕜) ^ 2) • P i := by
  let _ : ∀ i, (LinearMap.range (P i).toLinearMap).HasOrthogonalProjection :=
    fun i ↦ hasOrthogonalProjection_range_of_idempotent (hP_idem i)
  let V : I → Submodule 𝕜 H := fun i ↦ LinearMap.range (P i).toLinearMap
  have hBess := isBesselFusionSeq_of_fintype V hv
  ext x
  have hs := isFusionFrameOp_iff.mp hBess.isFusionFrameOp_fusionFrameCLM x
  rw [← hs.tsum_eq, tsum_fintype, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, starProjection_range_eq_of_idempotent_selfAdjoint (hP_idem i) (hP_sa i)]

/-- On a complete Hilbert space `H` over a finite index set `I`, a family of self-adjoint
idempotents `P_i` (`P_i^2 = P_i`, `P_i^* = P_i`) with positive weights `v_i > 0` defines a fusion
frame `V_i = range P_i` if and only if `∑ i, (v_i ^ 2) • P_i` is strictly positive. -/
theorem isFusionFrame_range_iff_isStrictlyPositive_sum [CompleteSpace H] [Fintype I]
    {P : I → H →L[𝕜] H} (hP_idem : ∀ i, IsIdempotentElem (P i))
    (hP_sa : ∀ i, IsSelfAdjoint (P i)) {v : I → ℝ} (hv : ∀ i, 0 < v i) :
    let _ : ∀ i, (LinearMap.range (P i).toLinearMap).HasOrthogonalProjection :=
      fun i ↦ hasOrthogonalProjection_range_of_idempotent (hP_idem i)
    IsFusionFrame (fun i ↦ LinearMap.range (P i).toLinearMap) v ↔
      IsStrictlyPositive (∑ i : I, ((v i : 𝕜) ^ 2) • P i) := by
  dsimp only
  let _ : ∀ i, (LinearMap.range (P i).toLinearMap).HasOrthogonalProjection :=
    fun i ↦ hasOrthogonalProjection_range_of_idempotent (hP_idem i)
  let _ : Algebra ℝ (H →L[𝕜] H) := ContinuousLinearMap.realAlgebra
  have : IsScalarTower ℝ 𝕜 (H →L[𝕜] H) := ContinuousLinearMap.realIsScalarTower
  let V : I → Submodule 𝕜 H := fun i ↦ LinearMap.range (P i).toLinearMap
  have hS_eq : fusionFrameCLM V v = ∑ i : I, ((v i : 𝕜) ^ 2) • P i :=
    fusionFrameCLM_range_eq_sum hP_idem hP_sa hv
  rw [← hS_eq, isFusionFrame_iff]
  have hBess := isBesselFusionSeq_of_fintype V hv
  obtain ⟨B₀, hB₀⟩ := isBesselFusionSeq_iff.mp hBess
  refine ⟨fun ⟨A, B, hVb⟩ ↦ ?_, fun hsp ↦ ?_⟩
  · exact ContinuousLinearMap.isStrictlyPositive_of_lowerFormBoundOn
      (isSelfAdjoint_fusionFrameCLM V v) hVb.lower_pos
      (((fusionFrameCLM V v).lowerFormBoundOn_iff ⊤ A).mpr fun x _ ↦ by
        rw [fusionFrameCLM_def,
          InnerProductSpace.re_inner_gFrameCLM_self hVb.isGFrameWithBounds.isGBessel]
        exact hVb.isGFrameWithBounds.lower_le x)
  · obtain ⟨_, a, ha, hcoerc⟩ := isStrictlyPositive_iff_exists_coercive.mp hsp
    set B := max a B₀
    refine ⟨a, B, (isFusionFrameWithBounds_iff_loewner ha (le_max_left _ _) hv).mpr
      ⟨hBess, ?_, ?_⟩⟩
    · have hlo : (fusionFrameCLM V v).LowerFormBoundOn ⊤ a :=
        ((fusionFrameCLM V v).lowerFormBoundOn_iff ⊤ a).mpr fun x _ ↦ by
          rw [inner_re_symm]
          exact hcoerc x
      have h1 := (ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn
        (isSelfAdjoint_fusionFrameCLM V v)).mpr hlo
      rwa [← Algebra.algebraMap_eq_smul_one,
        IsScalarTower.algebraMap_apply ℝ 𝕜 (H →L[𝕜] H),
        Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal] at h1
    · have hupp : (fusionFrameCLM V v).UpperFormBoundOn ⊤ B :=
        ((fusionFrameCLM V v).upperFormBoundOn_iff ⊤ B).mpr fun x _ ↦ by
          rw [fusionFrameCLM_def,
            InnerProductSpace.re_inner_gFrameCLM_self hB₀.isGBesselWithBound.isGBessel]
          exact ((InnerProductSpace.isGBesselWithBound_iff.mp hB₀.isGBesselWithBound).2 x).2.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖x‖))
      have h2 := (ContinuousLinearMap.le_smul_one_iff_upperFormBoundOn
        (isSelfAdjoint_fusionFrameCLM V v)).mpr hupp
      rwa [← Algebra.algebraMap_eq_smul_one,
        IsScalarTower.algebraMap_apply ℝ 𝕜 (H →L[𝕜] H),
        Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal] at h2

/-- Parseval fusion frame dimension-trace identity: for a Parseval fusion frame `(V, v)` on a
finite-dimensional Hilbert space `H` over a finite index type `I`,
`∑ i, v i ^ 2 * finrank 𝕜 (V i) = finrank 𝕜 H`. -/
theorem parseval_fusionFrame_finrank_sum [FiniteDimensional 𝕜 H] [Fintype I]
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsParsevalFusionFrame V v) :
    (∑ i : I, v i ^ 2 * (Module.finrank 𝕜 ↥(V i) : ℝ)) = (Module.finrank 𝕜 H : ℝ) := by
  simpa only [mul_one] using
    tight_fusionFrame_finrank_sum
      (isTightFusionFrameWithBound_iff.mpr (isParsevalFusionFrame_iff.mp hV))

end IdempotentProjectionsAndTrace

/-! ### Optimal Fusion Frame Bounds and Condition Number of `S_V` -/

section ConditionNumber

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Optimal (largest) lower fusion frame bound
`A_V^{opt} = sSup {A | ∃ B, IsFusionFrameWithBounds V v A B}`. -/
@[expose]
def optimalLowerFusionBound (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : I → ℝ) : ℝ :=
  sSup {A : ℝ | ∃ B : ℝ, IsFusionFrameWithBounds V v A B}

/-- Optimal (smallest) upper fusion frame bound
`B_V^{opt} = sInf {B | ∃ A, IsFusionFrameWithBounds V v A B}`. -/
@[expose]
def optimalUpperFusionBound (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : I → ℝ) : ℝ :=
  sInf {B : ℝ | ∃ A : ℝ, IsFusionFrameWithBounds V v A B}

/-- Spectral condition number `λ_max(S) / λ_min(S)` of a self-adjoint operator `S` on a nontrivial
finite-dimensional Hilbert space `H`. -/
@[expose]
def spectralConditionNumber [CompleteSpace H] [FiniteDimensional 𝕜 H] [Nontrivial H]
    {S : H →L[𝕜] H} (hS : IsSelfAdjoint S) : ℝ :=
  let hne : (Finset.univ : Finset (Fin (Module.finrank 𝕜 H))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Module.finrank_pos⟩⟩
  Finset.univ.sup' hne (hS.isSymmetric.eigenvalues rfl) /
    Finset.univ.inf' hne (hS.isSymmetric.eigenvalues rfl)

section FiniteDimConditionNumber

variable [CompleteSpace H] [FiniteDimensional 𝕜 H] [Nontrivial H]

omit [CompleteSpace H] [FiniteDimensional 𝕜 H] [Nontrivial H] in
private lemma real_smul_one_eq_ofReal [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    (c : ℝ) : c • (1 : H →L[𝕜] H) = (c : 𝕜) • (1 : H →L[𝕜] H) := by
  rw [← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply ℝ 𝕜 (H →L[𝕜] H),
    Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal]

private lemma fusionFrameWithBounds_eigenvalue_bounds
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) :
    let hne : (Finset.univ : Finset (Fin (Module.finrank 𝕜 H))).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Module.finrank_pos⟩⟩
    let hS := isSelfAdjoint_fusionFrameCLM V v
    let lmin := Finset.univ.inf' hne (hS.isSymmetric.eigenvalues rfl)
    let lmax := Finset.univ.sup' hne (hS.isSymmetric.eigenvalues rfl)
    IsFusionFrameWithBounds V v lmin lmax ∧
      (∀ {A B : ℝ}, IsFusionFrameWithBounds V v A B → A ≤ lmin ∧ lmax ≤ B) := by
  let _ : Algebra ℝ (H →L[𝕜] H) := ContinuousLinearMap.realAlgebra
  have : IsScalarTower ℝ 𝕜 (H →L[𝕜] H) := ContinuousLinearMap.realIsScalarTower
  set hne : (Finset.univ : Finset (Fin (Module.finrank 𝕜 H))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Module.finrank_pos⟩⟩
  set hS := isSelfAdjoint_fusionFrameCLM V v
  set lmin := Finset.univ.inf' hne (hS.isSymmetric.eigenvalues rfl)
  set lmax := Finset.univ.sup' hne (hS.isSymmetric.eigenvalues rfl)
  obtain ⟨A₀, B₀, hVb₀⟩ := isFusionFrame_iff.mp hV
  have hv : ∀ i, 0 < v i := hVb₀.weight_pos
  have hbds : ∀ {A B : ℝ}, IsFusionFrameWithBounds V v A B → A ≤ lmin ∧ lmax ≤ B :=
    fun {A B} hAB ↦ by
      obtain ⟨_, hlo, hupp⟩ := (isFusionFrameWithBounds_iff_loewner hAB.lower_pos
        hAB.le hv).mp hAB
      rw [← real_smul_one_eq_ofReal (H := H) A] at hlo
      rw [← real_smul_one_eq_ofReal (H := H) B] at hupp
      exact ⟨(ContinuousLinearMap.smul_one_le_iff_le_inf'_eigenvalues hS rfl
          Module.finrank_pos).mp hlo,
        (ContinuousLinearMap.le_smul_one_iff_sup'_eigenvalues_le hS rfl
          Module.finrank_pos).mp hupp⟩
  have hlmin_pos : 0 < lmin := lt_of_lt_of_le hVb₀.lower_pos (hbds hVb₀).1
  have hlmin_le_max : lmin ≤ lmax :=
    (Finset.inf'_le _ (Finset.mem_univ ⟨0, Module.finrank_pos⟩)).trans
      (Finset.le_sup' (hS.isSymmetric.eigenvalues rfl) (Finset.mem_univ ⟨0, Module.finrank_pos⟩))
  refine ⟨(isFusionFrameWithBounds_iff_loewner hlmin_pos hlmin_le_max hv).mpr
    ⟨hV.isBesselFusionSeq, ?_, ?_⟩, hbds⟩
  · rw [← real_smul_one_eq_ofReal (H := H) lmin]
    exact (ContinuousLinearMap.smul_one_le_iff_le_inf'_eigenvalues hS rfl
      Module.finrank_pos).mpr le_rfl
  · rw [← real_smul_one_eq_ofReal (H := H) lmax]
    exact (ContinuousLinearMap.le_smul_one_iff_sup'_eigenvalues_le hS rfl
      Module.finrank_pos).mpr le_rfl

/-- On a nontrivial finite-dimensional Hilbert space, the optimal lower fusion frame bound
`optimalLowerFusionBound V v` of a fusion frame `(V, v)` equals the smallest eigenvalue of `S_V`. -/
theorem optimalLowerFusionBound_eq_min_eigenvalue
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) :
    optimalLowerFusionBound V v =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Module.finrank_pos⟩⟩)
        ((isSelfAdjoint_fusionFrameCLM V v).isSymmetric.eigenvalues rfl) := by
  obtain ⟨hmem_opt, hbds⟩ := fusionFrameWithBounds_eigenvalue_bounds hV
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨_, _, hmem_opt⟩ fun A ⟨B, hAB⟩ ↦ (hbds hAB).1
  · exact le_csSup ⟨_, fun A ⟨B, hAB⟩ ↦ (hbds hAB).1⟩ ⟨_, hmem_opt⟩

/-- On a nontrivial finite-dimensional Hilbert space, the optimal upper fusion frame bound
`optimalUpperFusionBound V v` of a fusion frame `(V, v)` equals the largest eigenvalue of `S_V`. -/
theorem optimalUpperFusionBound_eq_max_eigenvalue
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) :
    optimalUpperFusionBound V v =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Module.finrank_pos⟩⟩)
        ((isSelfAdjoint_fusionFrameCLM V v).isSymmetric.eigenvalues rfl) := by
  obtain ⟨hmem_opt, hbds⟩ := fusionFrameWithBounds_eigenvalue_bounds hV
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨_, fun B ⟨A, hAB⟩ ↦ (hbds hAB).2⟩ ⟨_, hmem_opt⟩
  · exact le_csInf ⟨_, _, hmem_opt⟩ fun B ⟨A, hAB⟩ ↦ (hbds hAB).2

omit [CompleteSpace H] in
/-- On a nontrivial finite-dimensional Hilbert space, the optimal fusion frame bounds
`(optimalLowerFusionBound V v, optimalUpperFusionBound V v)` are themselves fusion frame bounds. -/
theorem isFusionFrameWithBounds_optimal
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) :
    IsFusionFrameWithBounds V v (optimalLowerFusionBound V v) (optimalUpperFusionBound V v) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace 𝕜 H
  rw [optimalLowerFusionBound_eq_min_eigenvalue hV, optimalUpperFusionBound_eq_max_eigenvalue hV]
  exact (fusionFrameWithBounds_eigenvalue_bounds hV).1

/-- The spectral condition number of the fusion frame operator `S_V` equals the ratio
`optimalUpperFusionBound V v / optimalLowerFusionBound V v` of the optimal fusion frame bounds. -/
theorem spectralConditionNumber_fusionFrameCLM
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) :
    spectralConditionNumber (isSelfAdjoint_fusionFrameCLM V v) =
      optimalUpperFusionBound V v / optimalLowerFusionBound V v := by
  rw [optimalLowerFusionBound_eq_min_eigenvalue hV,
    optimalUpperFusionBound_eq_max_eigenvalue hV, spectralConditionNumber]

end FiniteDimConditionNumber

end ConditionNumber

/-! ### The Fusion Frame Algorithm (Richardson Iteration) -/

section FusionFrameAlgorithm

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Richardson iteration (`fusion frame algorithm`) approximating `f : H` from fusion frame
operator evaluations without inverting `S_V`: `g_0 = 0` and
`g_{n+1} = g_n + (2 / (A + B)) • S_V (f - g_n)`. -/
@[expose]
def fusionFrameIter (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : I → ℝ) (A B : ℝ) (f : H) : ℕ → H
  | 0 => 0
  | n + 1 =>
    let g := fusionFrameIter V v A B f n
    g + ((2 / (A + B) : ℝ) : 𝕜) • fusionFrameCLM V v (f - g)

/-- Initial iterate `g_0 = 0` of `fusionFrameIter`. -/
@[simp] theorem fusionFrameIter_zero (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) (A B : ℝ) (f : H) :
    fusionFrameIter V v A B f 0 = 0 := rfl

/-- Recurrence `g_{n+1} = g_n + (2 / (A + B)) • S_V (f - g_n)` of `fusionFrameIter`. -/
@[simp] theorem fusionFrameIter_succ (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) (A B : ℝ) (f : H) (n : ℕ) :
    fusionFrameIter V v A B f (n + 1) =
      fusionFrameIter V v A B f n +
        ((2 / (A + B) : ℝ) : 𝕜) • fusionFrameCLM V v (f - fusionFrameIter V v A B f n) := rfl

/-- Exact residual power identity `f - g_n = (1 - (2 / (A + B)) • S_V)^n f`. -/
theorem sub_fusionFrameIter_eq_pow (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) (A B : ℝ) (f : H) (n : ℕ) :
    f - fusionFrameIter V v A B f n =
      (((1 : H →L[𝕜] H) - ((2 / (A + B) : ℝ) : 𝕜) • fusionFrameCLM V v) ^ n) f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fusionFrameIter_succ, sub_add_eq_sub_sub, pow_succ', ContinuousLinearMap.mul_def,
      comp_apply, ← ih, sub_apply, one_apply_eq_self, smul_apply]

/-- Operator-norm contraction bound `‖1 - (2 / (A + B)) • S_V‖ ≤ (B - A) / (B + A)` for any
`(A, B)`-fusion frame `(V, v)`. -/
theorem opNorm_one_sub_relax_fusionFrameCLM_le
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {A B : ℝ}
    (hV : IsFusionFrameWithBounds V v A B) :
    ‖(1 : H →L[𝕜] H) - ((2 / (A + B) : ℝ) : 𝕜) • fusionFrameCLM V v‖ ≤
      (B - A) / (B + A) := by
  let _ : Algebra ℝ (H →L[𝕜] H) := ContinuousLinearMap.realAlgebra
  have : IsScalarTower ℝ 𝕜 (H →L[𝕜] H) := ContinuousLinearMap.realIsScalarTower
  have hA : 0 < A := hV.lower_pos
  have hAB : A ≤ B := hV.le
  have hsum_pos : 0 < A + B := by linarith
  have hBA_pos : 0 < B + A := by linarith
  have hq_nonneg : 0 ≤ (B - A) / (B + A) := div_nonneg (by linarith) hBA_pos.le
  set c : ℝ := 2 / (A + B)
  have hc_nonneg : 0 ≤ c := div_nonneg (by norm_num) hsum_pos.le
  set S : H →L[𝕜] H := fusionFrameCLM V v
  set T : H →L[𝕜] H := (1 : H →L[𝕜] H) - (c : 𝕜) • S
  have hT_sa : IsSelfAdjoint T := by
    rw [IsSelfAdjoint, star_sub, star_one, star_smul, RCLike.star_def, RCLike.conj_ofReal,
      (isSelfAdjoint_fusionFrameCLM V v).star_eq]
  rw [hT_sa.opNorm_le_iff_smul_one_bounds hq_nonneg,
    ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds hT_sa,
    T.lowerFormBoundOn_iff, T.upperFormBoundOn_iff]
  have hre_T : ∀ x : H, RCLike.re ⟪T x, x⟫_𝕜 =
      ‖x‖ ^ 2 - c * (∑' i, ‖FusionFrame.fusionGFamily V v i x‖ ^ 2) := fun x ↦ by
    have hre_S : RCLike.re ⟪S x, x⟫_𝕜 = ∑' i, ‖FusionFrame.fusionGFamily V v i x‖ ^ 2 := by
      rw [show S = fusionFrameCLM V v from rfl, fusionFrameCLM_def,
        InnerProductSpace.re_inner_gFrameCLM_self hV.isGFrameWithBounds.isGBessel]
    rw [sub_apply, one_apply_eq_self, smul_apply, inner_sub_left, map_sub,
      inner_self_eq_norm_sq, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, hre_S]
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [hre_T x]
    have hupp := hV.isGFrameWithBounds.le_upper x
    have hmul : c * (∑' i, ‖FusionFrame.fusionGFamily V v i x‖ ^ 2) ≤ c * (B * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hupp hc_nonneg
    have hid : ‖x‖ ^ 2 - c * (B * ‖x‖ ^ 2) = -((B - A) / (B + A)) * ‖x‖ ^ 2 := by
      dsimp only [c]
      field_simp [hsum_pos.ne', hBA_pos.ne']
      ring
    linarith
  · rw [hre_T x]
    have hlow := hV.isGFrameWithBounds.lower_le x
    have hmul : c * (A * ‖x‖ ^ 2) ≤ c * (∑' i, ‖FusionFrame.fusionGFamily V v i x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hlow hc_nonneg
    have hid : ‖x‖ ^ 2 - c * (A * ‖x‖ ^ 2) = ((B - A) / (B + A)) * ‖x‖ ^ 2 := by
      dsimp only [c]
      field_simp [hsum_pos.ne', hBA_pos.ne']
      ring
    linarith

/-- Geometric error bound `‖f - g_n‖ ≤ ((B - A) / (B + A)) ^ n * ‖f‖` for the fusion frame
algorithm on any complete Hilbert space `H`. -/
theorem norm_sub_fusionFrameIter_le
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {A B : ℝ}
    (hV : IsFusionFrameWithBounds V v A B) (f : H) (n : ℕ) :
    ‖f - fusionFrameIter V v A B f n‖ ≤ ((B - A) / (B + A)) ^ n * ‖f‖ := by
  set T : H →L[𝕜] H := (1 : H →L[𝕜] H) - ((2 / (A + B) : ℝ) : 𝕜) • fusionFrameCLM V v
  have hq0 : 0 ≤ (B - A) / (B + A) :=
    div_nonneg (sub_nonneg.mpr hV.le) (add_pos hV.upper_pos hV.lower_pos).le
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : f - fusionFrameIter V v A B f (n + 1) = T (f - fusionFrameIter V v A B f n) := by
      rw [fusionFrameIter_succ, sub_add_eq_sub_sub, sub_apply, one_apply_eq_self, smul_apply]
    rw [hstep, pow_succ', mul_assoc]
    exact (T.le_opNorm _).trans
      (mul_le_mul (opNorm_one_sub_relax_fusionFrameCLM_le hV) ih (norm_nonneg _) hq0)

/-- Convergence of the residual norm `‖f - g_n‖ → 0` as `n → ∞`. -/
theorem tendsto_norm_sub_fusionFrameIter
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {A B : ℝ}
    (hV : IsFusionFrameWithBounds V v A B) (f : H) :
    Tendsto (fun n ↦ ‖f - fusionFrameIter V v A B f n‖) atTop (𝓝 0) := by
  have hA : 0 < A := hV.lower_pos
  have hAB : A ≤ B := hV.le
  have hBA_pos : 0 < B + A := by linarith
  have hq0 : 0 ≤ (B - A) / (B + A) := div_nonneg (by linarith) hBA_pos.le
  have hq1 : (B - A) / (B + A) < 1 := (div_lt_one hBA_pos).mpr (by linarith)
  have hgeom : Tendsto (fun n : ℕ ↦ ((B - A) / (B + A)) ^ n * ‖f‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖f‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
    (fun n ↦ norm_nonneg _) (norm_sub_fusionFrameIter_le hV f)

/-- Norm convergence `g_n → f` of the fusion frame algorithm on any complete Hilbert space `H`. -/
theorem tendsto_fusionFrameIter
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {A B : ℝ}
    (hV : IsFusionFrameWithBounds V v A B) (f : H) :
    Tendsto (fusionFrameIter V v A B f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact (tendsto_norm_sub_fusionFrameIter hV f).congr fun n ↦ norm_sub_rev f _

end FusionFrameAlgorithm

/-! ### Section 8 Formulations: Local Dual Projections, `ℝ³` Example, and Region Subfamilies -/

section ImplementationFormulations

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Computing the orthogonal projection `π_W f` onto a closed subspace `W` via reconstruction
against a local frame `φ : J → ↥W` and its canonical local dual frame `S_φ⁻¹ φ`:
`π_W f = ∑_k ⟪f, φ_k⟫ (S_φ⁻¹ φ_k)`. -/
theorem hasSum_localCanonicalDual_starProjection [CompleteSpace H]
    (W : Submodule 𝕜 H) [W.HasOrthogonalProjection] {J : Type*} {φ : J → ↥W} {A B : ℝ}
    (hφ : InnerProductSpace.IsHilbertFrame 𝕜 φ A B) (f : H) :
    have : CompleteSpace ↥W := by
      have hcl : IsClosed (W : Set H) := by
        rw [← W.range_starProjection]
        exact W.isIdempotentElem_starProjection.isClosed_range
      exact hcl.completeSpace_coe
    HasSum (fun k : J ↦ ⟪(φ k : H), f⟫_𝕜 • (hφ.dualFamily k : H)) (W.starProjection f) := by
  have : CompleteSpace ↥W := by
    have hcl : IsClosed (W : Set H) := by
      rw [← W.range_starProjection]
      exact W.isIdempotentElem_starProjection.isClosed_range
    exact hcl.completeSpace_coe
  let pW : ↥W := W.orthogonalProjectionOnto f
  have hrec : HasSum (fun k : J ↦ ⟪φ k, pW⟫_𝕜 • hφ.dualFamily k) pW :=
    hφ.isDualFramePair_dualFamily.hasSum pW
  have hpush := W.subtypeL.hasSum hrec
  rw [Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply] at hpush
  refine hpush.congr_fun fun k ↦ ?_
  rw [map_smul, Submodule.subtypeL_apply,
    W.inner_orthogonalProjectionOnto_eq_of_mem_left (φ k) f]

private abbrev Euc3R_fd := EuclideanSpace ℝ (Fin 3)

omit [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] in
/-- Explicit three-dimensional projection calculation for the uniform fusion frame system in `ℝ³`
generated by `φ_{11} = (1, 0, 0)`, `φ_{12} = (0, 1, 1/2)`, `φ_{21} = (1, 1, 0)`, and
`φ_{22} = (0, 0, 1)` with weights `w_1 = w_2 = 1`: `(W, 1, φ)` is a fusion frame system for `ℝ³`,
and for `f = (-1/2, -3/2, 1/2)`, `π_{W_1} f = (-1/2, -1, -1/2)` and
`π_{W_2} f = (-1, -1, 1/2)`. -/
theorem example_r3_uniformFusionFrameSystem_projections :
    let H₃ := EuclideanSpace ℝ (Fin 3)
    let mk3 : ℝ → ℝ → ℝ → H₃ := fun a b c ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c]
    let φ₁₁ : H₃ := mk3 1 0 0
    let φ₁₂ : H₃ := mk3 0 1 (1 / 2)
    let φ₂₁ : H₃ := mk3 1 1 0
    let φ₂₂ : H₃ := mk3 0 0 1
    let W₀ : Submodule ℝ H₃ := Submodule.span ℝ {φ₁₁, φ₁₂}
    let W₁ : Submodule ℝ H₃ := Submodule.span ℝ {φ₂₁, φ₂₂}
    let W : Fin 2 → Submodule ℝ H₃ := ![W₀, W₁]
    let φ : ∀ i : Fin 2, Fin 2 → ↥(W i) :=
      Fin.cases (motive := fun i ↦ Fin 2 → ↥(W i))
        ![⟨φ₁₁, Submodule.subset_span (by simp)⟩, ⟨φ₁₂, Submodule.subset_span (by simp)⟩]
        (fun j ↦ Fin.cases
          ![⟨φ₂₁, Submodule.subset_span (by simp)⟩, ⟨φ₂₂, Submodule.subset_span (by simp)⟩]
          (fun k ↦ k.elim0) j)
    let f : H₃ := mk3 (-1 / 2) (-3 / 2) (1 / 2)
    IsFusionFrameSystem W (fun _ ↦ 1) φ ∧
      W₀.starProjection f = mk3 (-1 / 2) (-1) (-1 / 2) ∧
      W₁.starProjection f = mk3 (-1) (-1) (1 / 2) := by
  dsimp only
  let mk3 : ℝ → ℝ → ℝ → Euc3R_fd := fun a b c ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c]
  let φ₁₁ : Euc3R_fd := mk3 1 0 0
  let φ₁₂ : Euc3R_fd := mk3 0 1 (1 / 2)
  let φ₂₁ : Euc3R_fd := mk3 1 1 0
  let φ₂₂ : Euc3R_fd := mk3 0 0 1
  let W₀ : Submodule ℝ Euc3R_fd := Submodule.span ℝ {φ₁₁, φ₁₂}
  let W₁ : Submodule ℝ Euc3R_fd := Submodule.span ℝ {φ₂₁, φ₂₂}
  let W : Fin 2 → Submodule ℝ Euc3R_fd := ![W₀, W₁]
  let φ : ∀ i : Fin 2, Fin 2 → ↥(W i) :=
    Fin.cases (motive := fun i ↦ Fin 2 → ↥(W i))
      ![⟨φ₁₁, Submodule.subset_span (by simp)⟩, ⟨φ₁₂, Submodule.subset_span (by simp)⟩]
      (fun j ↦ Fin.cases
        ![⟨φ₂₁, Submodule.subset_span (by simp)⟩, ⟨φ₂₂, Submodule.subset_span (by simp)⟩]
        (fun k ↦ k.elim0) j)
  let f : Euc3R_fd := mk3 (-1 / 2) (-3 / 2) (1 / 2)
  have hsup : ⨆ i : Fin 2, W i = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have he0 : mk3 1 0 0 ∈ ⨆ i : Fin 2, W i :=
      le_iSup W 0 (Submodule.subset_span (by simp [φ₁₁]))
    have he2 : mk3 0 0 1 ∈ ⨆ i : Fin 2, W i :=
      le_iSup W 1 (Submodule.subset_span (by simp [φ₂₂]))
    have he01 : mk3 1 1 0 ∈ ⨆ i : Fin 2, W i :=
      le_iSup W 1 (Submodule.subset_span (by simp [φ₂₁]))
    have he1 : mk3 0 1 0 ∈ ⨆ i : Fin 2, W i := by
      have hsub : mk3 1 1 0 - mk3 1 0 0 = mk3 0 1 0 := by
        ext k; fin_cases k <;> simp [mk3]
      exact hsub ▸ (⨆ i : Fin 2, W i).sub_mem he01 he0
    have hx_eq : x = x 0 • mk3 1 0 0 + x 1 • mk3 0 1 0 + x 2 • mk3 0 0 1 := by
      ext k; fin_cases k <;> simp [mk3]
    rw [hx_eq]
    exact (⨆ i : Fin 2, W i).add_mem
      ((⨆ i : Fin 2, W i).add_mem
        ((⨆ i : Fin 2, W i).smul_mem _ he0)
        ((⨆ i : Fin 2, W i).smul_mem _ he1))
      ((⨆ i : Fin 2, W i).smul_mem _ he2)
  have hFF : IsFusionFrame W (fun _ ↦ 1) :=
    (isFusionFrame_iff_iSup_eq_top fun _ ↦ zero_lt_one).mpr hsup
  have hfr₀ : InnerProductSpace.IsHilbertFrame ℝ (φ 0) 1 (5 / 4) := by
    refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨zero_lt_one, by norm_num, fun u ↦
      ⟨(hasSum_fintype _).summable, ?_, ?_⟩⟩
    · obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp u.2
      rw [tsum_fintype, Fin.sum_univ_two]
      have h0 : ⟪φ 0 0, u⟫_ℝ = a := by
        change ⟪φ₁₁, (u : Euc3R_fd)⟫_ℝ = a
        rw [← hab, PiLp.inner_apply, Fin.sum_univ_three]
        simp [φ₁₁, φ₁₂, mk3]
      have h1 : ⟪φ 0 1, u⟫_ℝ = (5 / 4 : ℝ) * b := by
        change ⟪φ₁₂, (u : Euc3R_fd)⟫_ℝ = (5 / 4 : ℝ) * b
        rw [← hab, PiLp.inner_apply, Fin.sum_univ_three]
        simp [φ₁₁, φ₁₂, mk3]; ring
      have hun : ‖u‖ ^ 2 = a ^ 2 + (5 / 4 : ℝ) * b ^ 2 := by
        rw [← Submodule.norm_coe, ← hab, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [φ₁₁, φ₁₂, mk3]; ring
      rw [h0, h1, hun, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [sq_nonneg b]
    · obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp u.2
      rw [tsum_fintype, Fin.sum_univ_two]
      have h0 : ⟪φ 0 0, u⟫_ℝ = a := by
        change ⟪φ₁₁, (u : Euc3R_fd)⟫_ℝ = a
        rw [← hab, PiLp.inner_apply, Fin.sum_univ_three]
        simp [φ₁₁, φ₁₂, mk3]
      have h1 : ⟪φ 0 1, u⟫_ℝ = (5 / 4 : ℝ) * b := by
        change ⟪φ₁₂, (u : Euc3R_fd)⟫_ℝ = (5 / 4 : ℝ) * b
        rw [← hab, PiLp.inner_apply, Fin.sum_univ_three]
        simp [φ₁₁, φ₁₂, mk3]; ring
      have hun : ‖u‖ ^ 2 = a ^ 2 + (5 / 4 : ℝ) * b ^ 2 := by
        rw [← Submodule.norm_coe, ← hab, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [φ₁₁, φ₁₂, mk3]; ring
      rw [h0, h1, hun, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [sq_nonneg a]
  have hfr₁ : InnerProductSpace.IsHilbertFrame ℝ (φ 1) 1 2 := by
    refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨zero_lt_one, by norm_num, fun u ↦
      ⟨(hasSum_fintype _).summable, ?_, ?_⟩⟩
    · obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp u.2
      rw [tsum_fintype, Fin.sum_univ_two]
      have h0 : ⟪φ 1 0, u⟫_ℝ = 2 * a := by
        change ⟪φ₂₁, (u : Euc3R_fd)⟫_ℝ = 2 * a
        rw [← hab, PiLp.inner_apply, Fin.sum_univ_three]
        simp [φ₂₁, φ₂₂, mk3]; ring
      have h1 : ⟪φ 1 1, u⟫_ℝ = b := by
        change ⟪φ₂₂, (u : Euc3R_fd)⟫_ℝ = b
        rw [← hab, PiLp.inner_apply, Fin.sum_univ_three]
        simp [φ₂₁, φ₂₂, mk3]
      have hun : ‖u‖ ^ 2 = 2 * a ^ 2 + b ^ 2 := by
        rw [← Submodule.norm_coe, ← hab, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [φ₂₁, φ₂₂, mk3]; ring
      rw [h0, h1, hun, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [sq_nonneg a]
    · obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp u.2
      rw [tsum_fintype, Fin.sum_univ_two]
      have h0 : ⟪φ 1 0, u⟫_ℝ = 2 * a := by
        change ⟪φ₂₁, (u : Euc3R_fd)⟫_ℝ = 2 * a
        rw [← hab, PiLp.inner_apply, Fin.sum_univ_three]
        simp [φ₂₁, φ₂₂, mk3]; ring
      have h1 : ⟪φ 1 1, u⟫_ℝ = b := by
        change ⟪φ₂₂, (u : Euc3R_fd)⟫_ℝ = b
        rw [← hab, PiLp.inner_apply, Fin.sum_univ_three]
        simp [φ₂₁, φ₂₂, mk3]
      have hun : ‖u‖ ^ 2 = 2 * a ^ 2 + b ^ 2 := by
        rw [← Submodule.norm_coe, ← hab, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [φ₂₁, φ₂₂, mk3]; ring
      rw [h0, h1, hun, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [sq_nonneg b]
  have hSys : IsFusionFrameSystem W (fun _ ↦ 1) φ := by
    refine isFusionFrameSystem_iff.mpr ⟨hFF, 1, 2, zero_lt_one, by norm_num, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨1, 5 / 4, le_rfl, by norm_num, hfr₀⟩
    · exact ⟨1, 2, le_rfl, le_rfl, hfr₁⟩
  have hp₀ : W₀.starProjection f = mk3 (-1 / 2) (-1) (-1 / 2) := by
    have hmem : mk3 (-1 / 2) (-1) (-1 / 2) ∈ W₀ := by
      have heq : mk3 (-1 / 2) (-1) (-1 / 2) = (-1 / 2 : ℝ) • φ₁₁ + (-1 : ℝ) • φ₁₂ := by
        ext k; fin_cases k <;> simp [mk3, φ₁₁, φ₁₂]; norm_num
      rw [heq]
      exact W₀.add_mem (W₀.smul_mem _ (Submodule.subset_span (by simp)))
        (W₀.smul_mem _ (Submodule.subset_span (by simp)))
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_
    intro w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hw
    rintro _ (rfl | rfl)
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [f, φ₁₁, mk3]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [f, φ₁₂, mk3]; norm_num
  have hp₁ : W₁.starProjection f = mk3 (-1) (-1) (1 / 2) := by
    have hmem : mk3 (-1) (-1) (1 / 2) ∈ W₁ := by
      have heq : mk3 (-1) (-1) (1 / 2) = (-1 : ℝ) • φ₂₁ + (1 / 2 : ℝ) • φ₂₂ := by
        ext k; fin_cases k <;> simp [mk3, φ₂₁, φ₂₂]
      rw [heq]
      exact W₁.add_mem (W₁.smul_mem _ (Submodule.subset_span (by simp)))
        (W₁.smul_mem _ (Submodule.subset_span (by simp)))
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_
    intro w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hw
    rintro _ (rfl | rfl)
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [f, φ₂₁, mk3]; norm_num
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [f, φ₂₂, mk3]
  exact ⟨hSys, hp₀, hp₁⟩

omit [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] in
private lemma exists_isHilbertFrame_of_span_eq_top_fintype {E κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Finite κ]
    {φ : κ → E} (hspan : Submodule.span 𝕜 (Set.range φ) = ⊤) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ InnerProductSpace.IsHilbertFrame 𝕜 φ A B := by
  cases nonempty_fintype κ
  by_cases hnt : Nontrivial E
  · have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    have hne : (Metric.sphere (0 : E) 1).Nonempty := by
      refine ⟨(‖x₀‖⁻¹ : 𝕜) • x₀, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hx₀_pos, inv_mul_cancel₀ hx₀_pos.ne']
    let E_fn : E → ℝ := fun x ↦ ∑ k : κ, ‖⟪φ k, x⟫_𝕜‖ ^ 2
    have hcont : Continuous E_fn :=
      continuous_sum_univ_fd fun k ↦ ((continuous_const.inner continuous_id).norm).pow 2
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hne hcont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
    set A := E_fn u₀
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hA_ne : A ≠ 0 := fun hA0 ↦ by
      have hall0 : ∀ k : κ, ⟪φ k, u₀⟫_𝕜 = 0 := fun k ↦ by
        have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          hA0 k (Finset.mem_univ k)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hle : Submodule.span 𝕜 (Set.range φ) ≤ (𝕜 ∙ u₀)ᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩ z hz
        rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
        rw [inner_smul_left, ← inner_conj_symm u₀ (φ k), hall0 k, map_zero, mul_zero]
      rw [hspan] at hle
      have hu0 := inner_self_eq_zero.mp
        ((Submodule.mem_orthogonal (𝕜 ∙ u₀) u₀).mp (hle Submodule.mem_top) u₀
          (Submodule.mem_span_singleton_self u₀))
      rw [hu0, norm_zero] at hu₀_norm
      exact zero_ne_one hu₀_norm
    have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg hA_ne.symm
    set B := max A (∑ k : κ, ‖φ k‖ ^ 2)
    refine ⟨A, B, hA_pos, le_max_left _ _, InnerProductSpace.isHilbertFrame_iff.mpr
      ⟨hA_pos, le_max_left _ _, fun x ↦ ⟨(hasSum_fintype _).summable, ?_, ?_⟩⟩⟩
    · rw [tsum_fintype]
      by_cases hx : x = 0
      · simp [hx]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let u : E := (‖x‖⁻¹ : 𝕜) • x
        have hu_sp : u ∈ Metric.sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal,
            abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
        have hmin_u : A ≤ E_fn u := isMinOn_iff.mp hu₀_min u hu_sp
        have hscale : E_fn u = ‖x‖⁻¹ ^ 2 * ∑ k : κ, ‖⟪φ k, x⟫_𝕜‖ ^ 2 := by
          dsimp only [E_fn, u]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [inner_smul_right, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos, mul_pow]
        rw [hscale, inv_pow] at hmin_u
        have hmul := mul_le_mul_of_nonneg_right hmin_u (sq_nonneg ‖x‖)
        rwa [inv_mul_eq_div, div_mul_cancel₀ _ (pow_ne_zero 2 hx_pos.ne')] at hmul
    · rw [tsum_fintype]
      have hcs : (∑ k : κ, ‖⟪φ k, x⟫_𝕜‖ ^ 2) ≤ (∑ k : κ, ‖φ k‖ ^ 2) * ‖x‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := 𝕜) (φ k) x) 2
        rwa [mul_pow] at this
      exact hcs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖x‖))
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨1, 1, zero_lt_one, le_rfl, InnerProductSpace.isHilbertFrame_iff.mpr
      ⟨zero_lt_one, le_rfl, fun x ↦ ⟨(hasSum_fintype _).summable, ?_, ?_⟩⟩⟩ <;>
    · rw [Subsingleton.elim x 0]
      simp

/-- Region-selected mixed transform fusion frame system: given finitely many finite families
`ψ : ∀ i : I, K i → H`, coordinate tags `coord : ∀ i : I, K i → Λ`, and subsets `Q : I → Set Λ`,
the restricted local families `φ^{(i)} = (ψ_{ik})_{coord i k ∈ Q i}` and subspaces
`W_i = span(φ^{(i)})` with unit weights `1` form a fusion frame system for a finite-dimensional
Hilbert space `H` if and only if `⨆ i, W_i = ⊤`. -/
theorem isFusionFrameSystem_regionSubfamily_iff [FiniteDimensional 𝕜 H]
    {I Λ : Type*} [Nonempty I] [Finite I] {K : I → Type*} [∀ i, Finite (K i)]
    (ψ : ∀ i, K i → H) (coord : ∀ i, K i → Λ) (Q : I → Set Λ) :
    let W : I → Submodule 𝕜 H := fun i ↦
      Submodule.span 𝕜 (Set.range fun k : {k : K i // coord i k ∈ Q i} ↦ ψ i k.1)
    let φ : ∀ i : I, {k : K i // coord i k ∈ Q i} → ↥(W i) := fun i k ↦
      ⟨ψ i k.1, Submodule.subset_span ⟨k, rfl⟩⟩
    IsFusionFrameSystem W (fun _ ↦ 1) φ ↔ ⨆ i : I, W i = ⊤ := by
  classical
  cases nonempty_fintype I
  let _ : ∀ i, Fintype (K i) := fun i ↦ Fintype.ofFinite (K i)
  let W : I → Submodule 𝕜 H := fun i ↦
    Submodule.span 𝕜 (Set.range fun k : {k : K i // coord i k ∈ Q i} ↦ ψ i k.1)
  let φ : ∀ i : I, {k : K i // coord i k ∈ Q i} → ↥(W i) := fun i k ↦
    ⟨ψ i k.1, Submodule.subset_span ⟨k, rfl⟩⟩
  refine ⟨fun hSys ↦ (isFusionFrame_iff_iSup_eq_top fun _ ↦ zero_lt_one).mp hSys.isFusionFrame,
    fun hsup ↦ ?_⟩
  have hFF : IsFusionFrame W (fun _ ↦ 1) :=
    (isFusionFrame_iff_iSup_eq_top fun _ ↦ zero_lt_one).mpr hsup
  have hloc : ∀ i : I, ∃ Aᵢ Bᵢ : ℝ, 0 < Aᵢ ∧ Aᵢ ≤ Bᵢ ∧
      InnerProductSpace.IsHilbertFrame 𝕜 (φ i) Aᵢ Bᵢ := fun i ↦ by
    refine exists_isHilbertFrame_of_span_eq_top_fintype ?_
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    have hmap : z ∈ Submodule.map (W i).subtype
        (Submodule.span 𝕜 (Set.range (φ i))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact hz
    obtain ⟨u, hu, hval⟩ := hmap
    have hu_eq : u = ⟨z, hz⟩ := Subtype.ext hval
    exact hu_eq ▸ hu
  choose Aᵢ Bᵢ hAᵢ hABᵢ hfr using hloc
  set A := Finset.univ.inf' Finset.univ_nonempty Aᵢ
  set B := Finset.univ.sup' Finset.univ_nonempty Bᵢ
  have hA_pos : 0 < A := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hAᵢ i
  have hAB : A ≤ B := by
    obtain ⟨i₀⟩ := ‹Nonempty I›
    exact (Finset.inf'_le _ (Finset.mem_univ i₀)).trans
      ((hABᵢ i₀).trans (Finset.le_sup' Bᵢ (Finset.mem_univ i₀)))
  exact isFusionFrameSystem_iff.mpr
    ⟨hFF, A, B, hA_pos, hAB, fun i ↦
      ⟨Aᵢ i, Bᵢ i, Finset.inf'_le _ (Finset.mem_univ i),
        Finset.le_sup' Bᵢ (Finset.mem_univ i), hfr i⟩⟩

end ImplementationFormulations

end Papers.arxiv_2303_01202
