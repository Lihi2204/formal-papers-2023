module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Arndt, Alexander Denker, Sören
   Dittmer, Nick Heilenkötter, Meira Iske, Tobias Kluth, Peter Maass, Judith Nickel, "Invertible
   residual networks in the context of regularization theory for linear inverse problems",
   arXiv:2306.01335, https://arxiv.org/abs/2306.01335, DOI:
   https://doi.org/10.1088/1361-6420/ad0660. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01335.ContractionRegularization

/-!
# One-Parameter Linear Diagonal iResNet and Tikhonov Regularization

Formalizes Subsection 4.1 of Arndt–Denker–Dittmer–Heilenkötter–Iske–Kluth–Maass–Nickel
(*Invertible residual networks in the context of regularization theory for linear inverse
problems*, `arXiv:2306.01335`) under standard Lean axioms:

1. **Residual architecture and Lipschitz characterization (`oneParamMap`)**:
   the single-parameter residual `x ↦ k • (x - gramOp Atilde x)` satisfies
   `LipschitzWith L (oneParamMap Atilde k) ↔ |k| * ‖id - gramOp Atilde‖ ≤ L`. When `‖Atilde‖ ≤ 1`,
   `‖id - gramOp Atilde‖ ≤ 1`, with equality `‖id - gramOp Atilde‖ = 1` whenever `ker Atilde` is
   nontrivial or `Atilde` is compact on an infinite-dimensional real Hilbert space.
2. **Repaired training optimality and Tikhonov filter**:
   under `‖id - gramOp Atilde‖ = 1`, `L ∈ [0, 1)`, `N ≠ 0`, and non-fixed training data
   `∃ i, gramOp Atilde (xData i) ≠ xData i`, `k = L` uniquely minimizes `approxTrainingLoss`
   subject to `LipschitzWith L.toNNReal`, inducing the rescaled Tikhonov filter
   `tikhonovRescaledFilter L s = (1 - L + L * s)⁻¹ = L⁻¹ * ((1 - L) / L + s)⁻¹` (`0 < L`).
3. **Approximation property set and global convergence**:
   characterization `approxPropertySet_oneParam_eq_ker_sub` (`ker (id - gramOp Atilde)`) and
   `approxPropertySet_oneParam_eq_span` (`span {v j₀}` when `σ j₀ = 1` and `∀ j ≠ j₀, σ j < 1`),
   together with convergence on all of `(ker Atilde)ᗮ` via both the weaker inverse-approximation
   condition and linear spectral filter theory.

## Main declarations

* `oneParamMap`, `oneParamMap_def`, `oneParamMap_apply`,
  `lipschitzWith_oneParamMap_iff`,
  `norm_id_sub_gramOp_le_one_of_opNorm_le_one`,
  `lipschitzWith_oneParamMap_of_opNorm_le_one`,
  `norm_id_sub_gramOp_eq_one_of_ker_nontrivial`,
  `norm_id_sub_gramOp_eq_one_of_isCompact_infiniteDimensional`.
* `approxTrainingLoss_oneParamMap`,
  `isMinOn_and_unique_oneParam_approxTrainingLoss`,
  `tikhonovRescaledFilter`, `tikhonovRescaledFilter_def`,
  `tikhonovRescaledFilter_apply`,
  `tikhonovRescaledFilter_eq_factorization`,
  `tikhonovRescaledFilter_isPiecewiseContinuousOn`,
  `iResNetReconstruct_oneParam_eq_spectralFilterOp`,
  `hasSum_iResNetReconstruct_oneParam`,
  `hasSum_iResNetReconstruct_oneParam_factorization`.
* `approxPropertySet_oneParam_eq_ker_sub`,
  `approxPropertySet_oneParam_eq_span`,
  `hasSum_norm_sq_iResNetInv_gram_sub_oneParam`,
  `tendsto_iResNetInv_gram_oneParam`,
  `tendsto_iResNetReconstruct_oneParam`,
  `tendsto_iResNetReconstruct_oneParam_via_filter`.

## Source correspondence

Corresponds to `main_1.tex` (`arXiv:2306.01335`) Subsection 4.1:
- `(4.1)`, `\label{lem:one_parameter_network}` (Lemma 4.1), and `\label{eq:filter-Tikhonov}`
  (`(4.2)`): `oneParamMap`, `lipschitzWith_oneParamMap_iff`,
  `norm_id_sub_gramOp_le_one_of_opNorm_le_one`, `lipschitzWith_oneParamMap_of_opNorm_le_one`,
  `norm_id_sub_gramOp_eq_one_of_ker_nontrivial`,
  `norm_id_sub_gramOp_eq_one_of_isCompact_infiniteDimensional`,
  `approxTrainingLoss_oneParamMap`, `isMinOn_and_unique_oneParam_approxTrainingLoss`,
  `tikhonovRescaledFilter`, `tikhonovRescaledFilter_eq_factorization`,
  `iResNetReconstruct_oneParam_eq_spectralFilterOp`,
  `hasSum_iResNetReconstruct_oneParam`,
  `hasSum_iResNetReconstruct_oneParam_factorization`.
- Remark 4.1 (`(4.3)`, lines 757–768): `approxPropertySet_oneParam_eq_ker_sub`,
  `approxPropertySet_oneParam_eq_span`, `hasSum_norm_sq_iResNetInv_gram_sub_oneParam`,
  `tendsto_iResNetInv_gram_oneParam`, `tendsto_iResNetReconstruct_oneParam`,
  `tendsto_iResNetReconstruct_oneParam_via_filter`.

## Formalization Notes

* **Lemma 4.1 (`\label{lem:one_parameter_network}`, `arXiv:2306.01335`)**:
  Assuming only `‖Atilde‖ ≤ 1` (or even `‖Atilde‖ = 1`) and
  `∃ i, gramOp Atilde (xData i) ≠ xData i` does not make `k = L` a minimizer or unique minimizer
  of `(4.1)`: if `‖id - gramOp Atilde‖ < 1`, then `LipschitzWith L.toNNReal (oneParamMap Atilde k)`
  holds for `|k| ≤ L / ‖id - gramOp Atilde‖`, allowing values `k > L` (when `0 < L < 1`) with
  strictly smaller training loss. Requiring `‖ContinuousLinearMap.id ℝ X - gramOp Atilde‖ = 1`
  repairs Lemma 4.1; this equality holds automatically under `‖Atilde‖ ≤ 1` whenever `ker Atilde`
  is nontrivial or `Atilde` is compact on an infinite-dimensional real Hilbert space.
-/

public section

namespace Papers.arxiv_2306_01335

open Filter Topology
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right coe_coe hasSum_spectralFilterOp
  id_apply inner_spectralDiagOp opNorm_le_bound spectralFilterOp spectralFilterOp_def
  spectralFilterWithBias spectralFilterWithBias_apply)
open scoped InnerProductSpace NNReal

section OneParam

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Residual map `x ↦ k • (x - gramOp Atilde x)` for the one-parameter iResNet architecture. -/
noncomputable def oneParamMap (Atilde : X →L[ℝ] Y) (k : ℝ) (x : X) : X :=
  k • (x - gramOp Atilde x)

/-- Definitional formula for `oneParamMap`. -/
theorem oneParamMap_def (Atilde : X →L[ℝ] Y) (k : ℝ) :
    oneParamMap Atilde k = fun x ↦ k • (x - gramOp Atilde x) := by
  rfl

/-- Evaluation formula for `oneParamMap`. -/
@[simp, grind =]
theorem oneParamMap_apply (Atilde : X →L[ℝ] Y) (k : ℝ) (x : X) :
    oneParamMap Atilde k x = k • (x - gramOp Atilde x) := by
  rfl

private theorem oneParamMap_eq_clm (Atilde : X →L[ℝ] Y) (k : ℝ) :
    oneParamMap Atilde k = ⇑(k • (ContinuousLinearMap.id ℝ X - gramOp Atilde)) := by
  ext x
  simp [oneParamMap_apply]

/-- Exact Lipschitz characterization of `oneParamMap Atilde k`:
`LipschitzWith L (oneParamMap Atilde k) ↔ |k| * ‖id - gramOp Atilde‖ ≤ L`. -/
theorem lipschitzWith_oneParamMap_iff (Atilde : X →L[ℝ] Y) (k : ℝ) (L : ℝ≥0) :
    LipschitzWith L (oneParamMap Atilde k) ↔
      |k| * ‖ContinuousLinearMap.id ℝ X - gramOp Atilde‖ ≤ (L : ℝ) := by
  let T : X →L[ℝ] X := k • (ContinuousLinearMap.id ℝ X - gramOp Atilde)
  have hT_eq : oneParamMap Atilde k = ⇑T := oneParamMap_eq_clm Atilde k
  have hnormT : ‖T‖ = |k| * ‖ContinuousLinearMap.id ℝ X - gramOp Atilde‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  rw [hT_eq, ← hnormT]
  constructor
  · intro hLip
    refine opNorm_le_bound T L.coe_nonneg fun x ↦ ?_
    simpa only [map_zero, dist_eq_norm, sub_zero] using hLip.dist_le_mul x 0
  · intro hle
    exact T.lipschitzWith.weaken (by exact_mod_cast hle)

/-- When `‖Atilde‖ ≤ 1`, the operator `id - gramOp Atilde` has operator norm at most `1`. -/
theorem norm_id_sub_gramOp_le_one_of_opNorm_le_one (Atilde : X →L[ℝ] Y) (hnorm : ‖Atilde‖ ≤ 1) :
    ‖ContinuousLinearMap.id ℝ X - gramOp Atilde‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hgram_norm : ‖gramOp Atilde x‖ ≤ ‖Atilde x‖ := by
    rw [gramOp_apply]
    calc
      ‖Atilde.adjoint (Atilde x)‖ ≤ ‖Atilde.adjoint‖ * ‖Atilde x‖ := Atilde.adjoint.le_opNorm _
      _ = ‖Atilde‖ * ‖Atilde x‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * ‖Atilde x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ‖Atilde x‖ := one_mul _
  have hsq : ‖(ContinuousLinearMap.id ℝ X - gramOp Atilde) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sub_apply, id_apply, norm_sub_sq_real]
    have hinner : ⟪x, gramOp Atilde x⟫_ℝ = ‖Atilde x‖ ^ 2 := by
      rw [gramOp_apply, adjoint_inner_right, real_inner_self_eq_norm_sq]
    have hgram_sq : ‖gramOp Atilde x‖ ^ 2 ≤ ‖Atilde x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hgram_norm 2
    linarith [sq_nonneg ‖Atilde x‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg x) two_ne_zero).mp hsq

/-- When `‖Atilde‖ ≤ 1` and `0 ≤ L`, `oneParamMap Atilde L` is `L`-Lipschitz. -/
theorem lipschitzWith_oneParamMap_of_opNorm_le_one (Atilde : X →L[ℝ] Y) (hnorm : ‖Atilde‖ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) :
    LipschitzWith L.toNNReal (oneParamMap Atilde L) := by
  rw [lipschitzWith_oneParamMap_iff, Real.coe_toNNReal L hL, abs_of_nonneg hL]
  calc
    L * ‖ContinuousLinearMap.id ℝ X - gramOp Atilde‖ ≤ L * 1 :=
      mul_le_mul_of_nonneg_left (norm_id_sub_gramOp_le_one_of_opNorm_le_one Atilde hnorm) hL
    _ = L := mul_one L

/-- If `‖Atilde‖ ≤ 1` and `ker Atilde` is nontrivial, then `‖id - gramOp Atilde‖ = 1`. -/
theorem norm_id_sub_gramOp_eq_one_of_ker_nontrivial (Atilde : X →L[ℝ] Y) (hnorm : ‖Atilde‖ ≤ 1)
    (hker : Nontrivial (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))) :
    ‖ContinuousLinearMap.id ℝ X - gramOp Atilde‖ = 1 := by
  refine le_antisymm (norm_id_sub_gramOp_le_one_of_opNorm_le_one Atilde hnorm) ?_
  obtain ⟨x, hx_mem, hx_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.nontrivial_iff_ne_bot.mp hker)
  have hx_ker : Atilde x = 0 := LinearMap.mem_ker.mp hx_mem
  have hgram : gramOp Atilde x = 0 := by rw [gramOp_apply, hx_ker, map_zero]
  have happly : (ContinuousLinearMap.id ℝ X - gramOp Atilde) x = x := by
    rw [sub_apply, id_apply, hgram, sub_zero]
  have hle : ‖x‖ ≤ ‖ContinuousLinearMap.id ℝ X - gramOp Atilde‖ * ‖x‖ := by
    simpa only [happly] using (ContinuousLinearMap.id ℝ X - gramOp Atilde).le_opNorm x
  exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hx_ne)).mp hle

/-- If `‖Atilde‖ ≤ 1` and `Atilde` is a compact operator on an infinite-dimensional real Hilbert
space `X`, then `‖id - gramOp Atilde‖ = 1`. -/
theorem norm_id_sub_gramOp_eq_one_of_isCompact_infiniteDimensional (Atilde : X →L[ℝ] Y)
    (hnorm : ‖Atilde‖ ≤ 1) (hcomp : IsCompactOperator Atilde) (hinfX : ¬ FiniteDimensional ℝ X) :
    ‖ContinuousLinearMap.id ℝ X - gramOp Atilde‖ = 1 := by
  obtain ⟨s, _, u, σ, hSVD, htend⟩ := hcomp.exists_isSVD
  by_cases hker : (LinearMap.ker (Atilde : X →ₗ[ℝ] Y)) = ⊥
  · have hinf : ¬ s.Finite := by
      intro hfin
      have hfin_rng : (Set.range ((↑) : s → X)).Finite := by
        simpa only [Subtype.range_coe] using hfin
      have hfin_span : FiniteDimensional ℝ (Submodule.span ℝ (Set.range ((↑) : s → X))) :=
        FiniteDimensional.span_of_finite ℝ hfin_rng
      have hclosed : IsClosed (Submodule.span ℝ (Set.range ((↑) : s → X)) : Set X) :=
        Submodule.isClosed_of_finiteDimensional _
      have htop : Submodule.span ℝ (Set.range ((↑) : s → X)) = ⊤ := by
        rw [← hclosed.submodule_topologicalClosure_eq,
          hSVD.closure_span_right_eq_orthogonal_ker, hker, Submodule.bot_orthogonal_eq_top]
      have hfin_top : FiniteDimensional ℝ (⊤ : Submodule ℝ X) := htop ▸ hfin_span
      have hfinX : FiniteDimensional ℝ X := (Submodule.topEquiv (R := ℝ) (M := X)).finiteDimensional
      exact hinfX hfinX
    refine le_antisymm (norm_id_sub_gramOp_le_one_of_opNorm_le_one Atilde hnorm) ?_
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hsq_tend : Tendsto (fun j : s ↦ σ j ^ 2) cofinite (𝓝 0) := by
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using htend.pow 2
    have hmem : {j : s | dist (σ j ^ 2) 0 < ε} ∈ (cofinite : Filter s) :=
      hsq_tend (Metric.ball_mem_nhds 0 hε)
    have hex : ∃ j : s, σ j ^ 2 < ε := by
      by_contra hnone
      push Not at hnone
      have hempty : {j : s | dist (σ j ^ 2) 0 < ε} = ∅ := by
        ext j
        simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
          abs_of_nonneg (sq_nonneg (σ j)), Set.mem_empty_iff_false, iff_false, not_lt]
        exact hnone j
      rw [hempty, Filter.mem_cofinite, Set.compl_empty] at hmem
      exact hinf (Set.finite_coe_iff.mp (Set.finite_univ_iff.mp hmem))
    obtain ⟨j, hj⟩ := hex
    have hle1 : σ j ^ 2 ≤ 1 := hSVD.singularValue_sq_le_one hnorm j
    have happly : (ContinuousLinearMap.id ℝ X - gramOp Atilde) (j : X) =
        (1 - σ j ^ 2) • (j : X) := by
      rw [sub_apply, id_apply, gramOp_def, hSVD.gram_apply_right j, sub_smul, one_smul]
    have hnorm_j : ‖(j : X)‖ = 1 := hSVD.orthonormal_right.norm_eq_one j
    have hbound : 1 - σ j ^ 2 ≤ ‖ContinuousLinearMap.id ℝ X - gramOp Atilde‖ := by
      calc
        1 - σ j ^ 2 = ‖(1 - σ j ^ 2) • (j : X)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle1), hnorm_j, mul_one]
        _ = ‖(ContinuousLinearMap.id ℝ X - gramOp Atilde) (j : X)‖ := by rw [happly]
        _ ≤ ‖ContinuousLinearMap.id ℝ X - gramOp Atilde‖ * ‖(j : X)‖ :=
          (ContinuousLinearMap.id ℝ X - gramOp Atilde).le_opNorm _
        _ = ‖ContinuousLinearMap.id ℝ X - gramOp Atilde‖ := by rw [hnorm_j, mul_one]
    linarith
  · have hnt : Nontrivial (LinearMap.ker (Atilde : X →ₗ[ℝ] Y)) :=
      Submodule.nontrivial_iff_ne_bot.mpr hker
    exact norm_id_sub_gramOp_eq_one_of_ker_nontrivial Atilde hnorm hnt

/-- Exact factorization of the empirical approximation training loss on `oneParamMap Atilde k`. -/
theorem approxTrainingLoss_oneParamMap {N : ℕ} (Atilde : X →L[ℝ] Y) (k : ℝ)
    (xData : Fin N → X) :
    approxTrainingLoss Atilde (oneParamMap Atilde k) xData =
      (1 - k) ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖xData i - gramOp Atilde (xData i)‖ ^ 2) := by
  rw [approxTrainingLoss_def]
  have hterm : ∀ i : Fin N,
      ‖iResNetPhi (oneParamMap Atilde k) (xData i) - gramOp Atilde (xData i)‖ ^ 2 =
        (1 - k) ^ 2 * ‖xData i - gramOp Atilde (xData i)‖ ^ 2 := fun i ↦ by
    have hsub :
        iResNetPhi (oneParamMap Atilde k) (xData i) - gramOp Atilde (xData i) =
          (1 - k) • (xData i - gramOp Atilde (xData i)) := by
      rw [iResNetPhi_apply, oneParamMap_apply]
      module
    rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- When `‖id - gramOp Atilde‖ = 1`, `L ∈ [0, 1)`, `N ≠ 0`, and at least one training sample
satisfies `gramOp Atilde (xData i) ≠ xData i`, `k = L` is the unique global minimizer of
`approxTrainingLoss Atilde (oneParamMap Atilde k) xData` subject to
`LipschitzWith L.toNNReal (oneParamMap Atilde k)`. -/
theorem isMinOn_and_unique_oneParam_approxTrainingLoss {N : ℕ} [NeZero N]
    (Atilde : X →L[ℝ] Y) (hid : ‖ContinuousLinearMap.id ℝ X - gramOp Atilde‖ = 1)
    {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1) (xData : Fin N → X)
    (hdata : ∃ i : Fin N, gramOp Atilde (xData i) ≠ xData i) :
    let S : Set ℝ := {k : ℝ | LipschitzWith L.toNNReal (oneParamMap Atilde k)}
    L ∈ S ∧
      IsMinOn (fun k ↦ approxTrainingLoss Atilde (oneParamMap Atilde k) xData) S L ∧
      ∀ k ∈ S,
        approxTrainingLoss Atilde (oneParamMap Atilde k) xData ≤
          approxTrainingLoss Atilde (oneParamMap Atilde L) xData → k = L := by
  intro S
  have hS_iff : ∀ k : ℝ, k ∈ S ↔ |k| ≤ L := fun k ↦ by
    change LipschitzWith L.toNNReal (oneParamMap Atilde k) ↔ |k| ≤ L
    rw [lipschitzWith_oneParamMap_iff, hid, mul_one, Real.coe_toNNReal L hL.1]
  have hL_mem : L ∈ S := (hS_iff L).mpr (abs_of_nonneg hL.1).le
  set c : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, ‖xData i - gramOp Atilde (xData i)‖ ^ 2
  have hc_pos : 0 < c := by
    obtain ⟨i₀, hi₀⟩ := hdata
    have hN_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
    have hterm_pos : 0 < ‖xData i₀ - gramOp Atilde (xData i₀)‖ ^ 2 := by
      rw [sq_pos_iff, norm_ne_zero_iff]
      exact fun h ↦ hi₀ (sub_eq_zero.mp h).symm
    have hsum_pos : 0 < ∑ i : Fin N, ‖xData i - gramOp Atilde (xData i)‖ ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
    exact mul_pos hN_pos hsum_pos
  have hmin : IsMinOn (fun k ↦ approxTrainingLoss Atilde (oneParamMap Atilde k) xData) S L := by
    intro k hk
    have hk_le : k ≤ L := (le_abs_self k).trans ((hS_iff k).mp hk)
    have h1L_pos : 0 ≤ 1 - L := sub_nonneg.mpr hL.2.le
    have h1k_ge : 1 - L ≤ 1 - k := sub_le_sub_left hk_le 1
    have hsq : (1 - L) ^ 2 ≤ (1 - k) ^ 2 := pow_le_pow_left₀ h1L_pos h1k_ge 2
    change approxTrainingLoss Atilde (oneParamMap Atilde L) xData ≤
      approxTrainingLoss Atilde (oneParamMap Atilde k) xData
    rw [approxTrainingLoss_oneParamMap, approxTrainingLoss_oneParamMap]
    exact mul_le_mul_of_nonneg_right hsq hc_pos.le
  refine ⟨hL_mem, hmin, fun k hk hle ↦ ?_⟩
  rw [approxTrainingLoss_oneParamMap, approxTrainingLoss_oneParamMap] at hle
  have hsq : (1 - k) ^ 2 ≤ (1 - L) ^ 2 := le_of_mul_le_mul_right hle hc_pos
  have hk_le : k ≤ L := (le_abs_self k).trans ((hS_iff k).mp hk)
  have h1L_pos : 0 < 1 - L := sub_pos.mpr hL.2
  have h1k_ge : 1 - L ≤ 1 - k := sub_le_sub_left hk_le 1
  have h1k_le : 1 - k ≤ 1 - L :=
    (pow_le_pow_iff_left₀ (h1L_pos.le.trans h1k_ge) h1L_pos.le two_ne_zero).mp hsq
  linarith

/-- Rescaled Tikhonov spectral filter `s ↦ (1 - L + L * s)⁻¹` induced by the one-parameter
network `oneParamMap Atilde L`. -/
noncomputable def tikhonovRescaledFilter (L s : ℝ) : ℝ :=
  (1 - L + L * s)⁻¹

/-- Definitional formula for `tikhonovRescaledFilter`. -/
theorem tikhonovRescaledFilter_def (L : ℝ) :
    tikhonovRescaledFilter L = fun s ↦ (1 - L + L * s)⁻¹ := by
  rfl

/-- Evaluation formula for `tikhonovRescaledFilter`. -/
@[simp, grind =]
theorem tikhonovRescaledFilter_apply (L s : ℝ) :
    tikhonovRescaledFilter L s = (1 - L + L * s)⁻¹ := by
  rfl

/-- Factorization of `tikhonovRescaledFilter` into standard Tikhonov form for `0 < L`:
`tikhonovRescaledFilter L s = L⁻¹ * ((1 - L) / L + s)⁻¹`. -/
theorem tikhonovRescaledFilter_eq_factorization {L : ℝ} (hL : 0 < L) (s : ℝ) :
    tikhonovRescaledFilter L s = L⁻¹ * ((1 - L) / L + s)⁻¹ := by
  rw [tikhonovRescaledFilter_apply, ← mul_inv]
  congr 1
  field_simp [hL.ne']

omit [CompleteSpace X] [CompleteSpace Y] in
/-- For `L ∈ [0, 1)`, `tikhonovRescaledFilter L` is piecewise continuous on `[0, ‖Atilde‖ ^ 2]`. -/
theorem tikhonovRescaledFilter_isPiecewiseContinuousOn (Atilde : X →L[ℝ] Y) {L : ℝ}
    (hL : L ∈ Set.Ico (0 : ℝ) 1) :
    Real.IsPiecewiseContinuousOn 0 (‖Atilde‖ ^ 2) (tikhonovRescaledFilter L) := by
  refine Real.IsPiecewiseContinuousOn.of_continuousOn ?_
  rw [tikhonovRescaledFilter_def]
  refine continuousOn_inv₀.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    fun s hs ↦ ?_
  have hden : 0 < 1 - L + L * s :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hL.2) (mul_nonneg hL.1 hs.1)
  exact hden.ne'

omit [CompleteSpace Y] in
private theorem eq_of_mem_orthogonal_ker_of_inner_eq {ι : Type*}
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    (hx₂ : x₂ ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    (hinner : ∀ j, ⟪x₁, v j⟫_ℝ = ⟪x₂, v j⟫_ℝ) : x₁ = x₂ := by
  have hx₁_mem : x₁ ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure :=
    h.closure_span_right_eq_orthogonal_ker.symm ▸ hx₁
  have hx₂_mem : x₂ ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure :=
    h.closure_span_right_eq_orthogonal_ker.symm ▸ hx₂
  have h1 := InnerProductSpace.hasSum_inner_smul_of_mem_closure_span h.orthonormal_right hx₁_mem
  have h2 := InnerProductSpace.hasSum_inner_smul_of_mem_closure_span h.orthonormal_right hx₂_mem
  exact h1.unique (h2.congr_fun fun j ↦ by rw [hinner j])

private theorem inner_gramOp_right {ι : Type*} {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (x : X) (j : ι) :
    ⟪gramOp Atilde x, v j⟫_ℝ = σ j ^ 2 * ⟪x, v j⟫_ℝ := by
  rw [gramOp_apply, adjoint_inner_left, h.apply_right j, real_inner_smul_right,
    h.inner_apply_left, ← mul_assoc, sq]

private theorem inner_adjoint_right {ι : Type*} {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (y : Y) (j : ι) :
    ⟪Atilde.adjoint y, v j⟫_ℝ = σ j * ⟪y, u j⟫_ℝ := by
  rw [adjoint_inner_left, h.apply_right j, real_inner_smul_right]

/-- Identification of the one-parameter reconstruction operator with the rescaled Tikhonov
spectral filter operator. -/
theorem iResNetReconstruct_oneParam_eq_spectralFilterOp {ι : Type*}
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1)
    (y : Y) :
    iResNetReconstruct Atilde (oneParamMap Atilde L) (Real.toNNReal_lt_one.mpr hL.2)
        (lipschitzWith_oneParamMap_of_opNorm_le_one Atilde hnorm hL.1) y =
      spectralFilterOp h (tikhonovRescaledFilter L)
        (h.bddAbove_abs_mul_singularValue
          (h.isPiecewiseContinuousOn_bddAbove_abs
            (tikhonovRescaledFilter_isPiecewiseContinuousOn Atilde hL))) y := by
  let xbar := iResNetReconstruct Atilde (oneParamMap Atilde L) (Real.toNNReal_lt_one.mpr hL.2)
    (lipschitzWith_oneParamMap_of_opNorm_le_one Atilde hnorm hL.1) y
  let hr := h.bddAbove_abs_mul_singularValue
    (h.isPiecewiseContinuousOn_bddAbove_abs
      (tikhonovRescaledFilter_isPiecewiseContinuousOn Atilde hL))
  let xrhs := spectralFilterOp h (tikhonovRescaledFilter L) hr y
  have hxbar_eq : iResNetPhi (oneParamMap Atilde L) xbar = Atilde.adjoint y :=
    iResNetPhi_iResNetInv _ _ _ _
  have hxbar_orth : xbar ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro k hk
    have hAk : Atilde k = 0 := hk
    have hgram_k : ⟪gramOp Atilde xbar, k⟫_ℝ = 0 := by
      rw [gramOp_apply, adjoint_inner_left, hAk, inner_zero_right]
    have hadj_k : ⟪Atilde.adjoint y, k⟫_ℝ = 0 := by
      rw [adjoint_inner_left, hAk, inner_zero_right]
    have hid_k : (1 - L) * ⟪xbar, k⟫_ℝ = 0 := by
      have hid := congrArg (fun z ↦ ⟪z, k⟫_ℝ) hxbar_eq
      rw [iResNetPhi_apply, oneParamMap_apply, inner_sub_left, real_inner_smul_left,
        inner_sub_left, hgram_k, sub_zero, hadj_k] at hid
      linarith
    rw [real_inner_comm]
    exact (mul_eq_zero.mp hid_k).resolve_left (sub_pos.mpr hL.2).ne'
  have hxrhs_orth : xrhs ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ := by
    rw [← h.closure_span_right_eq_orthogonal_ker]
    refine isClosed_closure.mem_of_tendsto (hasSum_spectralFilterOp h _ hr y) ?_
    refine Eventually.of_forall fun s ↦ Submodule.le_topologicalClosure _ ?_
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine eq_of_mem_orthogonal_ker_of_inner_eq h hxbar_orth hxrhs_orth fun j ↦ ?_
  have hden_pos : 0 < 1 - L + L * σ j ^ 2 :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hL.2) (mul_nonneg hL.1 (sq_nonneg _))
  have hxbar_j : (1 - L + L * σ j ^ 2) * ⟪xbar, v j⟫_ℝ = σ j * ⟪y, u j⟫_ℝ := by
    have hid := congrArg (fun z ↦ ⟪z, v j⟫_ℝ) hxbar_eq
    rw [iResNetPhi_apply, oneParamMap_apply, inner_sub_left, real_inner_smul_left,
      inner_sub_left, inner_gramOp_right h, inner_adjoint_right h] at hid
    linarith
  have hxbar_coord : ⟪xbar, v j⟫_ℝ = tikhonovRescaledFilter L (σ j ^ 2) * σ j * ⟪y, u j⟫_ℝ := by
    rw [tikhonovRescaledFilter_apply, mul_assoc]
    exact eq_inv_mul_iff_mul_eq₀ hden_pos.ne' |>.mpr hxbar_j
  have hxrhs_coord : ⟪xrhs, v j⟫_ℝ = tikhonovRescaledFilter L (σ j ^ 2) * σ j * ⟪y, u j⟫_ℝ := by
    dsimp only [xrhs]
    rw [spectralFilterOp_def, inner_spectralDiagOp]
  exact hxbar_coord.trans hxrhs_coord.symm

/-- Unconditional SVD expansion for the one-parameter iResNet reconstruction at `k = L`. -/
theorem hasSum_iResNetReconstruct_oneParam {ι : Type*}
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1)
    (y : Y) :
    HasSum (fun j ↦ (tikhonovRescaledFilter L (σ j ^ 2) * σ j * ⟪y, u j⟫_ℝ) • v j)
      (iResNetReconstruct Atilde (oneParamMap Atilde L) (Real.toNNReal_lt_one.mpr hL.2)
        (lipschitzWith_oneParamMap_of_opNorm_le_one Atilde hnorm hL.1) y) := by
  rw [iResNetReconstruct_oneParam_eq_spectralFilterOp h hnorm hL y]
  exact hasSum_spectralFilterOp h _ _ y

/-- Factored Tikhonov SVD expansion for `L ∈ (0, 1)`. -/
theorem hasSum_iResNetReconstruct_oneParam_factorization {ι : Type*}
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : L ∈ Set.Ioo (0 : ℝ) 1)
    (y : Y) :
    HasSum (fun j ↦ (L⁻¹ * ((1 - L) / L + σ j ^ 2)⁻¹ * σ j * ⟪y, u j⟫_ℝ) • v j)
      (iResNetReconstruct Atilde (oneParamMap Atilde L) (Real.toNNReal_lt_one.mpr hL.2)
        (lipschitzWith_oneParamMap_of_opNorm_le_one Atilde hnorm hL.1.le) y) := by
  refine (hasSum_iResNetReconstruct_oneParam h hnorm ⟨hL.1.le, hL.2⟩ y).congr_fun fun j ↦ ?_
  rw [tikhonovRescaledFilter_eq_factorization hL.1]

/-- The approximation property set of `oneParamMap Atilde` equals `ker (id - gramOp Atilde)`. -/
theorem approxPropertySet_oneParam_eq_ker_sub (Atilde : X →L[ℝ] Y) :
    approxPropertySet Atilde (oneParamMap Atilde) =
      (LinearMap.ker (ContinuousLinearMap.id ℝ X - gramOp Atilde : X →ₗ[ℝ] X) : Set X) := by
  ext x
  rw [mem_approxPropertySet_iff, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply,
    coe_coe, coe_coe, id_apply]
  constructor
  · rintro ⟨ψ, happrox⟩
    obtain ⟨hψ, C, _, hC⟩ :=
      (hasLocalApproxProperty_iff_exists_bound Atilde (oneParamMap Atilde) ψ x).mp happrox
    have hbound : ∀ᶠ L in 𝓝[<] 1, ‖x - gramOp Atilde x‖ ≤ C * ψ (1 - L) := by
      filter_upwards [hC, eventually_nhdsWithin_of_forall fun _ hL ↦ hL] with L hCL (hL : L < 1)
      have hpos : 0 < 1 - L := sub_pos.mpr hL
      have hdiff : gramOp Atilde x - iResNetPhi (oneParamMap Atilde L) x =
          -(1 - L) • (x - gramOp Atilde x) := by
        rw [iResNetPhi_apply, oneParamMap_apply]
        module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hpos] at hCL
      have hdiv : (1 - L) * ‖x - gramOp Atilde x‖ ≤ (1 - L) * (C * ψ (1 - L)) := by linarith
      exact le_of_mul_le_mul_left hdiv hpos
    have hlim : Tendsto (fun L : ℝ ↦ C * ψ (1 - L)) (𝓝[<] 1) (𝓝 0) := by
      simpa only [mul_zero] using hψ.tendsto_sub_one_nhdsLT.const_mul C
    exact norm_le_zero_iff.mp (ge_of_tendsto hlim hbound)
  · intro hx
    refine ⟨id, Real.isIndexFunction_id, Asymptotics.IsBigO.of_bound 0 ?_⟩
    refine Eventually.of_forall fun L ↦ ?_
    have hdiff : gramOp Atilde x - iResNetPhi (oneParamMap Atilde L) x = 0 := by
      rw [iResNetPhi_apply, oneParamMap_apply, hx, smul_zero, sub_zero,
        sub_eq_zero.mpr (sub_eq_zero.mp hx).symm]
    rw [hdiff, norm_zero, zero_mul]

/-- Under a unique maximal singular value `σ j₀ = 1` (`∀ j ≠ j₀, σ j < 1`), the approximation
property set of `oneParamMap Atilde` equals `span {v j₀}`. -/
theorem approxPropertySet_oneParam_eq_span {ι : Type*}
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (j₀ : ι) (hσ1 : σ j₀ = 1) (hgap : ∀ j ≠ j₀, σ j < 1) :
    approxPropertySet Atilde (oneParamMap Atilde) =
      (Submodule.span ℝ ({v j₀} : Set X) : Set X) := by
  classical
  rw [approxPropertySet_oneParam_eq_ker_sub]
  ext x
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, coe_coe, coe_coe, id_apply,
    sub_eq_zero, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hx_orth : x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro k hk
      have hAk : Atilde k = 0 := hk
      nth_rw 1 [hx]
      rw [gramOp_apply, real_inner_comm, adjoint_inner_left, hAk, inner_zero_right]
    have hx_mem : x ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure :=
      h.closure_span_right_eq_orthogonal_ker.symm ▸ hx_orth
    have hx_sum :=
      InnerProductSpace.hasSum_inner_smul_of_mem_closure_span h.orthonormal_right hx_mem
    have hcoord : ∀ j ≠ j₀, ⟪x, v j⟫_ℝ = 0 := fun j hj ↦ by
      have hid : ⟪x, v j⟫_ℝ = σ j ^ 2 * ⟪x, v j⟫_ℝ := by
        nth_rw 1 [hx, inner_gramOp_right h]
      have hmul : (1 - σ j ^ 2) * ⟪x, v j⟫_ℝ = 0 := by linarith
      have hlt : σ j ^ 2 < 1 := by
        have hpos := h.singularValue_pos j
        nlinarith [hgap j hj]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_pos.mpr hlt).ne'
    have hsingle : HasSum (fun j ↦ if j = j₀ then ⟪x, v j₀⟫_ℝ • v j₀ else 0) x := by
      refine hx_sum.congr_fun fun j ↦ ?_
      by_cases hj : j = j₀
      · subst hj; simp
      · simp only [hj, ↓reduceIte, hcoord j hj, zero_smul]
    exact ⟨⟪x, v j₀⟫_ℝ, (hsingle.unique (hasSum_ite_eq j₀ _)).symm⟩
  · rintro ⟨c, rfl⟩
    rw [map_smul, gramOp_def, h.gram_apply_right j₀, hσ1, one_pow, one_smul]

/-- Exact squared-norm error expansion for
`iResNetInv (oneParamMap Atilde L) _ _ (gramOp Atilde x†)` when `x† ∈ (ker Atilde)ᗮ`. -/
theorem hasSum_norm_sq_iResNetInv_gram_sub_oneParam {ι : Type*}
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1)
    {xdag : X} (hx : xdag ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ) :
    HasSum
      (fun j ↦ (σ j ^ 2 / (1 - L * (1 - σ j ^ 2)) - 1) ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2)
      (‖iResNetInv (oneParamMap Atilde L) (Real.toNNReal_lt_one.mpr hL.2)
          (lipschitzWith_oneParamMap_of_opNorm_le_one Atilde hnorm hL.1)
          (gramOp Atilde xdag) - xdag‖ ^ 2) := by
  have hrec :
      iResNetInv (oneParamMap Atilde L) (Real.toNNReal_lt_one.mpr hL.2)
          (lipschitzWith_oneParamMap_of_opNorm_le_one Atilde hnorm hL.1) (gramOp Atilde xdag) =
        spectralFilterOp h (tikhonovRescaledFilter L)
          (h.bddAbove_abs_mul_singularValue
            (h.isPiecewiseContinuousOn_bddAbove_abs
              (tikhonovRescaledFilter_isPiecewiseContinuousOn Atilde hL)))
          (Atilde xdag) := by
    rw [← iResNetReconstruct_oneParam_eq_spectralFilterOp h hnorm hL (Atilde xdag),
      iResNetReconstruct_apply, gramOp_apply]
  rw [hrec]
  refine (h.hasSum_norm_sq_spectralFilterOp_sub (tikhonovRescaledFilter L) _ hx).congr_fun
    fun j ↦ ?_
  rw [tikhonovRescaledFilter_apply, mul_pow]
  congr 2
  have heq : 1 - L + L * σ j ^ 2 = 1 - L * (1 - σ j ^ 2) := by ring
  rw [heq, div_eq_inv_mul]

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem tikhonovRescaledFilter_tendsto {ι : Type*}
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (j : ι) :
    Tendsto (fun L ↦ tikhonovRescaledFilter L (σ j ^ 2)) (𝓝[<] 1) (𝓝 (σ j ^ 2)⁻¹) := by
  have hcont : Continuous fun L : ℝ ↦ 1 - L + L * σ j ^ 2 :=
    (continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)
  have hne : 1 - (1 : ℝ) + 1 * σ j ^ 2 ≠ 0 := by
    have hσ := sq_pos_of_pos (h.singularValue_pos j)
    linarith
  have hlim : Tendsto (fun L : ℝ ↦ (1 - L + L * σ j ^ 2)⁻¹)
      (𝓝[<] 1) (𝓝 (1 - (1 : ℝ) + 1 * σ j ^ 2)⁻¹) :=
    ((hcont.tendsto 1).mono_left nhdsWithin_le_nhds).inv₀ hne
  simpa only [sub_self, zero_add, one_mul, tikhonovRescaledFilter_def] using hlim

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem tikhonovRescaledFilter_mul_sq_le_one {ι : Type*}
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ)
    (hnorm : ‖Atilde‖ ≤ 1) {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1) (j : ι) :
    σ j ^ 2 * |tikhonovRescaledFilter L (σ j ^ 2)| ≤ 1 := by
  have hden : 0 < 1 - L + L * σ j ^ 2 :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hL.2) (mul_nonneg hL.1 (sq_nonneg _))
  rw [tikhonovRescaledFilter_apply, abs_of_pos (inv_pos.mpr hden), ← div_eq_mul_inv,
    div_le_one hden]
  nlinarith [h.singularValue_sq_le_one hnorm j, sub_pos.mpr hL.2]

/-- Under `‖Atilde‖ ≤ 1`, the weaker inverse-approximation condition converges to `x†` for every
`x† ∈ (ker Atilde)ᗮ`. -/
theorem tendsto_iResNetInv_gram_oneParam {ι : Type*}
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1)
    {xdag : X} (hx : xdag ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ) :
    Tendsto
      (fun M ↦ if hM : M ∈ Set.Ico (0 : ℝ) 1 then
        iResNetInv (oneParamMap Atilde M) (Real.toNNReal_lt_one.mpr hM.2)
          (lipschitzWith_oneParamMap_of_opNorm_le_one Atilde hnorm hM.1) (gramOp Atilde xdag)
      else xdag)
      (𝓝[<] 1) (𝓝 xdag) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hspec := h.tendsto_norm_spectralFilterOp_apply_sub tikhonovRescaledFilter
    (fun L hL ↦ h.isPiecewiseContinuousOn_bddAbove_abs
      (tikhonovRescaledFilter_isPiecewiseContinuousOn Atilde hL))
    (tikhonovRescaledFilter_tendsto h) zero_le_one
    (fun L hL j ↦ tikhonovRescaledFilter_mul_sq_le_one h hnorm hL j) hx
  refine hspec.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with M hM
  rw [dite_eq_left hM, dite_eq_left hM,
    ← iResNetReconstruct_oneParam_eq_spectralFilterOp h hnorm hM (Atilde xdag),
    iResNetReconstruct_apply, gramOp_apply]

/-- Convergence of the one-parameter iResNet reconstruction for arbitrary `x† ∈ (ker Atilde)ᗮ`
via `tendsto_iResNetReconstruct_of_tendsto_iResNetInv_gram`. -/
theorem tendsto_iResNetReconstruct_oneParam {ι : Type*}
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1)
    {xdag : X} (hx_orth : xdag ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    {y : Y} (hx : Atilde xdag = y) {yd : ℝ → Y} (hyd : ∀ δ > 0, ‖yd δ - y‖ ≤ δ)
    {L : ℝ → ℝ} (hL_mem : ∀ δ > 0, L δ ∈ Set.Ico (0 : ℝ) 1)
    (hL_lim : Tendsto L (𝓝[>] 0) (𝓝 1))
    (hL_rate : Tendsto (fun δ ↦ δ / (1 - L δ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun δ ↦ if hδ : 0 < δ then
        iResNetReconstruct Atilde (oneParamMap Atilde (L δ))
          (Real.toNNReal_lt_one.mpr (hL_mem δ hδ).2)
          (lipschitzWith_oneParamMap_of_opNorm_le_one Atilde hnorm (hL_mem δ hδ).1) (yd δ)
      else xdag)
      (𝓝[>] 0) (𝓝 xdag) := by
  let hlip : ∀ M ∈ Set.Ico (0 : ℝ) 1, LipschitzWith (Real.toNNReal M) (oneParamMap Atilde M) :=
    fun M hM ↦ lipschitzWith_oneParamMap_of_opNorm_le_one Atilde hnorm hM.1
  refine (tendsto_iResNetReconstruct_of_tendsto_iResNetInv_gram Atilde hx hyd hlip
    (tendsto_iResNetInv_gram_oneParam h hnorm hx_orth) hL_mem hL_lim hL_rate).congr' ?_
  filter_upwards [eventually_nhdsWithin_of_forall fun _ hδ ↦ hδ] with δ (hδ : 0 < δ)
  simp only [dite_eq_left hδ]

/-- Convergence of the one-parameter iResNet reconstruction for arbitrary `x† ∈ (ker Atilde)ᗮ`
via spectral filter theory under the Tikhonov parameter-choice condition. -/
theorem tendsto_iResNetReconstruct_oneParam_via_filter {ι : Type*}
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (hnorm : ‖Atilde‖ ≤ 1)
    {xdag : X} (hx_orth : xdag ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    {yd : ℝ → Y} (hyd : ∀ δ > 0, ‖yd δ - Atilde xdag‖ ≤ δ)
    {L : ℝ → ℝ} (hL_mem : ∀ δ > 0, L δ ∈ Set.Ico (0 : ℝ) 1)
    (hL_lim : Tendsto L (𝓝[>] 0) (𝓝 1))
    (hL_param : Tendsto
      (fun δ ↦ δ * Real.sqrt (⨆ i, |tikhonovRescaledFilter (L δ) (σ i ^ 2)|)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun δ ↦ if hδ : 0 < δ then
        iResNetReconstruct Atilde (oneParamMap Atilde (L δ))
          (Real.toNNReal_lt_one.mpr (hL_mem δ hδ).2)
          (lipschitzWith_oneParamMap_of_opNorm_le_one Atilde hnorm (hL_mem δ hδ).1) (yd δ)
      else xdag)
      (𝓝[>] 0) (𝓝 xdag) := by
  have hb : Tendsto (fun _ : ℝ ↦ ‖(0 : X)‖) (𝓝[<] 1) (𝓝 0) := by simp
  have hspec := h.tendsto_spectralFilterWithBias_of_piecewiseContinuous tikhonovRescaledFilter
    (fun _ ↦ 0) (fun M hM ↦ tikhonovRescaledFilter_isPiecewiseContinuousOn Atilde hM)
    (tikhonovRescaledFilter_tendsto h) zero_le_one
    (fun M hM j ↦ tikhonovRescaledFilter_mul_sq_le_one h hnorm hM j)
    hb hx_orth hyd hL_mem hL_lim hL_param
  refine hspec.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_forall fun _ hδ ↦ hδ] with δ (hδ : 0 < δ)
  rw [dite_eq_left hδ, dite_eq_left hδ, spectralFilterWithBias_apply, zero_add,
    ← iResNetReconstruct_oneParam_eq_spectralFilterOp h hnorm (hL_mem δ hδ) (yd δ)]

end OneParam

end Papers.arxiv_2306_01335
