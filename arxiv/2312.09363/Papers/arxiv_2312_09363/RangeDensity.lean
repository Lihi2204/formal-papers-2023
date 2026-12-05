module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "A continuous field of Roe
   algebras", arXiv:2312.09363 (2025-03-05 revision), https://arxiv.org/abs/2312.09363. Original
   paper copyright (c) 2023-2025 V. Manuilov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2312_09363.CellSubspaces
public import Papers.arxiv_2312_09363.DiscretizationMaps

/-!
# Discretization Roe $C^*$-Algebra, Asymptotic Compression, and Range Density

This module formalizes Section 6 (`main.tex`, lines 505–552,
building on Lemma 6.1 in `CellSubspaces.lean`) of V. Manuilov, *A continuous field of Roe
algebras*, `arXiv:2312.09363` (2025-03-05 revision): the discretization Roe $C^*$-algebra
$C^*_{\mathcal{D}}(X)$, the hierarchy
$\mathbb{K}(L^2(X, \mu)) \subseteq C^*_{\mathcal{D}}(X) \subseteq C^*_k(X) \subseteq C^*(X)$,
repaired asymptotic compression $\alpha^{D_n}\beta^{D_n}(T) \to T$, repaired density of
$\bigcup_n \alpha^{D_n}(C^*_u(D_n))$ in $C^*_{\mathcal{D}}(X)$, exact verbatim compact-space
specializations to Špakula's algebra $C^*_k(X) = C^*(X) = \mathbb{K}(L^2(X, \mu))$, and bundled
compression and inclusion maps with asymptotic multiplicativity for Section 7.

## Main declarations

* `tendsto_proj_comp_sub_zero_of_tendsto_proj_comp_proj`, `tendsto_proj_comp_proj_sub_zero_iff`:
  equivalence between two-sided compression `P_n T P_n → T` and simultaneous left/right
  convergence `P_n T → T`, `T P_n → T`.
* `discretizationRoeSubalgebra`, `DiscretizationRoeAlgebra`, `canonicalAlphaRaw`,
  `canonicalBetaRaw`, `canonicalDiscretizationRoeSubalgebra`, `CanonicalDiscretizationRoeAlgebra`:
  norm-closed discretization Roe $C^*$-algebras $C^*_{\mathcal{D}}(X)$ for general and canonical
  controlled Delone sequences.
* `discretizationRoeSubalgebra_le_roeL2Subalgebra`,
  `discretizationRoeSubalgebra_le_spakulaRoeSubalgebra`,
  `tendsto_proj_comp_proj_sub_zero_of_isCompactOperator`,
  `isCompactOperator_mem_discretizationRoeSubalgebra`,
  `discretizationRoeSubalgebra_eq_spakulaRoeSubalgebra_of_compactSpace`,
  `discretizationRoeEquivSpakula_of_compactSpace`: Roe algebra hierarchy and compact-space collapse
  to $C^*_k(X) = C^*(X) = \mathbb{K}(L^2(X, \mu))$.
* `tendsto_alphaRaw_betaRaw_sub_zero`, `tendsto_alphaHom_betaCLM_sub_zero`,
  `tendsto_canonicalAlphaHom_betaCLM_sub_zero`,
  `tendsto_alphaRaw_betaRaw_sub_zero_of_compactSpace`,
  `tendsto_canonicalAlphaRaw_betaRaw_sub_zero_of_compactSpace`: asymptotic compression
  $\alpha^{D_n}\beta^{D_n}(T) - T \to 0$ on $C^*_{\mathcal{D}}(X)$ and verbatim on compact
  $C^*_k(X)$.
* `alphaRaw_mem_discretizationRoeSubalgebra`,
  `closure_iUnion_range_alphaRaw_eq_discretizationRoeSubalgebra`,
  `closure_iUnion_range_canonicalAlphaRaw_eq_canonicalDiscretizationRoeSubalgebra`,
  `closure_iUnion_range_alphaRaw_eq_spakulaRoeSubalgebra_of_compactSpace`,
  `closure_iUnion_range_canonicalAlphaRaw_eq_spakulaRoeSubalgebra_of_compactSpace`: norm density of
  $\bigcup_n \alpha^{D_n}(C^*_u(D_n))$ in $C^*_{\mathcal{D}}(X)$ and verbatim in compact $C^*_k(X)$.
* `discretizationRoeIncl`, `discretizationRoeToSpakula`, `betaDiscretizationCLM`,
  `alphaDiscretizationHom`, `tendsto_betaDiscretizationCLM_mul`,
  `tendsto_norm_betaDiscretizationCLM`, `canonicalDiscretizationRoeIncl`,
  `canonicalDiscretizationRoeToSpakula`, `canonicalBetaDiscretizationCLM`,
  `tendsto_canonicalBetaDiscretizationCLM_mul`: bundled inclusions, compressions, and asymptotic
  multiplicativity on $C^*_{\mathcal{D}}(X)$.

## Source correspondence

* `\label{S6}` `\label{dim}` (lines 507–523) — formalized in `CellSubspaces.lean`
  (`tendsto_cellSubspaceMinDim_atTop`, `tendsto_cellSubspaceMinDim_atTop_of_compactSpace`).
* `\label{Corollary-asymptotic}` (lines 525–538) — `discretizationRoeSubalgebra`,
  `tendsto_alphaRaw_betaRaw_sub_zero`, `tendsto_alphaHom_betaCLM_sub_zero`,
  `tendsto_canonicalAlphaHom_betaCLM_sub_zero`,
  `tendsto_alphaRaw_betaRaw_sub_zero_of_compactSpace`,
  `tendsto_canonicalAlphaRaw_betaRaw_sub_zero_of_compactSpace`.
* `\label{S6}` range density lemma (lines 540–551) — `alphaRaw_mem_discretizationRoeSubalgebra`,
  `closure_iUnion_range_alphaRaw_eq_discretizationRoeSubalgebra`,
  `closure_iUnion_range_canonicalAlphaRaw_eq_canonicalDiscretizationRoeSubalgebra`,
  `closure_iUnion_range_alphaRaw_eq_spakulaRoeSubalgebra_of_compactSpace`,
  `closure_iUnion_range_canonicalAlphaRaw_eq_spakulaRoeSubalgebra_of_compactSpace`.

## Formalization Notes

* Asymptotic compression and range density on non-compact spaces (`\label{Corollary-asymptotic}`,
  lines 525–538, and the density lemma, lines 540–551): lines 530–550 rely on the line 272
  fixed-trivialization criterion (refuted on non-compact spaces in `RoeAlgebrasErratum.lean`),
  apply `α^{D_n}` directly to an operator `T` on `L²(X, μ)` in line 534, equate
  `α^{D_n} β^{D_n}(T) = P_{D_n} T P_{D_n}` with the cell-interior compression `Q^n T Q^n`, and use
  the false operator-order inequality `T ≥ P T P` for non-commuting projections. Replacing
  `C^*_k(X)` by the norm-closed discretization Roe $C^*$-algebra `discretizationRoeSubalgebra`
  (`C^*_𝒟(X) ⊆ C^*_k(X)`) repairs both results unconditionally via uniform Lipschitz-subspace
  approximation (`tendsto_norm_sub_discretizationProj_comp`), while over any compact space
  `C^*_𝒟(X) = C^*_k(X) = C^*(X) = 𝕂(L²(X, μ))` recovers the exact verbatim statements for every
  `T ∈ C^*_k(X)`.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology ZeroAtInfty

open Metric
namespace Papers.arxiv_2312_09363

/-! ### Algebraic Projection-Compression and Compact-Operator Lemmas -/

section ProjectionCompression

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Left projection error bound from two-sided compression error for a contractive idempotent
operator `P`: `‖P T - T‖ ≤ 2 ‖P T P - T‖`. -/
theorem norm_proj_comp_sub_le {P T : H →L[ℂ] H} (hP_norm : ‖P‖ ≤ 1) (hP_idem : P.comp P = P) :
    ‖P.comp T - T‖ ≤ 2 * ‖P.comp (T.comp P) - T‖ := by
  have hsplit : P.comp T - T = P.comp (T - P.comp (T.comp P)) + (P.comp (T.comp P) - T) :=
    ContinuousLinearMap.ext fun x ↦ by
      have hpp : P (P (T (P x))) = P (T (P x)) := DFunLike.congr_fun hP_idem (T (P x))
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub, hpp]; abel
  rw [hsplit]
  have h1 : ‖P.comp (T - P.comp (T.comp P))‖ ≤ ‖P.comp (T.comp P) - T‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      rw [norm_sub_rev]; exact mul_le_of_le_one_left (norm_nonneg _) hP_norm
  linarith [norm_add_le (P.comp (T - P.comp (T.comp P))) (P.comp (T.comp P) - T)]

/-- Right projection error bound from two-sided compression error for a contractive idempotent
operator `P`: `‖T P - T‖ ≤ 2 ‖P T P - T‖`. -/
theorem norm_comp_proj_sub_le {P T : H →L[ℂ] H} (hP_norm : ‖P‖ ≤ 1) (hP_idem : P.comp P = P) :
    ‖T.comp P - T‖ ≤ 2 * ‖P.comp (T.comp P) - T‖ := by
  have hsplit : T.comp P - T = (T - P.comp (T.comp P)).comp P + (P.comp (T.comp P) - T) :=
    ContinuousLinearMap.ext fun x ↦ by
      have hpp : P (P x) = P x := DFunLike.congr_fun hP_idem x
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, hpp]; abel
  rw [hsplit]
  have h1 : ‖(T - P.comp (T.comp P)).comp P‖ ≤ ‖P.comp (T.comp P) - T‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      rw [norm_sub_rev]; exact mul_le_of_le_one_right (norm_nonneg _) hP_norm
  linarith [norm_add_le ((T - P.comp (T.comp P)).comp P) (P.comp (T.comp P) - T)]

/-- Two-sided compression error bound from left and right projection errors for a contractive
operator `P`: `‖P T P - T‖ ≤ ‖T P - T‖ + ‖P T - T‖`. -/
theorem norm_proj_comp_proj_sub_le {P T : H →L[ℂ] H} (hP_norm : ‖P‖ ≤ 1) :
    ‖P.comp (T.comp P) - T‖ ≤ ‖T.comp P - T‖ + ‖P.comp T - T‖ := by
  have hsplit : P.comp (T.comp P) - T = P.comp (T.comp P - T) + (P.comp T - T) :=
    ContinuousLinearMap.ext fun x ↦ by
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
  rw [hsplit]
  have h1 : ‖P.comp (T.comp P - T)‖ ≤ ‖T.comp P - T‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP_norm)
  exact (norm_add_le _ _).trans (add_le_add h1 le_rfl)

/-- Two-sided compression convergence `‖P_n T P_n - T‖ → 0` along contractive idempotent operators
implies both left convergence `‖P_n T - T‖ → 0` and right convergence `‖T P_n - T‖ → 0`. -/
theorem tendsto_proj_comp_sub_zero_of_tendsto_proj_comp_proj {P : ℕ → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hP_norm : ∀ n, ‖P n‖ ≤ 1) (hP_idem : ∀ n, (P n).comp (P n) = P n)
    (hT : Tendsto (fun n ↦ ‖(P n).comp (T.comp (P n)) - T‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(P n).comp T - T‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖T.comp (P n) - T‖) atTop (𝓝 0) :=
  ⟨squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_proj_comp_sub_le (hP_norm n) (hP_idem n))
      (by simpa using hT.const_mul 2),
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_comp_proj_sub_le (hP_norm n) (hP_idem n))
      (by simpa using hT.const_mul 2)⟩

/-- Equivalence between two-sided compression convergence `‖P_n T P_n - T‖ → 0` and simultaneous
left and right convergence `‖P_n T - T‖ → 0` and `‖T P_n - T‖ → 0` along contractive idempotents.
-/
theorem tendsto_proj_comp_proj_sub_zero_iff {P : ℕ → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hP_norm : ∀ n, ‖P n‖ ≤ 1) (hP_idem : ∀ n, (P n).comp (P n) = P n) :
    Tendsto (fun n ↦ ‖(P n).comp (T.comp (P n)) - T‖) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ ‖(P n).comp T - T‖) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ‖T.comp (P n) - T‖) atTop (𝓝 0) :=
  ⟨tendsto_proj_comp_sub_zero_of_tendsto_proj_comp_proj hP_norm hP_idem, fun ⟨hL, hR⟩ ↦
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_proj_comp_proj_sub_le (hP_norm n))
      (by simpa using hR.add hL)⟩

end ProjectionCompression

section HilbertHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma starOrderedRingOfClosed [CompleteSpace H]
    (S : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (S : Set (H →L[ℂ] H))] :
    StarOrderedRing S := Subtype.starOrderedRing (𝕜 := ℂ) S

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      simpa [Finset.sum_insert ha] using
        (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_norm_proj_comp_sub_of_finiteRank {P : ℕ → H →L[ℂ] H}
    (hP_strong : ∀ f : H, Tendsto (fun n ↦ P n f) atTop (𝓝 f))
    {F : H →L[ℂ] H} {m : ℕ} (hF : F.rank ≤ m) :
    Tendsto (fun n ↦ ‖(P n).comp F - F‖) atTop (𝓝 0) := by
  let V : Submodule ℂ H := LinearMap.range (F : H →ₗ[ℂ] H)
  have : FiniteDimensional ℂ V :=
    Module.rank_lt_aleph0_iff.mp (hF.trans_lt Cardinal.natCast_lt_aleph0)
  let b := stdOrthonormalBasis ℂ V
  have hsum : Tendsto (fun n ↦ (∑ i, ‖P n (b i : H) - (b i : H)‖) * ‖F‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_finset_sum_zero Finset.univ fun i _ ↦
        tendsto_iff_norm_sub_tendsto_zero.mp (hP_strong (b i : H))).mul_const ‖F‖
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)) fun ξ ↦ ?_
  let y : V := ⟨F ξ, LinearMap.mem_range_self _ ξ⟩
  have hy_eq : F ξ = ∑ i, ⟪b i, y⟫_ℂ • (b i : H) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      (congrArg Subtype.val (b.sum_repr' y)).symm
  change ‖P n (F ξ) - F ξ‖ ≤ (∑ i, ‖P n (b i : H) - (b i : H)‖) * ‖F‖ * ‖ξ‖
  have hdiff : P n (F ξ) - F ξ = ∑ i, ⟪b i, y⟫_ℂ • (P n (b i : H) - (b i : H)) := by
    conv_lhs => rw [hy_eq]
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, ← smul_sub]
  rw [hdiff]
  calc ‖∑ i, ⟪b i, y⟫_ℂ • (P n (b i : H) - (b i : H))‖
    _ ≤ ∑ i, ‖⟪b i, y⟫_ℂ‖ * ‖P n (b i : H) - (b i : H)‖ :=
        (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun i _ ↦ norm_smul _ _
    _ ≤ ∑ i, (‖F‖ * ‖ξ‖) * ‖P n (b i : H) - (b i : H)‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right ((norm_inner_le_norm (b i) y).trans <| by
          rw [b.orthonormal.1 i, one_mul]; exact F.le_opNorm ξ) (norm_nonneg _)
    _ = (∑ i, ‖P n (b i : H) - (b i : H)‖) * ‖F‖ * ‖ξ‖ := by rw [← Finset.mul_sum]; ring

private lemma tendsto_norm_proj_comp_proj_sub_of_isCompactOperator [CompleteSpace H]
    {P : ℕ → H →L[ℂ] H} (hP_norm : ∀ n, ‖P n‖ ≤ 1) (hP_sa : ∀ n, IsSelfAdjoint (P n))
    (hP_strong : ∀ f : H, Tendsto (fun n ↦ P n f) atTop (𝓝 f))
    {K : H →L[ℂ] H} (hK : IsCompactOperator K) :
    Tendsto (fun n ↦ ‖(P n).comp (K.comp (P n)) - K‖) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨Rseq, hRseq_rank, hRseq_lim⟩ :=
    ContinuousLinearMap.tendsto_singularValue_nhds_zero_iff.mp hK.tendsto_singularValue
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp hRseq_lim (ε / 4) (by positivity)).exists
  let F : H →L[ℂ] H := Rseq m
  have hKF : ‖K - F‖ < ε / 4 := by rwa [dist_eq_norm, norm_sub_rev] at hm
  have hF_left := tendsto_norm_proj_comp_sub_of_finiteRank hP_strong (hRseq_rank m)
  have hF_right : Tendsto (fun n ↦ ‖F.comp (P n) - F‖) atTop (𝓝 0) := by
    have hrank_star : (star F).rank ≤ m := by
      rw [ContinuousLinearMap.star_eq_adjoint]
      exact (ContinuousLinearMap.rank_adjoint_le_iff F).mpr (hRseq_rank m)
    refine (tendsto_norm_proj_comp_sub_of_finiteRank hP_strong hrank_star).congr fun n ↦ ?_
    rw [← norm_star]; congr 1
    change star (P n * star F - star F) = F * P n - F
    rw [star_sub, star_mul, star_star, (hP_sa n).star_eq]
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (hF_left.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).and
      (hF_right.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hdecomp : (P n).comp (K.comp (P n)) - K =
      ((P n).comp ((K - F).comp (P n)) - (K - F)) +
        (P n).comp (F.comp (P n) - F) + ((P n).comp F - F) :=
    ContinuousLinearMap.ext fun ξ ↦ by
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
  have hb1 : ‖(P n).comp ((K - F).comp (P n))‖ ≤ ‖K - F‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) (hP_norm n)).trans <|
        (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          mul_le_of_le_one_right (norm_nonneg _) (hP_norm n)
  have hb2 : ‖(P n).comp (F.comp (P n) - F)‖ ≤ ‖F.comp (P n) - F‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hP_norm n))
  have htri : ‖(P n).comp (K.comp (P n)) - K‖ ≤
      (‖K - F‖ + ‖K - F‖) + ‖F.comp (P n) - F‖ + ‖(P n).comp F - F‖ := by
    rw [hdecomp]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans <|
      add_le_add (add_le_add ((norm_sub_le _ _).trans (add_le_add hb1 le_rfl)) hb2) le_rfl
  linarith [(hN n hn).1, (hN n hn).2]

end HilbertHelpers

/-! ### Projection Identities and Discretization Roe $C^*$-Algebra `C^*_𝒟(X)` -/

section DiscretizationProjBasics

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
variable {r₀ R₀ : ℝ} {D₀ : Set X} (hD₀ : IsDeloneWith r₀ R₀ D₀)
variable {φ₀ : D₀ → X → ℝ} (hφ₀ : IsDelonePartitionOfUnity r₀ R₀ D₀ φ₀)

/-- Contractive operator-norm bound `‖discretizationProj hμ hD₀ hφ₀‖ ≤ 1`. -/
theorem norm_discretizationProj_le : ‖discretizationProj hμ hD₀ hφ₀‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]; exact norm_discretizationProj_apply_le hμ hD₀ hφ₀ f

/-- Left absorption `P_D ∘ α^{D, φ}(A) = α^{D, φ}(A)`. -/
@[simp]
theorem discretizationProj_comp_alphaRaw
    (A : lp (fun _ : D₀ ↦ ℂ) 2 →L[ℂ] lp (fun _ : D₀ ↦ ℂ) 2) :
    (discretizationProj hμ hD₀ hφ₀).comp (alphaRaw hμ hD₀ hφ₀ A) = alphaRaw hμ hD₀ hφ₀ A := by
  change discretizationProj hμ hD₀ hφ₀ * alphaRaw hμ hD₀ hφ₀ A = alphaRaw hμ hD₀ hφ₀ A
  rw [← alphaRaw_one hμ hD₀ hφ₀, ← alphaRaw_mul, one_mul]

/-- Right absorption `α^{D, φ}(A) ∘ P_D = α^{D, φ}(A)`. -/
@[simp]
theorem alphaRaw_comp_discretizationProj
    (A : lp (fun _ : D₀ ↦ ℂ) 2 →L[ℂ] lp (fun _ : D₀ ↦ ℂ) 2) :
    (alphaRaw hμ hD₀ hφ₀ A).comp (discretizationProj hμ hD₀ hφ₀) = alphaRaw hμ hD₀ hφ₀ A := by
  change alphaRaw hμ hD₀ hφ₀ A * discretizationProj hμ hD₀ hφ₀ = alphaRaw hμ hD₀ hφ₀ A
  rw [← alphaRaw_one hμ hD₀ hφ₀, ← alphaRaw_mul, mul_one]

end DiscretizationProjBasics

section GeneralDiscretization

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
variable {r R : ℕ → ℝ} {D : ℕ → Set X} {φ : ∀ n, D n → X → ℝ}
variable (hD : ∀ n, IsDeloneWith (r n) (R n) (D n))
variable (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n))

/-- The discretization Roe $C^*$-subalgebra `C^*_𝒟(X) ⊆ C^*(X, L²(X, μ))` consisting of Roe
operators `T ∈ C^*(X)` asymptotically compressed by `P_{D_n}` (`‖P_{D_n} T P_{D_n} - T‖ → 0`). -/
noncomputable def discretizationRoeSubalgebra :
    NonUnitalStarSubalgebra ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  carrier := {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ | T ∈ roeL2Subalgebra μ ∧
    Tendsto (fun n ↦ ‖(discretizationProj hμ (hD n) (hφ n)).comp
      (T.comp (discretizationProj hμ (hD n) (hφ n))) - T‖) atTop (𝓝 0)}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' {S T} hS hT := ⟨add_mem hS.1 hT.1, by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hS.2.add hT.2)
    let P := discretizationProj hμ (hD n) (hφ n)
    have hsplit : P.comp ((S + T).comp P) - (S + T) =
        (P.comp (S.comp P) - S) + (P.comp (T.comp P) - T) :=
      ContinuousLinearMap.ext fun f ↦ by
        simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_add]; abel
    rw [hsplit]; exact norm_add_le _ _⟩
  mul_mem' {S T} hS hT := ⟨mul_mem hS.1 hT.1, by
    have hS_left := (tendsto_proj_comp_sub_zero_of_tendsto_proj_comp_proj
      (fun n ↦ norm_discretizationProj_le hμ (hD n) (hφ n))
      (fun n ↦ discretizationProj_comp_self hμ (hD n) (hφ n)) hS.2).1
    have hT_right := (tendsto_proj_comp_sub_zero_of_tendsto_proj_comp_proj
      (fun n ↦ norm_discretizationProj_le hμ (hD n) (hφ n))
      (fun n ↦ discretizationProj_comp_self hμ (hD n) (hφ n)) hT.2).2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (hS_left.mul_const ‖T‖).add (hT_right.const_mul ‖S‖))
    let P := discretizationProj hμ (hD n) (hφ n)
    have hsplit : P.comp ((S * T).comp P) - S * T =
        ((P.comp S - S).comp T).comp P + S.comp (T.comp P - T) :=
      ContinuousLinearMap.ext fun f ↦ by
        simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
          mul_apply_eq_comp, map_sub]; abel
    rw [hsplit]
    have h1 : ‖((P.comp S - S).comp T).comp P‖ ≤ ‖P.comp S - S‖ * ‖T‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_of_le_one_right (norm_nonneg _)
          (norm_discretizationProj_le hμ (hD n) (hφ n))).trans
          (ContinuousLinearMap.opNorm_comp_le _ _)
    exact (norm_add_le _ _).trans (add_le_add h1 (ContinuousLinearMap.opNorm_comp_le _ _))⟩
  smul_mem' c {T} hT := ⟨SMulMemClass.smul_mem c hT.1, by
    have hlim : Tendsto (fun n ↦ ‖c‖ * ‖(discretizationProj hμ (hD n) (hφ n)).comp
        (T.comp (discretizationProj hμ (hD n) (hφ n))) - T‖) atTop (𝓝 0) := by
      simpa using hT.2.const_mul ‖c‖
    refine hlim.congr fun n ↦ ?_
    let P := discretizationProj hμ (hD n) (hφ n)
    have hsmul : c • (P.comp (T.comp P) - T) = P.comp ((c • T).comp P) - c • T :=
      ContinuousLinearMap.ext fun f ↦ by
        simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_sub]
    rw [← norm_smul, hsmul]⟩
  star_mem' {T} hT := ⟨star_mem hT.1, hT.2.congr fun n ↦ by
    let P := discretizationProj hμ (hD n) (hφ n)
    have hstar : star (P.comp (T.comp P) - T) = P.comp ((star T).comp P) - star T := by
      change star (P * (T * P) - T) = P * (star T * P) - star T
      rw [star_sub, star_mul, star_mul, (isSelfAdjoint_discretizationProj hμ (hD n) (hφ n)).star_eq,
        mul_assoc]
    rw [← norm_star, hstar]⟩

lemma discretizationRoeSubalgebra_def :
    (discretizationRoeSubalgebra hμ hD hφ : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) =
      {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ | T ∈ roeL2Subalgebra μ ∧
        Tendsto (fun n ↦ ‖(discretizationProj hμ (hD n) (hφ n)).comp
          (T.comp (discretizationProj hμ (hD n) (hφ n))) - T‖) atTop (𝓝 0)} := rfl

@[simp, grind =]
theorem mem_discretizationRoeSubalgebra_iff (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    T ∈ discretizationRoeSubalgebra hμ hD hφ ↔ T ∈ roeL2Subalgebra μ ∧
      Tendsto (fun n ↦ ‖(discretizationProj hμ (hD n) (hφ n)).comp
        (T.comp (discretizationProj hμ (hD n) (hφ n))) - T‖) atTop (𝓝 0) := Iff.rfl

/-- Equivalent characterization of `discretizationRoeSubalgebra` via simultaneous left and right
projection convergence `‖P_{D_n} T - T‖ → 0` and `‖T P_{D_n} - T‖ → 0`. -/
theorem mem_discretizationRoeSubalgebra_iff_left_right (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    T ∈ discretizationRoeSubalgebra hμ hD hφ ↔ T ∈ roeL2Subalgebra μ ∧
      Tendsto (fun n ↦ ‖(discretizationProj hμ (hD n) (hφ n)).comp T - T‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖T.comp (discretizationProj hμ (hD n) (hφ n)) - T‖) atTop (𝓝 0) := by
  rw [mem_discretizationRoeSubalgebra_iff,
    tendsto_proj_comp_proj_sub_zero_iff
      (fun n ↦ norm_discretizationProj_le hμ (hD n) (hφ n))
      (fun n ↦ discretizationProj_comp_self hμ (hD n) (hφ n))]

/-- `discretizationRoeSubalgebra` is operator-norm closed in `B(L²(X, μ))`. -/
instance instIsClosedDiscretizationRoeSubalgebra :
    IsClosed (discretizationRoeSubalgebra hμ hD hφ : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) := by
  rw [← closure_subset_iff_isClosed]; intro T hT
  have hT_roe : T ∈ roeL2Subalgebra μ :=
    closure_minimal (fun _ (hS : _ ∈ discretizationRoeSubalgebra hμ hD hφ) ↦ hS.1)
      (instIsClosedRoeL2Subalgebra μ) hT
  refine ⟨hT_roe, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨S, hS, hTS⟩ := Metric.mem_closure_iff.mp hT (ε / 3) (by positivity)
  rw [dist_eq_norm] at hTS
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hS.2.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  let P := discretizationProj hμ (hD n) (hφ n)
  have hsplit : P.comp (T.comp P) - T =
      P.comp ((T - S).comp P) + (P.comp (S.comp P) - S) - (T - S) :=
    ContinuousLinearMap.ext fun f ↦ by
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
  have hP_le : ‖P.comp ((T - S).comp P)‖ ≤ ‖T - S‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _)
        (norm_discretizationProj_le hμ (hD n) (hφ n))).trans <|
        (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          mul_le_of_le_one_right (norm_nonneg _) (norm_discretizationProj_le hμ (hD n) (hφ n))
  have htri : ‖P.comp (T.comp P) - T‖ ≤
      ‖P.comp ((T - S).comp P)‖ + ‖P.comp (S.comp P) - S‖ + ‖T - S‖ := by
    rw [hsplit]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith [hN n hn]

/-- The discretization Roe $C^*$-algebra `C^*_𝒟(X)` as a bundled `NonUnitalCStarAlgebra`. -/
abbrev DiscretizationRoeAlgebra : Type _ := ↥(discretizationRoeSubalgebra hμ hD hφ)

instance instStarOrderedRingDiscretizationRoeAlgebra :
    StarOrderedRing (DiscretizationRoeAlgebra hμ hD hφ) :=
  starOrderedRingOfClosed (discretizationRoeSubalgebra hμ hD hφ)

/-! ### Roe Algebra Hierarchy, Asymptotic Compression, and Range Density -/

/-- Inclusion `C^*_𝒟(X) ⊆ C^*(X, L²(X, μ))`. -/
theorem discretizationRoeSubalgebra_le_roeL2Subalgebra :
    discretizationRoeSubalgebra hμ hD hφ ≤ roeL2Subalgebra μ := fun _ hT ↦ hT.1

/-- Inclusion `C^*_𝒟(X) ⊆ C^*_k(X)` into Špakula's uniformly locally compact Roe algebra. -/
theorem discretizationRoeSubalgebra_le_spakulaRoeSubalgebra :
    discretizationRoeSubalgebra hμ hD hφ ≤ spakulaRoeSubalgebra μ := fun T hT ↦ by
  refine (instIsClosedSpakulaRoeSubalgebra μ).mem_of_tendsto
    (tendsto_iff_norm_sub_tendsto_zero.mpr hT.2) (Eventually.of_forall fun n ↦ ?_)
  rw [← alphaRaw_betaRaw hμ (hD n) (hφ n) T]
  exact alphaRaw_mem_spakulaRoeSubalgebra hμ (hD n) (hφ n)
    (betaRaw_mem_uniformRoeSubalgebra hμ (hD n) (hφ n) hT.1)

/-- Compact operators on `L²(X, μ)` are asymptotically compressed in operator norm by
`discretizationProj` whenever the covering radii `R n → 0`. -/
theorem tendsto_proj_comp_proj_sub_zero_of_isCompactOperator
    (hR : Tendsto R atTop (𝓝 0)) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : IsCompactOperator T) :
    Tendsto (fun n ↦ ‖(discretizationProj hμ (hD n) (hφ n)).comp
      (T.comp (discretizationProj hμ (hD n) (hφ n))) - T‖) atTop (𝓝 0) :=
  tendsto_norm_proj_comp_proj_sub_of_isCompactOperator
    (fun n ↦ norm_discretizationProj_le hμ (hD n) (hφ n))
    (fun n ↦ isSelfAdjoint_discretizationProj hμ (hD n) (hφ n))
    (tendsto_discretizationProj_strong hμ hD hφ hR) hT

/-- Every compact operator on `L²(X, μ)` belongs to `discretizationRoeSubalgebra` when `R n → 0`.
-/
theorem isCompactOperator_mem_discretizationRoeSubalgebra
    (hR : Tendsto R atTop (𝓝 0)) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : IsCompactOperator T) :
    T ∈ discretizationRoeSubalgebra hμ hD hφ :=
  ⟨isCompactOperator_mem_roeL2Subalgebra hT,
    tendsto_proj_comp_proj_sub_zero_of_isCompactOperator hμ hD hφ hR hT⟩

/-- Asymptotic compression on `C^*_𝒟(X)`: for every `T ∈ discretizationRoeSubalgebra hμ hD hφ`,
`α^{D_n}(β^{D_n}(T)) - T → 0` in operator norm. -/
theorem tendsto_alphaRaw_betaRaw_sub_zero {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ discretizationRoeSubalgebra hμ hD hφ) :
    Tendsto (fun n ↦ alphaRaw hμ (hD n) (hφ n) (betaRaw hμ (hD n) (hφ n) T) - T)
      atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| by simpa only [alphaRaw_betaRaw] using hT.2

/-- Bundled `RoeL2Algebra` asymptotic compression for operators in `discretizationRoeSubalgebra`. -/
theorem tendsto_alphaHom_betaCLM_sub_zero {T : RoeL2Algebra μ}
    (hT : T.1 ∈ discretizationRoeSubalgebra hμ hD hφ) :
    Tendsto (fun n ↦ alphaHom hμ (hD n) (hφ n) (betaCLM hμ (hD n) (hφ n) T) - T)
      atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa only [AddSubgroupClass.coe_norm, AddSubgroupClass.coe_sub, coe_alphaHom, coe_betaCLM,
      alphaRaw_betaRaw] using hT.2

/-- Every image `α^{D_m}(A)` of a uniform Roe operator `A ∈ C^*_u(D_m)` belongs to
`discretizationRoeSubalgebra hμ hD hφ` whenever `R n → 0`. -/
theorem alphaRaw_mem_discretizationRoeSubalgebra (hR : Tendsto R atTop (𝓝 0)) {m : ℕ}
    {A : lp (fun _ : D m ↦ ℂ) 2 →L[ℂ] lp (fun _ : D m ↦ ℂ) 2}
    (hA : A ∈ Metric.uniformRoeSubalgebra (D m)) :
    alphaRaw hμ (hD m) (hφ m) A ∈ discretizationRoeSubalgebra hμ hD hφ := by
  have hproj := tendsto_norm_sub_discretizationProj_comp hμ (hD m) (hφ m) hD hφ hR
  have hleft : ∀ B : lp (fun _ : D m ↦ ℂ) 2 →L[ℂ] lp (fun _ : D m ↦ ℂ) 2,
      Tendsto (fun n ↦ ‖(discretizationProj hμ (hD n) (hφ n)).comp
        (alphaRaw hμ (hD m) (hφ m) B) - alphaRaw hμ (hD m) (hφ m) B‖) atTop (𝓝 0) := fun B ↦ by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hproj.mul_const ‖alphaRaw hμ (hD m) (hφ m) B‖)
    have hrew : (discretizationProj hμ (hD n) (hφ n)).comp (alphaRaw hμ (hD m) (hφ m) B) -
          alphaRaw hμ (hD m) (hφ m) B =
        -(((ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) - discretizationProj hμ (hD n) (hφ n)).comp
          (discretizationProj hμ (hD m) (hφ m))).comp (alphaRaw hμ (hD m) (hφ m) B)) := by
      rw [ContinuousLinearMap.comp_assoc, discretizationProj_comp_alphaRaw]
      exact ContinuousLinearMap.ext fun f ↦ by
        simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply]; abel
    rw [hrew, norm_neg]; exact ContinuousLinearMap.opNorm_comp_le _ _
  rw [mem_discretizationRoeSubalgebra_iff_left_right]
  refine ⟨alphaRaw_mem_roeL2Subalgebra hμ (hD m) (hφ m) hA, hleft A, (hleft (star A)).congr fun n ↦
    ?_⟩
  rw [← norm_star]; congr 1
  change star (discretizationProj hμ (hD n) (hφ n) * alphaRaw hμ (hD m) (hφ m) (star A) -
      alphaRaw hμ (hD m) (hφ m) (star A)) =
    alphaRaw hμ (hD m) (hφ m) A * discretizationProj hμ (hD n) (hφ n) - alphaRaw hμ (hD m) (hφ m) A
  rw [alphaRaw_star, star_sub, star_mul, star_star,
    (isSelfAdjoint_discretizationProj hμ (hD n) (hφ n)).star_eq]

/-- Operator-norm density of `⋃ n, α^{D_n}(C^*_u(D_n))` in `discretizationRoeSubalgebra` when
`R n → 0`. -/
theorem closure_iUnion_range_alphaRaw_eq_discretizationRoeSubalgebra
    (hR : Tendsto R atTop (𝓝 0)) :
    closure (⋃ n : ℕ, alphaRaw hμ (hD n) (hφ n) ''
        (Metric.uniformRoeSubalgebra (D n) : Set _)) =
      (discretizationRoeSubalgebra hμ hD hφ : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) := by
  refine subset_antisymm ?_ ?_
  · refine closure_minimal ?_ (instIsClosedDiscretizationRoeSubalgebra hμ hD hφ)
    rintro _ ⟨_, ⟨n, rfl⟩, A, hA, rfl⟩
    exact alphaRaw_mem_discretizationRoeSubalgebra hμ hD hφ hR hA
  · intro T hT
    have hlim : Tendsto (fun n ↦ alphaRaw hμ (hD n) (hφ n) (betaRaw hμ (hD n) (hφ n) T))
        atTop (𝓝 T) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [alphaRaw_betaRaw] using hT.2)
    exact mem_closure_of_tendsto hlim <| Eventually.of_forall fun n ↦
      Set.mem_iUnion.mpr ⟨n, betaRaw hμ (hD n) (hφ n) T,
        betaRaw_mem_uniformRoeSubalgebra hμ (hD n) (hφ n) hT.1, rfl⟩

/-! ### Bundled Inclusions, Compressions, and Asymptotic Multiplicativity -/

/-- Isometric non-unital `*`-inclusion `C^*_𝒟(X) →⋆ₙₐ[ℂ] C^*(X, L²(X, μ))`. -/
noncomputable def discretizationRoeIncl :
    DiscretizationRoeAlgebra hμ hD hφ →⋆ₙₐ[ℂ] RoeL2Algebra μ where
  toFun T := ⟨T.1, discretizationRoeSubalgebra_le_roeL2Subalgebra hμ hD hφ T.2⟩
  map_smul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  map_mul' _ _ := rfl; map_star' _ := rfl

@[simp]
theorem coe_discretizationRoeIncl (T : DiscretizationRoeAlgebra hμ hD hφ) :
    (discretizationRoeIncl hμ hD hφ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = T.1 := rfl

theorem norm_discretizationRoeIncl (T : DiscretizationRoeAlgebra hμ hD hφ) :
    ‖discretizationRoeIncl hμ hD hφ T‖ = ‖T‖ := rfl

theorem isometry_discretizationRoeIncl : Isometry (discretizationRoeIncl hμ hD hφ) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_discretizationRoeIncl hμ hD hφ)

/-- Isometric non-unital `*`-inclusion `C^*_𝒟(X) →⋆ₙₐ[ℂ] C^*_k(X)` into Špakula's Roe algebra. -/
noncomputable def discretizationRoeToSpakula :
    DiscretizationRoeAlgebra hμ hD hφ →⋆ₙₐ[ℂ] SpakulaRoeAlgebra μ where
  toFun T := ⟨T.1, discretizationRoeSubalgebra_le_spakulaRoeSubalgebra hμ hD hφ T.2⟩
  map_smul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  map_mul' _ _ := rfl; map_star' _ := rfl

@[simp]
theorem coe_discretizationRoeToSpakula (T : DiscretizationRoeAlgebra hμ hD hφ) :
    (discretizationRoeToSpakula hμ hD hφ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = T.1 := rfl

theorem norm_discretizationRoeToSpakula (T : DiscretizationRoeAlgebra hμ hD hφ) :
    ‖discretizationRoeToSpakula hμ hD hφ T‖ = ‖T‖ := rfl

theorem isometry_discretizationRoeToSpakula : Isometry (discretizationRoeToSpakula hμ hD hφ) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_discretizationRoeToSpakula hμ hD hφ)

/-- Contractive completely positive compression map
`β^{D_n} : DiscretizationRoeAlgebra hμ hD hφ →L[ℂ] UniformRoeAlgebra (D n)`. -/
noncomputable def betaDiscretizationCLM (n : ℕ) :
    DiscretizationRoeAlgebra hμ hD hφ →L[ℂ] Metric.UniformRoeAlgebra (D n) :=
  LinearMap.mkContinuous
    { toFun := fun S ↦
        ⟨betaRaw hμ (hD n) (hφ n) S.1, betaRaw_mem_uniformRoeSubalgebra hμ (hD n) (hφ n) S.2.1⟩
      map_add' := fun S₁ S₂ ↦ Subtype.ext (betaRaw_add hμ (hD n) (hφ n) S₁.1 S₂.1)
      map_smul' := fun c S ↦ Subtype.ext (betaRaw_smul hμ (hD n) (hφ n) c S.1) }
    1 fun S ↦ by rw [one_mul]; exact norm_betaRaw_le hμ (hD n) (hφ n) S.1

@[simp]
theorem coe_betaDiscretizationCLM (n : ℕ) (S : DiscretizationRoeAlgebra hμ hD hφ) :
    (betaDiscretizationCLM hμ hD hφ n S :
      lp (fun _ : D n ↦ ℂ) 2 →L[ℂ] lp (fun _ : D n ↦ ℂ) 2) = betaRaw hμ (hD n) (hφ n) S.1 := rfl

theorem betaDiscretizationCLM_eq_betaCLM (n : ℕ) (S : DiscretizationRoeAlgebra hμ hD hφ) :
    betaDiscretizationCLM hμ hD hφ n S =
      betaCLM hμ (hD n) (hφ n) (discretizationRoeIncl hμ hD hφ S) := rfl

theorem norm_betaDiscretizationCLM_le (n : ℕ) : ‖betaDiscretizationCLM hμ hD hφ n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `betaDiscretizationCLM` preserves the involution. -/
theorem betaDiscretizationCLM_star (n : ℕ) (S : DiscretizationRoeAlgebra hμ hD hφ) :
    betaDiscretizationCLM hμ hD hφ n (star S) = star (betaDiscretizationCLM hμ hD hφ n S) :=
  Subtype.ext (betaRaw_star hμ (hD n) (hφ n) S.1)

/-- `betaDiscretizationCLM` is positive in the $C^*$-algebra order. -/
theorem betaDiscretizationCLM_nonneg (n : ℕ) {S : DiscretizationRoeAlgebra hμ hD hφ} (hS : 0 ≤ S) :
    0 ≤ betaDiscretizationCLM hμ hD hφ n S := betaRaw_nonneg hμ (hD n) (hφ n) hS

/-- Asymptotic multiplicativity of `betaDiscretizationCLM`:
`‖β^{D_n}(R S) - β^{D_n}(R) β^{D_n}(S)‖ → 0` for all `R, S : DiscretizationRoeAlgebra hμ hD hφ`. -/
theorem tendsto_betaDiscretizationCLM_mul (A B : DiscretizationRoeAlgebra hμ hD hφ) :
    Tendsto (fun n ↦ ‖betaDiscretizationCLM hμ hD hφ n (A * B) -
      betaDiscretizationCLM hμ hD hφ n A * betaDiscretizationCLM hμ hD hφ n B‖) atTop (𝓝 0) := by
  have hB_left := (tendsto_proj_comp_sub_zero_of_tendsto_proj_comp_proj
    (fun n ↦ norm_discretizationProj_le hμ (hD n) (hφ n))
    (fun n ↦ discretizationProj_comp_self hμ (hD n) (hφ n)) B.2.2).1
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using hB_left.const_mul ‖A.1‖)
  have hdiff : betaRaw hμ (hD n) (hφ n) (A.1 * B.1) -
        betaRaw hμ (hD n) (hφ n) A.1 * betaRaw hμ (hD n) (hφ n) B.1 =
      betaRaw hμ (hD n) (hφ n)
        (A.1.comp (B.1 - (discretizationProj hμ (hD n) (hφ n)).comp B.1)) :=
    ContinuousLinearMap.ext fun ξ ↦ by
      simp only [sub_apply, mul_apply_eq_comp, betaRaw_apply,
        ContinuousLinearMap.comp_apply, discretizationProj_def, map_sub]; rfl
  change ‖betaRaw hμ (hD n) (hφ n) (A.1 * B.1) -
      betaRaw hμ (hD n) (hφ n) A.1 * betaRaw hμ (hD n) (hφ n) B.1‖ ≤
    ‖A.1‖ * ‖(discretizationProj hμ (hD n) (hφ n)).comp B.1 - B.1‖
  rw [hdiff]
  refine (norm_betaRaw_le hμ (hD n) (hφ n) _).trans ?_
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_sub_rev]

/-- Norm convergence `‖β^{D_n}(S)‖ → ‖S‖` for every `S : DiscretizationRoeAlgebra hμ hD hφ`. -/
theorem tendsto_norm_betaDiscretizationCLM (S : DiscretizationRoeAlgebra hμ hD hφ) :
    Tendsto (fun n ↦ ‖betaDiscretizationCLM hμ hD hφ n S‖) atTop (𝓝 ‖S‖) := by
  refine (tendsto_iff_norm_sub_tendsto_zero.mpr S.2.2).norm.congr fun n ↦ ?_
  change ‖(discretizationProj hμ (hD n) (hφ n)).comp
    (S.1.comp (discretizationProj hμ (hD n) (hφ n)))‖ = ‖betaRaw hμ (hD n) (hφ n) S.1‖
  rw [← alphaRaw_betaRaw hμ (hD n) (hφ n) S.1, norm_alphaRaw]

/-- Isometric non-unital `*`-homomorphism
`α^{D_n} : UniformRoeAlgebra (D n) →⋆ₙₐ[ℂ] DiscretizationRoeAlgebra hμ hD hφ` when `R n → 0`. -/
noncomputable def alphaDiscretizationHom (hR : Tendsto R atTop (𝓝 0)) (n : ℕ) :
    Metric.UniformRoeAlgebra (D n) →⋆ₙₐ[ℂ] DiscretizationRoeAlgebra hμ hD hφ where
  toFun T := ⟨alphaRaw hμ (hD n) (hφ n) T.1,
    alphaRaw_mem_discretizationRoeSubalgebra hμ hD hφ hR T.2⟩
  map_smul' c T := Subtype.ext (alphaRaw_smul hμ (hD n) (hφ n) c T.1)
  map_zero' := Subtype.ext (alphaRaw_zero hμ (hD n) (hφ n))
  map_add' T₁ T₂ := Subtype.ext (alphaRaw_add hμ (hD n) (hφ n) T₁.1 T₂.1)
  map_mul' T₁ T₂ := Subtype.ext (alphaRaw_mul hμ (hD n) (hφ n) T₁.1 T₂.1)
  map_star' T := Subtype.ext (alphaRaw_star hμ (hD n) (hφ n) T.1)

@[simp]
theorem coe_alphaDiscretizationHom (hR : Tendsto R atTop (𝓝 0)) (n : ℕ)
    (T : Metric.UniformRoeAlgebra (D n)) :
    (alphaDiscretizationHom hμ hD hφ hR n T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
      alphaRaw hμ (hD n) (hφ n) T.1 := rfl

theorem norm_alphaDiscretizationHom (hR : Tendsto R atTop (𝓝 0)) (n : ℕ)
    (T : Metric.UniformRoeAlgebra (D n)) :
    ‖alphaDiscretizationHom hμ hD hφ hR n T‖ = ‖T‖ := norm_alphaRaw hμ (hD n) (hφ n) T.1

@[simp]
theorem betaDiscretizationCLM_alphaDiscretizationHom (hR : Tendsto R atTop (𝓝 0)) (n : ℕ)
    (T : Metric.UniformRoeAlgebra (D n)) :
    betaDiscretizationCLM hμ hD hφ n (alphaDiscretizationHom hμ hD hφ hR n T) = T :=
  Subtype.ext (betaRaw_alphaRaw hμ (hD n) (hφ n) T.1)

/-- Asymptotic compression inside `DiscretizationRoeAlgebra hμ hD hφ` when `R n → 0`. -/
theorem tendsto_alphaDiscretizationHom_betaDiscretizationCLM_sub_zero
    (hR : Tendsto R atTop (𝓝 0)) (S : DiscretizationRoeAlgebra hμ hD hφ) :
    Tendsto (fun n ↦
      alphaDiscretizationHom hμ hD hφ hR n (betaDiscretizationCLM hμ hD hφ n S) - S)
      atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa only [AddSubgroupClass.coe_norm, AddSubgroupClass.coe_sub, coe_alphaDiscretizationHom,
      coe_betaDiscretizationCLM, alphaRaw_betaRaw] using S.2.2

end GeneralDiscretization

/-! ### Canonical Discretization Maps and `C^*_𝒟(X)` for Controlled Delone Sequences -/

section CanonicalDiscretization

section CanonicalRaw

variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X] [PerfectSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ) {D : Set X} (hD : IsDeloneSet D)

/-- Canonical raw discretization embedding `α^D : B(ℓ²(D, ℂ)) → B(L²(X, μ))` via
`canonicalDelonePou`. -/
noncomputable def canonicalAlphaRaw (T : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  alphaRaw hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD) T

lemma canonicalAlphaRaw_def (T : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) :
    canonicalAlphaRaw hμ hD T =
      alphaRaw hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD) T := rfl

/-- Canonical raw compression map `β^D : B(L²(X, μ)) → B(ℓ²(D, ℂ))` via `canonicalDelonePou`. -/
noncomputable def canonicalBetaRaw (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2 :=
  betaRaw hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD) S

lemma canonicalBetaRaw_def (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    canonicalBetaRaw hμ hD S =
      betaRaw hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD) S := rfl

@[simp]
theorem coe_canonicalAlphaHom (T : Metric.UniformRoeAlgebra D) :
    (canonicalAlphaHom hμ hD T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = canonicalAlphaRaw hμ hD T := rfl

@[simp]
theorem coe_canonicalBetaCLM (S : RoeL2Algebra μ) :
    (canonicalBetaCLM hμ hD S : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) =
      canonicalBetaRaw hμ hD S := rfl

theorem canonicalAlphaRaw_betaRaw (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    canonicalAlphaRaw hμ hD (canonicalBetaRaw hμ hD S) =
      (canonicalDiscretizationProj hμ hD).comp (S.comp (canonicalDiscretizationProj hμ hD)) :=
  alphaRaw_betaRaw hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD) S

@[simp]
theorem canonicalBetaRaw_alphaRaw (T : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) :
    canonicalBetaRaw hμ hD (canonicalAlphaRaw hμ hD T) = T :=
  betaRaw_alphaRaw hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD) T

end CanonicalRaw

section CanonicalSeq

variable {X : Type*} [MetricSpace X] [ProperSpace X] [PerfectSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable {x₀ : X} {F : ℝ → ℝ} {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
variable {D : ℕ → ChabautyMetricCloseds X x₀}
variable (hD_mem : ∀ n, D n ∈ controlledDeloneSpace X x₀ F)

/-- Canonical discretization Roe $C^*$-subalgebra `C^*_𝒟(X)` associated with a controlled Delone
sequence `D : ℕ → ChabautyMetricCloseds X x₀`. -/
noncomputable def canonicalDiscretizationRoeSubalgebra :
    NonUnitalStarSubalgebra ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  have : Nonempty X := ⟨x₀⟩
  discretizationRoeSubalgebra hμ (fun n ↦ (hD_mem n).1.isDeloneWith_canonical)
    (fun n ↦ canonicalDelonePou_spec hμ (hD_mem n).1)

lemma canonicalDiscretizationRoeSubalgebra_def [Nonempty X] :
    canonicalDiscretizationRoeSubalgebra hμ hD_mem =
      discretizationRoeSubalgebra hμ (fun n ↦ (hD_mem n).1.isDeloneWith_canonical)
        (fun n ↦ canonicalDelonePou_spec hμ (hD_mem n).1) := rfl

@[simp, grind =]
theorem mem_canonicalDiscretizationRoeSubalgebra_iff [Nonempty X]
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    T ∈ canonicalDiscretizationRoeSubalgebra hμ hD_mem ↔ T ∈ roeL2Subalgebra μ ∧
      Tendsto (fun n ↦ ‖(canonicalDiscretizationProj hμ (hD_mem n).1).comp
        (T.comp (canonicalDiscretizationProj hμ (hD_mem n).1)) - T‖) atTop (𝓝 0) := Iff.rfl

instance instIsClosedCanonicalDiscretizationRoeSubalgebra :
    IsClosed (canonicalDiscretizationRoeSubalgebra hμ hD_mem : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) :=
  have : Nonempty X := ⟨x₀⟩
  instIsClosedDiscretizationRoeSubalgebra hμ (fun n ↦ (hD_mem n).1.isDeloneWith_canonical)
    (fun n ↦ canonicalDelonePou_spec hμ (hD_mem n).1)

/-- Bundled canonical discretization Roe $C^*$-algebra for a controlled Delone sequence. -/
abbrev CanonicalDiscretizationRoeAlgebra : Type _ :=
  ↥(canonicalDiscretizationRoeSubalgebra hμ hD_mem)

instance instStarOrderedRingCanonicalDiscretizationRoeAlgebra :
    StarOrderedRing (CanonicalDiscretizationRoeAlgebra hμ hD_mem) :=
  starOrderedRingOfClosed (canonicalDiscretizationRoeSubalgebra hμ hD_mem)

/-- Canonical inclusion `C^*_𝒟(X) ⊆ C^*(X, L²(X, μ))`. -/
theorem canonicalDiscretizationRoeSubalgebra_le_roeL2Subalgebra :
    canonicalDiscretizationRoeSubalgebra hμ hD_mem ≤ roeL2Subalgebra μ :=
  have : Nonempty X := ⟨x₀⟩
  discretizationRoeSubalgebra_le_roeL2Subalgebra hμ (fun n ↦ (hD_mem n).1.isDeloneWith_canonical)
    (fun n ↦ canonicalDelonePou_spec hμ (hD_mem n).1)

/-- Canonical inclusion `C^*_𝒟(X) ⊆ C^*_k(X)`. -/
theorem canonicalDiscretizationRoeSubalgebra_le_spakulaRoeSubalgebra :
    canonicalDiscretizationRoeSubalgebra hμ hD_mem ≤ spakulaRoeSubalgebra μ :=
  have : Nonempty X := ⟨x₀⟩
  discretizationRoeSubalgebra_le_spakulaRoeSubalgebra hμ
    (fun n ↦ (hD_mem n).1.isDeloneWith_canonical) (fun n ↦ canonicalDelonePou_spec hμ (hD_mem n).1)

/-- Canonical controlled-Delone asymptotic compression in `RoeL2Algebra μ` for operators in
`canonicalDiscretizationRoeSubalgebra`. -/
theorem tendsto_canonicalAlphaHom_betaCLM_sub_zero [Nonempty X] {T : RoeL2Algebra μ}
    (hT : T.1 ∈ canonicalDiscretizationRoeSubalgebra hμ hD_mem) :
    Tendsto (fun n ↦
      canonicalAlphaHom hμ (hD_mem n).1 (canonicalBetaCLM hμ (hD_mem n).1 T) - T)
      atTop (𝓝 0) :=
  tendsto_alphaHom_betaCLM_sub_zero hμ (fun n ↦ (hD_mem n).1.isDeloneWith_canonical)
    (fun n ↦ canonicalDelonePou_spec hμ (hD_mem n).1) hT

/-- Operator-norm density of `⋃ n, α^{D_n}(C^*_u(D_n))` in `canonicalDiscretizationRoeSubalgebra`
for any controlled Delone sequence `D n → X`. -/
theorem closure_iUnion_range_canonicalAlphaRaw_eq_canonicalDiscretizationRoeSubalgebra [Nonempty X]
    (hF : IsControlFun F) (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) :
    closure (⋃ n : ℕ, canonicalAlphaRaw hμ (hD_mem n).1 ''
        (Metric.uniformRoeSubalgebra (D n : Set X) : Set _)) =
      (canonicalDiscretizationRoeSubalgebra hμ hD_mem : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) :=
  closure_iUnion_range_alphaRaw_eq_discretizationRoeSubalgebra hμ
    (fun n ↦ (hD_mem n).1.isDeloneWith_canonical)
    (fun n ↦ canonicalDelonePou_spec hμ (hD_mem n).1)
    (tendsto_deloneCovRad_zero_of_tendsto_univ x₀ hF hD_mem hlim)

/-- Canonical isometric inclusion `CanonicalDiscretizationRoeAlgebra →⋆ₙₐ[ℂ] RoeL2Algebra μ`. -/
noncomputable def canonicalDiscretizationRoeIncl :
    CanonicalDiscretizationRoeAlgebra hμ hD_mem →⋆ₙₐ[ℂ] RoeL2Algebra μ :=
  have : Nonempty X := ⟨x₀⟩
  discretizationRoeIncl hμ (fun n ↦ (hD_mem n).1.isDeloneWith_canonical)
    (fun n ↦ canonicalDelonePou_spec hμ (hD_mem n).1)

/-- Canonical isometric inclusion
`CanonicalDiscretizationRoeAlgebra →⋆ₙₐ[ℂ] SpakulaRoeAlgebra μ`. -/
noncomputable def canonicalDiscretizationRoeToSpakula :
    CanonicalDiscretizationRoeAlgebra hμ hD_mem →⋆ₙₐ[ℂ] SpakulaRoeAlgebra μ :=
  have : Nonempty X := ⟨x₀⟩
  discretizationRoeToSpakula hμ (fun n ↦ (hD_mem n).1.isDeloneWith_canonical)
    (fun n ↦ canonicalDelonePou_spec hμ (hD_mem n).1)

/-- Canonical contractive completely positive compression map
`CanonicalDiscretizationRoeAlgebra hμ hD_mem →L[ℂ] UniformRoeAlgebra (D n)`. -/
noncomputable def canonicalBetaDiscretizationCLM (n : ℕ) :
    CanonicalDiscretizationRoeAlgebra hμ hD_mem →L[ℂ] Metric.UniformRoeAlgebra (D n : Set X) :=
  have : Nonempty X := ⟨x₀⟩
  betaDiscretizationCLM hμ (fun k ↦ (hD_mem k).1.isDeloneWith_canonical)
    (fun k ↦ canonicalDelonePou_spec hμ (hD_mem k).1) n

theorem norm_canonicalBetaDiscretizationCLM_le (n : ℕ) :
    ‖canonicalBetaDiscretizationCLM hμ hD_mem n‖ ≤ 1 :=
  have : Nonempty X := ⟨x₀⟩
  norm_betaDiscretizationCLM_le hμ (fun k ↦ (hD_mem k).1.isDeloneWith_canonical)
    (fun k ↦ canonicalDelonePou_spec hμ (hD_mem k).1) n

theorem canonicalBetaDiscretizationCLM_star (n : ℕ)
    (S : CanonicalDiscretizationRoeAlgebra hμ hD_mem) :
    canonicalBetaDiscretizationCLM hμ hD_mem n (star S) =
      star (canonicalBetaDiscretizationCLM hμ hD_mem n S) :=
  have : Nonempty X := ⟨x₀⟩
  betaDiscretizationCLM_star hμ (fun k ↦ (hD_mem k).1.isDeloneWith_canonical)
    (fun k ↦ canonicalDelonePou_spec hμ (hD_mem k).1) n S

theorem tendsto_canonicalBetaDiscretizationCLM_mul
    (A B : CanonicalDiscretizationRoeAlgebra hμ hD_mem) :
    Tendsto (fun n ↦ ‖canonicalBetaDiscretizationCLM hμ hD_mem n (A * B) -
      canonicalBetaDiscretizationCLM hμ hD_mem n A *
        canonicalBetaDiscretizationCLM hμ hD_mem n B‖) atTop (𝓝 0) :=
  have : Nonempty X := ⟨x₀⟩
  tendsto_betaDiscretizationCLM_mul hμ (fun k ↦ (hD_mem k).1.isDeloneWith_canonical)
    (fun k ↦ canonicalDelonePou_spec hμ (hD_mem k).1) A B

theorem tendsto_norm_canonicalBetaDiscretizationCLM
    (S : CanonicalDiscretizationRoeAlgebra hμ hD_mem) :
    Tendsto (fun n ↦ ‖canonicalBetaDiscretizationCLM hμ hD_mem n S‖) atTop (𝓝 ‖S‖) :=
  have : Nonempty X := ⟨x₀⟩
  tendsto_norm_betaDiscretizationCLM hμ (fun k ↦ (hD_mem k).1.isDeloneWith_canonical)
    (fun k ↦ canonicalDelonePou_spec hμ (hD_mem k).1) S

end CanonicalSeq

end CanonicalDiscretization

/-! ### Exact Verbatim Compact-Space Specializations to `C^*_k(X)` -/

section CompactSpaceSpecialization

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)

section CompactParametric

variable {r R : ℕ → ℝ} {D : ℕ → Set X} {φ : ∀ n, D n → X → ℝ}
variable (hD : ∀ n, IsDeloneWith (r n) (R n) (D n))
variable (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n))

/-- Over a compact metric space with `R n → 0`, `C^*_𝒟(X)` coincides with Špakula's algebra
`C^*_k(X)`. -/
theorem discretizationRoeSubalgebra_eq_spakulaRoeSubalgebra_of_compactSpace
    (hR : Tendsto R atTop (𝓝 0)) :
    discretizationRoeSubalgebra hμ hD hφ = spakulaRoeSubalgebra μ :=
  le_antisymm (discretizationRoeSubalgebra_le_spakulaRoeSubalgebra hμ hD hφ) fun _ hT ↦
    isCompactOperator_mem_discretizationRoeSubalgebra hμ hD hφ hR
      (mem_spakulaRoeSubalgebra_iff_isCompactOperator.mp hT)

/-- Over a compact metric space with `R n → 0`, `C^*_𝒟(X)` coincides with `C^*(X, L²(X, μ))`. -/
theorem discretizationRoeSubalgebra_eq_roeL2Subalgebra_of_compactSpace
    (hR : Tendsto R atTop (𝓝 0)) :
    discretizationRoeSubalgebra hμ hD hφ = roeL2Subalgebra μ :=
  (discretizationRoeSubalgebra_eq_spakulaRoeSubalgebra_of_compactSpace hμ hD hφ hR).trans
    (spakulaRoeSubalgebra_eq_roeL2Subalgebra μ)

/-- Canonical `*`-isomorphism `C^*_𝒟(X) ≃⋆ₐ[ℂ] C^*_k(X)` over a compact metric space with
`R n → 0`. -/
noncomputable def discretizationRoeEquivSpakula_of_compactSpace (hR : Tendsto R atTop (𝓝 0)) :
    DiscretizationRoeAlgebra hμ hD hφ ≃⋆ₐ[ℂ] SpakulaRoeAlgebra μ where
  toFun T := ⟨T.1, discretizationRoeSubalgebra_le_spakulaRoeSubalgebra hμ hD hφ T.2⟩
  invFun T := ⟨T.1,
    (discretizationRoeSubalgebra_eq_spakulaRoeSubalgebra_of_compactSpace hμ hD hφ hR).symm ▸ T.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl
  map_smul' _ _ := rfl; map_star' _ := rfl

@[simp]
theorem coe_discretizationRoeEquivSpakula_of_compactSpace (hR : Tendsto R atTop (𝓝 0))
    (T : DiscretizationRoeAlgebra hμ hD hφ) :
    (discretizationRoeEquivSpakula_of_compactSpace hμ hD hφ hR T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
      T.1 := rfl

@[simp]
theorem coe_discretizationRoeEquivSpakula_of_compactSpace_symm (hR : Tendsto R atTop (𝓝 0))
    (T : SpakulaRoeAlgebra μ) :
    ((discretizationRoeEquivSpakula_of_compactSpace hμ hD hφ hR).symm T :
      Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = T.1 := rfl

theorem norm_discretizationRoeEquivSpakula_of_compactSpace (hR : Tendsto R atTop (𝓝 0))
    (T : DiscretizationRoeAlgebra hμ hD hφ) :
    ‖discretizationRoeEquivSpakula_of_compactSpace hμ hD hφ hR T‖ = ‖T‖ := rfl

/-- Over a compact metric space with `R n → 0`, asymptotic compression
`α^{D_n}(β^{D_n}(T)) - T → 0` holds for every `T ∈ spakulaRoeSubalgebra μ`. -/
theorem tendsto_alphaRaw_betaRaw_sub_zero_of_compactSpace (hR : Tendsto R atTop (𝓝 0))
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T ∈ spakulaRoeSubalgebra μ) :
    Tendsto (fun n ↦ alphaRaw hμ (hD n) (hφ n) (betaRaw hμ (hD n) (hφ n) T) - T)
      atTop (𝓝 0) :=
  tendsto_alphaRaw_betaRaw_sub_zero hμ hD hφ <|
    (discretizationRoeSubalgebra_eq_spakulaRoeSubalgebra_of_compactSpace hμ hD hφ hR).symm ▸ hT

/-- Over a compact metric space with `R n → 0`, `⋃ n, α^{D_n}(C^*_u(D_n))` is dense in Špakula's
Roe algebra `C^*_k(X)`. -/
theorem closure_iUnion_range_alphaRaw_eq_spakulaRoeSubalgebra_of_compactSpace
    (hR : Tendsto R atTop (𝓝 0)) :
    closure (⋃ n : ℕ, alphaRaw hμ (hD n) (hφ n) ''
        (Metric.uniformRoeSubalgebra (D n) : Set _)) =
      (spakulaRoeSubalgebra μ : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) := by
  rw [closure_iUnion_range_alphaRaw_eq_discretizationRoeSubalgebra hμ hD hφ hR,
    discretizationRoeSubalgebra_eq_spakulaRoeSubalgebra_of_compactSpace hμ hD hφ hR]

end CompactParametric

section CompactCanonical

variable [PerfectSpace X] {x₀ : X} {F : ℝ → ℝ}
variable {D : ℕ → ChabautyMetricCloseds X x₀}
variable (hD_mem : ∀ n, D n ∈ controlledDeloneSpace X x₀ F)

/-- Over a compact metric space without isolated points, the canonical discretization Roe
subalgebra along any controlled Delone sequence converging to `X` equals `C^*_k(X)`. -/
theorem canonicalDiscretizationRoeSubalgebra_eq_spakulaRoeSubalgebra_of_compactSpace
    (hF : IsControlFun F) (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) :
    canonicalDiscretizationRoeSubalgebra hμ hD_mem = spakulaRoeSubalgebra μ :=
  have : Nonempty X := ⟨x₀⟩
  discretizationRoeSubalgebra_eq_spakulaRoeSubalgebra_of_compactSpace hμ
    (fun n ↦ (hD_mem n).1.isDeloneWith_canonical)
    (fun n ↦ canonicalDelonePou_spec hμ (hD_mem n).1)
    (tendsto_deloneCovRad_zero_of_tendsto_univ x₀ hF hD_mem hlim)

/-- Over a compact metric space without isolated points, canonical asymptotic compression
`α^{D_n}(β^{D_n}(T)) - T → 0` holds for every `T ∈ spakulaRoeSubalgebra μ` along any controlled
Delone sequence converging to `X`. -/
theorem tendsto_canonicalAlphaRaw_betaRaw_sub_zero_of_compactSpace [Nonempty X]
    (hF : IsControlFun F) (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ))
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T ∈ spakulaRoeSubalgebra μ) :
    Tendsto (fun n ↦
      canonicalAlphaRaw hμ (hD_mem n).1 (canonicalBetaRaw hμ (hD_mem n).1 T) - T)
      atTop (𝓝 0) :=
  tendsto_alphaRaw_betaRaw_sub_zero_of_compactSpace hμ
    (fun n ↦ (hD_mem n).1.isDeloneWith_canonical)
    (fun n ↦ canonicalDelonePou_spec hμ (hD_mem n).1)
    (tendsto_deloneCovRad_zero_of_tendsto_univ x₀ hF hD_mem hlim) hT

/-- Over a compact metric space without isolated points, `⋃ n, α^{D_n}(C^*_u(D_n))` is dense in
`C^*_k(X)` along any controlled Delone sequence converging to `X`. -/
theorem closure_iUnion_range_canonicalAlphaRaw_eq_spakulaRoeSubalgebra_of_compactSpace
    [Nonempty X] (hF : IsControlFun F) (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) :
    closure (⋃ n : ℕ, canonicalAlphaRaw hμ (hD_mem n).1 ''
        (Metric.uniformRoeSubalgebra (D n : Set X) : Set _)) =
      (spakulaRoeSubalgebra μ : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) := by
  rw [closure_iUnion_range_canonicalAlphaRaw_eq_canonicalDiscretizationRoeSubalgebra hμ hD_mem hF
      hlim,
    canonicalDiscretizationRoeSubalgebra_eq_spakulaRoeSubalgebra_of_compactSpace hμ hD_mem hF hlim]

end CompactCanonical

end CompactSpaceSpecialization

end Papers.arxiv_2312_09363
