module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPartition.Subsampling
public import Papers.arxiv_2304_14748.Defs

import PaperLib.Analysis.Approximation.L2SamplingWidth.WeightedLeastSquares
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# RKHS Projections, Pliz–Ullrich Dyadic Tail Bound, and Spectral Subsampling

Formalizes Section 3 (Lemmas 3.1, 3.2, and 3.3) of Geng and Wang (`arXiv:2304.14748`):
the rank-`m` RKHS orthogonal projection $P_m$, the continuous embedding
$I_{\infty, d} : H(K_d) \to C(D, \mathbb{K})$, the Pliz–Ullrich (`[PU, Theorem 2.1]`) dyadic tail
bound (`lemma3_3_dyadic_tail_bound`), and the deterministic two-block Matrix Chernoff + spectral
subsampling discretization (`[MU, Theorem 1.1]`, `[NSU, Theorem 5.3]`, `[DKU, Proposition 13]`,
`lemma3_1_and_3_2_twoBlock_subsampling` and `lemma3_1_and_3_2_tail_sampling_bound`).

## Main declarations

* `Papers.arxiv_2304_14748.rkhsProj`, `rkhsProj_def`, `rkhsProj_zero`, `rkhsProj_apply`,
  `rkhsEmbeddingCont`, `rkhsEmbeddingCont_apply`, `rkhsTailEnergy`, `rkhsTailEnergy_def`:
  rank-`m` RKHS orthogonal projection, continuous embedding $I_{\infty, d}$, and tail energy.
* `Papers.arxiv_2304_14748.lemma3_3_dyadic_tail_bound`, `lemma3_3_dyadic_tail_bound_sqrt`:
  Lemma 3.3 (`[PU, Theorem 2.1]`).
* `Papers.arxiv_2304_14748.lemma3_1_and_3_2_twoBlock_subsampling`,
  `lemma3_1_and_3_2_tail_sampling_bound`: Lemmas 3.1 and 3.2 deterministic two-block Matrix
  Chernoff discretization and spectral subsampling.

## Source correspondence

From `main.tex` (`arXiv:2304.14748`, Section 3):
* Lemma 3.1 (`[MU, Theorem 1.1]`, `[NSU, Theorem 5.3]`) and Lemma 3.2 (`[DKU, Proposition 13]`):
  `lemma3_1_and_3_2_twoBlock_subsampling`, `lemma3_1_and_3_2_tail_sampling_bound`.
* Lemma 3.3 (`[PU, Theorem 2.1]`): `rkhsProj`, `lemma3_3_dyadic_tail_bound`,
  `lemma3_3_dyadic_tail_bound_sqrt`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2304_14748

/-! ### 1. Rank-`m` RKHS Projection and Lemma 3.3 (`[PU, Theorem 2.1]`) -/

section RKHSProjectionAndPU

/-- Rank-`m` orthogonal projection $P_m f := \sum_{k < m} \langle e_k, f \rangle_{H} e_k$ in the
RKHS `H` associated with a singular system `sys`. -/
noncomputable def rkhsProj {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ) (f : H) : H :=
  ∑ k ∈ Finset.range m, ⟪sys.e k, f⟫_𝕜 • sys.e k

/-- Definitional unfolding of `rkhsProj`. -/
theorem rkhsProj_def {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ) (f : H) :
    rkhsProj sys m f = ∑ k ∈ Finset.range m, ⟪sys.e k, f⟫_𝕜 • sys.e k := by rfl

/-- Zero-rank projection vanishes identically. -/
@[simp, grind =] theorem rkhsProj_zero {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (f : H) :
    rkhsProj sys 0 f = 0 := by
  simp [rkhsProj]

/-- Pointwise evaluation of `rkhsProj sys m f`. -/
theorem rkhsProj_apply {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ) (f : H) (x : D) :
    rkhsProj sys m f x = ∑ k ∈ Finset.range m, ⟪sys.e k, f⟫_𝕜 * ((sys.σ k : 𝕜) * sys.η k x) := by
  have heval : rkhsProj sys m f x = RKHS.eval H x (rkhsProj sys m f) :=
    (RKHS.eval_apply x (rkhsProj sys m f)).symm
  rw [heval, rkhsProj_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, RKHS.eval_apply, smul_eq_mul, sys.e_apply]

/-- Canonical continuous embedding $I_{\infty, d} : H(K_d) \to C(D, \mathbb{K})$ for a reproducing
kernel Hilbert space with continuous kernel on a compact domain `D`. -/
noncomputable def rkhsEmbeddingCont (𝕜 H D : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    [TopologicalSpace D] [CompactSpace D]
    (hK_cont : Continuous fun p : D × D ↦ RKHS.kernel H p.1 p.2) :
    H →L[𝕜] C(D, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ f x, RKHS.continuous_of_continuous_kernel hK_cont f⟩
      map_add' := fun f g ↦ by ext x; simp
      map_smul' := fun c f ↦ by ext x; simp }
    (kernelSupNorm 𝕜 H D) fun f ↦ by
      have hkn_nn : 0 ≤ kernelSupNorm 𝕜 H D := by
        by_cases hD : Nonempty D
        · exact kernelSupNorm_nonneg 𝕜 H D (isCompact_range
            (Real.continuous_sqrt.comp (continuous_norm.comp
              (hK_cont.comp (continuous_id.prodMk continuous_id))))).bddAbove
        · rw [kernelSupNorm_def]
          have hemp : (Set.range fun x : D ↦ Real.sqrt ‖RKHS.kernel H x x‖) = ∅ :=
            Set.eq_empty_of_forall_notMem fun _ ⟨x, _⟩ ↦ hD ⟨x⟩
          rw [hemp, Real.sSup_empty]
      refine (ContinuousMap.norm_le _ (mul_nonneg hkn_nn (norm_nonneg f))).mpr fun x ↦ ?_
      exact rkhs_norm_apply_le_kernelSupNorm hK_cont f x

/-- Pointwise evaluation of `rkhsEmbeddingCont`. -/
@[simp, grind =] theorem rkhsEmbeddingCont_apply (𝕜 H D : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    [TopologicalSpace D] [CompactSpace D]
    (hK_cont : Continuous fun p : D × D ↦ RKHS.kernel H p.1 p.2) (f : H) (x : D) :
    rkhsEmbeddingCont 𝕜 H D hK_cont f x = f x := by rfl

/-- Pointwise tail energy $\sum_{k \ge m} \sigma_k^2 \|\eta_k(x)\|^2$ of a singular system. -/
noncomputable def rkhsTailEnergy {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ) (x : D) : ℝ :=
  ∑' k : ℕ, if m ≤ k then sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2 else 0

/-- Definitional unfolding of `rkhsTailEnergy`. -/
theorem rkhsTailEnergy_def {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ) (x : D) :
    rkhsTailEnergy sys m x =
      ∑' k : ℕ, if m ≤ k then sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2 else 0 := by rfl

private lemma tsum_ite_le_eq_tsum_add {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (m : ℕ) (g : ℕ → α) :
    (∑' k : ℕ, if m ≤ k then g k else 0) = ∑' k : ℕ, g (k + m) := by
  have hinj : ∑' k : ℕ, (if m ≤ k + m then g (k + m) else 0) =
      ∑' k : ℕ, if m ≤ k then g k else 0 :=
    (add_left_injective m).tsum_eq (f := fun k ↦ if m ≤ k then g k else 0) fun k hk ↦ by
      rw [Function.mem_support] at hk
      have hmk : m ≤ k := by
        by_contra h
        exact hk (ite_eq_right h)
      exact ⟨k - m, Nat.sub_add_cancel hmk⟩
  rw [← hinj]
  exact tsum_congr fun k ↦ ite_eq_left (Nat.le_add_left m k)

private lemma summable_rkhs_apply_series {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (f : H) (x : D) :
    HasSum (fun k : ℕ ↦ ⟪sys.e k, f⟫_𝕜 * ((sys.σ k : 𝕜) * sys.η k x)) (f x) := by
  have hrep : HasSum (fun k : ℕ ↦ ⟪sys.e k, f⟫_𝕜 • sys.e k) f := by
    simpa only [HilbertBasis.repr_apply_apply] using sys.e.hasSum_repr f
  have hev := hrep.map (RKHS.eval H x) (RKHS.eval H x).continuous
  rw [RKHS.eval_apply] at hev
  refine hev.congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, map_smul, RKHS.eval_apply, smul_eq_mul, sys.e_apply]

private lemma rkhsSubProj_apply_eq_tsum {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ) (f : H) (x : D) :
    (f - rkhsProj sys m f) x =
      ∑' k : ℕ, if m ≤ k then ⟪sys.e k, f⟫_𝕜 * ((sys.σ k : 𝕜) * sys.η k x) else 0 := by
  have hhas := summable_rkhs_apply_series sys f x
  have hsplit := hhas.summable.sum_add_tsum_nat_add m
  rw [hhas.tsum_eq] at hsplit
  rw [tsum_ite_le_eq_tsum_add m, RKHS.coe_sub, Pi.sub_apply, rkhsProj_apply]
  exact sub_eq_of_eq_add' hsplit.symm

private lemma summable_σ_sq_mul_norm_sq_eta {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (x : D) :
    Summable fun k : ℕ ↦ sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2 := by
  let kx : H := RKHS.kerFun H x 1
  have hlp := lp.hasSum_inner (𝕜 := 𝕜) (sys.e.repr kx) (sys.e.repr kx)
  have hre := (RCLike.reCLM (K := 𝕜)).hasSum hlp
  refine hre.summable.congr fun k ↦ ?_
  have hk_inner : ⟪sys.e k, kx⟫_𝕜 = star ((sys.σ k : 𝕜) * sys.η k x) := by
    dsimp only [kx]
    rw [RKHS.inner_kerFun, RCLike.inner_apply, one_mul, sys.e_apply]
    rfl
  rw [RCLike.reCLM_apply, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
    HilbertBasis.repr_apply_apply, hk_inner, norm_star, norm_mul, RCLike.norm_ofReal,
    abs_of_pos (sys.σ_pos k), mul_pow]

private lemma summable_rkhsTailEnergy_term {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ) (x : D) :
    Summable fun k : ℕ ↦ if m ≤ k then sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2 else 0 :=
  (summable_σ_sq_mul_norm_sq_eta sys x).of_nonneg_of_le
    (fun k ↦ by
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      · exact le_rfl)
    (fun k ↦ by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma rkhsTailEnergy_nonneg {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ) (x : D) :
    0 ≤ rkhsTailEnergy sys m x :=
  tsum_nonneg fun k ↦ by
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact le_rfl

private lemma summable_norm_sq_inner_basis {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (f : H) :
    Summable (fun k : ℕ ↦ ‖⟪sys.e k, f⟫_𝕜‖ ^ 2) ∧
      ∑' k : ℕ, ‖⟪sys.e k, f⟫_𝕜‖ ^ 2 = ‖f‖ ^ 2 := by
  have hlp := lp.hasSum_inner (𝕜 := 𝕜) (sys.e.repr f) (sys.e.repr f)
  rw [sys.e.repr.inner_map_map] at hlp
  have hre := (RCLike.reCLM (K := 𝕜)).hasSum hlp
  have hL : (fun k : ℕ ↦ RCLike.reCLM ⟪sys.e.repr f k, sys.e.repr f k⟫_𝕜) =
      fun k : ℕ ↦ ‖⟪sys.e k, f⟫_𝕜‖ ^ 2 := funext fun k ↦ by
    rw [RCLike.reCLM_apply, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
      HilbertBasis.repr_apply_apply]
  have hR : RCLike.reCLM ⟪f, f⟫_𝕜 = ‖f‖ ^ 2 := by
    rw [RCLike.reCLM_apply, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hL, hR] at hre
  exact ⟨hre.summable, hre.tsum_eq⟩

private lemma norm_sub_rkhsProj_apply_sq_le {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ) (f : H) (x : D) :
    ‖(f - rkhsProj sys m f) x‖ ^ 2 ≤ ‖f‖ ^ 2 * rkhsTailEnergy sys m x := by
  rw [rkhsSubProj_apply_eq_tsum]
  have hsum_full := (summable_rkhs_apply_series sys f x).summable
  have hsum_term : Summable fun k : ℕ ↦
      if m ≤ k then ⟪sys.e k, f⟫_𝕜 * ((sys.σ k : 𝕜) * sys.η k x) else 0 :=
    hsum_full.norm.of_norm_bounded fun k ↦ by
      split_ifs
      · exact le_rfl
      · simp only [norm_zero, norm_nonneg]
  have hlim : Tendsto (fun N : ℕ ↦
      ‖∑ k ∈ Finset.range N,
        if m ≤ k then ⟪sys.e k, f⟫_𝕜 * ((sys.σ k : 𝕜) * sys.η k x) else 0‖ ^ 2)
      atTop (𝓝 (‖∑' k : ℕ,
        if m ≤ k then ⟪sys.e k, f⟫_𝕜 * ((sys.σ k : 𝕜) * sys.η k x) else 0‖ ^ 2)) :=
    (continuous_norm.pow 2).continuousAt.tendsto.comp hsum_term.hasSum.tendsto_sum_nat
  refine le_of_tendsto' hlim fun N ↦ ?_
  let a : ℕ → ℝ := fun k ↦ if m ≤ k then ‖⟪sys.e k, f⟫_𝕜‖ else 0
  let b : ℕ → ℝ := fun k ↦ if m ≤ k then sys.σ k * ‖sys.η k x‖ else 0
  have htri : ‖∑ k ∈ Finset.range N,
      if m ≤ k then ⟪sys.e k, f⟫_𝕜 * ((sys.σ k : 𝕜) * sys.η k x) else 0‖ ≤
      ∑ k ∈ Finset.range N, a k * b k := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    dsimp only [a, b]
    split_ifs
    · rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos (sys.σ_pos k)]
    · simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a b
  obtain ⟨hsum_f, htsum_f⟩ := summable_norm_sq_inner_basis sys f
  have ha2 : ∑ k ∈ Finset.range N, a k ^ 2 ≤ ‖f‖ ^ 2 := by
    have ha_le : ∀ k : ℕ, a k ^ 2 ≤ ‖⟪sys.e k, f⟫_𝕜‖ ^ 2 := fun k ↦ by
      dsimp only [a]
      split_ifs
      · exact le_rfl
      · simp
    calc ∑ k ∈ Finset.range N, a k ^ 2
        ≤ ∑ k ∈ Finset.range N, ‖⟪sys.e k, f⟫_𝕜‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ ha_le k
      _ ≤ ∑' k : ℕ, ‖⟪sys.e k, f⟫_𝕜‖ ^ 2 :=
          hsum_f.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
      _ = ‖f‖ ^ 2 := htsum_f
  have hb2 : ∑ k ∈ Finset.range N, b k ^ 2 ≤ rkhsTailEnergy sys m x := by
    have hb_eq : (fun k : ℕ ↦ b k ^ 2) =
        fun k : ℕ ↦ if m ≤ k then sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2 else 0 := funext fun k ↦ by
      dsimp only [b]
      split_ifs
      · ring
      · simp
    rw [hb_eq]
    exact (summable_rkhsTailEnergy_term sys m x).sum_le_tsum (Finset.range N) fun k _ ↦ by
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      · exact le_rfl
  calc ‖∑ k ∈ Finset.range N,
          if m ≤ k then ⟪sys.e k, f⟫_𝕜 * ((sys.σ k : 𝕜) * sys.η k x) else 0‖ ^ 2
      ≤ (∑ k ∈ Finset.range N, a k * b k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ k ∈ Finset.range N, a k ^ 2) * (∑ k ∈ Finset.range N, b k ^ 2) := hcs
    _ ≤ ‖f‖ ^ 2 * rkhsTailEnergy sys m x :=
        mul_le_mul ha2 hb2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

private lemma integral_norm_sq_eta_eq_one {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (k : ℕ) :
    Integrable (fun x : D ↦ ‖sys.η k x‖ ^ 2) ϱ ∧ ∫ x : D, ‖sys.η k x‖ ^ 2 ∂ϱ = 1 := by
  let g : Lp 𝕜 2 ϱ := (sys.memLp_η k).toLp (sys.η k)
  have hae : (g : D → 𝕜) =ᵐ[ϱ] sys.η k := (sys.memLp_η k).coeFn_toLp
  have hint_in : Integrable (fun x : D ↦ star (sys.η k x) * sys.η k x) ϱ :=
    (L2.integrable_inner g g).congr <| hae.mono fun _ hx ↦ by
      simp only [RCLike.inner_apply, RCLike.star_def, hx, mul_comm]
  have h_eq : (fun x : D ↦ ‖sys.η k x‖ ^ 2) =
      fun x : D ↦ RCLike.reCLM (star (sys.η k x) * sys.η k x) := funext fun _ ↦ by
    simp only [RCLike.reCLM_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
  have hint : Integrable (fun x : D ↦ ‖sys.η k x‖ ^ 2) ϱ := by
    rw [h_eq]; exact RCLike.reCLM.integrable_comp hint_in
  refine ⟨hint, ?_⟩
  have h_inner : ∫ x : D, star (sys.η k x) * sys.η k x ∂ϱ = ⟪g, g⟫_𝕜 := by
    rw [L2.inner_def]
    exact integral_congr_ae <| hae.mono fun _ hx ↦ by
      simp only [RCLike.inner_apply, RCLike.star_def, hx, mul_comm]
  rw [h_eq, RCLike.reCLM.integral_comp_comm hint_in, h_inner, RCLike.reCLM_apply,
    inner_self_eq_norm_sq_to_K, sys.orthonormal_η.1 k]
  simp

private lemma measurable_and_integrable_rkhsTailEnergy {𝕜 H D : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    [MeasurableSpace D] {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ) :
    Measurable (rkhsTailEnergy sys m) ∧
      Integrable (rkhsTailEnergy sys m) ϱ ∧
      ∫ x : D, rkhsTailEnergy sys m x ∂ϱ = ∑' k : ℕ, if m ≤ k then sys.σ k ^ 2 else 0 := by
  let g : ℕ → D → ℝ := fun k x ↦ if m ≤ k then sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2 else 0
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦ by
    dsimp only [g]
    split_ifs
    · exact ((sys.measurable_η k).norm.pow_const 2).const_mul _
    · exact measurable_const
  have hg_nn : ∀ (k : ℕ) (x : D), 0 ≤ g k x := fun k x ↦ by
    dsimp only [g]
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact le_rfl
  have hmeas : Measurable (rkhsTailEnergy sys m) := by
    refine measurable_of_tendsto_metrizable
      (f := fun N x ↦ ∑ k ∈ Finset.range N, g k x)
      (fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦ hg_meas k) ?_
    rw [tendsto_pi_nhds]
    intro x
    exact (summable_rkhsTailEnergy_term sys m x).hasSum.tendsto_sum_nat
  have hg_int : ∀ k : ℕ, Integrable (g k) ϱ ∧
      ∫ x : D, g k x ∂ϱ = if m ≤ k then sys.σ k ^ 2 else 0 := fun k ↦ by
    dsimp only [g]
    split_ifs with hmk
    · obtain ⟨hint_k, hval_k⟩ := integral_norm_sq_eta_eq_one sys k
      exact ⟨hint_k.const_mul _, by rw [integral_const_mul, hval_k, mul_one]⟩
    · exact ⟨integrable_zero D ℝ ϱ, by simp⟩
  have hsum_rhs : Summable fun k : ℕ ↦ if m ≤ k then sys.σ k ^ 2 else 0 :=
    sys.summable_σ_sq.of_nonneg_of_le
      (fun k ↦ by
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl)
      (fun k ↦ by
        split_ifs
        · exact le_rfl
        · exact sq_nonneg _)
  have hlint : (∑' k : ℕ, ∫⁻ x : D, ‖g k x‖ₑ ∂ϱ) ≠ ⊤ := by
    have hterm_eq : (fun k : ℕ ↦ ∫⁻ x : D, ‖g k x‖ₑ ∂ϱ) =
        fun k : ℕ ↦ ENNReal.ofReal (if m ≤ k then sys.σ k ^ 2 else 0) := funext fun k ↦ by
      simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn k _)]
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int k).1 (Eventually.of_forall (hg_nn k)),
        (hg_int k).2]
    rw [hterm_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl) hsum_rhs]
    exact ENNReal.ofReal_ne_top
  have hfin : HasFiniteIntegral (rkhsTailEnergy sys m) ϱ := by
    rw [HasFiniteIntegral]
    have hnorm_eq : (fun x : D ↦ ‖rkhsTailEnergy sys m x‖ₑ) =
        fun x : D ↦ ∑' k : ℕ, ‖g k x‖ₑ := funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (rkhsTailEnergy_nonneg sys m x)]
      simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn _ x)]
      exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nn k x) (summable_rkhsTailEnergy_term sys m x)
    rw [hnorm_eq, lintegral_tsum fun k ↦ (hg_meas k).eNorm.aemeasurable]
    exact hlint.lt_top
  refine ⟨hmeas, ⟨hmeas.aestronglyMeasurable, hfin⟩, ?_⟩
  dsimp only [rkhsTailEnergy]
  rw [integral_tsum (fun k ↦ (hg_meas k).aestronglyMeasurable) hlint]
  exact tsum_congr fun k ↦ (hg_int k).2

private lemma rkhs_nonempty_domain {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) : Nonempty D := by
  refine isEmpty_or_nonempty D |>.resolve_left fun hempty ↦ ?_
  have hsub : Subsingleton H :=
    (RKHS.coeCLM_injective (𝕜 := 𝕜) (H := H) (X := D) (V := 𝕜)).subsingleton
  have he0 : sys.e 0 = 0 := Subsingleton.elim _ _
  have hnorm1 : ‖sys.e 0‖ = 1 := sys.e.orthonormal.1 0
  rw [he0, norm_zero] at hnorm1
  exact zero_ne_one hnorm1

private lemma christoffelSup_nonneg {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ)
    (hbdd : BddAbove (Set.range fun x : D ↦ christoffelAt sys m x)) :
    0 ≤ christoffelSup sys m := by
  obtain ⟨x₀⟩ := rkhs_nonempty_domain sys
  rw [christoffelSup_def]
  exact (christoffelAt_nonneg sys m x₀).trans (le_csSup hbdd ⟨x₀, rfl⟩)

private lemma christoffelSup_mono {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) {m n : ℕ} (hmn : m ≤ n)
    (hbdd_n : BddAbove (Set.range fun x : D ↦ christoffelAt sys n x)) :
    christoffelSup sys m ≤ christoffelSup sys n := by
  have _ : Nonempty D := rkhs_nonempty_domain sys
  rw [christoffelSup_def, christoffelSup_def]
  refine csSup_le (Set.range_nonempty fun x : D ↦ christoffelAt sys m x) ?_
  rintro _ ⟨x, rfl⟩
  exact (christoffelAt_mono sys hmn x).trans (le_csSup hbdd_n ⟨x, rfl⟩)

private lemma dyadic_block_le_christoffelSup {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (a b : ℕ)
    (hbdd_b : BddAbove (Set.range fun x : D ↦ christoffelAt sys b x)) (x : D) :
    (∑ k ∈ Finset.Ico a b, sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2) ≤
      christoffelSup sys b * sys.σ a ^ 2 := by
  have hle_sup : christoffelAt sys b x ≤ christoffelSup sys b := by
    rw [christoffelSup_def]
    exact le_csSup hbdd_b ⟨x, rfl⟩
  calc ∑ k ∈ Finset.Ico a b, sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2
      ≤ ∑ k ∈ Finset.Ico a b, sys.σ a ^ 2 * ‖sys.η k x‖ ^ 2 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hak : a ≤ k := (Finset.mem_Ico.mp hk).1
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sys.σ_pos k).le (sys.σ_antitone hak) 2) (sq_nonneg _)
    _ = sys.σ a ^ 2 * ∑ k ∈ Finset.Ico a b, ‖sys.η k x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ sys.σ a ^ 2 * christoffelAt sys b x := by
        rw [christoffelAt_def]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) fun _ _ _ ↦ sq_nonneg _
    _ ≤ sys.σ a ^ 2 * christoffelSup sys b :=
        mul_le_mul_of_nonneg_left hle_sup (sq_nonneg _)
    _ = christoffelSup sys b * sys.σ a ^ 2 := mul_comm _ _

private lemma dyadic_block_compare_half {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) {a b : ℕ} (ha : 1 ≤ a) (hb_eq : b = 2 * a)
    (hbdd : ∀ k, BddAbove (Set.range fun x : D ↦ christoffelAt sys k x)) :
    christoffelSup sys (2 * b) * sys.σ b ^ 2 ≤
      2 * ∑ k ∈ Finset.Ico a b, christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hterm : ∀ k ∈ Finset.Ico a b,
      christoffelSup sys (2 * b) / (b : ℝ) * sys.σ b ^ 2 ≤
        christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 := by
    intro k hk
    obtain ⟨hak, hkb⟩ := Finset.mem_Ico.mp hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h4k : 2 * b ≤ 4 * k := by omega
    have hN_le : christoffelSup sys (2 * b) ≤ christoffelSup sys (4 * k) :=
      christoffelSup_mono sys h4k (hbdd (4 * k))
    have hdiv_le : christoffelSup sys (2 * b) / (b : ℝ) ≤ christoffelSup sys (4 * k) / (k : ℝ) :=
      div_le_div₀ (christoffelSup_nonneg sys (4 * k) (hbdd (4 * k))) hN_le hk_pos
        (by exact_mod_cast hkb.le)
    have hsig_le : sys.σ b ^ 2 ≤ sys.σ k ^ 2 :=
      pow_le_pow_left₀ (sys.σ_pos b).le (sys.σ_antitone hkb.le) 2
    exact mul_le_mul hdiv_le hsig_le (sq_nonneg _)
      (div_nonneg (christoffelSup_nonneg sys (4 * k) (hbdd (4 * k))) hk_pos.le)
  have hsum_ge : ((b - a : ℕ) : ℝ) * (christoffelSup sys (2 * b) / (b : ℝ) * sys.σ b ^ 2) ≤
      ∑ k ∈ Finset.Ico a b, christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 := by
    calc ((b - a : ℕ) : ℝ) * (christoffelSup sys (2 * b) / (b : ℝ) * sys.σ b ^ 2)
        = ∑ _k ∈ Finset.Ico a b, christoffelSup sys (2 * b) / (b : ℝ) * sys.σ b ^ 2 := by simp
      _ ≤ ∑ k ∈ Finset.Ico a b, christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 :=
          Finset.sum_le_sum hterm
  have hmul2 : (b : ℝ) ≤ 2 * ((b - a : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ 2 * (b - a))
  have hfac_nn : 0 ≤ christoffelSup sys (2 * b) / (b : ℝ) * sys.σ b ^ 2 :=
    mul_nonneg (div_nonneg (christoffelSup_nonneg sys (2 * b) (hbdd (2 * b))) hb_pos.le)
      (sq_nonneg _)
  calc christoffelSup sys (2 * b) * sys.σ b ^ 2
      = (b : ℝ) * (christoffelSup sys (2 * b) / (b : ℝ) * sys.σ b ^ 2) := by
        field_simp [hb_pos.ne']
    _ ≤ (2 * ((b - a : ℕ) : ℝ)) * (christoffelSup sys (2 * b) / (b : ℝ) * sys.σ b ^ 2) :=
        mul_le_mul_of_nonneg_right hmul2 hfac_nn
    _ = 2 * (((b - a : ℕ) : ℝ) * (christoffelSup sys (2 * b) / (b : ℝ) * sys.σ b ^ 2)) := by ring
    _ ≤ 2 * ∑ k ∈ Finset.Ico a b, christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_ge (by norm_num)

private lemma dyadic_block_compare_m_ge_four {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) {m : ℕ} (hm : 4 ≤ m)
    (hbdd : ∀ k, BddAbove (Set.range fun x : D ↦ christoffelAt sys k x)) :
    christoffelSup sys (2 * m) * sys.σ m ^ 2 ≤
      2 * ∑ k ∈ Finset.Ico ((m + 1) / 2) m,
        christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 := by
  let a : ℕ := (m + 1) / 2
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hterm : ∀ k ∈ Finset.Ico a m,
      christoffelSup sys (2 * m) / ((m - 1 : ℕ) : ℝ) * sys.σ m ^ 2 ≤
        christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 := by
    intro k hk
    obtain ⟨hak, hkm⟩ := Finset.mem_Ico.mp hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h4k : 2 * m ≤ 4 * k := by omega
    have hkm1 : k ≤ m - 1 := by omega
    have hN_le : christoffelSup sys (2 * m) ≤ christoffelSup sys (4 * k) :=
      christoffelSup_mono sys h4k (hbdd (4 * k))
    have hdiv_le : christoffelSup sys (2 * m) / ((m - 1 : ℕ) : ℝ) ≤
        christoffelSup sys (4 * k) / (k : ℝ) :=
      div_le_div₀ (christoffelSup_nonneg sys (4 * k) (hbdd (4 * k))) hN_le hk_pos
        (by exact_mod_cast hkm1)
    have hsig_le : sys.σ m ^ 2 ≤ sys.σ k ^ 2 :=
      pow_le_pow_left₀ (sys.σ_pos m).le (sys.σ_antitone hkm.le) 2
    exact mul_le_mul hdiv_le hsig_le (sq_nonneg _)
      (div_nonneg (christoffelSup_nonneg sys (4 * k) (hbdd (4 * k))) hk_pos.le)
  have hsum_ge : ((m - a : ℕ) : ℝ) *
      (christoffelSup sys (2 * m) / ((m - 1 : ℕ) : ℝ) * sys.σ m ^ 2) ≤
      ∑ k ∈ Finset.Ico a m, christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 := by
    calc ((m - a : ℕ) : ℝ) *
            (christoffelSup sys (2 * m) / ((m - 1 : ℕ) : ℝ) * sys.σ m ^ 2)
        = ∑ _k ∈ Finset.Ico a m,
            christoffelSup sys (2 * m) / ((m - 1 : ℕ) : ℝ) * sys.σ m ^ 2 := by simp
      _ ≤ ∑ k ∈ Finset.Ico a m, christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 :=
          Finset.sum_le_sum hterm
  have hmul2 : ((m - 1 : ℕ) : ℝ) ≤ 2 * ((m - a : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m - 1 ≤ 2 * (m - a))
  have hfac_nn : 0 ≤ christoffelSup sys (2 * m) / ((m - 1 : ℕ) : ℝ) * sys.σ m ^ 2 :=
    mul_nonneg (div_nonneg (christoffelSup_nonneg sys (2 * m) (hbdd (2 * m))) hm1_pos.le)
      (sq_nonneg _)
  calc christoffelSup sys (2 * m) * sys.σ m ^ 2
      = ((m - 1 : ℕ) : ℝ) *
          (christoffelSup sys (2 * m) / ((m - 1 : ℕ) : ℝ) * sys.σ m ^ 2) := by
        field_simp [hm1_pos.ne']
    _ ≤ (2 * ((m - a : ℕ) : ℝ)) *
          (christoffelSup sys (2 * m) / ((m - 1 : ℕ) : ℝ) * sys.σ m ^ 2) :=
        mul_le_mul_of_nonneg_right hmul2 hfac_nn
    _ = 2 * (((m - a : ℕ) : ℝ) *
          (christoffelSup sys (2 * m) / ((m - 1 : ℕ) : ℝ) * sys.σ m ^ 2)) := by ring
    _ ≤ 2 * ∑ k ∈ Finset.Ico a m, christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_ge (by norm_num)

private lemma biUnion_dyadic_Ico (m J : ℕ) :
    (Finset.range J).biUnion (fun j ↦ Finset.Ico (2 ^ j * m) (2 ^ (j + 1) * m)) =
      Finset.Ico m (2 ^ J * m) := by
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨j, hjJ, hlo, hhi⟩
    refine ⟨le_trans (Nat.le_mul_of_pos_left m (Nat.two_pow_pos j)) hlo, ?_⟩
    exact lt_of_lt_of_le hhi (Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num) hjJ))
  · rintro ⟨hmk, hkJ⟩
    induction J with
    | zero =>
      rw [pow_zero, one_mul] at hkJ
      omega
    | succ j ih =>
      by_cases hkj : k < 2 ^ j * m
      · obtain ⟨i, hij, hlo, hhi⟩ := ih hkj
        exact ⟨i, Nat.lt_succ_of_lt hij, hlo, hhi⟩
      · exact ⟨j, Nat.lt_succ_self j, Nat.le_of_not_gt hkj, hkJ⟩

private lemma rkhsTailEnergy_le_dyadic_sum {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) {m : ℕ} (hm : 1 ≤ m)
    (hbdd : ∀ k, BddAbove (Set.range fun x : D ↦ christoffelAt sys k x))
    (hsum : Summable fun k : ℕ ↦
      if max 1 (m / 4) ≤ k then christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 else 0)
    (x : D) :
    rkhsTailEnergy sys m x ≤
      2 * ∑' k : ℕ,
        if max 1 (m / 4) ≤ k then christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 else 0 := by
  let term : ℕ → ℝ := fun k ↦
    if max 1 (m / 4) ≤ k then christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 else 0
  have hterm_nn : ∀ k : ℕ, 0 ≤ term k := fun k ↦ by
    dsimp only [term]
    split_ifs
    · exact mul_nonneg (div_nonneg (christoffelSup_nonneg sys (4 * k) (hbdd (4 * k)))
        (Nat.cast_nonneg k)) (sq_nonneg _)
    · exact le_rfl
  refine (summable_rkhsTailEnergy_term sys m x).tsum_le_of_sum_le fun s ↦ ?_
  let N : ℕ := s.sup id + 1
  let J : ℕ := N + 2
  have hN_le : N ≤ 2 ^ J * m := by
    have hpow : N < 2 ^ J := lt_of_lt_of_le (by omega : N < N + 2) (Nat.lt_two_pow_self.le)
    exact le_trans hpow.le (Nat.le_mul_of_pos_right _ hm)
  have hpart_le : (∑ k ∈ s, if m ≤ k then sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2 else 0) ≤
      ∑ j ∈ Finset.range J,
        ∑ k ∈ Finset.Ico (2 ^ j * m) (2 ^ (j + 1) * m), sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2 := by
    have h1 : (∑ k ∈ s, if m ≤ k then sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2 else 0) ≤
        ∑ k ∈ Finset.range N, if m ≤ k then sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2 else 0 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ by
        split_ifs
        · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
        · exact le_rfl
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    have h2 : (∑ k ∈ Finset.range N, if m ≤ k then sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2 else 0) ≤
        ∑ k ∈ Finset.Ico m (2 ^ J * m), sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      obtain ⟨hkN, hmk⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hkN
      exact Finset.mem_Ico.mpr ⟨hmk, lt_of_lt_of_le hkN hN_le⟩
    have hdisj : ((Finset.range J : Finset ℕ) : Set ℕ).PairwiseDisjoint
        fun j ↦ Finset.Ico (2 ^ j * m) (2 ^ (j + 1) * m) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro k hki hkj
      obtain ⟨h1i, h2i⟩ := Finset.mem_Ico.mp hki
      obtain ⟨h1j, h2j⟩ := Finset.mem_Ico.mp hkj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : 2 ^ (i + 1) * m ≤ 2 ^ j * m :=
          Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num) hlt)
        omega
      · have hle : 2 ^ (j + 1) * m ≤ 2 ^ i * m :=
          Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num) hgt)
        omega
    rw [← biUnion_dyadic_Ico m J, Finset.sum_biUnion hdisj] at h2
    exact h1.trans h2
  let C : ℕ → Finset ℕ := fun j ↦
    if m = 1 then
      if j = 0 then {1} else if j = 1 then ∅ else Finset.Ico (2 ^ (j - 1)) (2 ^ j)
    else if m = 2 then
      if j = 0 then {1} else Finset.Ico (2 ^ j) (2 ^ (j + 1))
    else if m = 3 then
      if j = 0 then Finset.Ico 1 3 else Finset.Ico (2 ^ (j - 1) * 3) (2 ^ j * 3)
    else
      if j = 0 then Finset.Ico ((m + 1) / 2) m else Finset.Ico (2 ^ (j - 1) * m) (2 ^ j * m)
  have hC_sub : ∀ j : ℕ, ∀ k ∈ C j, max 1 (m / 4) ≤ k := by
    intro j k hk
    by_cases hm1 : m = 1
    · subst hm1
      dsimp only [C] at hk
      simp only [↓reduceIte] at hk
      split_ifs at hk with hj0 hj1
      · simp at hk; omega
      · simp at hk
      · obtain ⟨hak, _⟩ := Finset.mem_Ico.mp hk
        have : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
        omega
    · by_cases hm2 : m = 2
      · subst hm2
        dsimp only [C] at hk
        simp only [hm1, ↓reduceIte] at hk
        split_ifs at hk with hj0
        · simp at hk; omega
        · obtain ⟨hak, _⟩ := Finset.mem_Ico.mp hk
          have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          omega
      · by_cases hm3 : m = 3
        · subst hm3
          dsimp only [C] at hk
          simp only [hm1, hm2, ↓reduceIte] at hk
          split_ifs at hk with hj0
          · obtain ⟨hak, _⟩ := Finset.mem_Ico.mp hk; omega
          · obtain ⟨hak, _⟩ := Finset.mem_Ico.mp hk
            have : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
            omega
        · dsimp only [C] at hk
          simp only [hm1, hm2, hm3, ↓reduceIte] at hk
          split_ifs at hk with hj0
          · obtain ⟨hak, _⟩ := Finset.mem_Ico.mp hk; omega
          · obtain ⟨hak, _⟩ := Finset.mem_Ico.mp hk
            have h1 : m ≤ 2 ^ (j - 1) * m := Nat.le_mul_of_pos_left m (Nat.two_pow_pos (j - 1))
            omega
  have hC_lt_disj : ∀ {i j : ℕ}, i < j → Disjoint (C i) (C j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro k hki hkj
    by_cases hm1 : m = 1
    · subst hm1
      have hj0 : j ≠ 0 := by omega
      by_cases hj1 : j = 1
      · subst hj1; simp [C] at hkj
      · have hkj' : 2 ^ (j - 1) ≤ k ∧ k < 2 ^ j := by
          simpa [C, hj0, hj1] using hkj
        have h2j : 2 ≤ 2 ^ (j - 1) := by
          have hpow : 2 ^ 1 ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          simpa using hpow
        by_cases hi0 : i = 0
        · subst hi0
          have hk1 : k = 1 := by simpa [C] using hki
          omega
        · by_cases hi1 : i = 1
          · subst hi1; simp [C] at hki
          · have hki' : 2 ^ (i - 1) ≤ k ∧ k < 2 ^ i := by
              simpa [C, hi0, hi1] using hki
            have hle : 2 ^ i ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
    · by_cases hm2 : m = 2
      · subst hm2
        have hj0 : j ≠ 0 := by omega
        have hkj' : 2 ^ j ≤ k ∧ k < 2 ^ (j + 1) := by
          simpa [C, hj0] using hkj
        by_cases hi0 : i = 0
        · subst hi0
          have hk1 : k = 1 := by simpa [C] using hki
          have h2j : 2 ≤ 2 ^ j := by
            have hpow : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
            simpa using hpow
          omega
        · have hki' : 2 ^ i ≤ k ∧ k < 2 ^ (i + 1) := by
            simpa [C, hi0] using hki
          have hle : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      · by_cases hm3 : m = 3
        · subst hm3
          have hj0 : j ≠ 0 := by omega
          have hkj' : 2 ^ (j - 1) * 3 ≤ k ∧ k < 2 ^ j * 3 := by
            simpa [C, hj0] using hkj
          by_cases hi0 : i = 0
          · subst hi0
            have hki' : 1 ≤ k ∧ k < 3 := by simpa [C] using hki
            have h2j : 3 ≤ 2 ^ (j - 1) * 3 := Nat.le_mul_of_pos_left 3 (Nat.two_pow_pos (j - 1))
            omega
          · have hki' : 2 ^ (i - 1) * 3 ≤ k ∧ k < 2 ^ i * 3 := by
              simpa [C, hi0] using hki
            have hle : 2 ^ i * 3 ≤ 2 ^ (j - 1) * 3 :=
              Nat.mul_le_mul_right 3 (Nat.pow_le_pow_right (by norm_num) (by omega))
            omega
        · have hj0 : j ≠ 0 := by omega
          have hkj' : 2 ^ (j - 1) * m ≤ k ∧ k < 2 ^ j * m := by
            simpa [C, hm1, hm2, hm3, hj0] using hkj
          by_cases hi0 : i = 0
          · subst hi0
            have hki' : (m + 1) / 2 ≤ k ∧ k < m := by
              simpa [C, hm1, hm2, hm3] using hki
            have h2j : m ≤ 2 ^ (j - 1) * m := Nat.le_mul_of_pos_left m (Nat.two_pow_pos (j - 1))
            omega
          · have hki' : 2 ^ (i - 1) * m ≤ k ∧ k < 2 ^ i * m := by
              simpa [C, hm1, hm2, hm3, hi0] using hki
            have hle : 2 ^ i * m ≤ 2 ^ (j - 1) * m :=
              Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num) (by omega))
            omega
  have hC_disj : ((Finset.range J : Finset ℕ) : Set ℕ).PairwiseDisjoint C := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hC_lt_disj hlt
    · exact (hC_lt_disj hgt).symm
  have hblocks_le : (∑ j ∈ Finset.range J,
      ∑ k ∈ Finset.Ico (2 ^ j * m) (2 ^ (j + 1) * m), sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2) ≤
      2 * ∑ j ∈ Finset.range J, ∑ k ∈ C j, term k := by
    have hsplitJ : ∀ f : ℕ → ℝ,
        ∑ j ∈ Finset.range J, f j = f 0 + f 1 + ∑ j ∈ Finset.range N, f (j + 2) := by
      intro f
      dsimp only [J]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      ring
    rw [hsplitJ, hsplitJ]
    have htail_j : ∀ j : ℕ,
        (∑ k ∈ Finset.Ico (2 ^ (j + 2) * m) (2 ^ (j + 3) * m), sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2) ≤
          2 * ∑ k ∈ C (j + 2), term k := by
      intro j
      have hb1 := dyadic_block_le_christoffelSup sys (2 ^ (j + 2) * m) (2 ^ (j + 3) * m)
        (hbdd _) x
      have hpow_eq : 2 ^ (j + 3) * m = 2 * (2 ^ (j + 2) * m) := by ring
      rw [hpow_eq] at hb1 ⊢
      by_cases hm1 : m = 1
      · subst hm1
        have hC_eq : C (j + 2) = Finset.Ico (2 ^ (j + 1)) (2 ^ (j + 2)) := by simp [C]
        rw [hC_eq]
        have ha : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
        have hb_eq : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
        have hsum_eq : ∑ k ∈ Finset.Ico (2 ^ (j + 1)) (2 ^ (j + 2)), term k =
            ∑ k ∈ Finset.Ico (2 ^ (j + 1)) (2 ^ (j + 2)),
              christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 :=
          Finset.sum_congr rfl fun k hk ↦ by
            have h1 : 1 ≤ k := Nat.one_le_two_pow.trans (Finset.mem_Ico.mp hk).1
            dsimp only [term]
            exact ite_eq_left (by omega : max 1 (1 / 4) ≤ k)
        rw [hsum_eq]
        have heq1 : 2 ^ (j + 2) * 1 = 2 ^ (j + 2) := mul_one _
        rw [heq1] at hb1 ⊢
        exact hb1.trans (dyadic_block_compare_half sys ha hb_eq hbdd)
      · by_cases hm2 : m = 2
        · subst hm2
          have hC_eq : C (j + 2) = Finset.Ico (2 ^ (j + 2)) (2 ^ (j + 3)) := by simp [C]
          rw [hC_eq]
          have ha : 1 ≤ 2 ^ (j + 2) := Nat.one_le_two_pow
          have hb_eq : 2 ^ (j + 3) = 2 * 2 ^ (j + 2) := by ring
          have hsum_eq : ∑ k ∈ Finset.Ico (2 ^ (j + 2)) (2 ^ (j + 3)), term k =
              ∑ k ∈ Finset.Ico (2 ^ (j + 2)) (2 ^ (j + 3)),
                christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 :=
            Finset.sum_congr rfl fun k hk ↦ by
              have h1 : 1 ≤ k := Nat.one_le_two_pow.trans (Finset.mem_Ico.mp hk).1
              dsimp only [term]
              exact ite_eq_left (by omega : max 1 (2 / 4) ≤ k)
          rw [hsum_eq]
          have heq1 : 2 ^ (j + 2) * 2 = 2 ^ (j + 3) := by ring
          rw [heq1] at hb1 ⊢
          exact hb1.trans (dyadic_block_compare_half sys ha hb_eq hbdd)
        · have hC_eq : C (j + 2) = Finset.Ico (2 ^ (j + 1) * m) (2 ^ (j + 2) * m) := by
            by_cases hm3 : m = 3 <;> simp [C, hm1, hm2, hm3]
          rw [hC_eq]
          have ha : 1 ≤ 2 ^ (j + 1) * m := Nat.mul_pos (Nat.two_pow_pos _) hm
          have hb_eq : 2 ^ (j + 2) * m = 2 * (2 ^ (j + 1) * m) := by ring
          have hsum_eq : ∑ k ∈ Finset.Ico (2 ^ (j + 1) * m) (2 ^ (j + 2) * m), term k =
              ∑ k ∈ Finset.Ico (2 ^ (j + 1) * m) (2 ^ (j + 2) * m),
                christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 :=
            Finset.sum_congr rfl fun k hk ↦ by
              have h1 := (Finset.mem_Ico.mp hk).1
              have h2 : m ≤ 2 ^ (j + 1) * m := Nat.le_mul_of_pos_left m (Nat.two_pow_pos _)
              have h3 : m / 4 ≤ m := Nat.div_le_self m 4
              dsimp only [term]
              exact ite_eq_left (by omega : max 1 (m / 4) ≤ k)
          rw [hsum_eq]
          exact hb1.trans (dyadic_block_compare_half sys ha hb_eq hbdd)
    have hsum_tail :
        (∑ j ∈ Finset.range N,
          ∑ k ∈ Finset.Ico (2 ^ (j + 2) * m) (2 ^ (j + 3) * m), sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2) ≤
        2 * ∑ j ∈ Finset.range N, ∑ k ∈ C (j + 2), term k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ htail_j j
    have h01 :
        ((∑ k ∈ Finset.Ico (2 ^ 0 * m) (2 ^ 1 * m), sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2) +
          ∑ k ∈ Finset.Ico (2 ^ 1 * m) (2 ^ 2 * m), sys.σ k ^ 2 * ‖sys.η k x‖ ^ 2) ≤
        2 * ((∑ k ∈ C 0, term k) + ∑ k ∈ C 1, term k) := by
      have hb0 := dyadic_block_le_christoffelSup sys (2 ^ 0 * m) (2 ^ 1 * m) (hbdd _) x
      have hb1 := dyadic_block_le_christoffelSup sys (2 ^ 1 * m) (2 ^ 2 * m) (hbdd _) x
      by_cases hm1 : m = 1
      · subst hm1
        have hC0 : C 0 = {1} := by simp [C]
        have hC1 : C 1 = ∅ := by simp [C]
        rw [hC0, hC1]
        simp only [pow_zero, one_mul, pow_one, Nat.reducePow, Finset.sum_singleton,
          Finset.sum_empty, add_zero, Nat.mul_one] at hb0 hb1 ⊢
        dsimp only [term]
        rw [ite_eq_left (by decide : max 1 (1 / 4) ≤ 1)]
        simp only [Nat.mul_one, Nat.cast_one, div_one]
        have hN2 : christoffelSup sys 2 ≤ christoffelSup sys 4 :=
          christoffelSup_mono sys (by norm_num) (hbdd 4)
        have hs2 : sys.σ 2 ^ 2 ≤ sys.σ 1 ^ 2 :=
          pow_le_pow_left₀ (sys.σ_pos 2).le (sys.σ_antitone (by norm_num)) 2
        nlinarith [sq_nonneg (sys.σ 1), sq_nonneg (sys.σ 2), christoffelSup_nonneg sys 4 (hbdd 4)]
      · by_cases hm2 : m = 2
        · subst hm2
          have hC0 : C 0 = {1} := by simp [C]
          have hC1 : C 1 = Finset.Ico 2 4 := by simp [C]
          rw [hC0, hC1]
          simp only [pow_zero, one_mul, pow_one, Nat.reducePow, Nat.reduceMul,
            Finset.sum_singleton] at hb0 hb1 ⊢
          have ht1 : term 1 = christoffelSup sys 4 * sys.σ 1 ^ 2 := by
            dsimp only [term]
            rw [ite_eq_left (by decide : max 1 (2 / 4) ≤ 1)]
            norm_num
          have hs2 : sys.σ 2 ^ 2 ≤ sys.σ 1 ^ 2 :=
            pow_le_pow_left₀ (sys.σ_pos 2).le (sys.σ_antitone (by norm_num)) 2
          have h0_le : christoffelSup sys 4 * sys.σ 2 ^ 2 ≤ 2 * term 1 := by
            rw [ht1]
            nlinarith [christoffelSup_nonneg sys 4 (hbdd 4)]
          have h1_le : christoffelSup sys 8 * sys.σ 4 ^ 2 ≤
              2 * ∑ k ∈ (Finset.Ico 2 4 : Finset ℕ), term k := by
            have hsum_eq : ∑ k ∈ (Finset.Ico 2 4 : Finset ℕ), term k =
                ∑ k ∈ (Finset.Ico 2 4 : Finset ℕ),
                  christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 :=
              Finset.sum_congr rfl fun k hk ↦ by
                have := (Finset.mem_Ico.mp hk).1
                dsimp only [term]
                exact ite_eq_left (by omega : max 1 (2 / 4) ≤ k)
            rw [hsum_eq]
            exact dyadic_block_compare_half sys (a := 2) (b := 4) (by norm_num) (by norm_num) hbdd
          linarith
        · by_cases hm3 : m = 3
          · subst hm3
            have hC0 : C 0 = Finset.Ico 1 3 := by simp [C]
            have hC1 : C 1 = Finset.Ico 3 6 := by simp [C]
            rw [hC0, hC1]
            simp only [pow_zero, one_mul, pow_one, Nat.reducePow, Nat.reduceMul] at hb0 hb1 ⊢
            have h0_le : christoffelSup sys 6 * sys.σ 3 ^ 2 ≤
                2 * ∑ k ∈ (Finset.Ico 1 3 : Finset ℕ), term k := by
              have hmem2 : (2 : ℕ) ∈ (Finset.Ico 1 3 : Finset ℕ) :=
                Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩
              have ht2_le : term 2 ≤ ∑ k ∈ (Finset.Ico 1 3 : Finset ℕ), term k :=
                Finset.single_le_sum (fun k _ ↦ hterm_nn k) hmem2
              have ht2_eq : 2 * term 2 = christoffelSup sys 8 * sys.σ 2 ^ 2 := by
                dsimp only [term]
                rw [ite_eq_left (by decide : max 1 (3 / 4) ≤ 2)]
                norm_num
                ring
              have hN6 : christoffelSup sys 6 ≤ christoffelSup sys 8 :=
                christoffelSup_mono sys (by norm_num) (hbdd 8)
              have hs3 : sys.σ 3 ^ 2 ≤ sys.σ 2 ^ 2 :=
                pow_le_pow_left₀ (sys.σ_pos 3).le (sys.σ_antitone (by norm_num)) 2
              nlinarith [sq_nonneg (sys.σ 2), sq_nonneg (sys.σ 3),
                christoffelSup_nonneg sys 8 (hbdd 8)]
            have h1_le : christoffelSup sys 12 * sys.σ 6 ^ 2 ≤
                2 * ∑ k ∈ (Finset.Ico 3 6 : Finset ℕ), term k := by
              have hsum_eq : ∑ k ∈ (Finset.Ico 3 6 : Finset ℕ), term k =
                  ∑ k ∈ (Finset.Ico 3 6 : Finset ℕ),
                    christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 :=
                Finset.sum_congr rfl fun k hk ↦ by
                  have := (Finset.mem_Ico.mp hk).1
                  dsimp only [term]
                  exact ite_eq_left (by omega : max 1 (3 / 4) ≤ k)
              rw [hsum_eq]
              exact dyadic_block_compare_half sys (a := 3) (b := 6) (by norm_num) (by norm_num) hbdd
            linarith
          · have hm4 : 4 ≤ m := by omega
            have hC0 : C 0 = Finset.Ico ((m + 1) / 2) m := by
              simp [C, hm1, hm2, hm3]
            have hC1 : C 1 = Finset.Ico m (2 * m) := by
              simp [C, hm1, hm2, hm3]
            rw [hC0, hC1]
            simp only [pow_zero, one_mul, pow_one, Nat.reducePow] at hb0 hb1 ⊢
            have hpow2 : 4 * m = 2 * (2 * m) := by ring
            rw [hpow2] at hb1 ⊢
            have h0_le : christoffelSup sys (2 * m) * sys.σ m ^ 2 ≤
                2 * ∑ k ∈ Finset.Ico ((m + 1) / 2) m, term k := by
              have hsum_eq : ∑ k ∈ Finset.Ico ((m + 1) / 2) m, term k =
                  ∑ k ∈ Finset.Ico ((m + 1) / 2) m,
                    christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 :=
                Finset.sum_congr rfl fun k hk ↦ by
                  have := (Finset.mem_Ico.mp hk).1
                  dsimp only [term]
                  exact ite_eq_left (by omega : max 1 (m / 4) ≤ k)
              rw [hsum_eq]
              exact dyadic_block_compare_m_ge_four sys hm4 hbdd
            have h1_le : christoffelSup sys (2 * (2 * m)) * sys.σ (2 * m) ^ 2 ≤
                2 * ∑ k ∈ Finset.Ico m (2 * m), term k := by
              have hsum_eq : ∑ k ∈ Finset.Ico m (2 * m), term k =
                  ∑ k ∈ Finset.Ico m (2 * m),
                    christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 :=
                Finset.sum_congr rfl fun k hk ↦ by
                  have := (Finset.mem_Ico.mp hk).1
                  dsimp only [term]
                  exact ite_eq_left (by omega : max 1 (m / 4) ≤ k)
              rw [hsum_eq]
              exact dyadic_block_compare_half sys hm (by ring) hbdd
            linarith
    linarith
  have hbi_le : (∑ j ∈ Finset.range J, ∑ k ∈ C j, term k) ≤ ∑' k : ℕ, term k := by
    rw [← Finset.sum_biUnion hC_disj]
    exact hsum.sum_le_tsum _ fun k _ ↦ hterm_nn k
  exact hpart_le.trans (hblocks_le.trans (mul_le_mul_of_nonneg_left hbi_le (by norm_num)))

/-- **Lemma 3.3 (`[PU, Theorem 2.1]`)**: uniform squared-error tail bound for the rank-`m` RKHS
orthogonal projection $P_m$: for every `1 ≤ m` and $\|f\|_{H(K_d)} \le 1$,
$$\|f(x) - P_m f(x)\|^2 \le 2 \sum_{k \ge \max(1, \lfloor m/4 \rfloor)} \frac{N_{\varrho_d}(4k)}{k}
\sigma_k^2$$
(the `max 1` avoids the 0-indexed `k = 0` term when `m < 4`). -/
theorem lemma3_3_dyadic_tail_bound {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) {m : ℕ} (hm : 1 ≤ m)
    (hbdd : ∀ k, BddAbove (Set.range fun x : D ↦ christoffelAt sys k x))
    (hsum : Summable fun k : ℕ ↦
      if max 1 (m / 4) ≤ k then christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 else 0)
    (f : H) (hf : ‖f‖ ≤ 1) (x : D) :
    ‖(f - rkhsProj sys m f) x‖ ^ 2 ≤
      2 * ∑' k : ℕ,
        if max 1 (m / 4) ≤ k then christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 else 0 := by
  have h1 := norm_sub_rkhsProj_apply_sq_le sys m f x
  have h2 : ‖f‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f]
  have h3 : ‖f‖ ^ 2 * rkhsTailEnergy sys m x ≤ rkhsTailEnergy sys m x :=
    mul_le_of_le_one_left (rkhsTailEnergy_nonneg sys m x) h2
  exact h1.trans (h3.trans (rkhsTailEnergy_le_dyadic_sum sys hm hbdd hsum x))

/-- Square-root pointwise bound for Lemma 3.3 (`[PU, Theorem 2.1]`). -/
theorem lemma3_3_dyadic_tail_bound_sqrt {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) {m : ℕ} (hm : 1 ≤ m)
    (hbdd : ∀ k, BddAbove (Set.range fun x : D ↦ christoffelAt sys k x))
    (hsum : Summable fun k : ℕ ↦
      if max 1 (m / 4) ≤ k then christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 else 0)
    (f : H) (hf : ‖f‖ ≤ 1) (x : D) :
    ‖(f - rkhsProj sys m f) x‖ ≤
      Real.sqrt (2 * ∑' k : ℕ,
        if max 1 (m / 4) ≤ k then
          christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2
        else 0) := by
  have hsq := lemma3_3_dyadic_tail_bound sys hm hbdd hsum f hf x
  calc ‖(f - rkhsProj sys m f) x‖
      = Real.sqrt (‖(f - rkhsProj sys m f) x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (2 * ∑' k : ℕ,
          if max 1 (m / 4) ≤ k then
            christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2
          else 0) :=
        Real.sqrt_le_sqrt hsq

end RKHSProjectionAndPU

/-! ### 2. Two-Block Matrix Chernoff Discretization and Spectral Subsampling (Lemmas 3.1–3.2) -/

section MatrixChernoffAndSubsampling

/-- **Lemmas 3.1 and 3.2 (`[MU, Theorem 1.1]`, `[NSU, Theorem 5.3]`, `[DKU, Proposition 13]`)**:
deterministic two-block Matrix Chernoff discretization and spectral subsampling for the first `m`
singular functions (`(1 / 2)` lower frame bound), `d₂` intermediate modes scaled by
$\gamma_j = \sigma_{m+j} / \gamma_m$, and the remaining tail energy `rkhsTailEnergy sys (m + d₂)`,
using at most `(3 * Matrix.twoBlockSubsamplingConst) * m` sample nodes with positive weights. -/
theorem lemma3_1_and_3_2_twoBlock_subsampling {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) {m : ℕ} (hm : 1 ≤ m) (d₂ : ℕ) :
    let γ_m_sq : ℝ := max (sys.σ m ^ 2) ((m : ℝ)⁻¹ * ∑' k : ℕ, if m ≤ k then sys.σ k ^ 2 else 0)
    let γ : Fin d₂ → ℝ := fun j ↦ Real.sqrt (sys.σ (m + j.1) ^ 2 / γ_m_sq)
    let E_rem : ℝ := max γ_m_sq (∑' k : ℕ, if m + d₂ ≤ k then sys.σ k ^ 2 else 0)
    ∃ (n : ℕ) (x : Fin n → D) (lam : Fin n → ℝ),
      n ≤ (3 * Matrix.twoBlockSubsamplingConst) * m ∧
      (∀ s : Fin n, 0 < lam s) ∧
      (∀ z₁ : Fin m → 𝕜,
        (1 / 2 : ℝ) * ∑ a : Fin m, ‖z₁ a‖ ^ 2 ≤
          ∑ s : Fin n, lam s * ‖∑ a : Fin m, z₁ a * sys.η a.1 (x s)‖ ^ 2) ∧
      (∀ c : Fin d₂ → 𝕜,
        ∑ s : Fin n, lam s * ‖∑ j : Fin d₂, c j * (γ j • sys.η (m + j.1) (x s))‖ ^ 2 ≤
          10 * ∑ j : Fin d₂, ‖c j‖ ^ 2) ∧
      (∑ s : Fin n, lam s * rkhsTailEnergy sys (m + d₂) (x s) ≤ 10 * E_rem) := by
  intro γ_m_sq γ E_rem
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hγm_pos : 0 < γ_m_sq :=
    lt_of_lt_of_le (sq_pos_of_pos (sys.σ_pos m)) (le_max_left _ _)
  have hγ_nn : ∀ j : Fin d₂, 0 ≤ γ j := fun _ ↦ Real.sqrt_nonneg _
  have hγ_sq : ∀ j : Fin d₂, γ j ^ 2 = sys.σ (m + j.1) ^ 2 / γ_m_sq := fun j ↦
    Real.sq_sqrt (div_nonneg (sq_nonneg _) hγm_pos.le)
  have hγ_le : ∀ j : Fin d₂, γ j ≤ 1 := fun j ↦ by
    rw [Real.sqrt_le_iff]
    refine ⟨zero_le_one, ?_⟩
    rw [one_pow, div_le_one hγm_pos]
    have hsig_le : sys.σ (m + j.1) ^ 2 ≤ sys.σ m ^ 2 :=
      pow_le_pow_left₀ (sys.σ_pos _).le (sys.σ_antitone (Nat.le_add_right m j.1)) 2
    exact hsig_le.trans (le_max_left _ _)
  have hsum_tail_m : Summable fun k : ℕ ↦ if m ≤ k then sys.σ k ^ 2 else 0 :=
    sys.summable_σ_sq.of_nonneg_of_le
      (fun k ↦ by
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl)
      (fun k ↦ by
        split_ifs
        · exact le_rfl
        · exact sq_nonneg _)
  have hγ_sum : ∑ j : Fin d₂, γ j ^ 2 ≤ (m : ℝ) := by
    simp_rw [hγ_sq, div_eq_mul_inv, ← Finset.sum_mul]
    have hfin_le : (∑ j : Fin d₂, sys.σ (m + j.1) ^ 2) ≤
        ∑' k : ℕ, if m ≤ k then sys.σ k ^ 2 else 0 := by
      have heq : (∑ j : Fin d₂, sys.σ (m + j.1) ^ 2) =
          ∑ k ∈ Finset.Ico m (m + d₂), if m ≤ k then sys.σ k ^ 2 else 0 := by
        have hsum_ico : (∑ k ∈ Finset.Ico m (m + d₂), if m ≤ k then sys.σ k ^ 2 else 0) =
            ∑ k ∈ Finset.Ico m (m + d₂), sys.σ k ^ 2 :=
          Finset.sum_congr rfl fun k hk ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hk).1 h
        rw [hsum_ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        exact Fin.sum_univ_eq_sum_range (fun j ↦ sys.σ (m + j) ^ 2) d₂
      rw [heq]
      exact hsum_tail_m.sum_le_tsum _ fun k _ ↦ by
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
    have htail_le : (∑' k : ℕ, if m ≤ k then sys.σ k ^ 2 else 0) ≤ (m : ℝ) * γ_m_sq := by
      have h1 : (m : ℝ)⁻¹ * (∑' k : ℕ, if m ≤ k then sys.σ k ^ 2 else 0) ≤ γ_m_sq :=
        le_max_right _ _
      calc (∑' k : ℕ, if m ≤ k then sys.σ k ^ 2 else 0)
          = (m : ℝ) * ((m : ℝ)⁻¹ * ∑' k : ℕ, if m ≤ k then sys.σ k ^ 2 else 0) := by
            rw [mul_inv_cancel_left₀ hm_pos.ne']
        _ ≤ (m : ℝ) * γ_m_sq := mul_le_mul_of_nonneg_left h1 hm_pos.le
    calc (∑ j : Fin d₂, sys.σ (m + j.1) ^ 2) * γ_m_sq⁻¹
        ≤ ((m : ℝ) * γ_m_sq) * γ_m_sq⁻¹ :=
          mul_le_mul_of_nonneg_right (hfin_le.trans htail_le) (inv_nonneg.mpr hγm_pos.le)
      _ = (m : ℝ) := mul_inv_cancel_right₀ hγm_pos.ne' _
  let φ : Fin m → Lp 𝕜 2 ϱ := fun a ↦ (sys.memLp_η a.1).toLp (sys.η a.1)
  have hφ_orth : Orthonormal 𝕜 φ := by
    rw [orthonormal_iff_ite]
    intro a b
    dsimp only [φ]
    exact (orthonormal_iff_ite.mp sys.orthonormal_η a.1 b.1).trans (by simp [Fin.ext_iff])
  let ψ : Fin d₂ → Lp 𝕜 2 ϱ := fun j ↦ (sys.memLp_η (m + j.1)).toLp (sys.η (m + j.1))
  have hψ_orth : Orthonormal 𝕜 ψ := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [ψ]
    exact (orthonormal_iff_ite.mp sys.orthonormal_η (m + i.1) (m + j.1)).trans
      (by simp [Fin.ext_iff])
  obtain ⟨hη_meas, hη_int, hη_val⟩ := measurable_and_integrable_rkhsTailEnergy sys (m + d₂)
  have hE_pos : 0 < E_rem := lt_of_lt_of_le hγm_pos (le_max_left _ _)
  have hη_le : ∫ x : D, rkhsTailEnergy sys (m + d₂) x ∂ϱ ≤ E_rem :=
    hη_val.le.trans (le_max_right _ _)
  obtain ⟨N₀, ρ, hdisc⟩ := exists_twoBlock_matrixChernoff_discretization
    (μ := ϱ) hm le_rfl
    hφ_orth (fun a ↦ sys.measurable_η a.1) (fun a ↦ (sys.memLp_η a.1).coeFn_toLp)
    hψ_orth (fun j ↦ sys.measurable_η (m + j.1)) (fun j ↦ (sys.memLp_η (m + j.1)).coeFn_toLp)
    hγ_nn hγ_le hγ_sum
    hη_meas (rkhsTailEnergy_nonneg sys (m + d₂)) hη_int hE_pos hη_le
    MeasurableSet.empty measure_empty
  let B : ℕ := 3 * m
  have hB : 1 ≤ B := by dsimp only [B]; omega
  let K : ℕ := N₀
  let N : ℕ := 2 ^ K * (128 * 320 ^ 2 * B)
  have hN_pos : 0 < N := by
    dsimp only [N]
    positivity
  have hN₀_le : N₀ ≤ N := by
    have h1 : N₀ ≤ 2 ^ N₀ := Nat.lt_two_pow_self.le
    have h2 : 1 ≤ 128 * 320 ^ 2 * B := by omega
    exact h1.trans (Nat.le_mul_of_pos_right _ h2)
  obtain ⟨y, u, w, hy_reg, hu_quad, hw_zero, hw_tail, hu_lo, hw_hi, hu_bud, hw_bud⟩ :=
    hdisc hN₀_le hN_pos
  have hu_norm : ∀ i : Fin N, ∑ a : Fin m, ‖u i a‖ ^ 2 ≤ (B : ℝ) / (N : ℕ) := fun i ↦ by
    simpa [B] using hu_bud i
  have hw_norm : ∀ i : Fin N, ∑ b : Fin (d₂ + 1), ‖w i b‖ ^ 2 ≤ (B : ℝ) / (N : ℕ) := fun i ↦ by
    simpa [B] using hw_bud i
  obtain ⟨J, hJ_card, hJ_lo, hJ_hi⟩ :=
    Matrix.exists_subset_two_block_quadForm_rclike hB u w hu_lo hw_hi hu_norm hw_norm
  let n : ℕ := J.card
  let eJ : Fin n ≃ J := J.equivFin.symm
  let x : Fin n → D := fun s ↦ y (eJ s)
  let lam : Fin n → ℝ := fun s ↦ (2 ^ K : ℝ) * ((N : ℝ) * ρ (y (eJ s)))⁻¹
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hlam_pos : ∀ s : Fin n, 0 < lam s := fun s ↦
    mul_pos (by positivity) (inv_pos.mpr (mul_pos hN_pos_r (hy_reg (eJ s)).2))
  have hn_le : n ≤ (3 * Matrix.twoBlockSubsamplingConst) * m := by
    calc n = J.card := rfl
      _ ≤ Matrix.twoBlockSubsamplingConst * (3 * m) := hJ_card
      _ = (3 * Matrix.twoBlockSubsamplingConst) * m := by ring
  refine ⟨n, x, lam, hn_le, hlam_pos, fun z₁ ↦ ?_, fun c ↦ ?_, ?_⟩
  · have hsum_J : (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (u i) ⬝ᵥ z₁‖ ^ 2 =
        ∑ s : Fin n, lam s * ‖∑ a : Fin m, z₁ a * sys.η a.1 (x s)‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hu_quad (eJ s) z₁]
      dsimp only [lam, x]
      ring
    exact (hJ_lo z₁).trans_eq hsum_J
  · let z₂ : Fin (d₂ + 1) → 𝕜 := Fin.cons (0 : 𝕜) c
    have hhi_c := hJ_hi z₂
    have hnorm_cons : (∑ b : Fin (d₂ + 1), ‖z₂ b‖ ^ 2) = ∑ j : Fin d₂, ‖c j‖ ^ 2 := by
      dsimp only [z₂]
      rw [Fin.sum_univ_succ]
      simp
    rw [hnorm_cons] at hhi_c
    have hsum_J : (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (w i) ⬝ᵥ z₂‖ ^ 2 =
        (1 / 2 : ℝ) *
          ∑ s : Fin n, lam s * ‖∑ j : Fin d₂, c j * (γ j • sys.η (m + j.1) (x s))‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [z₂]
      rw [hw_tail (eJ s) c]
      dsimp only [lam, x]
      ring
    rw [hsum_J] at hhi_c
    linarith
  · let e₀ : Fin (d₂ + 1) → 𝕜 := Pi.single (0 : Fin (d₂ + 1)) (1 : 𝕜)
    have hhi_zero := hJ_hi e₀
    have hnorm_single : (∑ b : Fin (d₂ + 1), ‖e₀ b‖ ^ 2) = 1 := by
      dsimp only [e₀]
      rw [Finset.sum_eq_single (0 : Fin (d₂ + 1))]
      · simp
      · intro b _ hb0; simp [Pi.single_eq_of_ne hb0]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hnorm_single, mul_one] at hhi_zero
    have hsum_J : (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (w i) ⬝ᵥ e₀‖ ^ 2 =
        (2 * E_rem)⁻¹ * ∑ s : Fin n, lam s * rkhsTailEnergy sys (m + d₂) (x s) := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [e₀]
      rw [hw_zero (eJ s)]
      dsimp only [lam, x]
      ring
    rw [hsum_J] at hhi_zero
    have h2E_pos : 0 < 2 * E_rem := by positivity
    calc ∑ s : Fin n, lam s * rkhsTailEnergy sys (m + d₂) (x s)
        = (2 * E_rem) *
            ((2 * E_rem)⁻¹ * ∑ s : Fin n, lam s * rkhsTailEnergy sys (m + d₂) (x s)) := by
          rw [mul_inv_cancel_left₀ h2E_pos.ne']
      _ ≤ (2 * E_rem) * 5 := mul_le_mul_of_nonneg_left hhi_zero h2E_pos.le
      _ = 10 * E_rem := by ring

/-- Uniform worst-case tail sampling bound deduced from `lemma3_1_and_3_2_twoBlock_subsampling`
by choosing the intermediate truncation `d₂` so that the remaining tail sum is at most `γ_m_sq`. -/
theorem lemma3_1_and_3_2_tail_sampling_bound {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) {m : ℕ} (hm : 1 ≤ m) :
    let γ_m_sq : ℝ := max (sys.σ m ^ 2) ((m : ℝ)⁻¹ * ∑' k : ℕ, if m ≤ k then sys.σ k ^ 2 else 0)
    ∃ (n : ℕ) (x : Fin n → D) (lam : Fin n → ℝ),
      n ≤ (3 * Matrix.twoBlockSubsamplingConst) * m ∧
      (∀ s : Fin n, 0 < lam s) ∧
      (∀ z₁ : Fin m → 𝕜,
        (1 / 2 : ℝ) * ∑ a : Fin m, ‖z₁ a‖ ^ 2 ≤
          ∑ s : Fin n, lam s * ‖∑ a : Fin m, z₁ a * sys.η a.1 (x s)‖ ^ 2) ∧
      (∀ f : H, ‖f‖ ≤ 1 →
        ∑ s : Fin n, lam s * ‖(f - rkhsProj sys m f) (x s)‖ ^ 2 ≤ 40 * γ_m_sq) := by
  intro γ_m_sq
  have hγm_pos : 0 < γ_m_sq :=
    lt_of_lt_of_le (sq_pos_of_pos (sys.σ_pos m)) (le_max_left _ _)
  have hlim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, if N ≤ k then sys.σ k ^ 2 else 0) atTop (𝓝 0) := by
    have hsplit : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, sys.σ k ^ 2) + (∑' k : ℕ, if N ≤ k then sys.σ k ^ 2 else 0) =
          ∑' k : ℕ, sys.σ k ^ 2 := by
      intro N
      rw [tsum_ite_le_eq_tsum_add]
      exact sys.summable_σ_sq.sum_add_tsum_nat_add N
    have hconv := sys.summable_σ_sq.hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, sys.σ k ^ 2) - ∑ k ∈ Finset.range N, sys.σ k ^ 2)
        atTop (𝓝 ((∑' k : ℕ, sys.σ k ^ 2) - ∑' k : ℕ, sys.σ k ^ 2)) :=
      tendsto_const_nhds.sub hconv
    rw [sub_self] at hsub
    refine hsub.congr fun N ↦ ?_
    linarith [hsplit N]
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlim (Iio_mem_nhds hγm_pos))
  let d₂ : ℕ := N₁
  have hrem_le : (∑' k : ℕ, if m + d₂ ≤ k then sys.σ k ^ 2 else 0) ≤ γ_m_sq :=
    (hN₁ (m + d₂) (Nat.le_add_left d₂ m)).le
  obtain ⟨n, x, lam, hn_le, hlam_pos, hlo, hmid, htail⟩ :=
    lemma3_1_and_3_2_twoBlock_subsampling sys hm d₂
  have hE_eq : max γ_m_sq (∑' k : ℕ, if m + d₂ ≤ k then sys.σ k ^ 2 else 0) = γ_m_sq :=
    max_eq_left hrem_le
  rw [hE_eq] at htail
  refine ⟨n, x, lam, hn_le, hlam_pos, hlo, fun f hf ↦ ?_⟩
  let γ : Fin d₂ → ℝ := fun j ↦ Real.sqrt (sys.σ (m + j.1) ^ 2 / γ_m_sq)
  let c : Fin d₂ → 𝕜 := fun j ↦ ⟪sys.e (m + j.1), f⟫_𝕜 * ((Real.sqrt γ_m_sq : ℝ) : 𝕜)
  have hsplit_f : ∀ s : Fin n,
      (f - rkhsProj sys m f) (x s) =
        (∑ j : Fin d₂, c j * (γ j • sys.η (m + j.1) (x s))) +
          (f - rkhsProj sys (m + d₂) f) (x s) := by
    intro s
    have hdiff : f - rkhsProj sys m f =
        (rkhsProj sys (m + d₂) f - rkhsProj sys m f) + (f - rkhsProj sys (m + d₂) f) := by
      abel
    rw [hdiff, RKHS.coe_add, Pi.add_apply]
    congr 1
    rw [RKHS.coe_sub, Pi.sub_apply, rkhsProj_apply, rkhsProj_apply]
    have hIco : (∑ k ∈ Finset.range (m + d₂), ⟪sys.e k, f⟫_𝕜 * ((sys.σ k : 𝕜) * sys.η k (x s))) -
        (∑ k ∈ Finset.range m, ⟪sys.e k, f⟫_𝕜 * ((sys.σ k : 𝕜) * sys.η k (x s))) =
        ∑ j : Fin d₂, ⟪sys.e (m + j.1), f⟫_𝕜 * ((sys.σ (m + j.1) : 𝕜) * sys.η (m + j.1) (x s)) := by
      rw [Finset.sum_range_add, add_sub_cancel_left]
      exact (Fin.sum_univ_eq_sum_range
        (fun k ↦ ⟪sys.e (m + k), f⟫_𝕜 * ((sys.σ (m + k) : 𝕜) * sys.η (m + k) (x s))) d₂).symm
    rw [hIco]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hprod : ((Real.sqrt γ_m_sq : ℝ) : 𝕜) * ((γ j : ℝ) : 𝕜) = (sys.σ (m + j.1) : 𝕜) := by
      rw [← RCLike.ofReal_mul]
      congr 1
      dsimp only [γ]
      rw [← Real.sqrt_mul hγm_pos.le, mul_div_cancel₀ _ hγm_pos.ne',
        Real.sqrt_sq (sys.σ_pos _).le]
    symm
    calc c j * (γ j • sys.η (m + j.1) (x s))
        = (⟪sys.e (m + j.1), f⟫_𝕜 * ((Real.sqrt γ_m_sq : ℝ) : 𝕜)) *
            (((γ j : ℝ) : 𝕜) * sys.η (m + j.1) (x s)) := by
          dsimp only [c]
          rw [RCLike.real_smul_eq_coe_mul]
      _ = ⟪sys.e (m + j.1), f⟫_𝕜 *
            ((((Real.sqrt γ_m_sq : ℝ) : 𝕜) * ((γ j : ℝ) : 𝕜)) * sys.η (m + j.1) (x s)) := by ring
      _ = ⟪sys.e (m + j.1), f⟫_𝕜 * ((sys.σ (m + j.1) : 𝕜) * sys.η (m + j.1) (x s)) := by
          rw [hprod]
  have hc_norm : ∑ j : Fin d₂, ‖c j‖ ^ 2 ≤ γ_m_sq := by
    have hterm : ∀ j : Fin d₂, ‖c j‖ ^ 2 = γ_m_sq * ‖⟪sys.e (m + j.1), f⟫_𝕜‖ ^ 2 := fun j ↦ by
      dsimp only [c]
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hγm_pos.le, mul_comm]
    simp_rw [hterm, ← Finset.mul_sum]
    obtain ⟨hsum_f, htsum_f⟩ := summable_norm_sq_inner_basis sys f
    let emb : Fin d₂ ↪ ℕ := ⟨fun j ↦ m + j.1, fun i j hij ↦ by
      dsimp only at hij
      exact Fin.ext (by omega)⟩
    have hsub_le : (∑ j : Fin d₂, ‖⟪sys.e (m + j.1), f⟫_𝕜‖ ^ 2) ≤ ‖f‖ ^ 2 := by
      have hmap : (∑ j : Fin d₂, ‖⟪sys.e (m + j.1), f⟫_𝕜‖ ^ 2) =
          ∑ k ∈ Finset.univ.map emb, ‖⟪sys.e k, f⟫_𝕜‖ ^ 2 := by
        rw [Finset.sum_map]
        rfl
      rw [hmap, ← htsum_f]
      exact hsum_f.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    have hf2 : ‖f‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f]
    calc γ_m_sq * ∑ j : Fin d₂, ‖⟪sys.e (m + j.1), f⟫_𝕜‖ ^ 2
        ≤ γ_m_sq * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hsub_le hγm_pos.le
      _ ≤ γ_m_sq * 1 := mul_le_mul_of_nonneg_left hf2 hγm_pos.le
      _ = γ_m_sq := mul_one _
  have hmid_f := (hmid c).trans (mul_le_mul_of_nonneg_left hc_norm (by norm_num))
  have htail_f : ∑ s : Fin n, lam s * ‖(f - rkhsProj sys (m + d₂) f) (x s)‖ ^ 2 ≤ 10 * γ_m_sq := by
    have hf2 : ‖f‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f]
    refine (Finset.sum_le_sum fun s _ ↦ ?_).trans htail
    refine mul_le_mul_of_nonneg_left ?_ (hlam_pos s).le
    exact (norm_sub_rkhsProj_apply_sq_le sys (m + d₂) f (x s)).trans
      (mul_le_of_le_one_left (rkhsTailEnergy_nonneg sys (m + d₂) (x s)) hf2)
  have hquad : ∀ s : Fin n,
      ‖(f - rkhsProj sys m f) (x s)‖ ^ 2 ≤
        2 * ‖∑ j : Fin d₂, c j * (γ j • sys.η (m + j.1) (x s))‖ ^ 2 +
          2 * ‖(f - rkhsProj sys (m + d₂) f) (x s)‖ ^ 2 := fun s ↦ by
    rw [hsplit_f s]
    set a := ∑ j : Fin d₂, c j * (γ j • sys.η (m + j.1) (x s))
    set b := (f - rkhsProj sys (m + d₂) f) (x s)
    have htri := norm_add_le a b
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]
  calc ∑ s : Fin n, lam s * ‖(f - rkhsProj sys m f) (x s)‖ ^ 2
      ≤ ∑ s : Fin n, lam s *
          (2 * ‖∑ j : Fin d₂, c j * (γ j • sys.η (m + j.1) (x s))‖ ^ 2 +
            2 * ‖(f - rkhsProj sys (m + d₂) f) (x s)‖ ^ 2) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hquad s) (hlam_pos s).le
    _ = 2 * (∑ s : Fin n, lam s * ‖∑ j : Fin d₂, c j * (γ j • sys.η (m + j.1) (x s))‖ ^ 2) +
          2 * (∑ s : Fin n, lam s * ‖(f - rkhsProj sys (m + d₂) f) (x s)‖ ^ 2) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ ≤ 2 * (10 * γ_m_sq) + 2 * (10 * γ_m_sq) := by linarith
    _ = 40 * γ_m_sq := by ring

end MatrixChernoffAndSubsampling

end Papers.arxiv_2304_14748
