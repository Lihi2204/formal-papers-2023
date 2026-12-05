module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Zhang, Tao Li, Yan Chen, Qianyuan
   Long, "Decentralized Online Learning for Random Inverse Problems Over Graphs",
   arXiv:2303.11789 (v12), https://arxiv.org/abs/2303.11789v12. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11789.Convergence
public import Papers.arxiv_2303_11789.RKHSDefs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.ConditionalExpectation

/-!
# RKHS Decentralized Online Learning Theorems (`arXiv:2303.11789v12`, Section 4)

This module formalizes Section 4 of Xiwei Zhang, Tao Li, Yan Chen, and Qianyuan Long,
*Decentralized Online Learning for Random Inverse Problems Over Graphs* (`arXiv:2303.11789v12`):

- `Papers.arxiv_2303_11789.lemma_rabdomelerkhs`: Lemma 4.1 (, `L1222–1224`,
  proof App. C `L3110–3150`), uniform operator-norm bound and norm/SOT random-element measurability
  of `H_i(k) = rkhsEvalOp H (x_i(k))`.
- `Papers.arxiv_2303_11789.rkhs_eval_measurable_of_continuous_kernel`: Borel measurability of
  point evaluations along random inputs.
- `Papers.arxiv_2303_11789.rkhsFiltration_eq_algFiltration`: filtration equivalence
  (, `L1229–1234`).
- `Papers.arxiv_2303_11789.assumption1_rkhs_of_assumption3`,
  `Papers.arxiv_2303_11789.assumption2_rkhs_of_assumption4`: reduction from RKHS assumptions to
  operator-form assumptions (`L1674–1676`).
- `Papers.arxiv_2303_11789.theorem_rkhsdingli`: Theorem 4.1 (, `L1264–1270`,
  proof App. A `L1660–1811`), mean-square and almost-sure strong consistency of decentralized RKHS
  online learning under a continuous bounded kernel and adaptive block persistence of excitation.
- `Papers.arxiv_2303_11789.corollary_vnlllleleeemmem`: Corollary 4.1 (,
  `L1280–1290`, proof App. A `L1815–1832`), summable conditional operator-block decay implies
  mean-square, almost-sure strong, and pointwise almost-sure consistency.
- `Papers.arxiv_2303_11789.corollary_rkhsdinglijjjjj`: Corollary 4.2 (,
  `L1306–1312`, proof App. A `L1836–1852`), i.i.d. specialization under strictly positive
  covariance operator.
- `Papers.arxiv_2303_11789.rkhs_covOp_identity`: Tarrès–Yao covariance operator identity
  (`L1317–1323`).

## Source correspondence

- Section 4 & Appendices A, C (`ZLCL-arXiv-2026-3-30.tex` L1209–1323, L1660–1852, L3110–3150):
  , , , ,
  , , ,
  , Tarrès–Yao covariance remark.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open ContinuousLinearMap (adjoint_inner_left comp_apply id_apply isSelfAdjoint_iff'
  isSelfAdjoint_iff_isSymmetric le_opNorm norm_id_le opNorm_comp_le opNorm_le_bound
  reApplyInnerSelf_apply)
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2303_11789

/-! ### 1. Kernel continuity, separability of `H`, and filtration bridge -/

section Bridge

private lemma isRandomElement_comp_continuous {Ω U₁ U₂ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {τ₁ : TopologicalSpace U₁} {τ₂ : TopologicalSpace U₂} {φ : U₁ → U₂}
    (hφ : Continuous[τ₁, τ₂] φ) {f : Ω → U₁} (hf : IsRandomElement P τ₁ f) :
    IsRandomElement P τ₂ (fun ω ↦ φ (f ω)) := by
  let : TopologicalSpace U₁ := τ₁
  let : TopologicalSpace U₂ := τ₂
  rcases isRandomElement_iff.mp hf with ⟨hfm, hsep⟩
  rcases isAlmostSeparablyValued_iff.mp hsep with ⟨U₀, hUs, _, Ω₀, hΩm, hPΩ, hm⟩
  exact isRandomElement_iff.mpr ⟨hφ.borel_measurable.comp hfm, isAlmostSeparablyValued_iff.mpr
    ⟨closure (φ '' U₀), (hUs.image hφ).closure, isClosed_closure, Ω₀, hΩm, hPΩ,
      fun _ hω ↦ subset_closure (mem_image_of_mem φ (hm hω))⟩⟩

private lemma genSigma_comp_continuous_le {Ω U₁ U₂ : Type*} {τ₁ : TopologicalSpace U₁}
    {τ₂ : TopologicalSpace U₂} {φ : U₁ → U₂} (hφ : Continuous[τ₁, τ₂] φ) (f : Ω → U₁) :
    genSigma τ₂ (φ ∘ f) ≤ genSigma τ₁ f := by
  rw [genSigma_def, genSigma_def, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (@Continuous.borel_measurable _ _ τ₁ τ₂ _ hφ).comap_le

private lemma continuous_kernel_of_continuous_one {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace X] [RKHS ℝ H X ℝ]
    (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2) := by
  have heq : (fun p : X × X ↦ RKHS.kernel H p.1 p.2) =
      fun p : X × X ↦ (RKHS.kernel H p.1 p.2 1) • ContinuousLinearMap.id ℝ ℝ := by
    refine funext fun p ↦ ContinuousLinearMap.ext fun c ↦ ?_
    have h1 : RKHS.kernel H p.1 p.2 c = RKHS.kernel H p.1 p.2 (c • (1 : ℝ)) := by simp
    have h2 : RKHS.kernel H p.1 p.2 (c • (1 : ℝ)) = c • RKHS.kernel H p.1 p.2 1 :=
      map_smul (RKHS.kernel H p.1 p.2) c 1
    simpa [smul_apply, id_apply, smul_eq_mul, mul_comm] using h1.trans h2
  rw [heq]
  exact hker.smul continuous_const

private lemma continuous_rkhsSec {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace X] [RKHS ℝ H X ℝ]
    (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    Continuous (rkhsSec H (X := X)) := by
  have hkf : Continuous (RKHS.kerFun H (X := X)) :=
    (RKHS.continuous_kernel_iff_continuous_kerFun H).mp
      (continuous_kernel_of_continuous_one hker)
  have hfun : rkhsSec H (X := X) = (fun T : ℝ →L[ℝ] H ↦ T 1) ∘ RKHS.kerFun H :=
    funext fun x ↦ rkhsSec_def H x
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ H 1).continuous.comp hkf

private lemma separableSpace_of_continuous_kernel {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace X] [SeparableSpace X]
    [RKHS ℝ H X ℝ] (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    SeparableSpace H := by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  have hsec := continuous_rkhsSec hker
  let M : Submodule ℝ H := (Submodule.span ℝ (rkhsSec H '' D)).topologicalClosure
  have hle : Submodule.span ℝ {RKHS.kerFun H x v | (x) (v)} ≤ M := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, v, rfl⟩
    have hx_cl : rkhsSec H x ∈ closure (rkhsSec H '' D) :=
      image_closure_subset_closure_image hsec (by simp [hDd.closure_eq])
    have hkx : rkhsSec H x ∈ M :=
      (closure_mono (Submodule.subset_span (R := ℝ)) hx_cl : _)
    have hkv : RKHS.kerFun H x v = v • rkhsSec H x := by
      rw [rkhsSec_def, ← map_smul, smul_eq_mul, mul_one]
    rw [hkv]
    exact M.smul_mem v hkx
  have hMtop : M = ⊤ := top_unique <|
    (RKHS.kerFun_dense H).symm.trans_le
      (Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_topologicalClosure _))
  have hsep_M : TopologicalSpace.IsSeparable (M : Set H) := by
    simpa only [M, Submodule.topologicalClosure_coe] using
      ((hDc.image (rkhsSec H)).isSeparable.span (R := ℝ)).closure
  rw [hMtop, Submodule.top_coe] at hsep_M
  obtain ⟨D', hD'c, hD'd⟩ := hsep_M
  exact ⟨⟨D', hD'c, fun f ↦ hD'd (mem_univ f)⟩⟩

private lemma continuous_rkhsEvalOp {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace X] [RKHS ℝ H X ℝ]
    (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    Continuous (rkhsEvalOp H (X := X)) := by
  have heq : (rkhsEvalOp H (X := X)) = fun x ↦ RKHS.eval H x :=
    funext fun x ↦ ContinuousLinearMap.ext fun f ↦ by simp [RKHS.eval_apply]
  rw [heq]
  exact (RKHS.continuous_kernel_iff_continuous_eval H).mp (continuous_kernel_of_continuous_one hker)

private lemma continuous_rkhsRankOne_diag {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace X] [RKHS ℝ H X ℝ]
    (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    Continuous (fun x : X ↦ rkhsRankOne (rkhsSec H x) (rkhsSec H x)) := by
  have hsec := continuous_rkhsSec hker
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let R : ℝ := 2 * ‖rkhsSec H x₀‖ + 2
  have hR : 0 < R := by positivity
  have h1 := (Metric.tendsto_nhds.mp (hsec.tendsto x₀)) (min 1 (ε / R))
    (lt_min one_pos (div_pos hε hR))
  filter_upwards [h1] with x hx
  rw [dist_eq_norm] at hx ⊢
  have hbd1 : ‖rkhsSec H x‖ ≤ ‖rkhsSec H x₀‖ + 1 := by
    have hx1 : ‖rkhsSec H x - rkhsSec H x₀‖ < 1 := hx.trans_le (min_le_left _ _)
    have htr : ‖rkhsSec H x‖ - ‖rkhsSec H x₀‖ ≤ ‖rkhsSec H x - rkhsSec H x₀‖ :=
      norm_sub_norm_le _ _
    linarith
  have hop : ‖rkhsRankOne (rkhsSec H x) (rkhsSec H x) -
      rkhsRankOne (rkhsSec H x₀) (rkhsSec H x₀)‖ ≤
      (‖rkhsSec H x‖ + ‖rkhsSec H x₀‖) * ‖rkhsSec H x - rkhsSec H x₀‖ := by
    refine opNorm_le_bound _ (by positivity) fun f ↦ ?_
    rw [sub_apply, rkhsRankOne_apply, rkhsRankOne_apply]
    have hsp : ⟪f, rkhsSec H x⟫_ℝ • rkhsSec H x - ⟪f, rkhsSec H x₀⟫_ℝ • rkhsSec H x₀ =
        ⟪f, rkhsSec H x⟫_ℝ • (rkhsSec H x - rkhsSec H x₀) +
          ⟪f, rkhsSec H x - rkhsSec H x₀⟫_ℝ • rkhsSec H x₀ := by
      simp only [inner_sub_right, smul_sub, sub_smul]; abel
    rw [hsp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hc1 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm f (rkhsSec H x))
      (norm_nonneg (rkhsSec H x - rkhsSec H x₀))
    have hc2 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm f (rkhsSec H x - rkhsSec H x₀))
      (norm_nonneg (rkhsSec H x₀))
    linarith [show ‖f‖ * ‖rkhsSec H x‖ * ‖rkhsSec H x - rkhsSec H x₀‖ +
        ‖f‖ * ‖rkhsSec H x - rkhsSec H x₀‖ * ‖rkhsSec H x₀‖ =
        (‖rkhsSec H x‖ + ‖rkhsSec H x₀‖) * ‖rkhsSec H x - rkhsSec H x₀‖ * ‖f‖ by ring]
  have hxε : ‖rkhsSec H x - rkhsSec H x₀‖ < ε / R := hx.trans_le (min_le_right _ _)
  have hsum_le : ‖rkhsSec H x‖ + ‖rkhsSec H x₀‖ < R := by linarith
  exact hop.trans_lt (by
    calc
      (‖rkhsSec H x‖ + ‖rkhsSec H x₀‖) * ‖rkhsSec H x - rkhsSec H x₀‖
        ≤ R * ‖rkhsSec H x - rkhsSec H x₀‖ :=
          mul_le_mul_of_nonneg_right hsum_le.le (norm_nonneg _)
      _ < R * (ε / R) := mul_lt_mul_of_pos_left hxε hR
      _ = ε := mul_div_cancel₀ ε hR.ne')

private lemma norm_rkhsSec_sq {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x : X) :
    ‖rkhsSec H x‖ ^ 2 = RKHS.kernel H x x 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_rkhsSec, rkhsSec_apply]

private lemma norm_rkhsRankOne_self_le {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (x : X) :
    ‖rkhsRankOne (rkhsSec H x) (rkhsSec H x)‖ ≤ RKHS.kernel H x x 1 := by
  have hnn : 0 ≤ RKHS.kernel H x x 1 := by
    rw [← norm_rkhsSec_sq x]; exact sq_nonneg _
  refine opNorm_le_bound _ hnn fun f ↦ ?_
  rw [rkhsRankOne_apply, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm f (rkhsSec H x))
    (norm_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← sq, norm_rkhsSec_sq x, mul_comm]

private lemma borel_piLp_eq_iSup_comap (V : Type*) [Finite V] :
    (@borel (PiLp 2 (fun _ : V ↦ ℝ)) inferInstance) =
      ⨆ i : V, MeasurableSpace.comap (fun z : PiLp 2 (fun _ : V ↦ ℝ) ↦ z.ofLp i)
        (@borel ℝ inferInstance) := by
  let e : PiLp 2 (fun _ : V ↦ ℝ) ≃ₜ (V → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V ↦ ℝ)).toHomeomorph
  have h1 : @borel (PiLp 2 (fun _ : V ↦ ℝ)) inferInstance =
      MeasurableSpace.comap e (@borel (V → ℝ) inferInstance) := by
    refine le_antisymm ?_ ?_
    · intro s hs
      refine ⟨e.symm ⁻¹' s, e.symm.continuous.borel_measurable hs, ?_⟩
      ext x; simp
    · rw [MeasurableSpace.comap_le_iff_le_map]
      intro s hs
      exact e.continuous.borel_measurable hs
  have hpi : @borel (V → ℝ) inferInstance =
      ⨆ i : V, MeasurableSpace.comap (fun u : V → ℝ ↦ u i) (@borel ℝ inferInstance) := by
    rw [← BorelSpace.measurable_eq (α := V → ℝ)]
    change MeasurableSpace.pi = _
    rfl
  rw [h1, hpi, MeasurableSpace.comap_iSup]
  refine iSup_congr fun i ↦ ?_
  rw [MeasurableSpace.comap_comp]
  rfl

private noncomputable def piToStackedCLM {V H : Type*} [Fintype V] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    (V → (H →L[ℝ] ℝ)) →L[ℝ] (H →L[ℝ] PiLp 2 (fun _ : V ↦ ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ stackedOp F
      map_add' := fun F G ↦ by ext h i; simp
      map_smul' := fun c F ↦ by ext h i; simp }
    (Real.sqrt (Fintype.card V))
    fun F ↦ by
      refine opNorm_le_bound _ (by positivity) fun h ↦ ?_
      have hsq : ‖stackedOp F h‖ ^ 2 ≤ (Fintype.card V : ℝ) * ‖F‖ ^ 2 * ‖h‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hterm (i : V) : ‖(stackedOp F h).ofLp i‖ ^ 2 ≤ ‖F‖ ^ 2 * ‖h‖ ^ 2 := by
          rw [stackedOp_ofLp_apply]
          have h1 : ‖F i h‖ ≤ ‖F‖ * ‖h‖ :=
            ((F i).le_opNorm h).trans
              (mul_le_mul_of_nonneg_right (norm_le_pi_norm F i) (norm_nonneg h))
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
        calc
          ∑ i : V, ‖(stackedOp F h).ofLp i‖ ^ 2
            ≤ ∑ _i : V, ‖F‖ ^ 2 * ‖h‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
          _ = (Fintype.card V : ℝ) * ‖F‖ ^ 2 * ‖h‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      have hs := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _),
        show (Fintype.card V : ℝ) * ‖F‖ ^ 2 * ‖h‖ ^ 2 =
          (Real.sqrt (Fintype.card V) * ‖F‖ * ‖h‖) ^ 2 by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)],
        Real.sqrt_sq (by positivity)] at hs
      exact hs

private lemma separableSpace_dual_of_continuous_kernel {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace X] [SeparableSpace X]
    [RKHS ℝ H X ℝ] (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)) :
    SeparableSpace (H →L[ℝ] ℝ) := by
  have : SeparableSpace H := separableSpace_of_continuous_kernel hker
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense H
  refine ⟨⟨(InnerProductSpace.toDual ℝ H) '' D, hDc.image _, fun f ↦ ?_⟩⟩
  have hmem : (InnerProductSpace.toDual ℝ H).symm f ∈ closure D := by
    rw [hDd.closure_eq]; exact mem_univ _
  have himg := image_closure_subset_closure_image (InnerProductSpace.toDual ℝ H).continuous
    (Set.mem_image_of_mem (InnerProductSpace.toDual ℝ H) hmem)
  simpa using himg

/-- Lemma 4.1 (, `ZLCL-arXiv-2026-3-30.tex` L1222–1224, proof App. C
L3110–3150): under a continuous bounded reproducing kernel (`Assumption5`) and `Assumption3`, each
point-evaluation forward operator `H_i(k) = rkhsEvalOp H (x_i(k))` satisfies the uniform operator
norm bound `‖H_i(k)‖ ≤ √(sup_x K(x, x))`, is a norm-topology random element in `(H →L[ℝ] ℝ, τ_N)`,
and hence is an SOT random element in `(H →L[ℝ] ℝ, τ_S)`. -/
theorem lemma_rabdomelerkhs {Ω V H X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace X]
    [RKHS ℝ H X ℝ] {P : Measure Ω} {x : ℕ → V → Ω → X} {v : ℕ → V → Ω → ℝ}
    (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (hA5 : Assumption5 H) (hA3 : Assumption3 P x v) (k : ℕ) (i : V) :
    (∀ ω, ‖rkhsEvalOp H (x k i ω)‖ ≤
        Real.sqrt (sSup (Set.range fun z : X ↦ RKHS.kernel H z z 1))) ∧
      IsNormRandomElement P (fun ω ↦ rkhsEvalOp H (x k i ω)) ∧
      IsSOTRandomElement P (fun ω ↦ rkhsEvalOp H (x k i ω)) := by
  have hnorm : IsNormRandomElement P (fun ω ↦ rkhsEvalOp H (x k i ω)) :=
    isNormRandomElement_iff.mpr
      (isRandomElement_comp_continuous (continuous_rkhsEvalOp hker)
        ((assumption3_iff.mp hA3).1 k i))
  refine ⟨fun ω ↦ ?_, hnorm, hnorm.isSOTRandomElement⟩
  refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
  rw [rkhsEvalOp_apply, ← inner_rkhsSec f (x k i ω)]
  refine (abs_real_inner_le_norm f (rkhsSec H (x k i ω))).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)
  rw [← Real.sqrt_sq (norm_nonneg (rkhsSec H (x k i ω))), norm_rkhsSec_sq]
  exact Real.sqrt_le_sqrt (le_csSup (assumption5_iff.mp hA5) ⟨x k i ω, rfl⟩)

/-- Under continuity of the scalar reproducing kernel, every RKHS element evaluated along a
random input `x s i` is Borel measurable (`ZLCL-arXiv-2026-3-30.tex` L1222–1234). -/
theorem rkhs_eval_measurable_of_continuous_kernel {Ω V H X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace X]
    [RKHS ℝ H X ℝ] {P : Measure Ω} {x : ℕ → V → Ω → X} {v : ℕ → V → Ω → ℝ}
    (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (hA3 : Assumption3 P x v) :
    ∀ s i (f : H), @Measurable Ω ℝ mΩ (@borel ℝ inferInstance) (fun ω ↦ f (x s i ω)) := by
  intro s i f
  have hf_cont : Continuous (f : X → ℝ) :=
    RKHS.continuous_of_continuous_kernel (continuous_kernel_of_continuous_one hker) f
  have hxm : @Measurable Ω X mΩ (@borel X inferInstance) (x s i) :=
    (isRandomElement_iff.mp ((assumption3_iff.mp hA3).1 s i)).1
  exact (@Continuous.borel_measurable X ℝ inferInstance inferInstance f hf_cont).comp hxm

/-- Borel measurability of the scalar noise variables extracted from `Assumption3`. -/
theorem rkhs_noise_measurable_of_assumption3 {Ω V X : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace X] {P : Measure Ω} {x : ℕ → V → Ω → X} {v : ℕ → V → Ω → ℝ}
    (hA3 : Assumption3 P x v) :
    ∀ s i, @Measurable Ω ℝ mΩ (@borel ℝ inferInstance) (v s i) :=
  fun s i ↦ (isRandomElement_iff.mp (isNormRandomElement_iff.mp
    ((assumption3_iff.mp hA3).2.1 s i))).1

/-- Exact equality between the RKHS natural filtration (`rkhsFiltration`) and the operator-form
algorithm filtration (`algFiltration`) under `H_i(k) = rkhsEvalOp H (x_i(k))`
(`ZLCL-arXiv-2026-3-30.tex` L1229–1234, ). -/
theorem rkhsFiltration_eq_algFiltration {Ω V H X : Type*} [Fintype V]
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace X] [SeparableSpace X] [RKHS ℝ H X ℝ]
    {x : ℕ → V → Ω → X} {v : ℕ → V → Ω → ℝ}
    (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (hx : ∀ s i (f : H), @Measurable Ω ℝ mΩ (@borel ℝ inferInstance) (fun ω ↦ f (x s i ω)))
    (hv : ∀ s i, @Measurable Ω ℝ mΩ (@borel ℝ inferInstance) (v s i))
    (hH : ∀ k, @Measurable Ω (NodeSpace V H →L[ℝ] PiLp 2 (fun _ : V ↦ ℝ)) mΩ
      (strongOpBorel (NodeSpace V H) (PiLp 2 (fun _ : V ↦ ℝ)))
      (fun ω ↦ diagOp fun i ↦ rkhsEvalOp H (x k i ω)))
    (hvVec : ∀ k, @Measurable Ω (PiLp 2 (fun _ : V ↦ ℝ)) mΩ
      (@borel (PiLp 2 (fun _ : V ↦ ℝ)) inferInstance) (fun ω ↦ WithLp.toLp 2 (v k · ω))) :
    rkhsFiltration x v hx hv =
      algFiltration (fun k i ω ↦ rkhsEvalOp H (x k i ω))
        (fun k ω ↦ WithLp.toLp 2 (v k · ω)) hH hvVec := by
  have : SeparableSpace H := separableSpace_of_continuous_kernel hker
  suffices hseq : ∀ k, rkhsFiltration x v hx hv k =
      algFiltration (fun s i ω ↦ rkhsEvalOp H (x s i ω))
        (fun s ω ↦ WithLp.toLp 2 (v s · ω)) hH hvVec k by
    ext k s; rw [hseq k]
  intro k
  rw [rkhsFiltration_apply, algFiltration_apply]
  refine iSup_congr fun s ↦ iSup_congr fun _ ↦ le_antisymm ?_ ?_
  · refine iSup_le fun i ↦ sup_le (iSup_le fun f ↦ le_sup_of_le_left ?_) (le_sup_of_le_right ?_)
    · let evalFi : (NodeSpace V H →L[ℝ] PiLp 2 (fun _ : V ↦ ℝ)) → ℝ :=
        fun T ↦ (T (onesTensor V f)).ofLp i
      have heval_cont : Continuous[strongOpTopology (NodeSpace V H) (PiLp 2 (fun _ : V ↦ ℝ)),
          inferInstance] evalFi := by
        let : TopologicalSpace (NodeSpace V H →L[ℝ] PiLp 2 (fun _ : V ↦ ℝ)) :=
          strongOpTopology (NodeSpace V H) (PiLp 2 (fun _ : V ↦ ℝ))
        exact ((continuous_apply i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V ↦ ℝ)).continuous).comp
            (continuous_eval_strongOp (onesTensor V f))
      have heq : (fun ω ↦ f (x s i ω)) =
          evalFi ∘ (fun ω ↦ diagOp fun j ↦ rkhsEvalOp H (x s j ω)) := by
        ext ω; simp [evalFi]
      rw [heq]
      exact genSigma_comp_continuous_le heval_cont _
    · have heq : v s i =
          (fun z : PiLp 2 (fun _ : V ↦ ℝ) ↦ z.ofLp i) ∘ (fun ω ↦ WithLp.toLp 2 (v s · ω)) := by
        ext ω; rfl
      rw [heq]
      exact genSigma_comp_continuous_le
        ((continuous_apply i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V ↦ ℝ)).continuous) _
  · refine sup_le ?_ ?_
    · rw [genSigma_diagOp_eq_genSigma_stackedOp, genSigma_def, ← strongOpBorel_def,
        strongOpBorel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
      refine iSup_le fun f ↦ ?_
      rw [MeasurableSpace.comap_comp, borel_piLp_eq_iSup_comap, MeasurableSpace.comap_iSup]
      refine iSup_le fun i ↦ ?_
      rw [MeasurableSpace.comap_comp]
      have hcmp : ((fun z : PiLp 2 (fun _ : V ↦ ℝ) ↦ z.ofLp i) ∘
          (fun T : H →L[ℝ] PiLp 2 (fun _ : V ↦ ℝ) ↦ T f) ∘
          (fun ω ↦ stackedOp fun j ↦ rkhsEvalOp H (x s j ω))) = fun ω ↦ f (x s i ω) := by
        ext ω; simp
      rw [hcmp, ← genSigma_def (inferInstance : TopologicalSpace ℝ)]
      exact le_iSup_of_le i ((le_iSup (fun f' : H ↦ genSigma (inferInstance : TopologicalSpace ℝ)
        (fun ω ↦ f' (x s i ω))) f).trans le_sup_left)
    · rw [genSigma_def, borel_piLp_eq_iSup_comap, MeasurableSpace.comap_iSup]
      refine iSup_le fun i ↦ ?_
      rw [MeasurableSpace.comap_comp]
      have hcmp : ((fun z : PiLp 2 (fun _ : V ↦ ℝ) ↦ z.ofLp i) ∘
          (fun ω ↦ WithLp.toLp 2 (v s · ω))) = v s i := by
        ext ω; rfl
      rw [hcmp, ← genSigma_def (inferInstance : TopologicalSpace ℝ)]
      exact le_iSup_of_le i le_sup_right

/-- Derivation of `Assumption1` for `rkhsEvalOp` and stacked noise vectors from `Assumption3`
(`ZLCL-arXiv-2026-3-30.tex` L1674). -/
theorem assumption1_rkhs_of_assumption3 {Ω V H X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace X]
    [SeparableSpace X] [RKHS ℝ H X ℝ] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : ℕ → V → Ω → X} {v : ℕ → V → Ω → ℝ}
    (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (hA3 : Assumption3 P x v) :
    Assumption1 P (fun k i ω ↦ rkhsEvalOp H (x k i ω)) (fun k ω ↦ WithLp.toLp 2 (v k · ω)) := by
  have : SeparableSpace H := separableSpace_of_continuous_kernel hker
  have : SeparableSpace (H →L[ℝ] ℝ) := separableSpace_dual_of_continuous_kernel (X := X) hker
  have : SecondCountableTopology (H →L[ℝ] ℝ) :=
    UniformSpace.secondCountable_of_separable (H →L[ℝ] ℝ)
  have hev_cont : Continuous (rkhsEvalOp H (X := X)) := continuous_rkhsEvalOp hker
  have hpi_ev (k : ℕ) :
      @Measurable Ω (V → H →L[ℝ] ℝ) mΩ (@borel (V → H →L[ℝ] ℝ) inferInstance)
        (fun ω i ↦ rkhsEvalOp H (x k i ω)) := by
    let : MeasurableSpace (H →L[ℝ] ℝ) := borel (H →L[ℝ] ℝ)
    have : BorelSpace (H →L[ℝ] ℝ) := ⟨rfl⟩
    rw [← BorelSpace.measurable_eq (α := V → H →L[ℝ] ℝ)]
    refine measurable_pi_iff.mpr fun i ↦ ?_
    rw [BorelSpace.measurable_eq (α := H →L[ℝ] ℝ)]
    exact (hev_cont.borel_measurable).comp
      (isRandomElement_iff.mp ((assumption3_iff.mp hA3).1 k i)).1
  have hpi_ev_re (k : ℕ) :
      IsRandomElement P (inferInstance : TopologicalSpace (V → H →L[ℝ] ℝ))
        (fun ω i ↦ rkhsEvalOp H (x k i ω)) :=
    isRandomElement_iff.mpr ⟨hpi_ev k, isAlmostSeparablyValued_iff.mpr ⟨univ,
      ⟨(exists_countable_dense (V → H →L[ℝ] ℝ)).choose,
        (exists_countable_dense (V → H →L[ℝ] ℝ)).choose_spec.1,
        fun _ _ ↦ (exists_countable_dense (V → H →L[ℝ] ℝ)).choose_spec.2 _⟩,
      isClosed_univ, univ, MeasurableSet.univ, measure_univ, mapsTo_univ _ _⟩⟩
  have hH_norm (k : ℕ) :
      IsNormRandomElement P (fun ω ↦ stackedOp fun i ↦ rkhsEvalOp H (x k i ω)) := by
    rw [isNormRandomElement_iff]
    exact isRandomElement_comp_continuous (piToStackedCLM (V := V) (H := H)).continuous
      (hpi_ev_re k)
  have hv_m (k : ℕ) :
      @Measurable Ω (PiLp 2 (fun _ : V ↦ ℝ)) mΩ (@borel (PiLp 2 (fun _ : V ↦ ℝ)) inferInstance)
        (fun ω ↦ WithLp.toLp 2 (v k · ω)) := by
    rw [borel_piLp_eq_iSup_comap, measurable_iff_comap_le, MeasurableSpace.comap_iSup]
    refine iSup_le fun i ↦ ?_
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap (v k i) (@borel ℝ inferInstance) ≤ mΩ
    rw [← measurable_iff_comap_le]
    exact (isRandomElement_iff.mp (isNormRandomElement_iff.mp
      ((assumption3_iff.mp hA3).2.1 k i))).1
  have hv_norm (k : ℕ) : IsNormRandomElement P (fun ω ↦ WithLp.toLp 2 (v k · ω)) :=
    isNormRandomElement_of_measurable_separable (hv_m k)
  refine assumption1_iff.mpr ⟨fun k ↦ (hH_norm k).isSOTRandomElement, hv_norm, ?_⟩
  refine indep_of_indep_of_le (assumption3_iff.mp hA3).2.2 (iSup_le fun k ↦ ?_)
    (iSup_le fun k ↦ ?_)
  · rw [genSigma_def, ← strongOpBorel_def, strongOpBorel_eq_iSup_comap_eval,
      MeasurableSpace.comap_iSup]
    refine iSup_le fun f ↦ ?_
    rw [MeasurableSpace.comap_comp, borel_piLp_eq_iSup_comap, MeasurableSpace.comap_iSup]
    refine iSup_le fun i ↦ ?_
    rw [MeasurableSpace.comap_comp]
    have hcmp : ((fun z : PiLp 2 (fun _ : V ↦ ℝ) ↦ z.ofLp i) ∘
        (fun T : H →L[ℝ] PiLp 2 (fun _ : V ↦ ℝ) ↦ T f) ∘
        (fun ω ↦ stackedOp fun j ↦ rkhsEvalOp H (x k j ω))) = fun ω ↦ f (x k i ω) := by
      ext ω; simp
    rw [hcmp, ← genSigma_def (inferInstance : TopologicalSpace ℝ)]
    have hf_cont := RKHS.continuous_of_continuous_kernel
      (continuous_kernel_of_continuous_one hker) f
    exact (genSigma_comp_continuous_le hf_cont (x k i)).trans
      (le_iSup₂ (f := fun k' i' ↦ genSigma (inferInstance : TopologicalSpace X) (x k' i')) k i)
  · rw [genSigma_def, borel_piLp_eq_iSup_comap, MeasurableSpace.comap_iSup]
    refine iSup_le fun i ↦ ?_
    rw [MeasurableSpace.comap_comp]
    have hcmp : ((fun z : PiLp 2 (fun _ : V ↦ ℝ) ↦ z.ofLp i) ∘
        (fun ω ↦ WithLp.toLp 2 (v k · ω))) = v k i := by
      ext ω; rfl
    rw [hcmp, ← genSigma_def (inferInstance : TopologicalSpace ℝ)]
    exact le_iSup₂ (f := fun k' i' ↦ genSigma (inferInstance : TopologicalSpace ℝ) (v k' i')) k i

/-- Derivation of `Assumption2` for stacked noise vectors `v(k)` from `Assumption4`
(`ZLCL-arXiv-2026-3-30.tex` L1674–1676). -/
theorem assumption2_rkhs_of_assumption4 {Ω V H X : Type*} [Fintype V] [Nonempty V]
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace X] [SeparableSpace X] [RKHS ℝ H X ℝ] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : ℕ → V → Ω → X} {v : ℕ → V → Ω → ℝ}
    (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    {hx : ∀ s i (f : H), @Measurable Ω ℝ mΩ (@borel ℝ inferInstance) (fun ω ↦ f (x s i ω))}
    {hv : ∀ s i, @Measurable Ω ℝ mΩ (@borel ℝ inferInstance) (v s i)}
    (hA4 : Assumption4 P (rkhsFiltration x v hx hv) v)
    (hH : ∀ k, @Measurable Ω (NodeSpace V H →L[ℝ] PiLp 2 (fun _ : V ↦ ℝ)) mΩ
      (strongOpBorel (NodeSpace V H) (PiLp 2 (fun _ : V ↦ ℝ)))
      (fun ω ↦ diagOp fun i ↦ rkhsEvalOp H (x k i ω)))
    (hvVec : ∀ k, @Measurable Ω (PiLp 2 (fun _ : V ↦ ℝ)) mΩ
      (@borel (PiLp 2 (fun _ : V ↦ ℝ)) inferInstance) (fun ω ↦ WithLp.toLp 2 (v k · ω))) :
    Assumption2 P (algFiltration (fun k i ω ↦ rkhsEvalOp H (x k i ω))
        (fun k ω ↦ WithLp.toLp 2 (v k · ω)) hH hvVec)
      (fun k ω ↦ WithLp.toLp 2 (v k · ω)) := by
  classical
  let ℱr := rkhsFiltration x v hx hv
  let ℱa := algFiltration (fun k i ω ↦ rkhsEvalOp H (x k i ω))
    (fun k ω ↦ WithLp.toLp 2 (v k · ω)) hH hvVec
  have hFeq : ℱr = ℱa := rkhsFiltration_eq_algFiltration hker hx hv hH hvVec
  change Assumption2 P ℱa (fun k ω ↦ WithLp.toLp 2 (v k · ω))
  rw [← hFeq]
  obtain ⟨hmd, hv_lp, β, hβ, hv_bd⟩ := assumption4_iff.mp hA4
  let vVec : ℕ → Ω → PiLp 2 (fun _ : V ↦ ℝ) := fun k ω ↦ WithLp.toLp 2 (v k · ω)
  let e : V → PiLp 2 (fun _ : V ↦ ℝ) := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
  let L : V → ℝ →L[ℝ] PiLp 2 (fun _ : V ↦ ℝ) := fun i ↦
    (ContinuousLinearMap.id ℝ ℝ).smulRight (e i)
  have hvVec_sum (k : ℕ) (ω : Ω) : vVec k ω = ∑ i : V, L i (v k i ω) := by
    ext j
    simp only [vVec, L, e, WithLp.ofLp_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_smul,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ j)).elim]
  have hv_mem (k : ℕ) : MemLp (vVec k) 2 P := by
    rw [show vVec k = fun ω ↦ ∑ i : V, L i (v k i ω) from funext (hvVec_sum k)]
    exact memLp_finsetSum Finset.univ fun i _ ↦ (L i).comp_memLp' (hv_lp k i)
  have hv_inL0 (k : ℕ) : InL0Sub P (ℱr k) (vVec k) := by
    refine inL0Sub_iff.mpr ⟨ℱr.le k, ?_⟩
    rw [show vVec k = fun ω ↦ ∑ i : V, L i (v k i ω) from funext (hvVec_sum k)]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    have hi_sub := (isAdaptiveSeq_iff.mp (isMartingaleDiffSeq_iff.mp (hmd i)).1).2 k
    exact (L i).continuous.comp_aestronglyMeasurable (inL0Sub_iff.mp hi_sub).2
  have hv_ce0 (k : ℕ) : P[vVec k | prevSigma ℱr k] =ᵐ[P] 0 := by
    rw [show vVec k = ∑ i : V, fun ω ↦ L i (v k i ω) from
      funext fun ω ↦ by rw [hvVec_sum k ω, Finset.sum_apply]]
    have hsum_ce := condExp_finsetSum (μ := P) (s := Finset.univ) (m := prevSigma ℱr k)
      (fun i _ ↦ (L i).integrable_comp ((isMartingaleDiffSeq_iff.mp (hmd i)).2.1 k))
    have hterm (i : V) : P[fun ω ↦ L i (v k i ω) | prevSigma ℱr k] =ᵐ[P] 0 := by
      have hL_ce : P[fun ω ↦ L i (v k i ω) | prevSigma ℱr k] =ᵐ[P]
          fun ω ↦ L i (P[v k i | prevSigma ℱr k] ω) := by
        symm
        refine ae_eq_condExp_of_forall_setIntegral_eq (prevSigma_le_ambient ℱr k)
          ((L i).integrable_comp ((isMartingaleDiffSeq_iff.mp (hmd i)).2.1 k))
          (fun _ _ _ ↦ ((L i).integrable_comp integrable_condExp).integrableOn)
          (fun s hs _ ↦ ?_)
          ((L i).continuous.comp_stronglyMeasurable stronglyMeasurable_condExp).aestronglyMeasurable
        rw [(L i).integral_comp_comm integrable_condExp.integrableOn,
          setIntegral_condExp (prevSigma_le_ambient ℱr k)
            ((isMartingaleDiffSeq_iff.mp (hmd i)).2.1 k) hs,
          ← (L i).integral_comp_comm
            ((isMartingaleDiffSeq_iff.mp (hmd i)).2.1 k).integrableOn]
      filter_upwards [hL_ce, (isMartingaleDiffSeq_iff.mp (hmd i)).2.2 k] with ω h1 h2
      simp only [Pi.zero_apply] at h2 ⊢
      rw [h1, h2, map_zero]
    filter_upwards [hsum_ce, eventually_all.mpr hterm] with ω h1 h2
    simp only [Finset.sum_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, Finset.sum_eq_zero fun i _ ↦ h2 i]
  refine assumption2_iff.mpr ⟨isMartingaleDiffSeq_iff.mpr
      ⟨isAdaptiveSeq_iff.mpr ⟨isFilterSeq_iff.mpr ⟨ℱr.le, fun _ _ hmn ↦ ℱr.mono hmn⟩, hv_inL0⟩,
      fun k ↦ (hv_mem k).integrable one_le_two, hv_ce0⟩,
    hv_mem, (Fintype.card V : ℝ) * β, mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hβ,
    fun k ↦ ?_⟩
  have hsq_eq : (fun ω ↦ ‖vVec k ω‖ ^ 2) = ∑ i : V, fun ω ↦ ‖v k i ω‖ ^ 2 := by
    ext ω; simp [vVec, PiLp.norm_sq_eq_of_L2]
  have hi_sq (i : V) : Integrable (fun ω ↦ ‖v k i ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hv_lp k i).aestronglyMeasurable).mp (hv_lp k i)
  rw [hsq_eq]
  filter_upwards [condExp_finsetSum (μ := P) (s := Finset.univ) (m := prevSigma ℱr k)
    (fun i _ ↦ hi_sq i), eventually_all.mpr fun i ↦ hv_bd i k] with ω hsum hbd
  change P[∑ i : V, fun ω' ↦ ‖v k i ω'‖ ^ 2 | prevSigma ℱr k] ω ≤ (Fintype.card V : ℝ) * β
  rw [hsum]
  simp only [Finset.sum_apply]
  exact (Finset.sum_le_sum fun i _ ↦ hbd i).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

end Bridge

/-! ### 2. Section 4 convergence theorems (`L1308–1562`) -/

section Section4

private lemma rkhs_rankOne_memLp {Ω H X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace X]
    [RKHS ℝ H X ℝ] {P : Measure Ω} [IsProbabilityMeasure P]
    (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    {x : Ω → X} (hx : IsRandomElement P inferInstance x) {C : ℝ}
    (hC : ∀ z : X, RKHS.kernel H z z 1 ≤ C) :
    MemLp (fun ω ↦ rkhsRankOne (rkhsSec H (x ω)) (rkhsSec H (x ω))) 2 P := by
  have hre : IsNormRandomElement P (fun ω ↦ rkhsRankOne (rkhsSec H (x ω)) (rkhsSec H (x ω))) :=
    isNormRandomElement_iff.mpr
      (isRandomElement_comp_continuous (continuous_rkhsRankOne_diag (H := H) (X := X) hker) hx)
  refine MemLp.of_bound hre.aestronglyMeasurable C (Eventually.of_forall fun ω ↦ ?_)
  exact (norm_rkhsRankOne_self_le (H := H) (x ω)).trans (hC (x ω))

/-- Theorem 4.1 (, `ZLCL-arXiv-2026-3-30.tex` L1264–1270, App. A L1660–1811):
decentralized RKHS online learning on a connected graph is mean-square and almost surely strongly
consistent under a continuous bounded kernel, `Assumption3`–`5`, `Condition1`–`3`, and adaptive
block persistence of excitation. -/
theorem theorem_rkhsdingli {Ω V H X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace X] [SeparableSpace X] [RKHS ℝ H X ℝ]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A)
    (hconn : (supportGraph A hA).Connected) {a b : ℕ → ℝ} (hc1 : Condition1 a b)
    (hc2 : Condition2 a b) (hc3 : Condition3 a b)
    {x : ℕ → V → Ω → X} {v : ℕ → V → Ω → ℝ} (f₀ : H) (fInit : NodeSpace V H)
    (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (hA3 : Assumption3 P x v) :
    let ℱ : Filtration ℕ mΩ :=
      rkhsFiltration x v (rkhs_eval_measurable_of_continuous_kernel hker hA3)
        (rkhs_noise_measurable_of_assumption3 hA3)
    Assumption4 P ℱ v → Assumption5 H →
    ∀ {N : V → H →L[ℝ] H}, (∀ j, (N j).IsPositive) → IsStrictlyPositive (∑ j : V, N j) →
    ∀ {h : ℕ}, 0 < h →
    (∀ g : ℕ → Ω → H, IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) g → IsLpBounded P 2 g →
      ∀ j : V, Summable fun k : ℕ ↦ ∫ ω, ‖(N j - ∑ i ∈ Finset.Ico (k * h) ((k + 1) * h),
        P[fun ω' ↦ rkhsRankOne (rkhsSec H (x i j ω')) (rkhsSec H (x i j ω')) |
          prevSigma ℱ (k * h)] ω) (g k ω)‖ ^ 2 ∂P) →
    IsMeanSquareConsistent P (rkhsIter A a b x (rkhsMeasurementSeq x f₀ v) fInit) f₀ ∧
      IsAlmostSurelyConsistent P (rkhsIter A a b x (rkhsMeasurementSeq x f₀ v) fInit) f₀ := by
  intro ℱ hA4 hA5 N hN_pos hN_sum h hh h_exc
  have : Nonempty V := hconn.nonempty
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let H_op : ℕ → ∀ i : V, Ω → H →L[ℝ] ℝ := fun k i ω ↦ rkhsEvalOp H (x k i ω)
  let vVec : ℕ → Ω → PiLp 2 (fun _ : V ↦ ℝ) := fun k ω ↦ WithLp.toLp 2 (v k · ω)
  have hA1 : Assumption1 P H_op vVec := assumption1_rkhs_of_assumption3 hker hA3
  have hH_meas : ∀ k, @Measurable Ω (NodeSpace V H →L[ℝ] PiLp 2 (fun _ : V ↦ ℝ)) mΩ
      (strongOpBorel (NodeSpace V H) (PiLp 2 (fun _ : V ↦ ℝ)))
      (fun ω ↦ diagOp fun i ↦ H_op k i ω) :=
    fun k ↦ strongOpBorel_def (NodeSpace V H) (PiLp 2 (fun _ : V ↦ ℝ)) ▸ (isRandomElement_iff.mp
      (isSOTRandomElement_iff.mp ((isSOTRandomElement_diagOp_iff_stackedOp
        (fun i ↦ H_op k i)).mpr ((assumption1_iff.mp hA1).1 k)))).1
  have hv_meas : ∀ k, @Measurable Ω (PiLp 2 (fun _ : V ↦ ℝ)) mΩ
      (@borel (PiLp 2 (fun _ : V ↦ ℝ)) inferInstance) (vVec k) :=
    fun k ↦ (isRandomElement_iff.mp (isNormRandomElement_iff.mp
      ((assumption1_iff.mp hA1).2.1 k))).1
  let ℱa := algFiltration H_op vVec hH_meas hv_meas
  have hFeq : ℱ = ℱa := rkhsFiltration_eq_algFiltration hker _ _ hH_meas hv_meas
  have hA2 : Assumption2 P ℱa vVec := assumption2_rkhs_of_assumption4 hker hA4 hH_meas hv_meas
  let CK : ℝ := sSup (Set.range fun z : X ↦ RKHS.kernel H z z 1)
  have hCK_le (z : X) : RKHS.kernel H z z 1 ≤ CK :=
    le_csSup (assumption5_iff.mp hA5) ⟨z, rfl⟩
  have hCK_nn : 0 ≤ CK := by
    let z₀ : X := x 0 (Classical.arbitrary V) (Classical.arbitrary Ω)
    exact (norm_rkhsSec_sq (H := H) z₀ ▸ sq_nonneg _).trans (hCK_le z₀)
  let ρ₀ : ℝ := CK + 1
  have hρ₀ : 0 < ρ₀ := by linarith
  have hHk_norm_sq (k : ℕ) (ω : Ω) :
      ‖(diagOp fun j ↦ H_op k j ω).adjoint ∘L diagOp fun j ↦ H_op k j ω‖ ≤ CK := by
    have h1 : ‖diagOp fun j ↦ H_op k j ω‖ ^ 2 ≤ CK := by
      have hop : ‖diagOp fun j ↦ H_op k j ω‖ ≤ Real.sqrt CK := by
        refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
        have hsq : ‖(diagOp fun j ↦ H_op k j ω) u‖ ^ 2 ≤ CK * ‖u‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [diagOp_ofLp_apply]
          dsimp only [H_op]
          rw [rkhsEvalOp_apply, Real.norm_eq_abs, sq_abs, ← inner_rkhsSec (u.ofLp j) (x k j ω)]
          have hcs := pow_le_pow_left₀ (abs_nonneg _)
            (abs_real_inner_le_norm (u.ofLp j) (rkhsSec H (x k j ω))) 2
          rw [sq_abs, mul_pow, norm_rkhsSec_sq (x k j ω)] at hcs
          exact hcs.trans ((mul_le_mul_of_nonneg_left (hCK_le _) (sq_nonneg _)).trans_eq
            (mul_comm _ _))
        have hs := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hCK_nn,
          Real.sqrt_sq (norm_nonneg _)] at hs
      exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hCK_nn)
    rwa [sq, ← ContinuousLinearMap.norm_adjoint_comp_self] at h1
  have hHk_le_rho (k : ℕ) (ω : Ω) :
      ‖(diagOp fun j ↦ H_op k j ω).adjoint ∘L diagOp fun j ↦ H_op k j ω‖ ≤ ρ₀ :=
    (hHk_norm_sq k ω).trans (le_add_of_nonneg_right zero_le_one)
  have hH_sot (k : ℕ) : IsSOTRandomElement P (fun ω ↦ diagOp fun j ↦ H_op k j ω) :=
    (isSOTRandomElement_diagOp_iff_stackedOp (fun j ↦ H_op k j)).mpr ((assumption1_iff.mp hA1).1 k)
  have hU_m (k : ℕ) : Measurable
      (fun ω ↦ ‖(diagOp fun j ↦ H_op k j ω).adjoint ∘L diagOp fun j ↦ H_op k j ω‖) := by
    have heq : (fun ω ↦ ‖(diagOp fun j ↦ H_op k j ω).adjoint ∘L diagOp fun j ↦ H_op k j ω‖) =
        fun ω ↦ ‖diagOp fun j ↦ H_op k j ω‖ ^ 2 := funext fun ω ↦ by
      rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]
    rw [heq]
    exact ((BorelSpace.measurable_eq (α := ℝ) ▸
      measurable_strongOp_opNorm (Y := NodeSpace V H) (Z := PiLp 2 (fun _ : V ↦ ℝ))).comp
        (hH_meas k)).pow_const 2
  have hH_int (k : ℕ) : Integrable
      (fun ω ↦ ‖(diagOp fun j ↦ H_op k j ω).adjoint ∘L diagOp fun j ↦ H_op k j ω‖ ^
        (2 ^ max h 2)) P :=
    (integrable_const (ρ₀ ^ (2 ^ max h 2))).mono' ((hU_m k).pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hHk_le_rho k ω) _)
  have hH_mom (k : ℕ) : (fun ω ↦ (P[fun ω' ↦ ‖(diagOp fun j ↦ H_op k j ω').adjoint ∘L
      diagOp fun j ↦ H_op k j ω'‖ ^ (2 ^ max h 2) | prevSigma ℱa k] ω) ^
        ((1 : ℝ) / (2 ^ max h 2 : ℕ))) ≤ᵐ[P] fun _ ↦ ρ₀ := by
    have hpt : (fun ω ↦ ‖(diagOp fun j ↦ H_op k j ω).adjoint ∘L diagOp fun j ↦ H_op k j ω‖ ^
        (2 ^ max h 2)) ≤ᵐ[P] fun _ ↦ ρ₀ ^ (2 ^ max h 2) :=
      Eventually.of_forall fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hHk_le_rho k ω) _
    have h0 : (0 : Ω → ℝ) ≤ᵐ[P] P[fun ω' ↦ ‖(diagOp fun j ↦ H_op k j ω').adjoint ∘L
        diagOp fun j ↦ H_op k j ω'‖ ^ (2 ^ max h 2) | prevSigma ℱa k] :=
      condExp_nonneg (ae_of_all P fun ω ↦ pow_nonneg (norm_nonneg _) _)
    filter_upwards [h0, condExp_mono (hH_int k) (integrable_const _) hpt] with ω h0ω hle
    rw [condExp_const (prevSigma_le_ambient ℱa k)] at hle
    have hp := Real.rpow_le_rpow h0ω hle (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 ^ max h 2 : ℕ))
    rwa [← Real.rpow_natCast ρ₀ (2 ^ max h 2), ← Real.rpow_mul hρ₀.le,
      mul_one_div_cancel (by positivity), Real.rpow_one] at hp
  have h_exc' : ∀ g : ℕ → Ω → H, IsAdaptiveSeq P (fun k ↦ prevSigma ℱa (k * h)) g →
      IsLpBounded P 2 g → ∀ j : V, Summable fun k : ℕ ↦ ∫ ω, ‖N j (g k ω) -
        ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
          P[fun ω' ↦ (H_op s j ω').adjoint (H_op s j ω' (g k ω')) |
            prevSigma ℱa (k * h)] ω‖ ^ 2 ∂P := by
    intro g hg_ad hg_bdd j
    have hg_ad' : IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) g := hFeq ▸ hg_ad
    refine (h_exc g hg_ad' hg_bdd j).congr fun k ↦ integral_congr_ae ?_
    have hg_sub : InL0Sub P (prevSigma ℱ (k * h)) (g k) := (isAdaptiveSeq_iff.mp hg_ad').2 k
    have hg_lp : MemLp (g k) 2 P :=
      (memLp_two_iff_integrable_sq_norm hg_sub.aestronglyMeasurable).mpr
        (by simpa using (isLpBounded_iff.mp hg_bdd).2.1 k)
    have hce (s : ℕ) :
        P[fun ω' ↦ (H_op s j ω').adjoint (H_op s j ω' (g k ω')) | prevSigma ℱ (k * h)] =ᵐ[P]
          fun ω ↦ P[fun ω' ↦ rkhsRankOne (rkhsSec H (x s j ω')) (rkhsSec H (x s j ω')) |
            prevSigma ℱ (k * h)] ω (g k ω) := by
      let T : Ω → H →L[ℝ] H := fun ω' ↦ rkhsRankOne (rkhsSec H (x s j ω')) (rkhsSec H (x s j ω'))
      have hT_lp : MemLp T 2 P := rkhs_rankOne_memLp hker ((assumption3_iff.mp hA3).1 s j) hCK_le
      have hce_T := (condExp_clm_apply_ae hT_lp hg_lp hg_sub).2
      have hpt : (fun ω' ↦ (H_op s j ω').adjoint (H_op s j ω' (g k ω'))) =
          fun ω' ↦ T ω' (g k ω') := by
        ext ω'; dsimp only [H_op, T]; rw [← comp_apply, rkhsEvalOp_adjoint_comp_self]
      rw [hpt]; exact hce_T
    rw [← hFeq]
    filter_upwards [ae_all_iff.mpr hce] with ω hω
    congr 2
    simp only [sub_apply, sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ (hω s).symm
  obtain ⟨ha_pos, hb_pos, _, _⟩ := condition1_iff.mp hc1
  obtain ⟨ha_sum, hb_sum⟩ := condition2_iff.mp hc2
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp ha_sum.tendsto_atTop_zero
    simpa [Function.comp_def, Real.sqrt_sq (ha_pos _).le, Real.sqrt_zero] using this
  have hb_tend : Tendsto b atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hb_sum.tendsto_atTop_zero
    simpa [Function.comp_def, Real.sqrt_sq (hb_pos _).le, Real.sqrt_zero] using this
  let L := kroneckerId (X := H) (lapMatrix A)
  have hlim_bd : Tendsto (fun k ↦ 4 * (a k * ρ₀ + b k * ‖L‖)) atTop (𝓝 0) := by
    simpa using ((ha_tend.mul_const ρ₀).add (hb_tend.mul_const ‖L‖)).const_mul 4
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hlim_bd.eventually (Iio_mem_nhds zero_lt_one))
  let Γ (k : ℕ) : ℝ := if k < t₀ then 4 * (a k * ρ₀ + b k * ‖L‖) else 0
  have hΓ_nn (k : ℕ) : 0 ≤ Γ k := by
    dsimp only [Γ]; split_ifs
    · have := ha_pos k; have := hb_pos k; positivity
    · exact le_rfl
  have hΓ_sum : Summable Γ := summable_of_ne_finset_zero (s := Finset.range t₀) fun k hk ↦ by
    dsimp only [Γ]; split_ifs with h
    · exact absurd (Finset.mem_range.mpr h) hk
    · rfl
  have h_cond1 (k : ℕ) : P[fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V H) -
      (4 : ℝ) • algDriftOp A a b H_op k ω‖ | prevSigma ℱa k] ≤ᵐ[P] fun _ ↦ 1 + Γ k := by
    have hpt (ω : Ω) : ‖ContinuousLinearMap.id ℝ (NodeSpace V H) -
        (4 : ℝ) • algDriftOp A a b H_op k ω‖ ≤ 1 + Γ k := by
      have hD_norm : ‖algDriftOp A a b H_op k ω‖ ≤ a k * ρ₀ + b k * ‖L‖ := by
        rw [algDriftOp_apply]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (ha_pos k).le,
          Real.norm_of_nonneg (hb_pos k).le]
        exact add_le_add (mul_le_mul_of_nonneg_left (hHk_le_rho k ω) (ha_pos k).le) le_rfl
      by_cases hkt : k < t₀
      · have h4D : ‖(4 : ℝ) • algDriftOp A a b H_op k ω‖ ≤ 4 * (a k * ρ₀ + b k * ‖L‖) := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          exact mul_le_mul_of_nonneg_left hD_norm (by norm_num)
        simpa [Γ, hkt] using (norm_sub_le _ _).trans (add_le_add norm_id_le h4D)
      · have hle1 : 4 * (a k * ρ₀ + b k * ‖L‖) ≤ 1 := (ht₀ k (le_of_not_gt hkt)).le
        have hD_sa : IsSelfAdjoint (algDriftOp A a b H_op k ω) := by
          rw [algDriftOp_apply]
          have h1 : IsSelfAdjoint (a k • ((diagOp fun j ↦ H_op k j ω).adjoint ∘L
              diagOp fun j ↦ H_op k j ω)) := by
            rw [isSelfAdjoint_iff']
            refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun w ↦ ?_
            rw [adjoint_inner_left, smul_apply, smul_apply, real_inner_smul_left,
              real_inner_smul_right, comp_apply, comp_apply, adjoint_inner_left,
              ContinuousLinearMap.adjoint_inner_right]
          have h2 : IsSelfAdjoint (b k • L) := by
            have hL_adj : L.adjoint = L := isSelfAdjoint_iff'.mp
              (isSelfAdjoint_iff_isSymmetric.mpr (isPositive_kroneckerId_lapMatrix hA).1)
            rw [isSelfAdjoint_iff']
            refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun w ↦ ?_
            rw [adjoint_inner_left, smul_apply, smul_apply, real_inner_smul_left,
              real_inner_smul_right, ← adjoint_inner_left, hL_adj]
          exact h1.add h2
        have hsa : IsSelfAdjoint (ContinuousLinearMap.id ℝ (NodeSpace V H) -
            (4 : ℝ) • algDriftOp A a b H_op k ω) := by
          refine (isSelfAdjoint_iff'.mpr ContinuousLinearMap.adjoint_id).sub ?_
          rw [isSelfAdjoint_iff']
          refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun w ↦ ?_
          rw [adjoint_inner_left, smul_apply, smul_apply, real_inner_smul_left,
            real_inner_smul_right, ← adjoint_inner_left, isSelfAdjoint_iff'.mp hD_sa]
        rw [show Γ k = 0 by simp [Γ, hkt], add_zero, isSelfAdjoint_opNorm_le_iff hsa]
        refine ⟨zero_le_one, fun z ↦ ?_⟩
        rw [sub_apply, id_apply, smul_apply, inner_sub_left, real_inner_self_eq_norm_sq,
          real_inner_smul_left]
        have hD0 : 0 ≤ ⟪algDriftOp A a b H_op k ω z, z⟫_ℝ := by
          rw [algDriftOp_apply, add_apply, smul_apply, smul_apply,
            inner_add_left, real_inner_smul_left, real_inner_smul_left, comp_apply,
            adjoint_inner_left, real_inner_self_eq_norm_sq]
          exact add_nonneg (mul_nonneg (ha_pos k).le (sq_nonneg _))
            (mul_nonneg (hb_pos k).le
              (by simpa [reApplyInnerSelf_apply] using (isPositive_kroneckerId_lapMatrix hA).2 z))
        have hDub : ⟪algDriftOp A a b H_op k ω z, z⟫_ℝ ≤ (a k * ρ₀ + b k * ‖L‖) * ‖z‖ ^ 2 :=
          (real_inner_le_norm _ _).trans (((mul_le_mul_of_nonneg_right
            ((algDriftOp A a b H_op k ω).le_opNorm z) (norm_nonneg z)).trans_eq (by ring)).trans
            (mul_le_mul_of_nonneg_right hD_norm (sq_nonneg _)))
        rw [one_mul, abs_le]; constructor <;> nlinarith
    have hint14 : Integrable (fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V H) -
        (4 : ℝ) • algDriftOp A a b H_op k ω‖) P := by
      have hTm : @Measurable Ω (NodeSpace V H →L[ℝ] PiLp 2 (fun _ : V ↦ ℝ)) mΩ
          (strongOpBorel (NodeSpace V H) (PiLp 2 (fun _ : V ↦ ℝ)))
          (fun ω ↦ diagOp fun j ↦ H_op k j ω) :=
        strongOpBorel_def (NodeSpace V H) (PiLp 2 (fun _ : V ↦ ℝ)) ▸
          (isRandomElement_iff.mp (isSOTRandomElement_iff.mp (hH_sot k))).1
      have hasm : AEStronglyMeasurable (fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V H) -
          (4 : ℝ) • algDriftOp A a b H_op k ω‖) P := by
        have h_eq : (fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V H) -
              (4 : ℝ) • algDriftOp A a b H_op k ω‖) = fun ω ↦
              ‖ContinuousLinearMap.id ℝ (NodeSpace V H) - ((4 * a k) •
                ((diagOp fun j ↦ H_op k j ω).adjoint ∘L diagOp fun j ↦ H_op k j ω) +
                (4 * b k) • kroneckerId (X := H) (lapMatrix A))‖ := by
          ext ω; simp only [algDriftOp_apply, smul_add, smul_smul]
        rw [h_eq]
        exact (BorelSpace.measurable_eq (α := ℝ) ▸
          (measurable_strongOp_id_sub_algDriftOp_norm (V := V) (X := H)
            (Y := fun _ : V ↦ ℝ) hA (4 * a k) (4 * b k)).comp hTm).aestronglyMeasurable
      refine (integrable_const (1 + Γ k)).mono' hasm (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hpt ω
    filter_upwards [condExp_mono hint14 (integrable_const _) (Eventually.of_forall hpt)] with ω hω
    rwa [condExp_const (prevSigma_le_ambient ℱa k)] at hω
  have hmeas_eq : rkhsMeasurementSeq x f₀ v = measurementSeq H_op f₀ vVec := by
    ext k ω i; simp [H_op, vVec]
  have hit_eq : rkhsIter A a b x (rkhsMeasurementSeq x f₀ v) fInit =
      decentralizedIter A a b H_op (measurementSeq H_op f₀ vVec) fInit := by
    ext k ω i; rw [rkhsIter_eq_decentralizedIter, hmeas_eq]
  rw [hit_eq]
  exact theorem_vnknoklfl hA hconn hc1 hc2 hc3 f₀ fInit hA1 hA2 hN_pos hN_sum hh h_exc'
    hρ₀ hH_int hH_mom hΓ_nn hΓ_sum h_cond1

/-- Corollary 4.1 (, `ZLCL-arXiv-2026-3-30.tex` L1280–1290, App. A
L1815–1832): if the conditional covariance blocks approach `N_j` in mean-square operator norm with
summable rate `τ(k)`, then decentralized RKHS online learning is mean-square and almost surely
strongly consistent, and pointwisely almost surely strongly consistent
(`lim_{k → ∞} f_i(k)(z) = f₀(z)` a.s.). -/
theorem corollary_vnlllleleeemmem {Ω V H X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace X] [SeparableSpace X] [RKHS ℝ H X ℝ]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A)
    (hconn : (supportGraph A hA).Connected) {a b : ℕ → ℝ} (hc1 : Condition1 a b)
    (hc2 : Condition2 a b) (hc3 : Condition3 a b)
    {x : ℕ → V → Ω → X} {v : ℕ → V → Ω → ℝ} (f₀ : H) (fInit : NodeSpace V H)
    (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (hA3 : Assumption3 P x v) :
    let ℱ : Filtration ℕ mΩ :=
      rkhsFiltration x v (rkhs_eval_measurable_of_continuous_kernel hker hA3)
        (rkhs_noise_measurable_of_assumption3 hA3)
    Assumption4 P ℱ v → Assumption5 H →
    ∀ {N : V → H →L[ℝ] H}, (∀ j, (N j).IsPositive) → IsStrictlyPositive (∑ j : V, N j) →
    ∀ {h : ℕ}, 0 < h → ∀ {μ₀ : ℝ}, 0 < μ₀ → ∀ {τ : ℕ → ℝ}, (∀ k, 0 ≤ τ k) → Summable τ →
    (∀ (k : ℕ) (j : V), (fun ω ↦ ‖N j - ∑ i ∈ Finset.Ico (k * h) ((k + 1) * h),
        P[fun ω' ↦ rkhsRankOne (rkhsSec H (x i j ω')) (rkhsSec H (x i j ω')) |
          prevSigma ℱ (k * h)] ω‖ ^ 2) ≤ᵐ[P] fun _ ↦ μ₀ * τ k) →
    IsMeanSquareConsistent P (rkhsIter A a b x (rkhsMeasurementSeq x f₀ v) fInit) f₀ ∧
      IsAlmostSurelyConsistent P (rkhsIter A a b x (rkhsMeasurementSeq x f₀ v) fInit) f₀ ∧
      ∀ (i : V) (z : X), ∀ᵐ ω ∂P,
        Tendsto (fun k ↦ (rkhsIter A a b x (rkhsMeasurementSeq x f₀ v) fInit k ω).ofLp i z)
          atTop (𝓝 (f₀ z)) := by
  intro ℱ hA4 hA5 N hN_pos hN_sum h hh μ₀ hμ₀ τ hτ_nn hτ_sum hrate
  have h_exc : ∀ g : ℕ → Ω → H, IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) g →
      IsLpBounded P 2 g → ∀ j : V, Summable fun k : ℕ ↦ ∫ ω, ‖(N j -
        ∑ i ∈ Finset.Ico (k * h) ((k + 1) * h),
          P[fun ω' ↦ rkhsRankOne (rkhsSec H (x i j ω')) (rkhsSec H (x i j ω')) |
            prevSigma ℱ (k * h)] ω) (g k ω)‖ ^ 2 ∂P := by
    intro g hg_ad hg_bdd j
    obtain ⟨_, hsq_int, C, hC⟩ := isLpBounded_iff.mp hg_bdd
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ ?_) ((hτ_sum.mul_left (max C 0)).mul_left μ₀)
    let D : Ω → H →L[ℝ] H := fun ω ↦ N j - ∑ i ∈ Finset.Ico (k * h) ((k + 1) * h),
      P[fun ω' ↦ rkhsRankOne (rkhsSec H (x i j ω')) (rkhsSec H (x i j ω')) |
        prevSigma ℱ (k * h)] ω
    have hD_sm : StronglyMeasurable[prevSigma ℱ (k * h)] D :=
      stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun _ _ ↦
        stronglyMeasurable_condExp)
    have hD_asm : AEStronglyMeasurable D P :=
      (hD_sm.mono (prevSigma_le_ambient ℱ (k * h))).aestronglyMeasurable
    have hg_asm : AEStronglyMeasurable (g k) P :=
      InL0Sub.aestronglyMeasurable ((isAdaptiveSeq_iff.mp hg_ad).2 k)
    have hDg_asm : AEStronglyMeasurable (fun ω ↦ ‖D ω (g k ω)‖ ^ 2) P := by
      have h1 := aestronglyMeasurable_clm_apply hg_asm fun u ↦
        (ContinuousLinearMap.apply ℝ H u).continuous.comp_aestronglyMeasurable hD_asm
      exact h1.norm.pow 2
    have hpt : (fun ω ↦ ‖D ω (g k ω)‖ ^ 2) ≤ᵐ[P] fun ω ↦ μ₀ * τ k * ‖g k ω‖ ^ 2 := by
      filter_upwards [hrate k j] with ω hω
      have h1 : ‖D ω (g k ω)‖ ^ 2 ≤ ‖D ω‖ ^ 2 * ‖g k ω‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) ((D ω).le_opNorm (g k ω)) 2).trans_eq (by ring)
      exact h1.trans (mul_le_mul_of_nonneg_right hω (sq_nonneg _))
    have hk_sq_int : Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P := by
      simpa only [Real.rpow_two] using hsq_int k
    have hrhs_int : Integrable (fun ω ↦ μ₀ * τ k * ‖g k ω‖ ^ 2) P :=
      hk_sq_int.const_mul (μ₀ * τ k)
    have hDg_int : Integrable (fun ω ↦ ‖D ω (g k ω)‖ ^ 2) P :=
      hrhs_int.mono' hDg_asm (hpt.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
    refine (integral_mono_ae hDg_int hrhs_int hpt).trans ?_
    rw [integral_const_mul]
    have hCk : ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ max C 0 := by
      simpa only [Real.rpow_two] using (hC k).trans (le_max_left C 0)
    calc
      μ₀ * τ k * ∫ ω, ‖g k ω‖ ^ 2 ∂P
        ≤ μ₀ * τ k * max C 0 := mul_le_mul_of_nonneg_left hCk (mul_nonneg hμ₀.le (hτ_nn k))
      _ = μ₀ * (max C 0 * τ k) := by ring
  obtain ⟨hmsc, hasc⟩ := theorem_rkhsdingli hA hconn hc1 hc2 hc3 f₀ fInit hker hA3 hA4 hA5
    hN_pos hN_sum hh h_exc
  refine ⟨hmsc, hasc, fun i z ↦ ?_⟩
  filter_upwards [isAlmostSurelyConsistent_iff.mp hasc i] with ω hω
  have hpt (k : ℕ) :
      ‖(rkhsIter A a b x (rkhsMeasurementSeq x f₀ v) fInit k ω).ofLp i z - f₀ z‖ ≤
        ‖(rkhsIter A a b x (rkhsMeasurementSeq x f₀ v) fInit k ω).ofLp i - f₀‖ *
          Real.sqrt ‖RKHS.kernel H z z‖ := by
    rw [← Pi.sub_apply, ← RKHS.coe_sub _ f₀]
    exact RKHS.norm_apply_le _ z
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hpt
    (by simpa [zero_mul] using hω.mul_const (Real.sqrt ‖RKHS.kernel H z z‖)))

section RKHS_IIDHelpers

private lemma indep_of_areMutuallyIndep_prefix_rkhs {Ω U : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : TopologicalSpace U} {f : ℕ → Ω → U}
    (hf : AreMutuallyIndep P (fun _ ↦ τ) f) (k : ℕ) :
    Indep (genSigma τ (f k)) (⨆ i < k, genSigma τ (f i)) P := by
  obtain ⟨hf_rand, hf_ind⟩ := areMutuallyIndep_iff.mp hf
  let σ : ℕ → MeasurableSpace Ω := fun i ↦ genSigma τ (f i)
  have hσ_le (i : ℕ) : σ i ≤ mΩ := by
    change genSigma τ (f i) ≤ mΩ
    rw [genSigma_def]
    exact (isRandomElement_iff.mp (hf_rand i)).1.comap_le
  have hpre_le : (⨆ i < k, σ i) ≤ mΩ := iSup₂_le fun i _ ↦ hσ_le i
  let S : Set (Set Ω) := {E | ∃ A : Fin k → Set Ω, (∀ i : Fin k, MeasurableSet[σ i] (A i)) ∧
    E = ⋂ i : Fin k, A i}
  have hgen : (⨆ i < k, σ i) = MeasurableSpace.generateFrom S := by
    refine le_antisymm (iSup₂_le fun i hi E hE ↦ MeasurableSpace.measurableSet_generateFrom ?_)
      (MeasurableSpace.generateFrom_le ?_)
    · refine ⟨fun j ↦ if j.1 = i then E else univ, fun j ↦ by
        dsimp only; split_ifs with hj
        · subst hj; exact hE
        · exact MeasurableSet.univ, ?_⟩
      ext ω; simp only [mem_iInter]
      exact ⟨fun h j ↦ by split_ifs with hj <;> [exact h; exact mem_univ ω],
        fun h ↦ by simpa using h ⟨i, hi⟩⟩
    · rintro E ⟨A, hA, rfl⟩
      exact MeasurableSet.iInter fun j ↦ le_iSup₂ (f := fun i (_ : i < k) ↦ σ i) j.1 j.2 _ (hA j)
  have hpi : IsPiSystem S := by
    rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _
    exact ⟨fun i ↦ (A₁ i) ∩ (A₂ i), fun i ↦ (hA₁ i).inter (hA₂ i), by
      ext ω; simp only [mem_inter_iff, mem_iInter]; exact forall_and.symm⟩
  have hrec : ∀ {E₁ E₂ : Set Ω}, MeasurableSet[σ k] E₁ → E₂ ∈ S →
      P (E₁ ∩ E₂) = P E₁ * P E₂ := by
    rintro E₁ _ hE₁ ⟨A, hA, rfl⟩
    have chooseB : ∀ i : ℕ, ∃ B : Set U, @MeasurableSet U (@borel U τ) B ∧
        (if h : i < k then A ⟨i, h⟩ else if i = k then E₁ else univ) = f i ⁻¹' B := by
      intro i
      by_cases hi : i < k
      · have hAi := hA ⟨i, hi⟩
        rw [show σ i = MeasurableSpace.comap (f i) (@borel U τ) from genSigma_def τ (f i)] at hAi
        obtain ⟨B, hBm, hBe⟩ := hAi
        exact ⟨B, hBm, by simpa [hi] using hBe.symm⟩
      · by_cases hik : i = k
        · have hEk := hE₁
          rw [show σ k = MeasurableSpace.comap (f k) (@borel U τ) from genSigma_def τ (f k)] at hEk
          obtain ⟨B, hBm, hBe⟩ := hEk
          exact ⟨B, hBm, by simpa [hi, hik] using hBe.symm⟩
        · exact ⟨univ, MeasurableSet.univ, by simp [hi, hik]⟩
    choose B hBm hBe using chooseB
    have hk_eq : E₁ = f k ⁻¹' B k := by simpa [lt_irrefl] using hBe k
    have hi_eq {i : ℕ} (hi : i < k) : A ⟨i, hi⟩ = f i ⁻¹' B i := by simpa [hi] using hBe i
    have hP1 : P (E₁ ∩ ⋂ i : Fin k, A i) =
        P (⋂ i ∈ insert k (Finset.range k), f i ⁻¹' B i) := by
      congr 1; ext ω
      simp only [mem_inter_iff, mem_iInter, Finset.mem_insert, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩ i (rfl | hi)
        · rwa [← hk_eq]
        · rw [← hi_eq hi]; exact h2 ⟨i, hi⟩
      · intro h; refine ⟨hk_eq ▸ h k (Or.inl rfl), fun j ↦ (hi_eq j.2) ▸ h j.1 (Or.inr j.2)⟩
    have hP2 : P (⋂ i : Fin k, A i) = P (⋂ i ∈ Finset.range k, f i ⁻¹' B i) := by
      congr 1; ext ω; simp only [mem_iInter, Finset.mem_range]
      exact ⟨fun h i hi ↦ (hi_eq hi) ▸ h ⟨i, hi⟩, fun h j ↦ (hi_eq j.2) ▸ h j.1 j.2⟩
    have hP3 : P E₁ = P (f k ⁻¹' B k) := by rw [hk_eq]
    rw [hP1, hf_ind (insert k (Finset.range k)) B (fun i _ ↦ hBm i),
      Finset.prod_insert (by simp), hP2, hf_ind (Finset.range k) B (fun i _ ↦ hBm i), hP3]
  refine (Indep_iff _ _ P).mpr fun E₁ E₂ hE₁ hE₂ ↦ ?_
  refine @MeasurableSpace.induction_on_inter Ω (⨆ i < k, σ i)
    (fun s _ ↦ P (E₁ ∩ s) = P E₁ * P s) S hgen hpi (by simp) (fun _ ht ↦ hrec hE₁ ht)
    (fun t ht hih ↦ ?_) (fun u hd hu hih ↦ ?_) E₂ hE₂
  · have htm : MeasurableSet[mΩ] t := hpre_le _ ht
    have hsplit := measure_inter_add_sdiff E₁ htm (μ := P)
    rw [Set.sdiff_eq] at hsplit
    have h2 : P (E₁ ∩ t) + P (E₁ ∩ tᶜ) = P E₁ := by simpa [Set.inter_comm] using hsplit
    rw [hih] at h2
    have hmul : P E₁ * P t + P E₁ * P tᶜ = P E₁ := by
      rw [← mul_add, measure_add_measure_compl htm, measure_univ, mul_one]
    exact WithTop.add_left_cancel (ENNReal.mul_ne_top (measure_ne_top P E₁) (measure_ne_top P t))
      (h2.trans hmul.symm)
  · rw [Set.inter_iUnion, measure_iUnion (fun i j hij ↦ (hd hij).mono Set.inter_subset_right
        Set.inter_subset_right) (fun i ↦ (hσ_le k _ hE₁).inter (hpre_le _ (hu i))),
      measure_iUnion hd (fun i ↦ hpre_le _ (hu i)), ← ENNReal.tsum_mul_left, tsum_congr hih]

private lemma indep_sup_of_indep_left_rkhs {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝒜 ℬ 𝒞 : MeasurableSpace Ω}
    (h𝒜 : 𝒜 ≤ mΩ) (hℬ : ℬ ≤ mΩ) (h𝒞 : 𝒞 ≤ mΩ)
    (h𝒜ℬ : Indep 𝒜 ℬ P) (h𝒜ℬ𝒞 : Indep (𝒜 ⊔ ℬ) 𝒞 P) : Indep 𝒜 (ℬ ⊔ 𝒞) P := by
  let S : Set (Set Ω) := {E | ∃ B C, MeasurableSet[ℬ] B ∧ MeasurableSet[𝒞] C ∧ E = B ∩ C}
  have hgen : ℬ ⊔ 𝒞 = MeasurableSpace.generateFrom S := le_antisymm
    (sup_le (fun B hB ↦ MeasurableSpace.measurableSet_generateFrom ⟨B, univ, hB, .univ,
        (inter_univ B).symm⟩)
      (fun C hC ↦ MeasurableSpace.measurableSet_generateFrom ⟨univ, C, .univ, hC,
        (univ_inter C).symm⟩))
    (MeasurableSpace.generateFrom_le (by rintro _ ⟨B, C, hB, hC, rfl⟩; exact
      ((le_sup_left : ℬ ≤ ℬ ⊔ 𝒞) _ hB).inter ((le_sup_right : 𝒞 ≤ ℬ ⊔ 𝒞) _ hC)))
  have hpi : IsPiSystem S := by
    rintro _ ⟨B₁, C₁, hB₁, hC₁, rfl⟩ _ ⟨B₂, C₂, hB₂, hC₂, rfl⟩ _
    exact ⟨B₁ ∩ B₂, C₁ ∩ C₂, hB₁.inter hB₂, hC₁.inter hC₂, by ext; simp; tauto⟩
  have hBC_le : ℬ ⊔ 𝒞 ≤ mΩ := sup_le hℬ h𝒞
  refine (Indep_iff _ _ P).mpr fun A E hA hE ↦ ?_
  refine @MeasurableSpace.induction_on_inter Ω (ℬ ⊔ 𝒞) (fun s _ ↦ P (A ∩ s) = P A * P s)
    S hgen hpi (by simp) ?_ (fun t ht hih ↦ ?_) (fun u hd hu hih ↦ ?_) E hE
  · rintro _ ⟨B, C, hB, hC, rfl⟩
    rw [← Set.inter_assoc,
      (Indep_iff _ _ P).mp h𝒜ℬ𝒞 _ _ (((le_sup_left : 𝒜 ≤ 𝒜 ⊔ ℬ) _ hA).inter
        ((le_sup_right : ℬ ≤ 𝒜 ⊔ ℬ) _ hB)) hC,
      (Indep_iff _ _ P).mp h𝒜ℬ _ _ hA hB, mul_assoc,
      ← (Indep_iff _ _ P).mp h𝒜ℬ𝒞 _ _ ((le_sup_right : ℬ ≤ 𝒜 ⊔ ℬ) _ hB) hC]
  · have htm : MeasurableSet[mΩ] t := hBC_le _ ht
    have hsplit := measure_inter_add_sdiff A htm (μ := P)
    rw [Set.sdiff_eq] at hsplit
    have h2 : P (A ∩ t) + P (A ∩ tᶜ) = P A := by simpa [Set.inter_comm] using hsplit
    rw [hih] at h2
    have hmul : P A * P t + P A * P tᶜ = P A := by
      rw [← mul_add, measure_add_measure_compl htm, measure_univ, mul_one]
    exact WithTop.add_left_cancel
      (ENNReal.mul_ne_top (measure_ne_top P A) (measure_ne_top P t)) (h2.trans hmul.symm)
  · rw [Set.inter_iUnion, measure_iUnion (fun i j hij ↦ (hd hij).mono Set.inter_subset_right
        Set.inter_subset_right) (fun i ↦ (h𝒜 _ hA).inter (hBC_le _ (hu i))),
      measure_iUnion hd (fun i ↦ hBC_le _ (hu i)), ← ENNReal.tsum_mul_left, tsum_congr hih]

/-- Conditional covariance block characterization for i.i.d. RKHS inputs (`L1535–1554`):
under i.i.d. mutually independent inputs and noise, `N_j = E[K_{x_j(0)} ⊗ K_{x_j(0)}]` are
positive, sum to a strictly positive operator, and match every 1-step conditional expectation
block. -/
theorem rkhs_iid_covOp_properties {Ω V H X : Type*} [Fintype V]
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace X] [RKHS ℝ H X ℝ] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : ℕ → V → Ω → X} {v : ℕ → V → Ω → ℝ}
    (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (hA3 : Assumption3 P x v) (hA5 : Assumption5 H)
    (hX_iid : IsIIDRandomElemSeq P (inferInstance : TopologicalSpace (V → X)) (fun k ω i ↦ x k i ω))
    (hV_iid : IsIIDRandomElemSeq P (inferInstance : TopologicalSpace (V → ℝ)) (fun k ω i ↦ v k i ω))
    (hXV_ind : Indep
      (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace (V → X)) (fun ω i ↦ x k i ω))
      (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace (V → ℝ)) (fun ω i ↦ v k i ω)) P)
    (hpos_cov : IsStrictlyPositive (bochnerExpect P fun ω ↦
      ∑ j : V, rkhsRankOne (rkhsSec H (x 0 j ω)) (rkhsSec H (x 0 j ω)))) :
    let ℱ : Filtration ℕ mΩ := rkhsFiltration x v
      (rkhs_eval_measurable_of_continuous_kernel hker hA3)
      (fun s i ↦ (isRandomElement_iff.mp (isNormRandomElement_iff.mp
        ((assumption3_iff.mp hA3).2.1 s i))).1)
    let N : V → H →L[ℝ] H := fun j ↦
      bochnerExpect P fun ω ↦ rkhsRankOne (rkhsSec H (x 0 j ω)) (rkhsSec H (x 0 j ω))
    (∀ j, (N j).IsPositive) ∧ IsStrictlyPositive (∑ j : V, N j) ∧
      ∀ (k : ℕ) (j : V), (fun ω ↦ ‖N j - ∑ i ∈ Finset.Ico (k * 1) ((k + 1) * 1),
        P[fun ω' ↦ rkhsRankOne (rkhsSec H (x i j ω')) (rkhsSec H (x i j ω')) |
          prevSigma ℱ (k * 1)] ω‖ ^ 2) ≤ᵐ[P] fun _ ↦ (1 : ℝ) * (0 : ℝ) := by
  intro ℱ N
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let CK : ℝ := sSup (Set.range fun z : X ↦ RKHS.kernel H z z 1)
  have hCK_le (z : X) : RKHS.kernel H z z 1 ≤ CK := le_csSup (assumption5_iff.mp hA5) ⟨z, rfl⟩
  let φ (j : V) : (V → X) → (H →L[ℝ] H) := fun u ↦ rkhsRankOne (rkhsSec H (u j)) (rkhsSec H (u j))
  have hφ_cont (j : V) : Continuous (φ j) :=
    (continuous_rkhsRankOne_diag (H := H) (X := X) hker).comp (continuous_apply j)
  let Xk (k : ℕ) (ω : Ω) : V → X := fun i ↦ x k i ω
  let Vk (k : ℕ) (ω : Ω) : V → ℝ := fun i ↦ v k i ω
  let T (k : ℕ) (j : V) (ω : Ω) : H →L[ℝ] H := φ j (Xk k ω)
  have hT_int (k : ℕ) (j : V) : Integrable (T k j) P :=
    (rkhs_rankOne_memLp hker ((assumption3_iff.mp hA3).1 k j) hCK_le).integrable one_le_two
  have hN_pos (j : V) : (N j).IsPositive := by
    have hsym (f g : H) : ⟪N j f, g⟫_ℝ = ⟪f, N j g⟫_ℝ := by
      have h1 : ⟪N j f, g⟫_ℝ = ∫ ω, f (x 0 j ω) * g (x 0 j ω) ∂P := by
        dsimp only [N]
        rw [bochnerExpect_apply]
        change ⟪(∫ ω, T 0 j ω ∂P) f, g⟫_ℝ = _
        have hcomm := ((ContinuousLinearMap.apply ℝ H f).integral_comp_comm (hT_int 0 j)).symm
        dsimp only [ContinuousLinearMap.apply_apply] at hcomm
        have hTf : Integrable (fun ω ↦ (T 0 j ω) f) P :=
          (ContinuousLinearMap.apply ℝ H f).integrable_comp (hT_int 0 j)
        rw [hcomm, real_inner_comm, ← integral_inner hTf g]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp only [T, φ, Xk, rkhsRankOne_apply, real_inner_smul_right, inner_rkhsSec]
      have h2 : ⟪f, N j g⟫_ℝ = ∫ ω, f (x 0 j ω) * g (x 0 j ω) ∂P := by
        dsimp only [N]
        rw [bochnerExpect_apply]
        change ⟪f, (∫ ω, T 0 j ω ∂P) g⟫_ℝ = _
        have hcomm := ((ContinuousLinearMap.apply ℝ H g).integral_comp_comm (hT_int 0 j)).symm
        dsimp only [ContinuousLinearMap.apply_apply] at hcomm
        have hTg : Integrable (fun ω ↦ (T 0 j ω) g) P :=
          (ContinuousLinearMap.apply ℝ H g).integrable_comp (hT_int 0 j)
        rw [hcomm, ← integral_inner hTg f]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp only [T, φ, Xk, rkhsRankOne_apply, real_inner_smul_right, inner_rkhsSec, mul_comm]
      exact h1.trans h2.symm
    refine ⟨isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_iff_isSymmetric.mpr hsym), fun f ↦ ?_⟩
    dsimp only [N]
    rw [reApplyInnerSelf_apply, bochnerExpect_apply]
    change 0 ≤ RCLike.re ⟪(∫ ω, T 0 j ω ∂P) f, f⟫_ℝ
    have hcomm := ((ContinuousLinearMap.apply ℝ H f).integral_comp_comm (hT_int 0 j)).symm
    dsimp only [ContinuousLinearMap.apply_apply] at hcomm
    have hTf : Integrable (fun ω ↦ (T 0 j ω) f) P :=
      (ContinuousLinearMap.apply ℝ H f).integrable_comp (hT_int 0 j)
    rw [hcomm, real_inner_comm, ← integral_inner hTf f]
    refine integral_nonneg fun ω ↦ ?_
    simp only [T, φ, Xk, rkhsRankOne_apply, real_inner_smul_right, inner_rkhsSec]
    exact mul_self_nonneg _
  have hN_sum : (∑ j : V, N j) =
      bochnerExpect P fun ω ↦ ∑ j : V, rkhsRankOne (rkhsSec H (x 0 j ω)) (rkhsSec H (x 0 j ω)) := by
    rw [bochnerExpect_apply]
    simp only [N, bochnerExpect_apply]
    exact (integral_finsetSum Finset.univ fun j _ ↦ hT_int 0 j).symm
  have hN_strict : IsStrictlyPositive (∑ j : V, N j) := hN_sum ▸ hpos_cov
  have hT_expect (k : ℕ) (j : V) : ∫ ω, T k j ω ∂P = N j := by
    dsimp only [N]
    rw [bochnerExpect_apply]
    change ∫ ω, T k j ω ∂P = ∫ ω, T 0 j ω ∂P
    let mVX := @borel (V → X) inferInstance
    let : MeasurableSpace (V → X) := mVX
    have : BorelSpace (V → X) := ⟨rfl⟩
    let : MeasurableSpace (H →L[ℝ] H) := borel (H →L[ℝ] H)
    have : BorelSpace (H →L[ℝ] H) := ⟨rfl⟩
    have hX_re (m : ℕ) :=
      isRandomElement_iff.mp ((areMutuallyIndep_iff.mp (isIIDRandomElemSeq_iff.mp hX_iid).1).1 m)
    have hφ_asm (m : ℕ) : AEStronglyMeasurable[mVX] (φ j) (P.map (Xk m)) := by
      obtain ⟨U₀, hUs, hUc, Ω₀, hΩm, hPΩ, hmaps⟩ := isAlmostSeparablyValued_iff.mp (hX_re m).2
      refine aestronglyMeasurable_iff_aemeasurable_separable.mpr
        ⟨(hφ_cont j).borel_measurable.aemeasurable, φ j '' U₀, hUs.image (hφ_cont j), ?_⟩
      refine ae_iff.mpr (measure_mono_null (show {u | φ j u ∉ φ j '' U₀} ⊆ U₀ᶜ from
        fun _ hu h ↦ hu (mem_image_of_mem _ h)) ?_)
      rw [Measure.map_apply (hX_re m).1 hUc.measurableSet.compl]
      refine measure_mono_null (show Xk m ⁻¹' U₀ᶜ ⊆ Ω₀ᶜ from fun _ h h' ↦ h (hmaps h')) ?_
      rw [measure_compl hΩm (measure_ne_top P _), hPΩ, measure_univ, tsub_self]
    rw [← MeasureTheory.integral_map (hX_re k).1.aemeasurable (hφ_asm k),
      ← MeasureTheory.integral_map (hX_re 0).1.aemeasurable (hφ_asm 0)]
    have heq : Measure.map (Xk k) P = Measure.map (Xk 0) P := by
      simpa only [elemDist_def] using (isIIDRandomElemSeq_iff.mp hX_iid).2 k
    rw [heq]
  have hindep_prev (k : ℕ) :
      Indep (genSigma (inferInstance : TopologicalSpace (V → X)) (Xk k)) (prevSigma ℱ k) P := by
    cases k with
    | zero => rw [prevSigma_zero]; exact indep_bot_right _
    | succ n =>
      rw [prevSigma_succ]
      have hX_pre := indep_of_areMutuallyIndep_prefix_rkhs
        (isIIDRandomElemSeq_iff.mp hX_iid).1 (n + 1)
      have hXV' : Indep (genSigma inferInstance (Xk (n + 1)) ⊔
            ⨆ s < n + 1, genSigma inferInstance (Xk s))
          (⨆ s ≤ n, genSigma inferInstance (Vk s)) P :=
        indep_of_indep_of_le hXV_ind
          (sup_le (le_iSup (fun s ↦ genSigma inferInstance (Xk s)) (n + 1))
            (iSup₂_le fun s _ ↦ le_iSup (fun s' ↦ genSigma inferInstance (Xk s')) s))
          (iSup₂_le fun s _ ↦ le_iSup (fun s' ↦ genSigma inferInstance (Vk s')) s)
      have hX_meas (m : ℕ) : genSigma (inferInstance : TopologicalSpace (V → X)) (Xk m) ≤ mΩ :=
        (genSigma_def _ _).symm ▸ (isRandomElement_iff.mp
          ((areMutuallyIndep_iff.mp (isIIDRandomElemSeq_iff.mp hX_iid).1).1 m)).1.comap_le
      have hV_meas (m : ℕ) : genSigma (inferInstance : TopologicalSpace (V → ℝ)) (Vk m) ≤ mΩ :=
        (genSigma_def _ _).symm ▸ (isRandomElement_iff.mp
          ((areMutuallyIndep_iff.mp (isIIDRandomElemSeq_iff.mp hV_iid).1).1 m)).1.comap_le
      have hsup_ind := indep_sup_of_indep_left_rkhs (hX_meas (n + 1)) (iSup₂_le fun s _ ↦ hX_meas s)
        (iSup₂_le fun s _ ↦ hV_meas s) hX_pre hXV'
      refine indep_of_indep_of_le hsup_ind le_rfl ?_
      dsimp only [ℱ]; rw [rkhsFiltration_apply]
      refine iSup₂_le fun s hs ↦ iSup_le fun i ↦ sup_le (iSup_le fun f ↦ ?_) ?_
      · have hfc := RKHS.continuous_of_continuous_kernel
          (continuous_kernel_of_continuous_one hker) f
        have hcmp : (fun ω ↦ f (x s i ω)) = (fun u : V → X ↦ f (u i)) ∘ Xk s := by ext; rfl
        rw [hcmp]
        exact (genSigma_comp_continuous_le (hfc.comp (continuous_apply i)) (Xk s)).trans
          ((le_iSup₂ (f := fun s' (_ : s' < n + 1) ↦
            genSigma (inferInstance : TopologicalSpace (V → X)) (Xk s')) s
            (Nat.lt_succ_of_le hs)).trans le_sup_left)
      · have hcmp : v s i = (fun u : V → ℝ ↦ u i) ∘ Vk s := by ext; rfl
        rw [hcmp]
        exact (genSigma_comp_continuous_le (continuous_apply i) (Vk s)).trans
          ((le_iSup₂ (f := fun s' (_ : s' ≤ n) ↦
            genSigma (inferInstance : TopologicalSpace (V → ℝ)) (Vk s')) s hs).trans le_sup_right)
  refine ⟨hN_pos, hN_strict, fun k j ↦ ?_⟩
  simp_rw [Nat.mul_one, show Finset.Ico k (k + 1) = {k} by simp, Finset.sum_singleton]
  have hTk_re : IsNormRandomElement P (T k j) :=
    isNormRandomElement_iff.mpr
      (isRandomElement_comp_continuous (hφ_cont j)
        ((areMutuallyIndep_iff.mp (isIIDRandomElemSeq_iff.mp hX_iid).1).1 k))
  obtain ⟨_, hTk_sm⟩ := inL0Sub_iff.mp hTk_re.inL0Sub_genSigma
  let f' := hTk_sm.mk (T k j)
  have hae : T k j =ᵐ[P] f' := ae_eq_of_ae_eq_trim hTk_sm.ae_eq_mk
  have hind_T : Indep (genSigma inferInstance (T k j)) (prevSigma ℱ k) P :=
    indep_of_indep_of_le (hindep_prev k) (genSigma_comp_continuous_le (hφ_cont j) (Xk k)) le_rfl
  have hce_f' : P[f' | prevSigma ℱ k] =ᵐ[P] fun _ ↦ ∫ ω, f' ω ∂P :=
    condExp_indep_eq hTk_re.inL0Sub_genSigma.hm (prevSigma_le_ambient ℱ k)
      hTk_sm.stronglyMeasurable_mk hind_T
  have hce : P[T k j | prevSigma ℱ k] =ᵐ[P] fun _ ↦ N j := by
    refine (condExp_congr_ae hae).trans (hce_f'.trans (Eventually.of_forall fun _ ↦ ?_))
    rw [← integral_congr_ae hae, hT_expect k j]
  filter_upwards [hce] with ω hω
  change ‖N j - P[T k j | prevSigma ℱ k] ω‖ ^ 2 ≤ 1 * 0
  rw [hω, sub_self, norm_zero, sq, mul_zero]
  norm_num

end RKHS_IIDHelpers

/-- Corollary 4.2 (, `ZLCL-arXiv-2026-3-30.tex` L1306–1312, App. A
L1836–1852): when the spatial input and noise vectors are i.i.d. and mutually independent, and the
mean rank-1 covariance operator `∑ j, E[K_{x_j(0)} ⊗ K_{x_j(0)}]` is strictly positive, the RKHS
online algorithm is mean square and almost surely strongly consistent. -/
theorem corollary_rkhsdinglijjjjj {Ω V H X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace X] [SeparableSpace X] [RKHS ℝ H X ℝ]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A)
    (hconn : (supportGraph A hA).Connected) {a b : ℕ → ℝ} (hc1 : Condition1 a b)
    (hc2 : Condition2 a b) (hc3 : Condition3 a b)
    {x : ℕ → V → Ω → X} {v : ℕ → V → Ω → ℝ} (f₀ : H) (fInit : NodeSpace V H)
    (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (hA3 : Assumption3 P x v) :
    let ℱ : Filtration ℕ mΩ :=
      rkhsFiltration x v (rkhs_eval_measurable_of_continuous_kernel hker hA3)
        (rkhs_noise_measurable_of_assumption3 hA3)
    Assumption4 P ℱ v → Assumption5 H →
    IsIIDRandomElemSeq P (inferInstance : TopologicalSpace (V → X)) (fun k ω i ↦ x k i ω) →
    IsIIDRandomElemSeq P (inferInstance : TopologicalSpace (V → ℝ)) (fun k ω i ↦ v k i ω) →
    Indep (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace (V → X)) (fun ω i ↦ x k i ω))
      (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace (V → ℝ)) (fun ω i ↦ v k i ω)) P →
    IsStrictlyPositive (bochnerExpect P fun ω ↦
      ∑ j : V, rkhsRankOne (rkhsSec H (x 0 j ω)) (rkhsSec H (x 0 j ω))) →
    IsMeanSquareConsistent P (rkhsIter A a b x (rkhsMeasurementSeq x f₀ v) fInit) f₀ ∧
      IsAlmostSurelyConsistent P (rkhsIter A a b x (rkhsMeasurementSeq x f₀ v) fInit) f₀ := by
  intro ℱ hA4 hA5 hX_iid hV_iid hXV_ind hpos_cov
  have : Nonempty V := hconn.nonempty
  obtain ⟨hN_pos, hN_strict, hrate⟩ :=
    rkhs_iid_covOp_properties hker hA3 hA5 hX_iid hV_iid hXV_ind hpos_cov
  obtain ⟨hmsc, hasc, _⟩ := corollary_vnlllleleeemmem hA hconn hc1 hc2 hc3 f₀ fInit hker hA3
    hA4 hA5 hN_pos hN_strict Nat.one_pos zero_lt_one (fun _ ↦ le_rfl) summable_zero hrate
  exact ⟨hmsc, hasc⟩

/-- Tarrès–Yao covariance operator identity (`ZLCL-arXiv-2026-3-30.tex` L1317–1323):
`(E[K_x ⊗ K_x](f))(y) = ∫ x', K(x', y) f(x') ∂μ_x`. -/
theorem rkhs_covOp_identity {Ω H X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace X]
    [RKHS ℝ H X ℝ] {P : Measure Ω} [IsProbabilityMeasure P]
    (hker : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2 1))
    (hA5 : Assumption5 H) {x : Ω → X} (hx : IsRandomElement P inferInstance x) (f : H) (y : X) :
    (bochnerExpect P (fun ω ↦ rkhsRankOne (rkhsSec H (x ω)) (rkhsSec H (x ω))) f) y =
      ∫ x', RKHS.kernel H x' y 1 * f x' ∂(elemDist P inferInstance x) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let CK : ℝ := sSup (Set.range fun z : X ↦ RKHS.kernel H z z 1)
  have hCK_le (z : X) : RKHS.kernel H z z 1 ≤ CK := le_csSup (assumption5_iff.mp hA5) ⟨z, rfl⟩
  let T : Ω → H →L[ℝ] H := fun ω ↦ rkhsRankOne (rkhsSec H (x ω)) (rkhsSec H (x ω))
  have hT_int : Integrable T P := (rkhs_rankOne_memLp hker hx hCK_le).integrable one_le_two
  let ev : (H →L[ℝ] H) →L[ℝ] ℝ := (RKHS.eval H y).comp (ContinuousLinearMap.apply ℝ H f)
  have hev : (bochnerExpect P T f) y = ∫ ω, (T ω f) y ∂P := by
    rw [bochnerExpect_apply]
    have heq := (ev.integral_comp_comm hT_int).symm
    dsimp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at heq
    simp_rw [RKHS.eval_apply] at heq
    exact heq
  have hker_sym (x' : X) : RKHS.kernel H y x' 1 = RKHS.kernel H x' y 1 := by
    rw [← rkhsSec_apply, ← inner_rkhsSec, real_inner_comm, inner_rkhsSec, rkhsSec_apply]
  have hpt (ω : Ω) : (T ω f) y = RKHS.kernel H (x ω) y 1 * f (x ω) := by
    simp only [T, rkhsRankOne_apply, inner_rkhsSec, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      rkhsSec_apply, hker_sym, mul_comm]
  rw [hev]
  simp_rw [hpt]
  have hf_cont : Continuous (f : X → ℝ) :=
    RKHS.continuous_of_continuous_kernel (continuous_kernel_of_continuous_one hker) f
  have hk_cont : Continuous (fun x' : X ↦ RKHS.kernel H x' y 1 * f x') :=
    (hker.comp (continuous_id.prodMk continuous_const)).mul hf_cont
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  rw [elemDist_def, MeasureTheory.integral_map (isRandomElement_iff.mp hx).1.aemeasurable
    hk_cont.stronglyMeasurable.aestronglyMeasurable]

end Section4

end Papers.arxiv_2303_11789
