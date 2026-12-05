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

public import Mathlib.Analysis.PSeries
public import Papers.arxiv_2303_01202.MinimalSystems

/-!
# Fusion Frames and Operators

Formalization of the first half of Section 5 (`Fusion frames and operators`) of *A Survey of Fusion
Frames in Hilbert Spaces* (`arXiv:2303.01202v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- Preliminary projection and closed-span operator lemmas (`norm_starProjection_le_self`,
  `starProjection_comp_adjoint_eq`, `map_topologicalClosure_span_le`,
  `map_topologicalClosure_span_eq_of_bijective`), the `ℓ²(ℕ)` strict-inclusion witness
  (`example_map_topologicalClosure_span_strict_lt`), minimality and completeness preservation
  (`isMinimalFamily_of_comp_clm`, `isMinimalFamily_comp_clm_iff_of_bijective`,
  `dense_span_comp_clm_of_denseRange`, `dense_span_comp_clm_iff_of_bijective`), and closedness of
  invertible operator images (`isClosed_map_of_bijective`,
  `hasOrthogonalProjection_map_of_bijective`).
- Fusion frames and fusion Riesz bases under bounded invertible and unitary operators
  (`loewner_fusionFrameCLM_map_of_bijective`, `isFusionFrameWithBounds_map_of_bijective`,
  `isFusionFrame_map_iff_of_bijective`, `isFusionFrameWithBounds_canonicalDualSubspaces`,
  `isFusionFrameWithBounds_map_unitary`, `fusionFrameCLM_map_unitary`,
  `isFusionRieszBasis_map_iff_of_bijective`).

## Source correspondence

Corresponds to the first half of Section 5 (`Fusion frames and operators`, `Main.tex:1164-1293`) of
`Main.tex` (`arXiv:2303.01202v1`):
- Lemma `\ref{fusionframeoplem}` and Eq. `\eqref{piTcomb}` (`starProjection_comp_adjoint_eq`)
- Lemma `\ref{techlemma2}` (`map_topologicalClosure_span_le`,
  `map_topologicalClosure_span_eq_of_bijective`)
- Example `\ref{techex}` (`example_map_topologicalClosure_span_strict_lt`)
- Corollary `\ref{techlemma3}` (`isMinimalFamily_of_comp_clm`,
  `isMinimalFamily_comp_clm_iff_of_bijective`, `dense_span_comp_clm_of_denseRange`,
  `dense_span_comp_clm_iff_of_bijective`)
- Corollary `\ref{techlemma}` (`isClosed_map_of_bijective`,
  `hasOrthogonalProjection_map_of_bijective`)
- Theorem `\ref{kate}` (`loewner_fusionFrameCLM_map_of_bijective`,
  `isFusionFrameWithBounds_map_of_bijective`)
- Corollary `\ref{3itemeq}` (`isFusionFrame_map_iff_of_bijective`)
- Corollary `\ref{canonicaldualfusion}` (`isFusionFrameWithBounds_canonicalDualSubspaces`)
- Corollary `\ref{surjappfu}` (`isFusionFrameWithBounds_map_unitary`,
  `fusionFrameCLM_map_unitary`)
- Theorem `\ref{3itemeqri}` (`isFusionRieszBasis_map_iff_of_bijective`)

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2303_01202

/-! ### Preliminary Operator and Subspace Lemmas -/

section PreliminaryLemmas

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- The topological closure of any submodule in a complete Hilbert space is complete. -/
instance instCompleteSpaceTopologicalClosure (S : Submodule 𝕜 H) :
    CompleteSpace ↥S.topologicalClosure :=
  S.isClosed_topologicalClosure.completeSpace_coe

omit [CompleteSpace H] in
/-- Orthogonal projections onto subspaces are norm-contractive: `‖W.starProjection x‖ ≤ ‖x‖`. -/
theorem norm_starProjection_le_self (W : Submodule 𝕜 H) [W.HasOrthogonalProjection]
    (x : H) : ‖W.starProjection x‖ ≤ ‖x‖ := by
  by_cases hp : W.starProjection x = 0
  · rw [hp, norm_zero]
    exact norm_nonneg x
  · have hpos : 0 < ‖W.starProjection x‖ := norm_pos_iff.mpr hp
    have hsq : ‖W.starProjection x‖ * ‖W.starProjection x‖ ≤ ‖W.starProjection x‖ * ‖x‖ := by
      calc ‖W.starProjection x‖ * ‖W.starProjection x‖
          = ‖W.starProjection x‖ ^ 2 := (sq _).symm
        _ = RCLike.re ⟪W.starProjection x, x⟫_𝕜 := by
            rw [W.re_inner_starProjection_eq_normSq x, ← Submodule.norm_coe,
              Submodule.coe_orthogonalProjectionOnto_apply]
        _ ≤ ‖⟪W.starProjection x, x⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖W.starProjection x‖ * ‖x‖ := norm_inner_le_norm _ _
    exact le_of_mul_le_mul_left hsq hpos

/-- Projection-adjoint absorption identity `π_V ∘ T^* = π_V ∘ T^* ∘ π_{\overline{T(V)}}` for any
closed subspace `V` of `H` and bounded operator `T : H →L[𝕜] H`. -/
theorem starProjection_comp_adjoint_eq (V : Submodule 𝕜 H) [V.HasOrthogonalProjection]
    (T : H →L[𝕜] H)
    [((Submodule.map T.toLinearMap V).topologicalClosure).HasOrthogonalProjection] :
    V.starProjection.comp T.adjoint =
      V.starProjection.comp
        (T.adjoint.comp ((Submodule.map T.toLinearMap V).topologicalClosure).starProjection) := by
  set W := (Submodule.map T.toLinearMap V).topologicalClosure
  ext f
  simp only [comp_apply]
  have hg_orth : f - W.starProjection f ∈ Wᗮ := W.sub_starProjection_mem_orthogonal f
  have hTadj_orth : T.adjoint (f - W.starProjection f) ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hTv : T v ∈ W :=
      Submodule.le_topologicalClosure (Submodule.map T.toLinearMap V) ⟨v, hv, rfl⟩
    rw [T.adjoint_inner_right]
    exact (Submodule.mem_orthogonal W _).mp hg_orth (T v) hTv
  have hzero : V.starProjection (T.adjoint (f - W.starProjection f)) = 0 :=
    V.starProjection_apply_eq_zero_iff.mpr hTadj_orth
  rw [map_sub, map_sub, sub_eq_zero] at hzero
  exact hzero

omit [CompleteSpace H] in
/-- For any bounded linear operator `U : H →L[𝕜] H` and any family `φ : I → H`,
`U(closure(span φ)) ⊆ closure(span(U ∘ φ))`. -/
theorem map_topologicalClosure_span_le (U : H →L[𝕜] H) (φ : I → H) :
    Submodule.map U.toLinearMap (Submodule.span 𝕜 (Set.range φ)).topologicalClosure ≤
      (Submodule.span 𝕜 (Set.range (U ∘ φ))).topologicalClosure := by
  set T := (Submodule.span 𝕜 (Set.range (U ∘ φ))).topologicalClosure
  rw [Submodule.map_le_iff_le_comap]
  have hcl : IsClosed ((Submodule.comap U.toLinearMap T : Submodule 𝕜 H) : Set H) :=
    (Submodule.span 𝕜 (Set.range (U ∘ φ))).isClosed_topologicalClosure.preimage U.continuous
  refine Submodule.topologicalClosure_minimal _ ?_ hcl
  rw [← Submodule.map_le_iff_le_comap, Submodule.map_span, ← Set.range_comp]
  exact Submodule.le_topologicalClosure _

private lemma comp_symm_boundedInverseEquiv {U : H →L[𝕜] H}
    (hbij : Function.Bijective U) (φ : I → H) :
    ((boundedInverseEquiv U hbij).symm : H →L[𝕜] H) ∘ (U ∘ φ) = φ :=
  funext fun i ↦ by
    change (boundedInverseEquiv U hbij).symm (U (φ i)) = φ i
    rw [← boundedInverseEquiv_apply U hbij (φ i), (boundedInverseEquiv U hbij).symm_apply_apply]

/-- If `U : H →L[𝕜] H` is bounded and bijective, then
`U(closure(span φ)) = closure(span(U ∘ φ))`. -/
theorem map_topologicalClosure_span_eq_of_bijective {U : H →L[𝕜] H}
    (hbij : Function.Bijective U) (φ : I → H) :
    Submodule.map U.toLinearMap (Submodule.span 𝕜 (Set.range φ)).topologicalClosure =
      (Submodule.span 𝕜 (Set.range (U ∘ φ))).topologicalClosure := by
  refine le_antisymm (map_topologicalClosure_span_le U φ) ?_
  let e : H ≃L[𝕜] H := boundedInverseEquiv U hbij
  let Uinv : H →L[𝕜] H := (e.symm : H →L[𝕜] H)
  have hle := map_topologicalClosure_span_le Uinv (U ∘ φ)
  rw [comp_symm_boundedInverseEquiv hbij φ] at hle
  rintro x hx
  have hmem : Uinv x ∈ (Submodule.span 𝕜 (Set.range φ)).topologicalClosure :=
    hle ⟨x, hx, rfl⟩
  refine ⟨Uinv x, hmem, ?_⟩
  change U (e.symm x) = x
  rw [← boundedInverseEquiv_apply U hbij (e.symm x), e.apply_symm_apply]

omit [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] in
/-- Concrete witness on `ℓ²(ℕ, 𝕜)` showing that the reverse inclusion in
`map_topologicalClosure_span_le` fails when `U` is not bijective: with
`φ_i = (i + 1)^{-1/2} e_i` and `(U a)_n = (n + 1)^{-1/2} a_n`, one has `‖U‖ = 1`,
`((n + 1)⁻¹)_n ∈ closure(span(U ∘ φ))`, and `((n + 1)⁻¹)_n ∉ U(closure(span φ))` (in fact
`((n + 1)⁻¹)_n ∉ range U`, so `U` is not surjective). -/
theorem example_map_topologicalClosure_span_strict_lt :
    ∃ (U : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2)
      (φ : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2) (y : lp (fun _ : ℕ ↦ 𝕜) 2),
      ‖U‖ = 1 ∧
      (∀ i : ℕ, φ i = lp.single 2 i (((Real.sqrt (i + 1 : ℝ))⁻¹ : ℝ) : 𝕜)) ∧
      (∀ i : ℕ, U (φ i) = lp.single 2 i (((i + 1 : ℝ)⁻¹ : ℝ) : 𝕜)) ∧
      HasSum (U ∘ φ) y ∧
      y ∈ (Submodule.span 𝕜 (Set.range (U ∘ φ))).topologicalClosure ∧
      y ∉ Submodule.map U.toLinearMap (Submodule.span 𝕜 (Set.range φ)).topologicalClosure ∧
      ¬ Function.Surjective U := by
  have hpos : ∀ n : ℕ, 0 < (n + 1 : ℝ) := fun n ↦ by positivity
  have hsqrt_ge : ∀ n : ℕ, 1 ≤ Real.sqrt (n + 1 : ℝ) := fun n ↦
    Real.one_le_sqrt.mpr (by exact_mod_cast Nat.le_add_left 1 n)
  have hinv_le : ∀ n : ℕ, (Real.sqrt (n + 1 : ℝ))⁻¹ ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (hsqrt_ge n)
  have hinv_pos : ∀ n : ℕ, 0 < (Real.sqrt (n + 1 : ℝ))⁻¹ := fun n ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (hpos n))
  have hUsumm : ∀ a : lp (fun _ : ℕ ↦ 𝕜) 2,
      Summable (fun n : ℕ ↦ ‖(((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) : 𝕜) * a n‖ ^ 2) := fun a ↦ by
    have ha : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2) :=
      InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp (lp.memℓp a)
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) ha
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (hinv_pos n), mul_pow]
    have hsq_le : ((Real.sqrt (n + 1 : ℝ))⁻¹) ^ 2 ≤ 1 := by
      calc ((Real.sqrt (n + 1 : ℝ))⁻¹) ^ 2 ≤ 1 ^ 2 :=
            pow_le_pow_left₀ (hinv_pos n).le (hinv_le n) 2
        _ = 1 := one_pow 2
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq_le (sq_nonneg ‖a n‖)
  let Ulin : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    { toFun := fun a ↦ InnerProductSpace.lpOfSummableNormSq (hUsumm a)
      map_add' := fun a b ↦ by
        ext n
        simp only [lp.coeFn_add, Pi.add_apply, InnerProductSpace.lpOfSummableNormSq_apply, mul_add]
      map_smul' := fun c a ↦ by
        ext n
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          InnerProductSpace.lpOfSummableNormSq_apply]
        ring }
  have hUbound : ∀ a : lp (fun _ : ℕ ↦ 𝕜) 2, ‖Ulin a‖ ≤ 1 * ‖a‖ := fun a ↦ by
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg (Ulin a)), ← Real.sqrt_sq (norm_nonneg a)]
    refine Real.sqrt_le_sqrt ?_
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hn1 := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (Ulin a)
    have hn2 := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) a
    rw [h2, Real.rpow_two] at hn1 hn2
    have htsum1 : ‖Ulin a‖ ^ 2 =
        ∑' n : ℕ, ‖(((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) : 𝕜) * a n‖ ^ 2 :=
      hn1.trans (tsum_congr fun n ↦ (Real.rpow_two _).trans
        (congrArg (fun z : 𝕜 ↦ ‖z‖ ^ 2)
          (InnerProductSpace.lpOfSummableNormSq_apply (hUsumm a) n)))
    have htsum2 : (∑' i : ℕ, ‖a i‖ ^ 2) = ‖a‖ ^ 2 :=
      (tsum_congr fun i ↦ (Real.rpow_two _).symm).trans hn2.symm
    rw [htsum1, ← htsum2]
    refine (hUsumm a).tsum_le_tsum (fun n ↦ ?_)
      (InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp (lp.memℓp a))
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (hinv_pos n), mul_pow]
    have hsq_le : ((Real.sqrt (n + 1 : ℝ))⁻¹) ^ 2 ≤ 1 := by
      calc ((Real.sqrt (n + 1 : ℝ))⁻¹) ^ 2 ≤ 1 ^ 2 :=
            pow_le_pow_left₀ (hinv_pos n).le (hinv_le n) 2
        _ = 1 := one_pow 2
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq_le (sq_nonneg ‖a n‖)
  let U : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 := Ulin.mkContinuous 1 hUbound
  have hU_apply : ∀ (a : lp (fun _ : ℕ ↦ 𝕜) 2) (n : ℕ),
      (U a) n = (((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) : 𝕜) * a n := fun a n ↦
    InnerProductSpace.lpOfSummableNormSq_apply (hUsumm a) n
  have hUnorm : ‖U‖ = 1 := by
    refine le_antisymm (Ulin.mkContinuous_norm_le zero_le_one hUbound) ?_
    let e0 : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single 2 0 1
    have he0_eq : U e0 = e0 := by
      ext n
      rw [hU_apply]
      by_cases hn : n = 0
      · subst hn
        simp [e0]
      · simp [e0, Pi.single_eq_of_ne hn]
    have he0_norm : ‖e0‖ = 1 := by simp [e0, lp.norm_single]
    have hle := U.le_opNorm e0
    rw [he0_eq, he0_norm, mul_one] at hle
    exact hle
  let φ : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 :=
    fun i ↦ lp.single 2 i (((Real.sqrt (i + 1 : ℝ))⁻¹ : ℝ) : 𝕜)
  have hUφ : ∀ i : ℕ, U (φ i) = lp.single 2 i (((i + 1 : ℝ)⁻¹ : ℝ) : 𝕜) := fun i ↦ by
    ext n
    rw [hU_apply]
    simp only [φ, lp.coeFn_single]
    by_cases hni : n = i
    · subst hni
      simp only [Pi.single_eq_same, ← RCLike.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (hpos n).le]
    · simp [Pi.single_eq_of_ne hni]
  have hysumm : Summable (fun n : ℕ ↦ ‖(((n + 1 : ℝ)⁻¹ : ℝ) : 𝕜)‖ ^ 2) := by
    have hp2 : Summable (fun n : ℕ ↦ (((n : ℝ) ^ (2 : ℕ))⁻¹ : ℝ)) :=
      (Real.summable_nat_pow_inv (p := 2)).mpr one_lt_two
    have hshift := hp2.comp_injective Nat.succ_injective
    refine hshift.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_succ, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.mpr (hpos n)), inv_pow]
  let y : lp (fun _ : ℕ ↦ 𝕜) 2 := InnerProductSpace.lpOfSummableNormSq hysumm
  have hy_apply : ∀ n : ℕ, y n = (((n + 1 : ℝ)⁻¹ : ℝ) : 𝕜) := fun n ↦
    InnerProductSpace.lpOfSummableNormSq_apply hysumm n
  have hHasSum : HasSum (U ∘ φ) y := by
    have hs := lp.hasSum_single (E := fun _ : ℕ ↦ 𝕜) (p := 2) (by norm_num) y
    refine hs.congr_fun fun i ↦ ?_
    rw [Function.comp_apply, hUφ i, hy_apply i]
  have hy_mem : y ∈ (Submodule.span 𝕜 (Set.range (U ∘ φ))).topologicalClosure := by
    refine (Submodule.span 𝕜 (Set.range (U ∘ φ))).isClosed_topologicalClosure.mem_of_tendsto
      hHasSum (Eventually.of_forall fun s ↦ ?_)
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  have hy_not_range : y ∉ Set.range U := by
    rintro ⟨a, ha⟩
    have ha_val : ∀ n : ℕ, a n = (((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) : 𝕜) := fun n ↦ by
      have hn := congr_arg (fun z : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ z n) ha
      rw [hU_apply, hy_apply] at hn
      have hsq_ne : (((Real.sqrt (n + 1 : ℝ)) : ℝ) : 𝕜) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (hpos n)).ne'
      have hmul := congr_arg ((((Real.sqrt (n + 1 : ℝ)) : ℝ) : 𝕜) * ·) hn
      dsimp only at hmul
      have hlhs : (((Real.sqrt (n + 1 : ℝ)) : ℝ) : 𝕜) *
          ((((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) : 𝕜) * a n) = a n := by
        rw [← mul_assoc, ← RCLike.ofReal_mul,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos n)).ne', RCLike.ofReal_one, one_mul]
      have hrhs : (((Real.sqrt (n + 1 : ℝ)) : ℝ) : 𝕜) * (((n + 1 : ℝ)⁻¹ : ℝ) : 𝕜) =
          (((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) : 𝕜) := by
        rw [← RCLike.ofReal_mul]
        congr 1
        have hinv_sq : (n + 1 : ℝ)⁻¹ =
            (Real.sqrt (n + 1 : ℝ))⁻¹ * (Real.sqrt (n + 1 : ℝ))⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (hpos n).le]
        rw [hinv_sq, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos n)).ne', one_mul]
      rwa [hlhs, hrhs] at hmul
    have ha_summ : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2) :=
      InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp (lp.memℓp a)
    have hharm_shift : Summable (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) := by
      refine ha_summ.congr fun n ↦ ?_
      rw [ha_val n, RCLike.norm_ofReal, abs_of_pos (hinv_pos n), inv_pow,
        Real.sq_sqrt (hpos n).le]
    have hharm : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (1 : ℕ))⁻¹) := by
      have hs0 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hharm_shift
      have hs1 := (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).mp hs0
      simpa only [pow_one] using hs1
    have hlt : 1 < (1 : ℕ) := (Real.summable_nat_pow_inv (p := 1)).mp hharm
    omega
  have hy_not_map : y ∉ Submodule.map U.toLinearMap
      (Submodule.span 𝕜 (Set.range φ)).topologicalClosure :=
    fun ⟨x, _, hUx⟩ ↦ hy_not_range ⟨x, hUx⟩
  have hnot_surj : ¬ Function.Surjective U := fun hsurj ↦ hy_not_range (hsurj y)
  exact ⟨U, φ, y, hUnorm, fun _ ↦ rfl, hUφ, hHasSum, hy_mem, hy_not_map, hnot_surj⟩

omit [CompleteSpace H] in
/-- If `U ∘ φ` is minimal in `H` for `U : H →L[𝕜] H`, then `φ` is minimal in `H`. -/
theorem isMinimalFamily_of_comp_clm {U : H →L[𝕜] H} {φ : I → H}
    (hmin : InnerProductSpace.IsMinimalFamily 𝕜 (U ∘ φ)) :
    InnerProductSpace.IsMinimalFamily 𝕜 φ := by
  rw [InnerProductSpace.isMinimalFamily_iff] at hmin ⊢
  intro m hm
  let ψ : {j : I // j ≠ m} → H := fun j ↦ φ j.1
  have hrange_ψ : Set.range ψ = φ '' {j : I | j ≠ m} := by
    ext x
    simp [ψ]
  have hrange_Uψ : Set.range (U ∘ ψ) = (U ∘ φ) '' {j : I | j ≠ m} := by
    ext x
    simp [ψ]
  rw [← hrange_ψ] at hm
  have hUm : (U ∘ φ) m ∈ (Submodule.span 𝕜 ((U ∘ φ) '' {j : I | j ≠ m})).topologicalClosure := by
    rw [← hrange_Uψ]
    exact map_topologicalClosure_span_le U ψ ⟨φ m, hm, rfl⟩
  exact hmin m hUm

/-- When `U : H →L[𝕜] H` is bijective, `U ∘ φ` is minimal if and only if `φ` is minimal. -/
theorem isMinimalFamily_comp_clm_iff_of_bijective {U : H →L[𝕜] H}
    (hbij : Function.Bijective U) (φ : I → H) :
    InnerProductSpace.IsMinimalFamily 𝕜 (U ∘ φ) ↔ InnerProductSpace.IsMinimalFamily 𝕜 φ := by
  refine ⟨isMinimalFamily_of_comp_clm, fun hmin ↦ ?_⟩
  rw [← comp_symm_boundedInverseEquiv hbij φ] at hmin
  exact isMinimalFamily_of_comp_clm hmin

omit [CompleteSpace H] in
/-- If `φ : I → H` is complete (`closure(span φ) = ⊤`) and `U : H →L[𝕜] H` has dense range, then
`U ∘ φ` is complete (`closure(span(U ∘ φ)) = ⊤`). -/
theorem dense_span_comp_clm_of_denseRange {U : H →L[𝕜] H} (hU : DenseRange U) {φ : I → H}
    (hφ : (Submodule.span 𝕜 (Set.range φ)).topologicalClosure = ⊤) :
    (Submodule.span 𝕜 (Set.range (U ∘ φ))).topologicalClosure = ⊤ := by
  set T := (Submodule.span 𝕜 (Set.range (U ∘ φ))).topologicalClosure
  have hrng : Set.range U ⊆ (T : Set H) := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ (Submodule.span 𝕜 (Set.range φ)).topologicalClosure := by
      rw [hφ]; exact Submodule.mem_top
    exact map_topologicalClosure_span_le U φ ⟨x, hx, rfl⟩
  have hcl : closure (Set.range U) ⊆ (T : Set H) :=
    closure_minimal hrng (Submodule.span 𝕜 (Set.range (U ∘ φ))).isClosed_topologicalClosure
  rw [hU.closure_range] at hcl
  rw [eq_top_iff]
  intro y _
  exact hcl (Set.mem_univ y)

/-- When `U : H →L[𝕜] H` is bijective, `U ∘ φ` is complete if and only if `φ` is complete. -/
theorem dense_span_comp_clm_iff_of_bijective {U : H →L[𝕜] H} (hbij : Function.Bijective U)
    (φ : I → H) :
    (Submodule.span 𝕜 (Set.range (U ∘ φ))).topologicalClosure = ⊤ ↔
      (Submodule.span 𝕜 (Set.range φ)).topologicalClosure = ⊤ := by
  refine ⟨fun hUφ ↦ ?_, dense_span_comp_clm_of_denseRange hbij.2.denseRange⟩
  rw [← comp_symm_boundedInverseEquiv hbij φ]
  exact dense_span_comp_clm_of_denseRange (boundedInverseEquiv U hbij).symm.surjective.denseRange
    hUφ

/-- If `V` is a closed subspace of `H` and `U : H →L[𝕜] H` is bounded and bijective, then
`U(V)` is a closed subspace of `H`. -/
theorem isClosed_map_of_bijective {V : Submodule 𝕜 H} (hV : IsClosed (V : Set H))
    {U : H →L[𝕜] H} (hbij : Function.Bijective U) :
    IsClosed ((Submodule.map U.toLinearMap V : Submodule 𝕜 H) : Set H) := by
  let e : H ≃L[𝕜] H := boundedInverseEquiv U hbij
  have hset : ((Submodule.map U.toLinearMap V : Submodule 𝕜 H) : Set H) =
      e.symm ⁻¹' (V : Set H) := by
    ext y
    simp only [SetLike.mem_coe, Submodule.mem_map, coe_coe, Set.mem_preimage]
    refine ⟨fun ⟨x, hx, hUx⟩ ↦ ?_, fun hy ↦ ⟨e.symm y, hy, ?_⟩⟩
    · subst hUx
      rw [← boundedInverseEquiv_apply U hbij x, e.symm_apply_apply]
      exact hx
    · rw [← boundedInverseEquiv_apply U hbij (e.symm y), e.apply_symm_apply]
  rw [hset]
  exact hV.preimage e.symm.continuous

/-- Orthogonal projection instance for `U(V)` when `V` has an orthogonal projection and
`U : H →L[𝕜] H` is bounded and bijective. -/
theorem hasOrthogonalProjection_map_of_bijective (V : Submodule 𝕜 H) [V.HasOrthogonalProjection]
    {U : H →L[𝕜] H} (hbij : Function.Bijective U) :
    (Submodule.map U.toLinearMap V).HasOrthogonalProjection :=
  have hV_closed : IsClosed (V : Set H) := by
    rw [← V.range_starProjection]
    exact V.isIdempotentElem_starProjection.isClosed_range
  have : CompleteSpace ↥(Submodule.map U.toLinearMap V) :=
    (isClosed_map_of_bijective hV_closed hbij).completeSpace_coe
  inferInstance

end PreliminaryLemmas

/-! ### Fusion Frames and Fusion Riesz Bases Under Invertible and Unitary Operators -/

section InvertibleAndUnitaryOperators

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

omit [CompleteSpace H] in
private lemma opNorm_pos_of_bijective [Nontrivial H] {U : H →L[𝕜] H}
    (hbij : Function.Bijective U) : 0 < ‖U‖ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hUx : U x ≠ 0 := fun h0 ↦ hx (hbij.1 (h0.trans (map_zero U).symm))
  have hpos : 0 < ‖U x‖ := norm_pos_iff.mpr hUx
  have hle : ‖U x‖ ≤ ‖U‖ * ‖x‖ := U.le_opNorm x
  by_contra hnp
  have h0 : ‖U‖ = 0 := le_antisymm (not_lt.mp hnp) (norm_nonneg U)
  rw [h0, zero_mul] at hle
  linarith

private lemma map_inv_map_eq_self {U : H →L[𝕜] H} (hbij : Function.Bijective U)
    (V : Submodule 𝕜 H) :
    Submodule.map ((boundedInverseEquiv U hbij).symm : H →L[𝕜] H).toLinearMap
      (Submodule.map U.toLinearMap V) = V := by
  let e := boundedInverseEquiv U hbij
  ext x
  simp only [Submodule.mem_map, coe_coe]
  refine ⟨fun ⟨_, ⟨v, hv, rfl⟩, hy⟩ ↦ ?_, fun hx ↦ ⟨U x, ⟨x, hx, rfl⟩, ?_⟩⟩
  · rw [ContinuousLinearEquiv.coe_coe, ← boundedInverseEquiv_apply U hbij v,
      e.symm_apply_apply] at hy
    rwa [← hy]
  · rw [ContinuousLinearEquiv.coe_coe, ← boundedInverseEquiv_apply U hbij x, e.symm_apply_apply]

omit [CompleteSpace H] in
private lemma topologicalClosure_eq_of_hasOrthogonalProjection (W : Submodule 𝕜 H)
    [W.HasOrthogonalProjection] : W.topologicalClosure = W := by
  have hcl : IsClosed (W : Set H) := by
    rw [← W.range_starProjection]
    exact W.isIdempotentElem_starProjection.isClosed_range
  exact SetLike.ext' hcl.closure_eq

omit [CompleteSpace H] in
/-- Squared norm identity `‖fusionGFamily V v i f‖ ^ 2 = v i ^ 2 * ‖(V i).starProjection f‖ ^ 2`. -/
theorem norm_fusionGFamily_apply_sq_op (V : I → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ) (i : I) (f : H) :
    ‖FusionFrame.fusionGFamily V v i f‖ ^ 2 = v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 := by
  rw [FusionFrame.fusionGFamily_apply, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]

omit [CompleteSpace H] in
private lemma starProjection_eq_of_eq {A B : Submodule 𝕜 H}
    [hA : A.HasOrthogonalProjection] [hB : B.HasOrthogonalProjection] (h : A = B) :
    A.starProjection = B.starProjection := by
  subst h
  obtain rfl : hA = hB := Subsingleton.elim _ _
  rfl

omit [CompleteSpace H] in
private lemma isFusionFrameWithBounds_congr_subspaces
    {V₁ V₂ : I → Submodule 𝕜 H} [h1 : ∀ i, (V₁ i).HasOrthogonalProjection]
    [h2 : ∀ i, (V₂ i).HasOrthogonalProjection] {v : I → ℝ} {A B : ℝ}
    (hV : V₁ = V₂) (hf : IsFusionFrameWithBounds V₁ v A B) :
    IsFusionFrameWithBounds V₂ v A B := by
  subst hV
  obtain rfl : h1 = h2 := Subsingleton.elim _ _
  exact hf

omit [CompleteSpace H] in
private lemma isFusionRieszBasis_congr_subspaces
    {V₁ V₂ : I → Submodule 𝕜 H} {v : I → ℝ}
    (hV : V₁ = V₂) (hf : IsFusionRieszBasis V₁ v) :
    IsFusionRieszBasis V₂ v := by
  subst hV
  exact hf

omit [CompleteSpace H] in
private lemma starProjection_map_unitary (V : Submodule 𝕜 H) [V.HasOrthogonalProjection]
    (U : H ≃ₗᵢ[𝕜] H)
    [(Submodule.map U.toLinearIsometry.toContinuousLinearMap.toLinearMap
      V).HasOrthogonalProjection] (f : H) :
    (Submodule.map U.toLinearIsometry.toContinuousLinearMap.toLinearMap V).starProjection f =
      U (V.starProjection (U.symm f)) := by
  have hmem : U (V.starProjection (U.symm f)) ∈
      Submodule.map U.toLinearIsometry.toContinuousLinearMap.toLinearMap V :=
    ⟨V.starProjection (U.symm f), V.starProjection_apply_mem _, rfl⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_
  rintro _ ⟨u, hu, rfl⟩
  change ⟪f - U (V.starProjection (U.symm f)), U u⟫_𝕜 = 0
  have hsub : f - U (V.starProjection (U.symm f)) =
      U (U.symm f - V.starProjection (U.symm f)) := by
    rw [map_sub, U.apply_symm_apply]
  rw [hsub, U.inner_map_map]
  exact inner_eq_zero_symm.mp
    ((Submodule.mem_orthogonal V _).mp (V.sub_starProjection_mem_orthogonal (U.symm f)) u hu)

/-- For a fusion frame `(V, v)` and bounded bijective `U : H →L[𝕜] H` on a nontrivial Hilbert
space `H`, `(U(V_i), v_i)` is a Bessel fusion sequence whose fusion frame operator `S_{UV}`
satisfies the two-sided Loewner sandwich
`(‖U‖ ^ 2)⁻¹ • (U ∘L S_V ∘L U.adjoint) ≤ S_{UV} ∧
S_{UV} ≤ ‖U⁻¹‖ ^ 2 • (U ∘L S_V ∘L U.adjoint)`. -/
theorem loewner_fusionFrameCLM_map_of_bijective [Nontrivial H]
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {A_V B_V : ℝ}
    (hV : IsFusionFrameWithBounds V v A_V B_V) {U : H →L[𝕜] H} (hbij : Function.Bijective U)
    [∀ i, (Submodule.map U.toLinearMap (V i)).HasOrthogonalProjection] :
    let Uinv : H →L[𝕜] H := ((boundedInverseEquiv U hbij).symm : H →L[𝕜] H)
    let W : I → Submodule 𝕜 H := fun i ↦ Submodule.map U.toLinearMap (V i)
    IsBesselFusionSeq W v ∧
      (((‖U‖ ^ 2)⁻¹ : ℝ) : 𝕜) • (U.comp ((fusionFrameCLM V v).comp U.adjoint)) ≤
        fusionFrameCLM W v ∧
      fusionFrameCLM W v ≤
        ((‖Uinv‖ ^ 2 : ℝ) : 𝕜) • (U.comp ((fusionFrameCLM V v).comp U.adjoint)) := by
  let e : H ≃L[𝕜] H := boundedInverseEquiv U hbij
  let Uinv : H →L[𝕜] H := (e.symm : H →L[𝕜] H)
  let W : I → Submodule 𝕜 H := fun i ↦ Submodule.map U.toLinearMap (V i)
  have hUnorm_pos : 0 < ‖U‖ := opNorm_pos_of_bijective hbij
  have hUinv_pos : 0 < ‖Uinv‖ := opNorm_pos_of_bijective e.symm.bijective
  have hU_Uinv : U.comp Uinv = 1 := by
    ext f
    change U (e.symm f) = f
    rw [← boundedInverseEquiv_apply U hbij (e.symm f), e.apply_symm_apply]
  have hUinv_adj_U_adj : Uinv.adjoint.comp U.adjoint = 1 := by
    rw [← adjoint_comp, hU_Uinv, adjoint_one]
  have hW_proj_le : ∀ (i : I) (f : H),
      ‖(W i).starProjection f‖ ^ 2 ≤
        ‖Uinv‖ ^ 2 * ‖(V i).starProjection (U.adjoint f)‖ ^ 2 := fun i f ↦ by
    have htc_V : (Submodule.map Uinv.toLinearMap (W i)).topologicalClosure = V i := by
      rw [map_inv_map_eq_self hbij (V i), topologicalClosure_eq_of_hasOrthogonalProjection]
    have habs := DFunLike.congr_fun (starProjection_comp_adjoint_eq (W i) Uinv) (U.adjoint f)
    simp only [comp_apply] at habs
    have hUinvU : Uinv.adjoint (U.adjoint f) = f :=
      DFunLike.congr_fun hUinv_adj_U_adj f
    have hproj_eq : ((Submodule.map Uinv.toLinearMap (W i)).topologicalClosure).starProjection
        (U.adjoint f) = (V i).starProjection (U.adjoint f) :=
      DFunLike.congr_fun (starProjection_eq_of_eq htc_V) (U.adjoint f)
    rw [hUinvU, hproj_eq] at habs
    have hn : ‖(W i).starProjection f‖ ≤ ‖Uinv‖ * ‖(V i).starProjection (U.adjoint f)‖ := by
      calc ‖(W i).starProjection f‖
          = ‖(W i).starProjection (Uinv.adjoint ((V i).starProjection (U.adjoint f)))‖ := by
            rw [habs]
        _ ≤ ‖Uinv.adjoint ((V i).starProjection (U.adjoint f))‖ :=
            norm_starProjection_le_self (W i) _
        _ ≤ ‖Uinv.adjoint‖ * ‖(V i).starProjection (U.adjoint f)‖ := Uinv.adjoint.le_opNorm _
        _ = ‖Uinv‖ * ‖(V i).starProjection (U.adjoint f)‖ := by
            rw [LinearIsometryEquiv.norm_map]
    calc ‖(W i).starProjection f‖ ^ 2
        ≤ (‖Uinv‖ * ‖(V i).starProjection (U.adjoint f)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = ‖Uinv‖ ^ 2 * ‖(V i).starProjection (U.adjoint f)‖ ^ 2 := mul_pow _ _ 2
  have hV_proj_le : ∀ (i : I) (f : H),
      ‖(V i).starProjection (U.adjoint f)‖ ^ 2 ≤
        ‖U‖ ^ 2 * ‖(W i).starProjection f‖ ^ 2 := fun i f ↦ by
    have htc_W : (Submodule.map U.toLinearMap (V i)).topologicalClosure = W i :=
      topologicalClosure_eq_of_hasOrthogonalProjection (W i)
    have habs := DFunLike.congr_fun (starProjection_comp_adjoint_eq (V i) U) f
    simp only [comp_apply] at habs
    have hproj_eq : ((Submodule.map U.toLinearMap (V i)).topologicalClosure).starProjection f =
        (W i).starProjection f :=
      DFunLike.congr_fun (starProjection_eq_of_eq htc_W) f
    rw [hproj_eq] at habs
    have hn : ‖(V i).starProjection (U.adjoint f)‖ ≤ ‖U‖ * ‖(W i).starProjection f‖ := by
      calc ‖(V i).starProjection (U.adjoint f)‖
          = ‖(V i).starProjection (U.adjoint ((W i).starProjection f))‖ := by rw [habs]
        _ ≤ ‖U.adjoint ((W i).starProjection f)‖ := norm_starProjection_le_self (V i) _
        _ ≤ ‖U.adjoint‖ * ‖(W i).starProjection f‖ := U.adjoint.le_opNorm _
        _ = ‖U‖ * ‖(W i).starProjection f‖ := by rw [LinearIsometryEquiv.norm_map]
    calc ‖(V i).starProjection (U.adjoint f)‖ ^ 2
        ≤ (‖U‖ * ‖(W i).starProjection f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = ‖U‖ ^ 2 * ‖(W i).starProjection f‖ ^ 2 := mul_pow _ _ 2
  have hBessW : IsBesselFusionSeqWithBound W v (B_V * ‖Uinv‖ ^ 2 * ‖U‖ ^ 2) := by
    have hBpos : 0 < B_V * ‖Uinv‖ ^ 2 * ‖U‖ ^ 2 :=
      mul_pos (mul_pos hV.upper_pos (sq_pos_of_pos hUinv_pos)) (sq_pos_of_pos hUnorm_pos)
    refine isBesselFusionSeqWithBound_iff.mpr
      ⟨hBpos, hV.weight_pos, InnerProductSpace.isGBesselWithBound_iff.mpr ⟨hBpos.le, fun f ↦ ?_⟩⟩
    have hVsumm := hV.isGFrameWithBounds.summable (U.adjoint f)
    have hWle : ∀ i : I, ‖FusionFrame.fusionGFamily W v i f‖ ^ 2 ≤
        ‖Uinv‖ ^ 2 * ‖FusionFrame.fusionGFamily V v i (U.adjoint f)‖ ^ 2 := fun i ↦ by
      rw [norm_fusionGFamily_apply_sq_op, norm_fusionGFamily_apply_sq_op]
      calc v i ^ 2 * ‖(W i).starProjection f‖ ^ 2
          ≤ v i ^ 2 * (‖Uinv‖ ^ 2 * ‖(V i).starProjection (U.adjoint f)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hW_proj_le i f) (sq_nonneg _)
        _ = ‖Uinv‖ ^ 2 * (v i ^ 2 * ‖(V i).starProjection (U.adjoint f)‖ ^ 2) := by ring
    have hWsumm : Summable (fun i : I ↦ ‖FusionFrame.fusionGFamily W v i f‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hWle (hVsumm.mul_left _)
    refine ⟨hWsumm, ?_⟩
    calc (∑' i, ‖FusionFrame.fusionGFamily W v i f‖ ^ 2)
        ≤ ∑' i, ‖Uinv‖ ^ 2 * ‖FusionFrame.fusionGFamily V v i (U.adjoint f)‖ ^ 2 :=
          hWsumm.tsum_le_tsum hWle (hVsumm.mul_left _)
      _ = ‖Uinv‖ ^ 2 * ∑' i, ‖FusionFrame.fusionGFamily V v i (U.adjoint f)‖ ^ 2 := tsum_mul_left
      _ ≤ ‖Uinv‖ ^ 2 * (B_V * ‖U.adjoint f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hV.isGFrameWithBounds.le_upper (U.adjoint f)) (sq_nonneg _)
      _ ≤ ‖Uinv‖ ^ 2 * (B_V * (‖U.adjoint‖ * ‖f‖) ^ 2) := by
          gcongr
          · exact hV.upper_pos.le
          · exact U.adjoint.le_opNorm f
      _ = B_V * ‖Uinv‖ ^ 2 * ‖U‖ ^ 2 * ‖f‖ ^ 2 := by
          rw [LinearIsometryEquiv.norm_map]
          ring
  let M_USU : H →L[𝕜] H := U.comp ((fusionFrameCLM V v).comp U.adjoint)
  have hsa_USU : IsSelfAdjoint M_USU := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_comp, adjoint_comp,
      adjoint_adjoint, (isSelfAdjoint_fusionFrameCLM V v).adjoint_eq, comp_assoc]
  have hsa_smul (c : ℝ) : IsSelfAdjoint ((c : 𝕜) • M_USU) := by
    rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, hsa_USU.star_eq]
  have hre_USU (f : H) : RCLike.re ⟪M_USU f, f⟫_𝕜 =
      ∑' i, ‖FusionFrame.fusionGFamily V v i (U.adjoint f)‖ ^ 2 := by
    dsimp only [M_USU]
    rw [comp_apply, comp_apply, ← U.adjoint_inner_right, fusionFrameCLM_def,
      InnerProductSpace.re_inner_gFrameCLM_self hV.isGFrameWithBounds.isGBessel]
  have hre_W (f : H) : RCLike.re ⟪fusionFrameCLM W v f, f⟫_𝕜 =
      ∑' i, ‖FusionFrame.fusionGFamily W v i f‖ ^ 2 := by
    rw [fusionFrameCLM_def,
      InnerProductSpace.re_inner_gFrameCLM_self hBessW.isGBesselWithBound.isGBessel]
  refine ⟨isBesselFusionSeq_iff.mpr ⟨_, hBessW⟩, ?_, ?_⟩
  · rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨(isSelfAdjoint_fusionFrameCLM W v).sub (hsa_smul _), fun f ↦ ?_⟩
    rw [reApplyInnerSelf_apply, sub_apply, smul_apply, inner_sub_left, inner_smul_left,
      RCLike.conj_ofReal, map_sub, RCLike.re_ofReal_mul, hre_W f, hre_USU f, sub_nonneg]
    have hVsumm := hV.isGFrameWithBounds.summable (U.adjoint f)
    have hWsumm := hBessW.isGBesselWithBound.summable f
    have hle_sum : (∑' i, ‖FusionFrame.fusionGFamily V v i (U.adjoint f)‖ ^ 2) ≤
        ‖U‖ ^ 2 * ∑' i, ‖FusionFrame.fusionGFamily W v i f‖ ^ 2 := by
      rw [← tsum_mul_left]
      refine hVsumm.tsum_le_tsum (fun i ↦ ?_) (hWsumm.mul_left _)
      rw [norm_fusionGFamily_apply_sq_op, norm_fusionGFamily_apply_sq_op]
      calc v i ^ 2 * ‖(V i).starProjection (U.adjoint f)‖ ^ 2
          ≤ v i ^ 2 * (‖U‖ ^ 2 * ‖(W i).starProjection f‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hV_proj_le i f) (sq_nonneg _)
        _ = ‖U‖ ^ 2 * (v i ^ 2 * ‖(W i).starProjection f‖ ^ 2) := by ring
    exact (inv_mul_le_iff₀ (sq_pos_of_pos hUnorm_pos)).mpr hle_sum
  · rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨(hsa_smul _).sub (isSelfAdjoint_fusionFrameCLM W v), fun f ↦ ?_⟩
    rw [reApplyInnerSelf_apply, sub_apply, smul_apply, inner_sub_left, inner_smul_left,
      RCLike.conj_ofReal, map_sub, RCLike.re_ofReal_mul, hre_W f, hre_USU f, sub_nonneg,
      ← tsum_mul_left]
    have hVsumm := hV.isGFrameWithBounds.summable (U.adjoint f)
    have hWsumm := hBessW.isGBesselWithBound.summable f
    refine hWsumm.tsum_le_tsum (fun i ↦ ?_) (hVsumm.mul_left _)
    rw [norm_fusionGFamily_apply_sq_op, norm_fusionGFamily_apply_sq_op]
    calc v i ^ 2 * ‖(W i).starProjection f‖ ^ 2
        ≤ v i ^ 2 * (‖Uinv‖ ^ 2 * ‖(V i).starProjection (U.adjoint f)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hW_proj_le i f) (sq_nonneg _)
      _ = ‖Uinv‖ ^ 2 * (v i ^ 2 * ‖(V i).starProjection (U.adjoint f)‖ ^ 2) := by ring

/-- Action of a bounded invertible operator `U : H →L[𝕜] H` on a fusion frame `(V, v)` on a
nontrivial Hilbert space `H`: `(U(V_i), v_i)` is a fusion frame with bounds
`A_V * (‖U⁻¹‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹` and `B_V * ‖U⁻¹‖ ^ 2 * ‖U‖ ^ 2`. -/
theorem isFusionFrameWithBounds_map_of_bijective [Nontrivial H]
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {A_V B_V : ℝ}
    (hV : IsFusionFrameWithBounds V v A_V B_V) {U : H →L[𝕜] H} (hbij : Function.Bijective U)
    [∀ i, (Submodule.map U.toLinearMap (V i)).HasOrthogonalProjection] :
    let Uinv : H →L[𝕜] H := ((boundedInverseEquiv U hbij).symm : H →L[𝕜] H)
    IsFusionFrameWithBounds (fun i ↦ Submodule.map U.toLinearMap (V i)) v
      (A_V * (‖Uinv‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹) (B_V * ‖Uinv‖ ^ 2 * ‖U‖ ^ 2) := by
  let e : H ≃L[𝕜] H := boundedInverseEquiv U hbij
  let Uinv : H →L[𝕜] H := (e.symm : H →L[𝕜] H)
  let W : I → Submodule 𝕜 H := fun i ↦ Submodule.map U.toLinearMap (V i)
  have hUnorm_pos : 0 < ‖U‖ := opNorm_pos_of_bijective hbij
  have hUinv_pos : 0 < ‖Uinv‖ := opNorm_pos_of_bijective e.symm.bijective
  have hU_Uinv : U.comp Uinv = 1 := by
    ext f
    change U (e.symm f) = f
    rw [← boundedInverseEquiv_apply U hbij (e.symm f), e.apply_symm_apply]
  have hUinv_adj_U_adj : Uinv.adjoint.comp U.adjoint = 1 := by
    rw [← adjoint_comp, hU_Uinv, adjoint_one]
  have h1_le_prod : 1 ≤ ‖Uinv‖ * ‖U‖ := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hnorm : 1 * ‖x‖ ≤ (‖Uinv‖ * ‖U‖) * ‖x‖ := by
      calc 1 * ‖x‖ = ‖Uinv (U x)‖ := by
            rw [one_mul]
            change ‖x‖ = ‖e.symm (U x)‖
            rw [← boundedInverseEquiv_apply U hbij x, e.symm_apply_apply]
        _ ≤ ‖Uinv‖ * ‖U x‖ := Uinv.le_opNorm _
        _ ≤ ‖Uinv‖ * (‖U‖ * ‖x‖) := mul_le_mul_of_nonneg_left (U.le_opNorm x) (norm_nonneg _)
        _ = (‖Uinv‖ * ‖U‖) * ‖x‖ := by ring
    exact le_of_mul_le_mul_right hnorm hx_pos
  have hprod_sq_ge_one : 1 ≤ ‖Uinv‖ ^ 2 * ‖U‖ ^ 2 := by
    calc (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
      _ ≤ (‖Uinv‖ * ‖U‖) ^ 2 := pow_le_pow_left₀ zero_le_one h1_le_prod 2
      _ = ‖Uinv‖ ^ 2 * ‖U‖ ^ 2 := mul_pow _ _ 2
  have hApos : 0 < A_V * (‖Uinv‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹ :=
    mul_pos (mul_pos hV.lower_pos (inv_pos.mpr (sq_pos_of_pos hUinv_pos)))
      (inv_pos.mpr (sq_pos_of_pos hUnorm_pos))
  have hAB : A_V * (‖Uinv‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹ ≤ B_V * ‖Uinv‖ ^ 2 * ‖U‖ ^ 2 := by
    have hinv_le : (‖Uinv‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹ ≤ 1 := by
      rw [← mul_inv]
      exact inv_le_one_of_one_le₀ hprod_sq_ge_one
    calc A_V * (‖Uinv‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹
        = A_V * ((‖Uinv‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹) := by ring
      _ ≤ A_V * 1 := mul_le_mul_of_nonneg_left hinv_le hV.lower_pos.le
      _ = A_V := mul_one _
      _ ≤ B_V * 1 := by rw [mul_one]; exact hV.le
      _ ≤ B_V * (‖Uinv‖ ^ 2 * ‖U‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_sq_ge_one hV.upper_pos.le
      _ = B_V * ‖Uinv‖ ^ 2 * ‖U‖ ^ 2 := by ring
  obtain ⟨hBessW, hlowL, huppL⟩ := loewner_fusionFrameCLM_map_of_bijective hV hbij
  refine (isFusionFrameWithBounds_iff_loewner hApos hAB hV.weight_pos).mpr ⟨hBessW, ?_, ?_⟩
  · refine le_trans ?_ hlowL
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    have hsaM : IsSelfAdjoint ((((‖U‖ ^ 2)⁻¹ : ℝ) : 𝕜) •
        (U.comp ((fusionFrameCLM V v).comp U.adjoint)) -
        ((A_V * (‖Uinv‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹ : ℝ) : 𝕜) • (1 : H →L[𝕜] H)) := by
      have hsa1 : IsSelfAdjoint (U.comp ((fusionFrameCLM V v).comp U.adjoint)) := by
        rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_comp, adjoint_comp,
          adjoint_adjoint, (isSelfAdjoint_fusionFrameCLM V v).adjoint_eq, comp_assoc]
      have hsa2 (c : ℝ) : IsSelfAdjoint ((c : 𝕜) • (1 : H →L[𝕜] H)) := by
        rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, star_one]
      have hsa3 (c : ℝ) : IsSelfAdjoint ((c : 𝕜) •
          (U.comp ((fusionFrameCLM V v).comp U.adjoint))) := by
        rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, hsa1.star_eq]
      exact (hsa3 _).sub (hsa2 _)
    refine ⟨hsaM, fun f ↦ ?_⟩
    rw [reApplyInnerSelf_apply, sub_apply, smul_apply, smul_apply, one_apply_eq_self,
      inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_ofReal, RCLike.conj_ofReal,
      map_sub, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
      comp_apply, comp_apply, ← U.adjoint_inner_right, fusionFrameCLM_def,
      InnerProductSpace.re_inner_gFrameCLM_self hV.isGFrameWithBounds.isGBessel, sub_nonneg]
    have hnorm_f : ‖f‖ ^ 2 ≤ ‖Uinv‖ ^ 2 * ‖U.adjoint f‖ ^ 2 := by
      have h1 : f = Uinv.adjoint (U.adjoint f) :=
        (DFunLike.congr_fun hUinv_adj_U_adj f).symm
      have h2 : ‖f‖ ≤ ‖Uinv‖ * ‖U.adjoint f‖ := by
        calc ‖f‖ = ‖Uinv.adjoint (U.adjoint f)‖ := by rw [← h1]
          _ ≤ ‖Uinv.adjoint‖ * ‖U.adjoint f‖ := Uinv.adjoint.le_opNorm _
          _ = ‖Uinv‖ * ‖U.adjoint f‖ := by rw [LinearIsometryEquiv.norm_map]
      calc ‖f‖ ^ 2 ≤ (‖Uinv‖ * ‖U.adjoint f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = ‖Uinv‖ ^ 2 * ‖U.adjoint f‖ ^ 2 := mul_pow _ _ 2
    have hUadj_le : (‖Uinv‖ ^ 2)⁻¹ * ‖f‖ ^ 2 ≤ ‖U.adjoint f‖ ^ 2 :=
      (inv_mul_le_iff₀ (sq_pos_of_pos hUinv_pos)).mpr hnorm_f
    calc (A_V * (‖Uinv‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹) * ‖f‖ ^ 2
        = (‖U‖ ^ 2)⁻¹ * (A_V * ((‖Uinv‖ ^ 2)⁻¹ * ‖f‖ ^ 2)) := by ring
      _ ≤ (‖U‖ ^ 2)⁻¹ * (A_V * ‖U.adjoint f‖ ^ 2) := by
          gcongr
          exact hV.lower_pos.le
      _ ≤ (‖U‖ ^ 2)⁻¹ * ∑' i, ‖FusionFrame.fusionGFamily V v i (U.adjoint f)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hV.isGFrameWithBounds.lower_le (U.adjoint f)) (by positivity)
  · refine le_trans huppL ?_
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    have hsaM : IsSelfAdjoint (((B_V * ‖Uinv‖ ^ 2 * ‖U‖ ^ 2 : ℝ) : 𝕜) • (1 : H →L[𝕜] H) -
        ((‖Uinv‖ ^ 2 : ℝ) : 𝕜) • (U.comp ((fusionFrameCLM V v).comp U.adjoint))) := by
      have hsa1 : IsSelfAdjoint (U.comp ((fusionFrameCLM V v).comp U.adjoint)) := by
        rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_comp, adjoint_comp,
          adjoint_adjoint, (isSelfAdjoint_fusionFrameCLM V v).adjoint_eq, comp_assoc]
      have hsa2 (c : ℝ) : IsSelfAdjoint ((c : 𝕜) • (1 : H →L[𝕜] H)) := by
        rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, star_one]
      have hsa3 (c : ℝ) : IsSelfAdjoint ((c : 𝕜) •
          (U.comp ((fusionFrameCLM V v).comp U.adjoint))) := by
        rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, hsa1.star_eq]
      exact (hsa2 _).sub (hsa3 _)
    refine ⟨hsaM, fun f ↦ ?_⟩
    rw [reApplyInnerSelf_apply, sub_apply, smul_apply, smul_apply, one_apply_eq_self,
      inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_ofReal, RCLike.conj_ofReal,
      map_sub, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
      comp_apply, comp_apply, ← U.adjoint_inner_right, fusionFrameCLM_def,
      InnerProductSpace.re_inner_gFrameCLM_self hV.isGFrameWithBounds.isGBessel, sub_nonneg]
    calc ‖Uinv‖ ^ 2 * (∑' i, ‖FusionFrame.fusionGFamily V v i (U.adjoint f)‖ ^ 2)
        ≤ ‖Uinv‖ ^ 2 * (B_V * ‖U.adjoint f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hV.isGFrameWithBounds.le_upper (U.adjoint f)) (sq_nonneg _)
      _ ≤ ‖Uinv‖ ^ 2 * (B_V * (‖U.adjoint‖ * ‖f‖) ^ 2) := by
          gcongr
          · exact hV.upper_pos.le
          · exact U.adjoint.le_opNorm f
      _ = (B_V * ‖Uinv‖ ^ 2 * ‖U‖ ^ 2) * ‖f‖ ^ 2 := by
          rw [LinearIsometryEquiv.norm_map]
          ring

/-- Equivalence of the fusion frame property under a bounded invertible operator `U : H →L[𝕜] H`:
`(V, v)` is a fusion frame if and only if `(U(V_i), v_i)` is a fusion frame. -/
theorem isFusionFrame_map_iff_of_bijective
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {U : H →L[𝕜] H} (hbij : Function.Bijective U)
    [∀ i, (Submodule.map U.toLinearMap (V i)).HasOrthogonalProjection] :
    IsFusionFrame V v ↔ IsFusionFrame (fun i ↦ Submodule.map U.toLinearMap (V i)) v := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · refine ⟨fun hV ↦ ?_, fun hW ↦ ?_⟩
    · obtain ⟨A, B, hVb⟩ := isFusionFrame_iff.mp hV
      refine isFusionFrame_iff.mpr ⟨1, 1, isFusionFrameWithBounds_iff.mpr
        ⟨hVb.weight_pos, InnerProductSpace.isGFrameWithBounds_iff.mpr
          ⟨zero_lt_one, le_rfl, fun f ↦ ?_⟩⟩⟩
      have hf0 : f = 0 := Subsingleton.elim f 0
      subst hf0
      simp
    · obtain ⟨A, B, hWb⟩ := isFusionFrame_iff.mp hW
      refine isFusionFrame_iff.mpr ⟨1, 1, isFusionFrameWithBounds_iff.mpr
        ⟨hWb.weight_pos, InnerProductSpace.isGFrameWithBounds_iff.mpr
          ⟨zero_lt_one, le_rfl, fun f ↦ ?_⟩⟩⟩
      have hf0 : f = 0 := Subsingleton.elim f 0
      subst hf0
      simp
  · rw [isFusionFrame_iff, isFusionFrame_iff]
    refine ⟨fun ⟨A, B, hVb⟩ ↦ ⟨_, _, isFusionFrameWithBounds_map_of_bijective hVb hbij⟩,
      fun ⟨A, B, hWb⟩ ↦ ?_⟩
    let e : H ≃L[𝕜] H := boundedInverseEquiv U hbij
    let Uinv : H →L[𝕜] H := (e.symm : H →L[𝕜] H)
    let W : I → Submodule 𝕜 H := fun i ↦ Submodule.map U.toLinearMap (V i)
    have hV_eq : (fun i ↦ Submodule.map Uinv.toLinearMap (W i)) = V :=
      funext fun i ↦ map_inv_map_eq_self hbij (V i)
    have hP_inv : ∀ i, (Submodule.map Uinv.toLinearMap (W i)).HasOrthogonalProjection := fun i ↦ by
      rw [map_inv_map_eq_self hbij (V i)]
      infer_instance
    have hres := @isFusionFrameWithBounds_map_of_bijective 𝕜 H I _ _ _ _ hnt W _ v A B hWb Uinv
      e.symm.bijective hP_inv
    exact ⟨_, _, @isFusionFrameWithBounds_congr_subspaces 𝕜 H I _ _ _
      (fun i ↦ Submodule.map Uinv.toLinearMap (W i)) V hP_inv _ v _ _ hV_eq hres⟩

/-- If `(V, v)` is an `(A_V, B_V)`-fusion frame, then the canonical dual subspace family
`(S_V⁻¹(V_i), v_i)` is a fusion frame with bounds `A_V ^ 3 / B_V ^ 2` and `B_V ^ 3 / A_V ^ 2`. -/
theorem isFusionFrameWithBounds_canonicalDualSubspaces
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {A_V B_V : ℝ}
    (hV : IsFusionFrameWithBounds V v A_V B_V)
    [∀ i, (Submodule.map ((fusionFrameEquiv hV.isFusionFrame).symm : H →L[𝕜] H).toLinearMap
      (V i)).HasOrthogonalProjection] :
    IsFusionFrameWithBounds
      (fun i ↦ Submodule.map ((fusionFrameEquiv hV.isFusionFrame).symm : H →L[𝕜] H).toLinearMap
        (V i))
      v (A_V ^ 3 / B_V ^ 2) (B_V ^ 3 / A_V ^ 2) := by
  have hA : 0 < A_V := hV.lower_pos
  have hB : 0 < B_V := hV.upper_pos
  have hAB : A_V ≤ B_V := hV.le
  have hlow_pos : 0 < A_V ^ 3 / B_V ^ 2 := by positivity
  have hbounds_le : A_V ^ 3 / B_V ^ 2 ≤ B_V ^ 3 / A_V ^ 2 := by
    have hA3 : A_V ^ 3 ≤ B_V ^ 3 := pow_le_pow_left₀ hA.le hAB 3
    have hA2B2 : A_V ^ 2 ≤ B_V ^ 2 := pow_le_pow_left₀ hA.le hAB 2
    rw [div_le_div_iff₀ (sq_pos_of_pos hB) (sq_pos_of_pos hA)]
    exact mul_le_mul hA3 hA2B2 (sq_nonneg A_V) (by positivity)
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · refine isFusionFrameWithBounds_iff.mpr
      ⟨hV.weight_pos, InnerProductSpace.isGFrameWithBounds_iff.mpr
        ⟨hlow_pos, hbounds_le, fun f ↦ ?_⟩⟩
    have hf0 : f = 0 := Subsingleton.elim f 0
    subst hf0
    simp
  · let eS := fusionFrameEquiv hV.isFusionFrame
    let Sinv : H →L[𝕜] H := (eS.symm : H →L[𝕜] H)
    have hbij : Function.Bijective Sinv := eS.symm.bijective
    have hkate := isFusionFrameWithBounds_map_of_bijective hV hbij
    have hinv_eq : ((boundedInverseEquiv Sinv hbij).symm : H →L[𝕜] H) = fusionFrameCLM V v := by
      ext x
      apply hbij.1
      calc Sinv (((boundedInverseEquiv Sinv hbij).symm : H →L[𝕜] H) x)
          = boundedInverseEquiv Sinv hbij ((boundedInverseEquiv Sinv hbij).symm x) := by
            rw [← boundedInverseEquiv_apply Sinv hbij]
            rfl
        _ = x := (boundedInverseEquiv Sinv hbij).apply_symm_apply x
        _ = eS.symm (eS x) := (eS.symm_apply_apply x).symm
        _ = Sinv (fusionFrameCLM V v x) := by
            change eS.symm (eS x) = eS.symm (fusionFrameCLM V v x)
            rw [fusionFrameEquiv_apply]
    have hS_le : ‖((boundedInverseEquiv Sinv hbij).symm : H →L[𝕜] H)‖ ≤ B_V := by
      rw [hinv_eq]
      exact hV.opNorm_fusionFrameCLM_le
    have hSinv_le : ‖Sinv‖ ≤ A_V⁻¹ := hV.opNorm_fusionFrameEquiv_symm_le
    have hS_pos : 0 < ‖((boundedInverseEquiv Sinv hbij).symm : H →L[𝕜] H)‖ :=
      opNorm_pos_of_bijective (boundedInverseEquiv Sinv hbij).symm.bijective
    have hSinv_pos : 0 < ‖Sinv‖ := opNorm_pos_of_bijective hbij
    have hlow_mono : A_V ^ 3 / B_V ^ 2 ≤
        A_V * (‖((boundedInverseEquiv Sinv hbij).symm : H →L[𝕜] H)‖ ^ 2)⁻¹ * (‖Sinv‖ ^ 2)⁻¹ := by
      have h1 : B_V⁻¹ ^ 2 ≤ (‖((boundedInverseEquiv Sinv hbij).symm : H →L[𝕜] H)‖ ^ 2)⁻¹ := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (inv_pos.mpr hB).le (inv_anti₀ hS_pos hS_le) 2
      have h2 : A_V ^ 2 ≤ (‖Sinv‖ ^ 2)⁻¹ := by
        have hinvA : A_V ≤ ‖Sinv‖⁻¹ := by
          simpa only [inv_inv] using inv_anti₀ hSinv_pos hSinv_le
        rw [← inv_pow]
        exact pow_le_pow_left₀ hA.le hinvA 2
      calc A_V ^ 3 / B_V ^ 2
          = A_V * (B_V⁻¹ ^ 2) * A_V ^ 2 := by field_simp
        _ ≤ A_V * (‖((boundedInverseEquiv Sinv hbij).symm : H →L[𝕜] H)‖ ^ 2)⁻¹ *
            (‖Sinv‖ ^ 2)⁻¹ := by
          have hm1 : A_V * (B_V⁻¹ ^ 2) ≤
              A_V * (‖((boundedInverseEquiv Sinv hbij).symm : H →L[𝕜] H)‖ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left h1 hA.le
          exact mul_le_mul hm1 h2 (sq_nonneg A_V) (by positivity)
    have hupp_mono :
        B_V * ‖((boundedInverseEquiv Sinv hbij).symm : H →L[𝕜] H)‖ ^ 2 * ‖Sinv‖ ^ 2 ≤
          B_V ^ 3 / A_V ^ 2 := by
      have h1 : ‖((boundedInverseEquiv Sinv hbij).symm : H →L[𝕜] H)‖ ^ 2 ≤ B_V ^ 2 :=
        pow_le_pow_left₀ hS_pos.le hS_le 2
      have h2 : ‖Sinv‖ ^ 2 ≤ A_V⁻¹ ^ 2 := pow_le_pow_left₀ hSinv_pos.le hSinv_le 2
      calc B_V * ‖((boundedInverseEquiv Sinv hbij).symm : H →L[𝕜] H)‖ ^ 2 * ‖Sinv‖ ^ 2
          ≤ B_V * B_V ^ 2 * A_V⁻¹ ^ 2 := by
            have hm1 : B_V * ‖((boundedInverseEquiv Sinv hbij).symm : H →L[𝕜] H)‖ ^ 2 ≤
                B_V * B_V ^ 2 := mul_le_mul_of_nonneg_left h1 hB.le
            exact mul_le_mul hm1 h2 (sq_nonneg _) (by positivity)
        _ = B_V ^ 3 / A_V ^ 2 := by field_simp
    obtain ⟨hv, hg⟩ := isFusionFrameWithBounds_iff.mp hkate
    refine isFusionFrameWithBounds_iff.mpr ⟨hv, InnerProductSpace.isGFrameWithBounds_iff.mpr
      ⟨hlow_pos, hbounds_le, fun f ↦ ⟨hg.summable f, ?_, ?_⟩⟩⟩
    · exact (mul_le_mul_of_nonneg_right hlow_mono (sq_nonneg ‖f‖)).trans (hg.lower_le f)
    · exact (hg.le_upper f).trans (mul_le_mul_of_nonneg_right hupp_mono (sq_nonneg ‖f‖))

omit [CompleteSpace H] in
/-- A unitary operator `U : H ≃ₗᵢ[𝕜] H` preserves fusion frame bounds exactly: if `(V, v)` is an
`(A_V, B_V)`-fusion frame, then `(U(V_i), v_i)` is an `(A_V, B_V)`-fusion frame. -/
theorem isFusionFrameWithBounds_map_unitary
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {A_V B_V : ℝ}
    (hV : IsFusionFrameWithBounds V v A_V B_V) (U : H ≃ₗᵢ[𝕜] H)
    [∀ i, (Submodule.map U.toLinearIsometry.toContinuousLinearMap.toLinearMap
      (V i)).HasOrthogonalProjection] :
    IsFusionFrameWithBounds
      (fun i ↦ Submodule.map U.toLinearIsometry.toContinuousLinearMap.toLinearMap (V i))
      v A_V B_V := by
  let Uclm : H →L[𝕜] H := U.toLinearIsometry.toContinuousLinearMap
  let W : I → Submodule 𝕜 H := fun i ↦ Submodule.map Uclm.toLinearMap (V i)
  have hnorm_eq : ∀ (i : I) (f : H),
      ‖FusionFrame.fusionGFamily W v i f‖ ^ 2 =
        ‖FusionFrame.fusionGFamily V v i (U.symm f)‖ ^ 2 := fun i f ↦ by
    rw [norm_fusionGFamily_apply_sq_op, norm_fusionGFamily_apply_sq_op,
      starProjection_map_unitary (V i) U f, U.norm_map]
  refine isFusionFrameWithBounds_iff.mpr
    ⟨hV.weight_pos, InnerProductSpace.isGFrameWithBounds_iff.mpr
      ⟨hV.lower_pos, hV.le, fun f ↦ ?_⟩⟩
  have hfun : (fun i ↦ ‖FusionFrame.fusionGFamily W v i f‖ ^ 2) =
      fun i ↦ ‖FusionFrame.fusionGFamily V v i (U.symm f)‖ ^ 2 :=
    funext fun i ↦ hnorm_eq i f
  rw [hfun]
  have hsymm_norm : ‖U.symm f‖ = ‖f‖ := U.symm.norm_map f
  refine ⟨hV.isGFrameWithBounds.summable (U.symm f), ?_, ?_⟩
  · rw [← hsymm_norm]
    exact hV.isGFrameWithBounds.lower_le (U.symm f)
  · rw [← hsymm_norm]
    exact hV.isGFrameWithBounds.le_upper (U.symm f)

/-- For a fusion frame `(V, v)` and a unitary operator `U : H ≃ₗᵢ[𝕜] H`, the fusion frame operator
of `(U(V_i), v_i)` satisfies `S_{UV} = U ∘L S_V ∘L U^*`. -/
theorem fusionFrameCLM_map_unitary
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hV : IsFusionFrame V v) (U : H ≃ₗᵢ[𝕜] H)
    [∀ i, (Submodule.map U.toLinearIsometry.toContinuousLinearMap.toLinearMap
      (V i)).HasOrthogonalProjection] :
    let Uclm : H →L[𝕜] H := U.toLinearIsometry.toContinuousLinearMap
    fusionFrameCLM (fun i ↦ Submodule.map Uclm.toLinearMap (V i)) v =
      Uclm.comp ((fusionFrameCLM V v).comp Uclm.adjoint) := by
  let Uclm : H →L[𝕜] H := U.toLinearIsometry.toContinuousLinearMap
  let W : I → Submodule 𝕜 H := fun i ↦ Submodule.map Uclm.toLinearMap (V i)
  obtain ⟨A, B, hVb⟩ := isFusionFrame_iff.mp hV
  have hWb : IsFusionFrameWithBounds W v A B := isFusionFrameWithBounds_map_unitary hVb U
  have hUadj : ∀ f : H, Uclm.adjoint f = U.symm f := fun f ↦ by
    refine ext_inner_left 𝕜 fun x ↦ ?_
    rw [Uclm.adjoint_inner_right]
    change ⟪U x, f⟫_𝕜 = ⟪x, U.symm f⟫_𝕜
    simpa only [U.apply_symm_apply] using U.inner_map_map x (U.symm f)
  have hproj : ∀ (i : I) (f : H),
      (W i).starProjection f = Uclm ((V i).starProjection (Uclm.adjoint f)) := fun i f ↦ by
    rw [hUadj f]
    exact starProjection_map_unitary (V i) U f
  ext f
  simp only [comp_apply]
  have hsV := (isFusionFrameOp_iff.mp hV.isBesselFusionSeq.isFusionFrameOp_fusionFrameCLM)
    (Uclm.adjoint f)
  have hsU := Uclm.hasSum hsV
  have hsW :=
    (isFusionFrameOp_iff.mp hWb.isFusionFrame.isBesselFusionSeq.isFusionFrameOp_fusionFrameCLM) f
  refine hsW.unique (hsU.congr_fun fun i ↦ ?_)
  rw [map_smul, ← hproj i f]

private lemma isFusionRieszBasis_map_of_bijective_aux
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    (hRB : IsFusionRieszBasis V v) {U : H →L[𝕜] H} (hbij : Function.Bijective U)
    [∀ i, (Submodule.map U.toLinearMap (V i)).HasOrthogonalProjection] :
    IsFusionRieszBasis (fun i ↦ Submodule.map U.toLinearMap (V i)) v := by
  let W : I → Submodule 𝕜 H := fun i ↦ Submodule.map U.toLinearMap (V i)
  obtain ⟨α, β, hRBb⟩ := isFusionRieszBasis_iff.mp hRB
  obtain ⟨hα, hαβ, hne, hv, hcomp, hfin⟩ := isFusionRieszBasisWithBounds_iff.mp hRBb
  have hneW : ∀ i, W i ≠ ⊥ := fun i hbot ↦ by
    apply hne i
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hUx : U x ∈ W i := ⟨x, hx, rfl⟩
    rw [hbot, Submodule.mem_bot] at hUx
    exact hbij.1 (hUx.trans (map_zero U).symm)
  have hcompW : (⨆ i, W i).topologicalClosure = ⊤ := by
    have hFFW : IsFusionFrame W v :=
      (isFusionFrame_map_iff_of_bijective hbij).mp hRB.isFusionFrame
    exact hFFW.closure_iSup_eq_top
  let e : H ≃L[𝕜] H := boundedInverseEquiv U hbij
  let M : ℝ := max ‖U‖ 1
  let K : ℝ := max ‖(e.symm : H →L[𝕜] H)‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h1_le_MK : 1 ≤ M * K := by
    nlinarith [le_max_right ‖U‖ 1, le_max_right ‖(e.symm : H →L[𝕜] H)‖ 1]
  let α' : ℝ := α * (K ^ 2)⁻¹ * (M ^ 2)⁻¹
  let β' : ℝ := β * K ^ 2 * M ^ 2
  have hα'_pos : 0 < α' := by positivity
  have hα'β' : α' ≤ β' := by
    have hMK_sq : 1 ≤ K ^ 2 * M ^ 2 := by
      have hKM : 1 ≤ K * M := by linarith
      calc (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
        _ ≤ (K * M) ^ 2 := pow_le_pow_left₀ zero_le_one hKM 2
        _ = K ^ 2 * M ^ 2 := mul_pow _ _ 2
    have hinv_le : (K ^ 2)⁻¹ * (M ^ 2)⁻¹ ≤ 1 := by
      rw [← mul_inv]
      exact inv_le_one_of_one_le₀ hMK_sq
    calc α' = α * ((K ^ 2)⁻¹ * (M ^ 2)⁻¹) := by ring
      _ ≤ α * 1 := mul_le_mul_of_nonneg_left hinv_le hα.le
      _ ≤ β * 1 := by linarith
      _ ≤ β * (K ^ 2 * M ^ 2) := mul_le_mul_of_nonneg_left hMK_sq (hα.trans_le hαβ).le
      _ = β' := by ring
  refine isFusionRieszBasis_iff.mpr ⟨α', β', isFusionRieszBasisWithBounds_iff.mpr
    ⟨hα'_pos, hα'β', hneW, hv, hcompW, fun s f ↦ ?_⟩⟩
  let g : ∀ i, ↥(V i) := fun i ↦ ⟨e.symm (f i : H), by
    obtain ⟨u, hu, hUu⟩ := (f i).2
    have heq : e.symm (f i : H) = u := by
      rw [← hUu, coe_coe, ← boundedInverseEquiv_apply U hbij u, e.symm_apply_apply]
    rwa [heq]⟩
  have hUg : ∀ i, U (g i : H) = (f i : H) := fun i ↦ by
    change U (e.symm (f i : H)) = (f i : H)
    rw [← boundedInverseEquiv_apply U hbij (e.symm (f i : H)), e.apply_symm_apply]
  have hsum_eq : (∑ i ∈ s, (v i : 𝕜) • (f i : H)) =
      U (∑ i ∈ s, (v i : 𝕜) • (g i : H)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hUg i]
  have hfg_le : ∀ i, ‖f i‖ ^ 2 ≤ M ^ 2 * ‖g i‖ ^ 2 := fun i ↦ by
    have hn : ‖(f i : H)‖ ≤ M * ‖(g i : H)‖ := by
      calc ‖(f i : H)‖ = ‖U (g i : H)‖ := by rw [hUg i]
        _ ≤ ‖U‖ * ‖(g i : H)‖ := U.le_opNorm _
        _ ≤ M * ‖(g i : H)‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    calc ‖f i‖ ^ 2 = ‖(f i : H)‖ ^ 2 := by rw [Submodule.norm_coe]
      _ ≤ (M * ‖(g i : H)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = M ^ 2 * ‖g i‖ ^ 2 := by rw [mul_pow, Submodule.norm_coe]
  have hgf_le : ∀ i, ‖g i‖ ^ 2 ≤ K ^ 2 * ‖f i‖ ^ 2 := fun i ↦ by
    have hn : ‖(g i : H)‖ ≤ K * ‖(f i : H)‖ := by
      calc ‖(g i : H)‖ = ‖(e.symm : H →L[𝕜] H) (f i : H)‖ := rfl
        _ ≤ ‖(e.symm : H →L[𝕜] H)‖ * ‖(f i : H)‖ := (e.symm : H →L[𝕜] H).le_opNorm _
        _ ≤ K * ‖(f i : H)‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    calc ‖g i‖ ^ 2 = ‖(g i : H)‖ ^ 2 := by rw [Submodule.norm_coe]
      _ ≤ (K * ‖(f i : H)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = K ^ 2 * ‖f i‖ ^ 2 := by rw [mul_pow, Submodule.norm_coe]
  have hg_bounds := hfin s g
  refine ⟨?_, ?_⟩
  · have hsum_fg : (∑ i ∈ s, ‖f i‖ ^ 2) ≤ M ^ 2 * ∑ i ∈ s, ‖g i‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hfg_le i
    have hvec_g : ‖∑ i ∈ s, (v i : 𝕜) • (g i : H)‖ ^ 2 ≤
        K ^ 2 * ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ ^ 2 := by
      have hn : ‖∑ i ∈ s, (v i : 𝕜) • (g i : H)‖ ≤
          K * ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ := by
        calc ‖∑ i ∈ s, (v i : 𝕜) • (g i : H)‖
            = ‖(e.symm : H →L[𝕜] H) (U (∑ i ∈ s, (v i : 𝕜) • (g i : H)))‖ := by
              change _ = ‖e.symm (U _)‖
              rw [← boundedInverseEquiv_apply U hbij, e.symm_apply_apply]
          _ = ‖(e.symm : H →L[𝕜] H) (∑ i ∈ s, (v i : 𝕜) • (f i : H))‖ := by rw [← hsum_eq]
          _ ≤ ‖(e.symm : H →L[𝕜] H)‖ * ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ :=
              (e.symm : H →L[𝕜] H).le_opNorm _
          _ ≤ K * ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      calc ‖∑ i ∈ s, (v i : 𝕜) • (g i : H)‖ ^ 2
          ≤ (K * ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = K ^ 2 * ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ ^ 2 := mul_pow _ _ 2
    have hstep1 : (M ^ 2)⁻¹ * ∑ i ∈ s, ‖f i‖ ^ 2 ≤ ∑ i ∈ s, ‖g i‖ ^ 2 :=
      (inv_mul_le_iff₀ (sq_pos_of_pos hM)).mpr hsum_fg
    have hstep2 : α * ((M ^ 2)⁻¹ * ∑ i ∈ s, ‖f i‖ ^ 2) ≤
        K ^ 2 * ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hstep1 hα.le).trans (hg_bounds.1.trans hvec_g)
    have hstep3 := (inv_mul_le_iff₀ (sq_pos_of_pos hK)).mpr hstep2
    calc α' * ∑ i ∈ s, ‖f i‖ ^ 2
        = (K ^ 2)⁻¹ * (α * ((M ^ 2)⁻¹ * ∑ i ∈ s, ‖f i‖ ^ 2)) := by ring
      _ ≤ ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ ^ 2 := hstep3
  · have hsum_gf : (∑ i ∈ s, ‖g i‖ ^ 2) ≤ K ^ 2 * ∑ i ∈ s, ‖f i‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hgf_le i
    have hvec_f : ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ ^ 2 ≤
        M ^ 2 * ‖∑ i ∈ s, (v i : 𝕜) • (g i : H)‖ ^ 2 := by
      have hn : ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ ≤
          M * ‖∑ i ∈ s, (v i : 𝕜) • (g i : H)‖ := by
        rw [hsum_eq]
        exact (U.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      calc ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ ^ 2
          ≤ (M * ‖∑ i ∈ s, (v i : 𝕜) • (g i : H)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = M ^ 2 * ‖∑ i ∈ s, (v i : 𝕜) • (g i : H)‖ ^ 2 := mul_pow _ _ 2
    calc ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ ^ 2
        ≤ M ^ 2 * ‖∑ i ∈ s, (v i : 𝕜) • (g i : H)‖ ^ 2 := hvec_f
      _ ≤ M ^ 2 * (β * ∑ i ∈ s, ‖g i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hg_bounds.2 (sq_nonneg M)
      _ ≤ M ^ 2 * (β * (K ^ 2 * ∑ i ∈ s, ‖f i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_gf (hα.trans_le hαβ).le) (sq_nonneg M)
      _ = β' * ∑ i ∈ s, ‖f i‖ ^ 2 := by ring

/-- Invariance of fusion Riesz bases under bounded invertible operators `U : H →L[𝕜] H`:
`(V, v)` is a fusion Riesz basis if and only if `(U(V_i), v_i)` is a fusion Riesz basis. -/
theorem isFusionRieszBasis_map_iff_of_bijective
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {U : H →L[𝕜] H} (hbij : Function.Bijective U)
    [∀ i, (Submodule.map U.toLinearMap (V i)).HasOrthogonalProjection] :
    IsFusionRieszBasis V v ↔
      IsFusionRieszBasis (fun i ↦ Submodule.map U.toLinearMap (V i)) v := by
  refine ⟨fun hRB ↦ isFusionRieszBasis_map_of_bijective_aux hRB hbij, fun hRBW ↦ ?_⟩
  let e : H ≃L[𝕜] H := boundedInverseEquiv U hbij
  let Uinv : H →L[𝕜] H := (e.symm : H →L[𝕜] H)
  let W : I → Submodule 𝕜 H := fun i ↦ Submodule.map U.toLinearMap (V i)
  have hV_eq : (fun i ↦ Submodule.map Uinv.toLinearMap (W i)) = V :=
    funext fun i ↦ map_inv_map_eq_self hbij (V i)
  have hP_inv : ∀ i, (Submodule.map Uinv.toLinearMap (W i)).HasOrthogonalProjection := fun i ↦ by
    rw [map_inv_map_eq_self hbij (V i)]
    infer_instance
  have hres := @isFusionRieszBasis_map_of_bijective_aux 𝕜 H I _ _ _ _ W _ v hRBW Uinv
    e.symm.bijective hP_inv
  exact isFusionRieszBasis_congr_subspaces hV_eq hres

end InvertibleAndUnitaryOperators

end Papers.arxiv_2303_01202
