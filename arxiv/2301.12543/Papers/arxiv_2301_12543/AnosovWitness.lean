module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Marino, Doriano Brogioli,
   "Covariant Lyapunov vectors as global solutions of a partial differential equation on the
   phase space", arXiv:2301.12543v3, https://arxiv.org/abs/2301.12543, DOI:
   https://doi.org/10.1088/1751-8121/ae1f6d. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12543.CatSuspension
public import Papers.arxiv_2301_12543.FoliationCompactConverse

import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Papers.arxiv_2301_12543.Counterexamples
import Papers.arxiv_2301_12543.FoliationMeasureCounterexamples
import Papers.arxiv_2301_12543.NormalizedField

/-!
# Joint Non-Vacuity Witness on the 3D Anosov Cat-Map Suspension Torus

This module verifies that all hypotheses of the main theorems of Massimo Marino and Doriano
Brogioli, `arXiv:2301.12543v3` (`lyapunov.tex`), are jointly
satisfied on the compact connected smooth three-dimensional Anosov Riemannian manifold
`CatSuspension` equipped with the suspension flow `catVectorField`, ergodic Haar probability
measure `catMeasure`, global orthonormal CLF frame `(catVectorField, catUnstableField,
catStableField)` with nondegenerate exponents `(0, catLyapunovExp, -catLyapunovExp)`, and smooth
rank-two foliations `catWeakUnstableFoliation` and `catWeakStableFoliation`.

## Main declarations

* `Papers.arxiv_2301_12543.isCovariantLyapunovVector_catStableField`,
  `Papers.arxiv_2301_12543.isCovariantLyapunovField_catUnstableField`,
  `Papers.arxiv_2301_12543.isCovariantLyapunovField_catStableField`,
  `Papers.arxiv_2301_12543.isNondegenerateLyapunovExponentOn_catStable`,
  `Papers.arxiv_2301_12543.linearIndependent_catFrame`,
  `Papers.arxiv_2301_12543.catVectorField_mem_catWeakUnstableFoliation`,
  `Papers.arxiv_2301_12543.flowOf_catVectorField_mem_catWeakUnstableLeaf`: full CLF and
  foliation properties on `CatSuspension`.
* `Papers.arxiv_2301_12543.catUnstableField_eq_and_prop_normalized`,
  `Papers.arxiv_2301_12543.catStableField_eq_and_prop_normalized`: Section 4 global PDE and
  Proposition 6.1 witnesses.
* `Papers.arxiv_2301_12543.catSuspension_prop62_witness`: Proposition 6.2 integral and
  Hilbert–Schmidt upper-bound witnesses.
* `Papers.arxiv_2301_12543.catSuspension_prop71_witness`: Proposition 7.1 direct CLF foliation
  witnesses for both weak foliations.
* `Papers.arxiv_2301_12543.catWeakUnstableFoliation_prop72_prop73_witness`,
  `Papers.arxiv_2301_12543.catWeakStableFoliation_prop72_prop73_witness`: Proposition 7.2 and
  Proposition 7.3 converse witnesses recovering `i₀ = 0` (`catUnstableField`) and `i₀ = 1`
  (`catStableField`).
* `Papers.arxiv_2301_12543.catSuspension_eq_foliation_ci_witness`: Section 7
  logarithmic coefficient identity witnesses.
* `Papers.arxiv_2301_12543.catSuspension_anosov_joint_witness`: combined joint witness on
  `CatSuspension`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12543

open Bundle Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology
open scoped Papers.arxiv_2301_12543

local instance instIsManifoldCatSuspensionOneWitness : IsManifold CatModel 1 CatSuspension :=
  IsManifold.of_le (n := ∞) (by simp)

/-! ### 1. CLF, nondegeneracy, frame independence, and weak-unstable leaf tangency -/

section CatCLFAndFoliations

/-- Nowhere-vanishing of `catVectorField` on `CatSuspension`. -/
theorem catVectorField_ne_zero (z : CatSuspension) : catVectorField z ≠ 0 := fun h0 ↦ by
  have hn := norm_catVectorField z
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

/-- At every point `z : CatSuspension`, `catStableField z` is a covariant Lyapunov vector with
exponent `-catLyapunovExp`. -/
theorem isCovariantLyapunovVector_catStableField (z : CatSuspension) :
    IsCovariantLyapunovVector CatModel catVectorField z (catStableField z) (-catLyapunovExp) := by
  have hne : catStableField z ≠ 0 := fun h0 ↦ by
    have hn := norm_catStableField z
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hnorm (s : ℝ) :
      ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z (catStableField z)‖ =
        Real.exp (-catLyapunovExp * s) := by
    rw [mfderiv_flowOf_catVectorField_catStableField, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_catStableField, mul_one]
  refine isCovariantLyapunovVector_iff.mpr ⟨hne, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
    dsimp only
    rw [hnorm s, Real.log_exp, mul_div_cancel_right₀ _ hs.ne']
  · refine tendsto_const_nhds.congr' ((eventually_lt_atBot (0 : ℝ)).mono fun s hs ↦ ?_)
    dsimp only
    rw [hnorm s, Real.log_exp, mul_div_cancel_right₀ _ hs.ne]

/-- `catUnstableField` is a global smooth covariant Lyapunov field on `CatSuspension` with
exponent `catLyapunovExp`. -/
theorem isCovariantLyapunovField_catUnstableField :
    IsCovariantLyapunovField CatModel catVectorField univ catUnstableField catLyapunovExp := by
  refine isCovariantLyapunovField_iff.mpr
    ⟨isFlowInvariant_univ _, contMDiff_catUnstableField.continuous.continuousOn, fun z _ ↦ ?_,
      fun z _ ↦ isCovariantLyapunovVector_catUnstableField z⟩
  rw [show (fun t : ℝ ↦ ‖catUnstableField (TauCeti.flowOf catVectorField t z)‖) =
      fun _ ↦ (1 : ℝ) from funext fun t ↦ norm_catUnstableField _]
  exact contDiff_const

/-- `catStableField` is a global smooth covariant Lyapunov field on `CatSuspension` with
exponent `-catLyapunovExp`. -/
theorem isCovariantLyapunovField_catStableField :
    IsCovariantLyapunovField CatModel catVectorField univ catStableField (-catLyapunovExp) := by
  refine isCovariantLyapunovField_iff.mpr
    ⟨isFlowInvariant_univ _, contMDiff_catStableField.continuous.continuousOn, fun z _ ↦ ?_,
      fun z _ ↦ isCovariantLyapunovVector_catStableField z⟩
  rw [show (fun t : ℝ ↦ ‖catStableField (TauCeti.flowOf catVectorField t z)‖) =
      fun _ ↦ (1 : ℝ) from funext fun t ↦ norm_catStableField _]
  exact contDiff_const

private lemma catTangent_eq_frame_sum_witness (z : CatSuspension)
    (v : TangentSpace CatModel z) :
    v = inner ℝ (catVectorField z) v • catVectorField z +
      inner ℝ (catUnstableField z) v • catUnstableField z +
      inner ℝ (catStableField z) v • catStableField z := by
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace CatModel z) :=
    OrthonormalBasis.mkOfOrthogonalEqBot (orthonormal_catGlobalFrame z) (by
      have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace CatModel z) := by
        rw [Fintype.card_fin, finrank_tangentSpace_catSuspension]
      rw [(orthonormal_catGlobalFrame z).linearIndependent.span_eq_top_of_card_eq_finrank hcard,
        Submodule.top_orthogonal_eq_bot])
  have hr := (b.sum_repr' v).symm
  rw [Fin.sum_univ_three] at hr
  have hb0 : b 0 = catVectorField z := by simp [b]
  have hb1 : b 1 = catUnstableField z := by simp [b]
  have hb2 : b 2 = catStableField z := by simp [b]
  rwa [hb0, hb1, hb2] at hr

private lemma norm_sq_catFrame_comb_witness (y : CatSuspension) (a x1 x2 : ℝ) :
    ‖a • catVectorField y + x1 • catUnstableField y + x2 • catStableField y‖ ^ 2 =
      a ^ 2 + x1 ^ 2 + x2 ^ 2 := by
  let e0 := catVectorField y
  let e1 := catUnstableField y
  let e2 := catStableField y
  have h00 : ⟪e0, e0⟫ = 1 := inner_catVectorField_self y
  have h11 : ⟪e1, e1⟫ = 1 := inner_catUnstableField_self y
  have h22 : ⟪e2, e2⟫ = 1 := inner_catStableField_self y
  have h01 : ⟪e0, e1⟫ = 0 := inner_catVectorField_catUnstableField y
  have h10 : ⟪e1, e0⟫ = 0 := inner_catUnstableField_catVectorField y
  have h02 : ⟪e0, e2⟫ = 0 := inner_catVectorField_catStableField y
  have h20 : ⟪e2, e0⟫ = 0 := inner_catStableField_catVectorField y
  have h12 : ⟪e1, e2⟫ = 0 := inner_catUnstableField_catStableField y
  have h21 : ⟪e2, e1⟫ = 0 := inner_catStableField_catUnstableField y
  rw [← real_inner_self_eq_norm_sq]
  change ⟪a • e0 + x1 • e1 + x2 • e2, a • e0 + x1 • e1 + x2 • e2⟫ = a ^ 2 + x1 ^ 2 + x2 ^ 2
  rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right,
    inner_add_right, inner_add_right, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    h00, h11, h22, h01, h10, h02, h20, h12, h21]
  ring

private lemma catCLV_eq_smul_stable_witness (z : CatSuspension) (v : TangentSpace CatModel z)
    (hv : IsCovariantLyapunovVector CatModel catVectorField z v (-catLyapunovExp)) :
    ∃ c : ℝ, v = c • catStableField z := by
  have hv_eq := catTangent_eq_frame_sum_witness z v
  generalize ha_eq : inner ℝ (catVectorField z) v = a at hv_eq
  generalize hb_eq : inner ℝ (catUnstableField z) v = bcoef at hv_eq
  generalize hc_eq : inner ℝ (catStableField z) v = c at hv_eq
  have hab : a ^ 2 + bcoef ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    let m := Real.sqrt (a ^ 2 + bcoef ^ 2)
    have hm_pos : 0 < m := Real.sqrt_pos.mpr hpos
    have hle_ev : ∀ᶠ s : ℝ in atTop,
        Real.log m / s ≤
          Real.log ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z v‖ / s := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      let y := TauCeti.flowOf catVectorField s z
      have hws : mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z v =
          a • catVectorField y +
          (bcoef * Real.exp (catLyapunovExp * s)) • catUnstableField y +
          (c * Real.exp (-catLyapunovExp * s)) • catStableField y := by
        dsimp only [y]
        conv_lhs => rw [hv_eq]
        rw [map_add, map_add, map_smul, map_smul, map_smul,
          mfderiv_flowOf_catVectorField_self, mfderiv_flowOf_catVectorField_catUnstableField,
          mfderiv_flowOf_catVectorField_catStableField, smul_smul, smul_smul, mul_comm bcoef _,
          mul_comm c _]
      have hsq : ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z v‖ ^ 2 =
          a ^ 2 + (bcoef * Real.exp (catLyapunovExp * s)) ^ 2 +
            (c * Real.exp (-catLyapunovExp * s)) ^ 2 := by
        rw [hws]
        exact norm_sq_catFrame_comb_witness y a _ _
      have hexp_ge : 1 ≤ Real.exp (catLyapunovExp * s) ^ 2 := by
        have h1 : 1 ≤ Real.exp (catLyapunovExp * s) :=
          Real.one_le_exp (mul_nonneg catLyapunovExp_pos.le hs.le)
        nlinarith
      have hmsq : m ^ 2 ≤
          ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z v‖ ^ 2 := by
        rw [Real.sq_sqrt hpos.le, hsq, mul_pow]
        have hbsq : bcoef ^ 2 ≤ bcoef ^ 2 * Real.exp (catLyapunovExp * s) ^ 2 :=
          le_mul_of_one_le_right (sq_nonneg bcoef) hexp_ge
        have hcsq : 0 ≤ (c * Real.exp (-catLyapunovExp * s)) ^ 2 := sq_nonneg _
        linarith
      have hm_le : m ≤ ‖mfderiv CatModel CatModel (TauCeti.flowOf catVectorField s) z v‖ := by
        have habs := sq_le_sq.mp hmsq
        rwa [abs_of_pos hm_pos, abs_of_nonneg (norm_nonneg _)] at habs
      exact div_le_div_of_nonneg_right (Real.log_le_log hm_pos hm_le) hs.le
    have hlim0 : Tendsto (fun s : ℝ ↦ Real.log m / s) atTop (𝓝 0) :=
      squeeze_zero_norm (fun s ↦ by rw [Real.norm_eq_abs, abs_div])
        ((tendsto_const_nhds (x := |Real.log m|)).div_atTop tendsto_abs_atTop_atTop)
    have hge := le_of_tendsto_of_tendsto hlim0 hv.tendsto_atTop hle_ev
    exact absurd (hge.trans_lt (neg_lt_zero.mpr catLyapunovExp_pos)) (lt_irrefl 0)
  have ha0 : a = 0 := sq_eq_zero_iff.mp
    (le_antisymm (le_trans (le_add_of_nonneg_right (sq_nonneg bcoef)) hab) (sq_nonneg a))
  have hb0 : bcoef = 0 := sq_eq_zero_iff.mp
    (le_antisymm (le_trans (le_add_of_nonneg_left (sq_nonneg a)) hab) (sq_nonneg bcoef))
  exact ⟨c, by rw [hv_eq, ha0, hb0, zero_smul, zero_smul, zero_add, zero_add]⟩

/-- `-catLyapunovExp` is a nondegenerate Lyapunov exponent on all of `CatSuspension`. -/
theorem isNondegenerateLyapunovExponentOn_catStable :
    IsNondegenerateLyapunovExponentOn CatModel catVectorField univ (-catLyapunovExp) := by
  refine isNondegenerateLyapunovExponentOn_iff.mpr
    ⟨fun z _ ↦ ⟨catStableField z, isCovariantLyapunovVector_catStableField z⟩,
      fun z _ u w hu hw ↦ ?_⟩
  obtain ⟨c₁, rfl⟩ := catCLV_eq_smul_stable_witness z u hu
  obtain ⟨c₂, rfl⟩ := catCLV_eq_smul_stable_witness z w hw
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hu.ne_zero (by rw [h0, zero_smul])
  exact ⟨c₂ * c₁⁻¹, by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc₁_ne, mul_one]⟩

/-- Global linear independence of `(catVectorField z, catUnstableField z, catStableField z)` on
`CatSuspension`. -/
theorem linearIndependent_catFrame (z : CatSuspension) :
    LinearIndependent ℝ (Fin.cons (catVectorField z)
      (fun i : Fin 2 ↦ ![catUnstableField, catStableField] i z)) := by
  have heq : Fin.cons (catVectorField z)
      (fun i : Fin 2 ↦ ![catUnstableField, catStableField] i z) =
      ![catVectorField z, catUnstableField z, catStableField z] := by
    funext i; fin_cases i <;> rfl
  rw [heq]
  exact (orthonormal_catGlobalFrame z).linearIndependent

/-- `catVectorField` is everywhere tangent to `catWeakUnstableFoliation`. -/
theorem catVectorField_mem_catWeakUnstableFoliation (z : CatSuspension) :
    catVectorField z ∈ catWeakUnstableFoliation.distribution z := by
  rw [catWeakUnstableFoliation_distribution]
  exact Submodule.subset_span ⟨0, rfl⟩

/-- Every leaf of `catWeakUnstableFoliation` contains whole trajectories of `catVectorField`. -/
theorem flowOf_catVectorField_mem_catWeakUnstableLeaf (z : CatSuspension) (t : ℝ) :
    TauCeti.flowOf catVectorField t z ∈ catWeakUnstableFoliation.leaf z := by
  by_cases ht0 : t = 0
  · subst ht0; rw [TauCeti.flowOf_zero]; exact catWeakUnstableFoliation.mem_leaf_self z
  let γ : ℝ → CatSuspension := fun s ↦ TauCeti.flowOf catVectorField s z
  have hγ_mdiff : ContMDiff 𝓘(ℝ, ℝ) CatModel 1 γ := fun s ↦
    TauCeti.contMDiffAt_flowOf_comp le_rfl (contMDiff_catVectorField.of_le (by simp))
      contMDiffAt_id contMDiffAt_const (isCompleteVectorField_catVectorField.mem_flowDomain s z)
  have hlt : min 0 t < max 0 t := min_lt_max.mpr (Ne.symm ht0)
  have htan : ∀ u ∈ Icc (min 0 t) (max 0 t),
      TauCeti.Manifold.curveVelocityWithin CatModel γ (Icc (min 0 t) (max 0 t)) u ∈
        catWeakUnstableFoliation.distribution (γ u) := by
    intro u hu
    have hdom : {s | (s, z) ∈ TauCeti.flowDomain catVectorField} ∈ 𝓝 u := by
      rw [show {s | (s, z) ∈ TauCeti.flowDomain catVectorField} = univ from
        eq_univ_iff_forall.mpr fun s ↦ isCompleteVectorField_catVectorField.mem_flowDomain s z]
      exact Filter.univ_mem
    have hm :=
      (TauCeti.isMIntegralCurveOn_flowOf (contMDiff_catVectorField.of_le (by simp)) z
        ).isMIntegralCurveAt hdom
    have hvel := TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
      hm.hasMFDerivAt.hasMFDerivWithinAt (uniqueDiffOn_Icc hlt u hu)
    rw [hvel]
    exact catVectorField_mem_catWeakUnstableFoliation (γ u)
  rw [TauCeti.Foliation.mem_leaf]
  simpa [γ, TauCeti.flowOf_zero] using
    catWeakUnstableFoliation.sameLeaf_of_contMDiffOn_of_tangent hγ_mdiff.contMDiffOn htan
      (mem_Icc.mpr ⟨min_le_left 0 t, le_max_left 0 t⟩)
      (mem_Icc.mpr ⟨min_le_right 0 t, le_max_right 0 t⟩)

end CatCLFAndFoliations

/-! ### 2. Joint witnesses for PDE, Prop 6.1, Prop 6.2, Prop 7.1, Props 7.2–7.3, and eq. (42) -/

section JointWitnesses

/-- Global Lie-derivative PDE and unit-norm quadratic-PDE witness for `catUnstableField` on
`CatSuspension`. -/
theorem catUnstableField_eq_and_prop_normalized :
    (∀ z : CatSuspension, HasFlowLieDerivAt CatModel catVectorField catUnstableField z
      (-catLyapunovExp • catUnstableField z)) ∧
    (∀ z : CatSuspension, clfExponentField CatModel catVectorField catUnstableField z =
      catLyapunovExp) ∧
    (∀ z : CatSuspension, metricLieDeriv CatModel catVectorField z
      (catUnstableField z) (catUnstableField z) = 2 * catLyapunovExp) ∧
    (∀ z : CatSuspension, |clfExponentField CatModel catVectorField catUnstableField z| ≤
      (1 / 2 : ℝ) * hilbertSchmidtNorm (metricLieDeriv CatModel catVectorField z)) := by
  have hprop := prop_normalized_clf_equation contMDiff_catVectorField
    isCompleteVectorField_catVectorField isCovariantLyapunovField_catUnstableField
    isNondegenerateLyapunovExponentOn_catVectorField_univ
    (fun z _ ↦ norm_catUnstableField z)
  have hlie (z : CatSuspension) : HasFlowLieDerivAt CatModel catVectorField catUnstableField z
      (-catLyapunovExp • catUnstableField z) := by
    rw [← mlieBracket_catVectorField_catUnstableField z]
    exact hasFlowLieDerivAt_mlieBracket (contMDiff_catVectorField.of_le (by simp))
      ((contMDiff_catUnstableField z).mdifferentiableAt (by simp))
  have hb (z : CatSuspension) :
      clfExponentField CatModel catVectorField catUnstableField z = catLyapunovExp :=
    (eq_clfExponentField_of_hasFlowLieDerivAt (b := fun _ ↦ catLyapunovExp)
      contMDiff_catVectorField isCompleteVectorField_catVectorField
      isCovariantLyapunovField_catUnstableField
      isNondegenerateLyapunovExponentOn_catVectorField_univ (mem_univ z) (hlie z)).symm
  refine ⟨hlie, hb, fun z ↦ ?_, fun z ↦ hprop.2.2 z (mem_univ z)⟩
  have heq := hprop.2.1 z (mem_univ z)
  rw [hb z] at heq
  linarith

/-- Global Lie-derivative PDE and unit-norm quadratic-PDE witness for `catStableField` on
`CatSuspension`. -/
theorem catStableField_eq_and_prop_normalized :
    (∀ z : CatSuspension, HasFlowLieDerivAt CatModel catVectorField catStableField z
      (-(-catLyapunovExp) • catStableField z)) ∧
    (∀ z : CatSuspension, clfExponentField CatModel catVectorField catStableField z =
      -catLyapunovExp) ∧
    (∀ z : CatSuspension, metricLieDeriv CatModel catVectorField z
      (catStableField z) (catStableField z) = -2 * catLyapunovExp) ∧
    (∀ z : CatSuspension, |clfExponentField CatModel catVectorField catStableField z| ≤
      (1 / 2 : ℝ) * hilbertSchmidtNorm (metricLieDeriv CatModel catVectorField z)) := by
  have hprop := prop_normalized_clf_equation contMDiff_catVectorField
    isCompleteVectorField_catVectorField isCovariantLyapunovField_catStableField
    isNondegenerateLyapunovExponentOn_catStable (fun z _ ↦ norm_catStableField z)
  have hlie (z : CatSuspension) : HasFlowLieDerivAt CatModel catVectorField catStableField z
      (-(-catLyapunovExp) • catStableField z) := by
    rw [neg_neg, ← mlieBracket_catVectorField_catStableField z]
    exact hasFlowLieDerivAt_mlieBracket (contMDiff_catVectorField.of_le (by simp))
      ((contMDiff_catStableField z).mdifferentiableAt (by simp))
  have hb (z : CatSuspension) :
      clfExponentField CatModel catVectorField catStableField z = -catLyapunovExp :=
    (eq_clfExponentField_of_hasFlowLieDerivAt (b := fun _ ↦ -catLyapunovExp)
      contMDiff_catVectorField isCompleteVectorField_catVectorField
      isCovariantLyapunovField_catStableField isNondegenerateLyapunovExponentOn_catStable
      (mem_univ z) (hlie z)).symm
  refine ⟨hlie, hb, fun z ↦ ?_, fun z ↦ hprop.2.2 z (mem_univ z)⟩
  have heq := hprop.2.1 z (mem_univ z)
  rw [hb z] at heq
  linarith

/-- Metric Rayleigh-quotient integral and Hilbert–Schmidt upper-bound witness on `(CatSuspension,
catVectorField, catMeasure)` for both `catUnstableField` (`catLyapunovExp`) and `catStableField`
(`-catLyapunovExp`). -/
theorem catSuspension_prop62_witness :
    Integrable (fun z : CatSuspension ↦
      hilbertSchmidtNorm (metricLieDeriv CatModel catVectorField z)) catMeasure ∧
    (catLyapunovExp = ⨍ z : CatSuspension,
      (metricLieDeriv CatModel catVectorField z (catUnstableField z) (catUnstableField z) /
        (2 * ‖catUnstableField z‖ ^ 2)) ∂catMeasure ∧
      |catLyapunovExp| ≤ (1 / (2 * catMeasure.real Set.univ)) *
        ∫ z : CatSuspension, hilbertSchmidtNorm (metricLieDeriv CatModel catVectorField z)
          ∂catMeasure) ∧
    (-catLyapunovExp = ⨍ z : CatSuspension,
      (metricLieDeriv CatModel catVectorField z (catStableField z) (catStableField z) /
        (2 * ‖catStableField z‖ ^ 2)) ∂catMeasure ∧
      |-catLyapunovExp| ≤ (1 / (2 * catMeasure.real Set.univ)) *
        ∫ z : CatSuspension, hilbertSchmidtNorm (metricLieDeriv CatModel catVectorField z)
          ∂catMeasure) := by
  have hu := prop_lyapunov_exponent_integral_of_compactSpace contMDiff_catVectorField
    measurePreserving_flowOf_catVectorField isErgodicSemiflow_flowOf_catVectorField
    (by simp : catMeasure (univ : Set CatSuspension)ᶜ = 0)
    isCovariantLyapunovField_catUnstableField
    isNondegenerateLyapunovExponentOn_catVectorField_univ
  have hs := prop_lyapunov_exponent_integral_of_compactSpace contMDiff_catVectorField
    measurePreserving_flowOf_catVectorField isErgodicSemiflow_flowOf_catVectorField
    (by simp : catMeasure (univ : Set CatSuspension)ᶜ = 0)
    isCovariantLyapunovField_catStableField isNondegenerateLyapunovExponentOn_catStable
  have hbu := abs_lyapunov_exponent_le_integral_hilbertSchmidtNorm_of_compactSpace
    contMDiff_catVectorField measurePreserving_flowOf_catVectorField
    isErgodicSemiflow_flowOf_catVectorField
    (by simp : catMeasure (univ : Set CatSuspension)ᶜ = 0)
    isCovariantLyapunovField_catUnstableField
    isNondegenerateLyapunovExponentOn_catVectorField_univ
  have hbs := abs_lyapunov_exponent_le_integral_hilbertSchmidtNorm_of_compactSpace
    contMDiff_catVectorField measurePreserving_flowOf_catVectorField
    isErgodicSemiflow_flowOf_catVectorField
    (by simp : catMeasure (univ : Set CatSuspension)ᶜ = 0)
    isCovariantLyapunovField_catStableField isNondegenerateLyapunovExponentOn_catStable
  exact ⟨hu.1, ⟨hu.2.2.1, hbu⟩, ⟨hs.2.2.1, hbs⟩⟩

private lemma linearIndependent_cat_pair (j : Fin 2) (z : CatSuspension) :
    LinearIndependent ℝ ![catVectorField z, ![catUnstableField, catStableField] j z] := by
  let idx : Fin 2 → Fin 3 := fun a ↦ match a with
    | 0 => 0
    | 1 => if j = 0 then 1 else 2
  have hinj : Function.Injective idx := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> fin_cases j <;> simp_all [idx]
  have heq : ![catVectorField z, ![catUnstableField, catStableField] j z] =
      ![catVectorField z, catUnstableField z, catStableField z] ∘ idx := by
    funext a
    fin_cases a <;> fin_cases j <;> rfl
  rw [heq]
  exact (orthonormal_catGlobalFrame z).linearIndependent.comp idx hinj

/-- Direct CLF-to-foliation witness on `U = ⊤ : Opens CatSuspension`: both `catUnstableField`
and `catStableField` generate `C^∞` rank-2 involutive foliations whose distributions match
`catWeakUnstableFoliation` and `catWeakStableFoliation`, whose leaves contain full
`catVectorField`-trajectories, and which admit 2D `C^∞` integral slice-charts everywhere. -/
theorem catSuspension_prop71_witness :
    let U : TopologicalSpace.Opens CatSuspension := ⊤
    (∃ Φu : TauCeti.Foliation CatModel (⊤ : ℕ∞) U 2,
      (∀ x : U, (Φu.distribution x).map
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := CatModel) x).toLinearMap =
        catWeakUnstableFoliation.distribution (x : CatSuspension)) ∧
      (∀ (x : U) (t : ℝ), ∃ ht : TauCeti.flowOf catVectorField t (x : CatSuspension) ∈
          (U : Set CatSuspension),
        ⟨TauCeti.flowOf catVectorField t (x : CatSuspension), ht⟩ ∈ Φu.leaf x) ∧
      (∀ x : U, ∃ (W : Submodule ℝ (ℝ × (ℝ × ℝ)))
        (Ψ : PartialDiffeomorph CatModel 𝓘(ℝ, ℝ × (ℝ × ℝ)) U (ℝ × (ℝ × ℝ)) (⊤ : ℕ∞))
        (V : TopologicalSpace.Opens W) (u : V) (f : V → U),
        Module.finrank ℝ W = 2 ∧ x ∈ Ψ.source ∧
          (∀ y ∈ Ψ.source,
            (Φu.distribution y).map (mfderiv CatModel 𝓘(ℝ, ℝ × (ℝ × ℝ)) Ψ y).toLinearMap = W) ∧
          f u = x ∧ Set.range f ⊆ Ψ.source ∧ Topology.IsEmbedding f ∧
          TauCeti.IsSliceChart Ψ.toOpenPartialHomeomorph
            (Set.range fun w : W ↦ Ψ x + (w : ℝ × (ℝ × ℝ))) (Set.range f) ∧
          TauCeti.IsIntegralManifold 𝓘(ℝ, W) (⊤ : ℕ∞) Φu.distribution f)) ∧
    (∃ Φs : TauCeti.Foliation CatModel (⊤ : ℕ∞) U 2,
      (∀ x : U, (Φs.distribution x).map
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := CatModel) x).toLinearMap =
        catWeakStableFoliation.distribution (x : CatSuspension)) ∧
      (∀ (x : U) (t : ℝ), ∃ ht : TauCeti.flowOf catVectorField t (x : CatSuspension) ∈
          (U : Set CatSuspension),
        ⟨TauCeti.flowOf catVectorField t (x : CatSuspension), ht⟩ ∈ Φs.leaf x) ∧
      (∀ x : U, ∃ (W : Submodule ℝ (ℝ × (ℝ × ℝ)))
        (Ψ : PartialDiffeomorph CatModel 𝓘(ℝ, ℝ × (ℝ × ℝ)) U (ℝ × (ℝ × ℝ)) (⊤ : ℕ∞))
        (V : TopologicalSpace.Opens W) (u : V) (f : V → U),
        Module.finrank ℝ W = 2 ∧ x ∈ Ψ.source ∧
          (∀ y ∈ Ψ.source,
            (Φs.distribution y).map (mfderiv CatModel 𝓘(ℝ, ℝ × (ℝ × ℝ)) Ψ y).toLinearMap = W) ∧
          f u = x ∧ Set.range f ⊆ Ψ.source ∧ Topology.IsEmbedding f ∧
          TauCeti.IsSliceChart Ψ.toOpenPartialHomeomorph
            (Set.range fun w : W ↦ Ψ x + (w : ℝ × (ℝ × ℝ))) (Set.range f) ∧
          TauCeti.IsIntegralManifold 𝓘(ℝ, W) (⊤ : ℕ∞) Φs.distribution f)) := by
  intro U
  have hu := prop_clf_generates_foliation (U := U) (m := (⊤ : ℕ∞)) le_top
    contMDiff_catVectorField isCompleteVectorField_catVectorField
    isCovariantLyapunovField_catUnstableField
    isNondegenerateLyapunovExponentOn_catVectorField_univ
    contMDiff_catUnstableField.contMDiffOn (fun z _ ↦ linearIndependent_cat_pair 0 z)
  have hs := prop_clf_generates_foliation (U := U) (m := (⊤ : ℕ∞)) le_top
    contMDiff_catVectorField isCompleteVectorField_catVectorField
    isCovariantLyapunovField_catStableField isNondegenerateLyapunovExponentOn_catStable
    contMDiff_catStableField.contMDiffOn (fun z _ ↦ linearIndependent_cat_pair 1 z)
  obtain ⟨Φu, hΦu_dist, hΦu_leaf, hΦu_slice⟩ := hu
  obtain ⟨Φs, hΦs_dist, hΦs_leaf, hΦs_slice⟩ := hs
  have map_span_pair (v : (z : CatSuspension) → TangentSpace CatModel z) (x : U) :
      (Submodule.span ℝ (Set.range ![restrictVectorField U catVectorField x,
          restrictVectorField U v x])).map
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := CatModel) x).toLinearMap =
      Submodule.span ℝ
        (Set.range ![catVectorField (x : CatSuspension), v (x : CatSuspension)]) := by
    rw [Submodule.map_span, ← Set.range_comp]
    have h0 : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := CatModel) x).toLinearMap
        (restrictVectorField U catVectorField x) = catVectorField (x : CatSuspension) := by
      rw [restrictVectorField_apply]
      exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := CatModel) x).apply_symm_apply _
    have h1 : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := CatModel) x).toLinearMap
        (restrictVectorField U v x) = v (x : CatSuspension) := by
      rw [restrictVectorField_apply]
      exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := CatModel) x).apply_symm_apply _
    congr 1
    refine congrArg Set.range ?_
    funext j
    fin_cases j
    · simpa using h0
    · simpa using h1
  refine ⟨⟨Φu, fun x ↦ ?_, hΦu_leaf, hΦu_slice⟩, ⟨Φs, fun x ↦ ?_, hΦs_leaf, hΦs_slice⟩⟩
  · rw [hΦu_dist x, map_span_pair, catWeakUnstableFoliation_distribution]
  · rw [hΦs_dist x, map_span_pair, catWeakStableFoliation_distribution]

private lemma catFrame_prop72_hyp :
    Module.finrank ℝ (ℝ × (ℝ × ℝ)) = 2 + 1 ∧
    Function.Injective ![catLyapunovExp, -catLyapunovExp] ∧
    (∀ i : Fin 2, ![catLyapunovExp, -catLyapunovExp] i ≠ 0) ∧
    (∀ i : Fin 2,
      IsCovariantLyapunovField CatModel catVectorField univ
          (![catUnstableField, catStableField] i) (![catLyapunovExp, -catLyapunovExp] i) ∧
        IsNondegenerateLyapunovExponentOn CatModel catVectorField univ
          (![catLyapunovExp, -catLyapunovExp] i)) := by
  refine ⟨by rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self], ?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · have : catLyapunovExp = -catLyapunovExp := hab
      linarith [catLyapunovExp_pos]
    · have : -catLyapunovExp = catLyapunovExp := hab
      linarith [catLyapunovExp_pos]
    · rfl
  · intro i
    fin_cases i
    · exact catLyapunovExp_ne_zero
    · exact neg_ne_zero.mpr catLyapunovExp_ne_zero
  · intro i
    fin_cases i
    · exact ⟨isCovariantLyapunovField_catUnstableField,
        isNondegenerateLyapunovExponentOn_catVectorField_univ⟩
    · exact ⟨isCovariantLyapunovField_catStableField,
        isNondegenerateLyapunovExponentOn_catStable⟩

private lemma integrable_log_norm_unit_cat (w : (z : CatSuspension) → TangentSpace CatModel z)
    (hw : ∀ z, ‖w z‖ = 1) :
    Integrable (fun z : CatSuspension ↦ Real.log ‖w z‖) catMeasure ∧
    Integrable (flowScalarLieDeriv catVectorField (fun z : CatSuspension ↦ Real.log ‖w z‖))
      catMeasure := by
  have hlog : (fun z : CatSuspension ↦ Real.log ‖w z‖) = 0 := funext fun z ↦ by simp [hw z]
  have hL : flowScalarLieDeriv catVectorField (fun z : CatSuspension ↦ Real.log ‖w z‖) = 0 := by
    funext z; rw [flowScalarLieDeriv_apply]; simp [hw]
  exact ⟨hlog ▸ integrable_zero _ _ _, hL ▸ integrable_zero _ _ _⟩

/-- Foliation-to-CLF converse witness for `catWeakUnstableFoliation`: recovers uniquely the
index `i₀ = 0` corresponding to `catUnstableField` (`catLyapunovExp`). -/
theorem catWeakUnstableFoliation_prop72_prop73_witness :
    let v : Fin 2 → (z : CatSuspension) → TangentSpace CatModel z :=
      ![catUnstableField, catStableField]
    ∃ i₀ : Fin 2, i₀ = 0 ∧
      ∀ z : CatSuspension, catWeakUnstableFoliation.distribution z =
        Submodule.span ℝ (Set.range ![catVectorField z, v i₀ z]) := by
  obtain ⟨hk, hlam_inj, hlam_ne, hnondeg⟩ := catFrame_prop72_hyp
  obtain ⟨i₀, hi₀⟩ := prop_foliation_is_clf_foliation_of_compactSpace_univ_of_distinct_le
    catWeakUnstableFoliation hk contMDiff_catVectorField measurePreserving_flowOf_catVectorField
    isErgodicSemiflow_flowOf_catVectorField catVectorField_ne_zero hlam_inj hlam_ne hnondeg
    (fun z t ↦ TauCeti.Foliation.mem_leaf.mp (flowOf_catVectorField_mem_catWeakUnstableLeaf z t))
  refine ⟨i₀, ?_, hi₀⟩
  by_cases hi0 : i₀ = 0
  · exact hi0
  · exfalso
    have hi1 : i₀ = 1 := by fin_cases i₀ <;> simp_all
    rw [hi1] at hi₀
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hi₀
    let z := catMk 0 (0, 0)
    have hmem : catUnstableField z ∈
        Submodule.span ℝ (Set.range ![catVectorField z, catStableField z]) := by
      rw [← hi₀ z, catWeakUnstableFoliation_distribution]
      exact Submodule.subset_span ⟨1, rfl⟩
    have hspan : Set.range ![catVectorField z, catStableField z] =
        {catVectorField z, catStableField z} := by
      ext w
      refine ⟨by rintro ⟨j, rfl⟩; fin_cases j <;> simp, ?_⟩
      rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    rw [hspan, Submodule.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    have hin := congrArg (fun u ↦ inner ℝ u (catUnstableField z)) hab
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_catVectorField_catUnstableField,
      inner_catStableField_catUnstableField, inner_catUnstableField_self] at hin
    norm_num at hin

/-- Foliation-to-CLF converse witness for `catWeakStableFoliation`: recovers uniquely the index
`i₀ = 1` corresponding to `catStableField` (`-catLyapunovExp`). -/
theorem catWeakStableFoliation_prop72_prop73_witness :
    let v : Fin 2 → (z : CatSuspension) → TangentSpace CatModel z :=
      ![catUnstableField, catStableField]
    ∃ i₀ : Fin 2, i₀ = 1 ∧
      ∀ z : CatSuspension, catWeakStableFoliation.distribution z =
        Submodule.span ℝ (Set.range ![catVectorField z, v i₀ z]) := by
  obtain ⟨hk, hlam_inj, hlam_ne, hnondeg⟩ := catFrame_prop72_hyp
  obtain ⟨i₀, hi₀⟩ := prop_foliation_is_clf_foliation_of_compactSpace_univ_of_distinct_le
    catWeakStableFoliation hk contMDiff_catVectorField measurePreserving_flowOf_catVectorField
    isErgodicSemiflow_flowOf_catVectorField catVectorField_ne_zero hlam_inj hlam_ne hnondeg
    (fun z t ↦ TauCeti.Foliation.mem_leaf.mp (flowOf_catVectorField_mem_catWeakStableLeaf z t))
  refine ⟨i₀, ?_, hi₀⟩
  by_cases hi1 : i₀ = 1
  · exact hi1
  · exfalso
    have hi0 : i₀ = 0 := by fin_cases i₀ <;> simp_all
    rw [hi0] at hi₀
    simp only [Matrix.cons_val_zero] at hi₀
    let z := catMk 0 (0, 0)
    have hmem : catStableField z ∈
        Submodule.span ℝ (Set.range ![catVectorField z, catUnstableField z]) := by
      rw [← hi₀ z, catWeakStableFoliation_distribution]
      exact Submodule.subset_span ⟨1, rfl⟩
    have hspan : Set.range ![catVectorField z, catUnstableField z] =
        {catVectorField z, catUnstableField z} := by
      ext w
      refine ⟨by rintro ⟨j, rfl⟩; fin_cases j <;> simp, ?_⟩
      rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    rw [hspan, Submodule.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    have hin := congrArg (fun u ↦ inner ℝ u (catStableField z)) hab
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_catVectorField_catStableField,
      inner_catUnstableField_catStableField, inner_catStableField_self] at hin
    norm_num at hin

/-- Logarithmic coefficient identity witness on `CatSuspension`, both directly on
`(catUnstableField, catStableField)` and via `eq_foliation_ci_of_foliation` for the
`clfFoliation` of `catUnstableField` on `U = ⊤`. -/
theorem catSuspension_eq_foliation_ci_witness :
    (∀ z : CatSuspension, flowScalarLieDeriv catVectorField
        (fun _ ↦ Real.log |(1 : ℝ)|) z =
      clfExponentField CatModel catVectorField catUnstableField z - catLyapunovExp) ∧
    (⨍ z : CatSuspension, clfExponentField CatModel catVectorField catUnstableField z ∂catMeasure =
      catLyapunovExp) ∧
    (⨍ z : CatSuspension, clfExponentField CatModel catVectorField catStableField z ∂catMeasure =
      -catLyapunovExp) ∧
    (∃ c : CatSuspension → ℝ,
      (∀ z : CatSuspension, c z ≠ 0 ∧ Real.log |c z| = -Real.log ‖catUnstableField z‖) ∧
      ⨍ z : CatSuspension, clfExponentField CatModel catVectorField catUnstableField z ∂catMeasure =
        catLyapunovExp ∧
      ∫ z : CatSuspension, flowScalarLieDeriv catVectorField (fun y ↦ Real.log |c y|) z
        ∂catMeasure = 0) := by
  let U : TopologicalSpace.Opens CatSuspension := ⊤
  have hu := eq_foliation_ci_of_hasFlowLieDerivAt contMDiff_catVectorField
    isCompleteVectorField_catVectorField measurePreserving_flowOf_catVectorField
    isErgodicSemiflow_flowOf_catVectorField
    (by simp : catMeasure (univ : Set CatSuspension)ᶜ = 0)
    isCovariantLyapunovField_catUnstableField
    isNondegenerateLyapunovExponentOn_catVectorField_univ
    (c := fun _ ↦ 1) (β := fun _ ↦ catLyapunovExp)
    (fun z _ ↦ by rw [one_smul, norm_catUnstableField])
    (fun z _ ↦ by simpa only [one_smul] using catUnstableField_eq_and_prop_normalized.1 z)
  have hs := eq_foliation_ci_of_hasFlowLieDerivAt contMDiff_catVectorField
    isCompleteVectorField_catVectorField measurePreserving_flowOf_catVectorField
    isErgodicSemiflow_flowOf_catVectorField
    (by simp : catMeasure (univ : Set CatSuspension)ᶜ = 0)
    isCovariantLyapunovField_catStableField
    isNondegenerateLyapunovExponentOn_catStable
    (c := fun _ ↦ 1) (β := fun _ ↦ -catLyapunovExp)
    (fun z _ ↦ by rw [one_smul, norm_catStableField])
    (fun z _ ↦ by simpa only [one_smul] using catStableField_eq_and_prop_normalized.1 z)
  obtain ⟨hlog_u, hLlog_u⟩ := integrable_log_norm_unit_cat catUnstableField norm_catUnstableField
  obtain ⟨hlog_s, hLlog_s⟩ := integrable_log_norm_unit_cat catStableField norm_catStableField
  have hu_fin := hu.2.2.2.2 (integrable_const _) hlog_u hLlog_u
  have hs_fin := hs.2.2.2.2 (integrable_const _) hlog_s hLlog_s
  obtain ⟨hk, -, -, hnondeg_univ⟩ := catFrame_prop72_hyp
  have hli0 : ∀ z ∈ (U : Set CatSuspension),
      LinearIndependent ℝ ![catVectorField z, catUnstableField z] := fun z _ ↦ by
    simpa using linearIndependent_cat_pair 0 z
  let Φu := clfFoliation (U := U) (m := (∞ : ℕ∞ω)) (by simp) contMDiff_catVectorField
    isCompleteVectorField_catVectorField isCovariantLyapunovField_catUnstableField
    isNondegenerateLyapunovExponentOn_catVectorField_univ
    contMDiff_catUnstableField.contMDiffOn hli0
  have hmem : ∀ z : U, restrictVectorField U catVectorField z ∈ Φu.distribution z := fun z ↦ by
    dsimp only [Φu]
    rw [clfFoliation_distribution]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hnondeg : ∀ i : Fin 2,
      IsCovariantLyapunovField CatModel catVectorField (U : Set CatSuspension)
          (![catUnstableField, catStableField] i) (![catLyapunovExp, -catLyapunovExp] i) ∧
        IsNondegenerateLyapunovExponentOn CatModel catVectorField (U : Set CatSuspension)
          (![catLyapunovExp, -catLyapunovExp] i) := fun i ↦ by
    dsimp only [U]
    rw [TopologicalSpace.Opens.coe_top]
    exact hnondeg_univ i
  have hspan : ∀ z : U, Φu.distribution z = Submodule.span ℝ
      (Set.range ![restrictVectorField U catVectorField z,
        restrictVectorField U (![catUnstableField, catStableField] (0 : Fin 2)) z]) :=
    fun z ↦ by
      dsimp only [Φu]
      rw [clfFoliation_distribution]
      simp only [Matrix.cons_val_zero]
  obtain ⟨c, -, hc_log, -, -, -, hfol_fin⟩ := eq_foliation_ci_of_foliation Φu hk
    contMDiff_catVectorField isCompleteVectorField_catVectorField
    measurePreserving_flowOf_catVectorField isErgodicSemiflow_flowOf_catVectorField
    catSuspension_prop62_witness.1 (by dsimp only [U]; simp) hnondeg hmem
    (fun z _ ↦ linearIndependent_catFrame z) hspan
  have hc_fin := hfol_fin hlog_u hLlog_u
  exact ⟨fun z ↦ hu.2.1 z (mem_univ z), hu_fin.2.2.1, hs_fin.2.2.1,
    ⟨c, fun z ↦ hc_log z (mem_univ z), hc_fin.2.2.1, hc_fin.2.2.2.2⟩⟩

/-- Combined joint non-vacuity witness on `(CatSuspension, catVectorField, catMeasure)` confirming
simultaneously: (1) `(catVectorField, catUnstableField, catStableField)` are smooth, globally
orthonormal CLFs with pairwise distinct exponents `(0, catLyapunovExp, -catLyapunovExp)` and
nondegenerate unstable/stable exponents; (2) global flow Lie-derivative PDEs and unit-norm
quadratic PDEs; (3) metric Rayleigh-quotient integral formulas and Hilbert–Schmidt bounds;
(4) direct CLF-foliation constructions; (5) converse foliation-to-CLF identifications on both weak
foliations; and (6) logarithmic coefficient identities. -/
theorem catSuspension_anosov_joint_witness :
    IsCovariantLyapunovField CatModel catVectorField Set.univ catVectorField 0 ∧
    IsCovariantLyapunovField CatModel catVectorField Set.univ catUnstableField catLyapunovExp ∧
    IsCovariantLyapunovField CatModel catVectorField Set.univ catStableField (-catLyapunovExp) ∧
    IsNondegenerateLyapunovExponentOn CatModel catVectorField Set.univ catLyapunovExp ∧
    IsNondegenerateLyapunovExponentOn CatModel catVectorField Set.univ (-catLyapunovExp) ∧
    (∀ z : CatSuspension, LinearIndependent ℝ (Fin.cons (catVectorField z)
      (fun i : Fin 2 ↦ ![catUnstableField, catStableField] i z))) ∧
    (∀ z : CatSuspension, clfExponentField CatModel catVectorField catUnstableField z =
      catLyapunovExp) ∧
    (∀ z : CatSuspension, clfExponentField CatModel catVectorField catStableField z =
      -catLyapunovExp) ∧
    (catLyapunovExp = ⨍ z : CatSuspension,
      (metricLieDeriv CatModel catVectorField z (catUnstableField z) (catUnstableField z) /
        (2 * ‖catUnstableField z‖ ^ 2)) ∂catMeasure) ∧
    (-catLyapunovExp = ⨍ z : CatSuspension,
      (metricLieDeriv CatModel catVectorField z (catStableField z) (catStableField z) /
        (2 * ‖catStableField z‖ ^ 2)) ∂catMeasure) ∧
    (∃ i₀ : Fin 2, i₀ = 0 ∧
      ∀ z : CatSuspension, catWeakUnstableFoliation.distribution z =
        Submodule.span ℝ (Set.range ![catVectorField z,
          ![catUnstableField, catStableField] i₀ z])) ∧
    (∃ i₀ : Fin 2, i₀ = 1 ∧
      ∀ z : CatSuspension, catWeakStableFoliation.distribution z =
        Submodule.span ℝ (Set.range ![catVectorField z,
          ![catUnstableField, catStableField] i₀ z])) :=
  ⟨isCovariantLyapunovField_catVectorField_zero,
    isCovariantLyapunovField_catUnstableField,
    isCovariantLyapunovField_catStableField,
    isNondegenerateLyapunovExponentOn_catVectorField_univ,
    isNondegenerateLyapunovExponentOn_catStable,
    linearIndependent_catFrame,
    catUnstableField_eq_and_prop_normalized.2.1,
    catStableField_eq_and_prop_normalized.2.1,
    catSuspension_prop62_witness.2.1.1,
    catSuspension_prop62_witness.2.2.1,
    catWeakUnstableFoliation_prop72_prop73_witness,
    catWeakStableFoliation_prop72_prop73_witness⟩

end JointWitnesses

end Papers.arxiv_2301_12543
