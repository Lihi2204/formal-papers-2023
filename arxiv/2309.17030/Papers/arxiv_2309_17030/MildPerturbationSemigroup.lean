module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Magal, "A return-to-home model with
   commuting people and workers", arXiv:2309.17030, https://arxiv.org/abs/2309.17030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SectorialCalculus.Generation
public import PaperLib.Analysis.UnboundedOperator.Complexification
public import Papers.arxiv_2309_17030.MildPerturbation

import PaperLib.Analysis.Semigroups.AnalyticCriterion
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.LinearAlgebra.LinearPMap.RestrictScalars
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Analytic Perturbation Semigroup (`TH3.9`) and Resolvent Neumann Series (`LE3.10`)

Formalizes Theorem 3.9 (`TH3.9`) and Lemma 3.10 (`LE3.10`) of Section 3.3
(`Magal-article.tex:900-953`) under standard Lean axioms:
1. Complexification `diffComplexGen ε = (diffGen ε).complexify` and right half-plane bound.
2. Complexified convection `convComplexGen`, resolvent factorization, and `{Re z > r₀}` bound.
3. Analytic complex semigroup generation, conjugation symmetry, real `fullSemigroup`/`fullOp`,
   generator `diffConvGen`, and mild solution existence/uniqueness (`TH3.9`).
4. Resolvent inclusion `(α₀, +∞) ⊆ ρ(A + B_y)` and Neumann-series expansion (`LE3.10`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_17030

open Filter MeasureTheory Set TauCeti TauCeti.Semigroups Topology
open scoped ENNReal NNReal Real

/-! ### Section 1: Complexified diffusive generator and half-plane sectorial bound -/

private lemma complexGenerator_congr
    {T₁ T₂ : StronglyContinuousSemigroup (Complexification L1R2)} (hT : T₁ = T₂)
    (p₁ : T₁.IsComplexLinear) (p₂ : T₂.IsComplexLinear) :
    T₁.complexGenerator p₁ = T₂.complexGenerator p₂ := by subst hT; rfl

private lemma linearPMap_apply_congr {𝕜 X Y : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [AddCommGroup Y] [Module 𝕜 Y] {A B : X →ₗ.[𝕜] Y} (hAB : A = B) {x y : X} (hxy : x = y)
    (hx : x ∈ A.domain) (hy : y ∈ B.domain) : A ⟨x, hx⟩ = B ⟨y, hy⟩ := by subst hAB hxy; rfl

private lemma diffComplexSemigroup_toSCS (ε : ℝ) :
    (diffComplexSemigroup ε).toStronglyContinuousSemigroup =
      (diffSemigroup ε).toStronglyContinuousSemigroup.complexify := by
  rw [diffComplexSemigroup_def]
  exact ContractionSemigroup.complexify_toStronglyContinuousSemigroup (diffSemigroup ε)

/-- The complex generator of `diffComplexSemigroup ε` is `(diffGen ε).complexify`. -/
theorem diffComplexGen_eq_complexify (ε : ℝ) :
    diffComplexGen ε = (diffGen ε).complexify := by
  rw [diffComplexGen_def, complexGenerator_congr (diffComplexSemigroup_toSCS ε) _
    (diffSemigroup ε).toStronglyContinuousSemigroup.isComplexLinear_complexify]
  apply LinearPMap.eq_of_eq_graph; ext ⟨z, w⟩
  rw [LinearPMap.mem_graph_complexify_iff,
    StronglyContinuousSemigroup.mem_complexify_complexGenerator_graph_iff, diffGen_def]

theorem diffComplexGen_domain_eq (ε : ℝ) :
    (diffComplexGen ε).domain = (diffGen ε).domain.complexify := by
  rw [diffComplexGen_eq_complexify ε, LinearPMap.complexify_domain]

@[simp]
theorem mem_diffComplexGen_domain_iff (ε : ℝ) (z : Complexification L1R2) :
    z ∈ (diffComplexGen ε).domain ↔ z.re ∈ (diffGen ε).domain ∧ z.im ∈ (diffGen ε).domain := by
  rw [diffComplexGen_eq_complexify ε, LinearPMap.mem_domain_complexify_iff]

theorem dense_diffComplexGen_domain (ε : ℝ) :
    Dense ((diffComplexGen ε).domain : Set (Complexification L1R2)) := by
  rw [diffComplexGen_def, StronglyContinuousSemigroup.complexGenerator_domain]
  exact (diffComplexSemigroup ε).toStronglyContinuousSemigroup.dense_complexDomain
    (isComplexLinear_diffComplexSemigroup ε)

/-- Uniform right half-plane sectorial bound for the complexified diffusive resolvent
(`Section 3.3`): there exists `M_A > 0` such that `‖z • diffComplexResolvent ε z‖ ≤ M_A`
for all `z` with `Re z > 0`. -/
theorem exists_norm_smul_diffComplexResolvent_le {ε : ℝ} (hε : 0 < ε) :
    ∃ M_A : ℝ, 0 < M_A ∧ ∀ z : ℂ, 0 < z.re → ‖z • diffComplexResolvent ε z‖ ≤ M_A := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_diffGen_diffOp_le
  let S := (diffSemigroup ε).toStronglyContinuousSemigroup
  have hba : S.complexify.IsBoundedAnalyticSemigroup S.isComplexLinear_complexify := by
    refine S.complexify_isBoundedAnalyticSemigroup_of_hasGrowthBound_of_parabolicSmoothing
      (diffSemigroup ε).hasGrowthBound hC₁0 fun t ht u ↦ ?_
    have hm : S.realOperator t u ∈ S.generator.domain := by
      rw [S.generator_domain, ← diffGen_domain_eq, ← diffOp_def]
      exact diffOp_mem_domain_of_pos hε ht u
    refine ⟨hm, ?_⟩
    rw [linearPMap_apply_congr (diffGen_def ε).symm (by rw [diffOp_def]) hm
      (diffOp_mem_domain_of_pos hε ht u)]
    exact hC₁ hε ht u
  obtain ⟨ω, ⟨hω0, hωπ⟩, _⟩ :=
    (S.complexify.isBoundedAnalyticSemigroup_iff_exists_isSectorialOfAngle
      S.isComplexLinear_complexify).mp hba
  have hsec : (-diffComplexGen ε).IsSectorialOfAngle ω := by
    rwa [show diffComplexGen ε = S.complexify.complexGenerator S.isComplexLinear_complexify by
      rw [diffComplexGen_def]; exact complexGenerator_congr (diffComplexSemigroup_toSCS ε) _ _]
  let θ : ℝ := (ω + Real.pi / 2) / 2
  have hθπ2 : θ < Real.pi / 2 := by dsimp only [θ]; linarith
  obtain ⟨M_A, hMA_pos, hbound⟩ := hsec.exists_resolvent_bound
    (by dsimp only [θ]; linarith) (hθπ2.trans (by linarith))
  refine ⟨M_A, hMA_pos, fun z hz ↦ ?_⟩
  have hneg_not : -z ∉ Complex.closedSector θ := by
    intro hmem; rw [Complex.mem_closedSector_iff] at hmem
    have hneg_re : (-z).re < 0 := by simpa using hz
    rcases hmem with hz0 | harg
    · simp [hz0] at hneg_re
    · have hnz : -z ≠ 0 := fun h0 ↦ by simp [h0] at hneg_re
      have hcos : 0 < Real.cos (-z).arg := by
        rw [← Real.cos_abs]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg (-z).arg, Real.pi_pos],
          harg.trans_lt hθπ2⟩
      have hre_pos : 0 < (-z).re := by
        rw [← Complex.norm_mul_cos_arg (-z)]; exact mul_pos (norm_pos_iff.mpr hnz) hcos
      linarith
  rw [show z • diffComplexResolvent ε z = (-z) • (-diffComplexGen ε).resolvent (-z) by
    rw [diffComplexResolvent_def, LinearPMap.resolvent_neg (mem_resolventSet_diffComplexGen ε hz),
      neg_smul, smul_neg, neg_neg]]
  exact hbound (-z) hneg_not

/-! ### Section 2: Complexified convection and half-plane perturbation bound -/

/-- Complexification `(convGen C hC).complexify` of the convection generator `B_y`. -/
def convComplexGen (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    Complexification L1R2 →ₗ.[ℂ] Complexification L1R2 :=
  (convGen C hC).complexify

theorem convComplexGen_def (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    convComplexGen C hC = (convGen C hC).complexify :=
  (rfl)

theorem convComplexGen_domain_eq (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    (convComplexGen C hC).domain = (convGen C hC).domain.complexify :=
  (convGen C hC).complexify_domain

@[simp]
theorem mem_convComplexGen_domain_iff (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (z : Complexification L1R2) :
    z ∈ (convComplexGen C hC).domain ↔
      z.re ∈ (convGen C hC).domain ∧ z.im ∈ (convGen C hC).domain :=
  (convGen C hC).mem_domain_complexify_iff z

@[simp]
theorem convComplexGen_apply_re (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (z : (convComplexGen C hC).domain) :
    (convComplexGen C hC z).re =
      convGen C hC ⟨z.val.re, ((mem_convComplexGen_domain_iff C hC _).mp z.property).1⟩ :=
  (convGen C hC).complexify_apply_re z

@[simp]
theorem convComplexGen_apply_im (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (z : (convComplexGen C hC).domain) :
    (convComplexGen C hC z).im =
      convGen C hC ⟨z.val.im, ((mem_convComplexGen_domain_iff C hC _).mp z.property).2⟩ :=
  (convGen C hC).complexify_apply_im z

theorem domain_diffComplexGen_le_convComplexGen {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) :
    (diffComplexGen ε).domain ≤ (convComplexGen C hC).domain := fun _ hz ↦ by
  rw [mem_diffComplexGen_domain_iff] at hz; rw [mem_convComplexGen_domain_iff]
  exact ⟨domain_diffGen_le_convGen hε C hC hz.1, domain_diffGen_le_convGen hε C hC hz.2⟩

theorem complexify_diffConvGen {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) :
    (diffConvGen hε C hC).complexify = diffComplexGen ε + convComplexGen C hC := by
  rw [diffComplexGen_eq_complexify ε, convComplexGen_def, diffConvGen_def]
  apply LinearPMap.eq_of_eq_graph; ext ⟨z, w⟩
  rw [LinearPMap.mem_graph_complexify_iff, LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff,
    LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨⟨⟨xr, hxr⟩, hrx, hrw⟩, ⟨⟨xi, hxi⟩, hix, hiw⟩⟩
    dsimp only at hrx hrw hix hiw; subst hrx hix
    rw [LinearPMap.add_apply] at hrw hiw
    refine ⟨⟨z, ⟨(LinearPMap.mem_domain_complexify_iff _ _).mpr ⟨hxr.1, hxi.1⟩,
      (LinearPMap.mem_domain_complexify_iff _ _).mpr ⟨hxr.2, hxi.2⟩⟩⟩, rfl, ?_⟩
    rw [LinearPMap.add_apply]; apply Complexification.ext
    · rw [Complexification.add_re, LinearPMap.complexify_apply_re,
        LinearPMap.complexify_apply_re, ← hrw]
    · rw [Complexification.add_im, LinearPMap.complexify_apply_im,
        LinearPMap.complexify_apply_im, ← hiw]
  · rintro ⟨⟨u, hu1, hu2⟩, rfl, huw⟩
    dsimp only at huw; rw [LinearPMap.add_apply] at huw
    have h1 := (LinearPMap.mem_domain_complexify_iff _ _).mp hu1
    have h2 := (LinearPMap.mem_domain_complexify_iff _ _).mp hu2
    refine ⟨⟨⟨u.re, h1.1, h2.1⟩, rfl, ?_⟩, ⟨⟨u.im, h1.2, h2.2⟩, rfl, ?_⟩⟩
    · rw [← huw, LinearPMap.add_apply, Complexification.add_re,
        LinearPMap.complexify_apply_re, LinearPMap.complexify_apply_re]
    · rw [← huw, LinearPMap.add_apply, Complexification.add_im,
        LinearPMap.complexify_apply_im, LinearPMap.complexify_apply_im]

private noncomputable def diffComplexResolventShift (ε : ℝ) (z : ℂ) :
    Complexification L1R2 →L[ℂ] Complexification L1R2 :=
  ContinuousLinearMap.id ℂ (Complexification L1R2) -
    (((z.im : ℝ) : ℂ) * Complex.I) • diffComplexResolvent ε z

private lemma diffComplexResolvent_eq_comp_ofReal {ε : ℝ} {z : ℂ} (hz : 0 < z.re) :
    diffComplexResolvent ε z =
      (diffComplexResolvent ε (z.re : ℂ)).comp (diffComplexResolventShift ε z) := by
  have hid := LinearPMap.resolvent_sub_resolvent
    (mem_resolventSet_diffComplexGen ε (by simpa using hz : 0 < (z.re : ℂ).re))
    (mem_resolventSet_diffComplexGen ε hz)
  rw [← diffComplexResolvent_def, ← diffComplexResolvent_def,
    show z - (z.re : ℂ) = ((z.im : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp] at hid
  ext1 u
  have hu := congrArg (fun T : Complexification L1R2 →L[ℂ] Complexification L1R2 ↦ T u) hid
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hu
  simp only [diffComplexResolventShift, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply, map_sub, map_smul]
  rw [← hu]; abel

private lemma norm_diffComplexResolventShift_le {ε M_A : ℝ} {z : ℂ} (hz : 0 < z.re)
    (hMA : ∀ w : ℂ, 0 < w.re → ‖w • diffComplexResolvent ε w‖ ≤ M_A) :
    ‖diffComplexResolventShift ε z‖ ≤ 1 + M_A := by
  have hnorm_im : ‖(((z.im : ℝ) : ℂ) * Complex.I) • diffComplexResolvent ε z‖ ≤ M_A := by
    rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    calc |z.im| * ‖diffComplexResolvent ε z‖
        ≤ ‖z‖ * ‖diffComplexResolvent ε z‖ :=
          mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (norm_nonneg _)
      _ = ‖z • diffComplexResolvent ε z‖ := (norm_smul _ _).symm
      _ ≤ M_A := hMA z hz
  exact (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hnorm_im)

private lemma compResolventMap_diffComplexGen_eq {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {z : ℂ} (hz : 0 < z.re) (u : Complexification L1R2) :
    (diffComplexGen ε).compResolventMap (convComplexGen C hC) z
        (mem_resolventSet_diffComplexGen ε hz) (domain_diffComplexGen_le_convComplexGen hε C hC)
        u =
      ((((diffGen ε).compResolvent (convGen C hC) z.re (mem_resolventSet_diffGen ε z.re hz)
        (domain_diffGen_le_convGen hε C hC)
        (continuous_convGen_compResolvent_diffGen hε C hC hz)).complexify).comp
        (diffComplexResolventShift ε z)) u := by
  have hres : (diffComplexGen ε).resolvent z u =
      (diffResolvent ε z.re hz).complexify (diffComplexResolventShift ε z u) := by
    rw [← diffComplexResolvent_def, diffComplexResolvent_eq_comp_ofReal hz,
      ContinuousLinearMap.comp_apply, diffComplexResolvent_ofReal ε hz]
  rw [LinearPMap.compResolventMap_apply, ContinuousLinearMap.comp_apply]
  apply Complexification.ext
  · rw [convComplexGen_apply_re, ContinuousLinearMap.complexify_apply_re,
      LinearPMap.compResolvent_apply]
    refine congrArg (convGen C hC) (Subtype.ext ?_); dsimp only
    have hre := congrArg Complexification.re hres
    rw [ContinuousLinearMap.complexify_apply_re] at hre
    rw [linearPMap_resolvent_diffGen_eq ε z.re hz, hre]
  · rw [convComplexGen_apply_im, ContinuousLinearMap.complexify_apply_im,
      LinearPMap.compResolvent_apply]
    refine congrArg (convGen C hC) (Subtype.ext ?_); dsimp only
    have him := congrArg Complexification.im hres
    rw [ContinuousLinearMap.complexify_apply_im] at him
    rw [linearPMap_resolvent_diffGen_eq ε z.re hz, him]

theorem continuous_convComplexGen_compResolvent_diffComplexGen {ε : ℝ} (hε : 0 < ε)
    (C : R2 → R2) (hC : IsAdmissibleVelocity C) {z : ℂ} (hz : 0 < z.re) :
    Continuous ((diffComplexGen ε).compResolventMap (convComplexGen C hC) z
      (mem_resolventSet_diffComplexGen ε hz)
      (domain_diffComplexGen_le_convComplexGen hε C hC)) := by
  rw [show ⇑((diffComplexGen ε).compResolventMap (convComplexGen C hC) z
      (mem_resolventSet_diffComplexGen ε hz) (domain_diffComplexGen_le_convComplexGen hε C hC)) =
      ⇑((((diffGen ε).compResolvent (convGen C hC) z.re (mem_resolventSet_diffGen ε z.re hz)
        (domain_diffGen_le_convGen hε C hC)
        (continuous_convGen_compResolvent_diffGen hε C hC hz)).complexify).comp
        (diffComplexResolventShift ε z)) from
    funext (compResolventMap_diffComplexGen_eq hε C hC hz)]
  exact ContinuousLinearMap.continuous _

theorem norm_convComplexGen_compResolvent_diffComplexGen_le {ε M_A : ℝ} (hε : 0 < ε)
    (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (hMA : ∀ w : ℂ, 0 < w.re → ‖w • diffComplexResolvent ε w‖ ≤ M_A)
    {z : ℂ} (hz : 0 < z.re) :
    ‖(diffComplexGen ε).compResolvent (convComplexGen C hC) z
        (mem_resolventSet_diffComplexGen ε hz) (domain_diffComplexGen_le_convComplexGen hε C hC)
        (continuous_convComplexGen_compResolvent_diffComplexGen hε C hC hz)‖ ≤
      convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt z.re) + 1 / z.re) *
        (1 + M_A) := by
  let R := (diffGen ε).compResolvent (convGen C hC) z.re (mem_resolventSet_diffGen ε z.re hz)
    (domain_diffGen_le_convGen hε C hC) (continuous_convGen_compResolvent_diffGen hε C hC hz)
  rw [show (diffComplexGen ε).compResolvent (convComplexGen C hC) z
      (mem_resolventSet_diffComplexGen ε hz) (domain_diffComplexGen_le_convComplexGen hε C hC)
      (continuous_convComplexGen_compResolvent_diffComplexGen hε C hC hz) =
      R.complexify.comp (diffComplexResolventShift ε z) by
    ext1 u; rw [LinearPMap.compResolvent_apply, ← LinearPMap.compResolventMap_apply]
    exact compResolventMap_diffComplexGen_eq hε C hC hz u]
  have h1 := ContinuousLinearMap.opNorm_comp_le R.complexify (diffComplexResolventShift ε z)
  rw [ContinuousLinearMap.norm_complexify] at h1
  have h_kpos : 0 ≤ convCompDiffKappa C hC *
      (Real.sqrt Real.pi / (ε * Real.sqrt z.re) + 1 / z.re) := by
    have := convCompDiffKappa_pos C hC; positivity
  exact h1.trans (mul_le_mul (norm_convGen_compResolvent_diffGen_le hε C hC hz)
    (norm_diffComplexResolventShift_le hz hMA) (norm_nonneg _) h_kpos)

private lemma sqrt_pi_div_add_one_div_le {ε d r : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hr : max ((d * Real.sqrt Real.pi / ε) ^ 2) d < r) :
    Real.sqrt Real.pi / (ε * Real.sqrt r) + 1 / r ≤ 2 / d := by
  have hr1 : (d * Real.sqrt Real.pi / ε) ^ 2 < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hr2 : d < r := lt_of_le_of_lt (le_max_right _ _) hr
  have hsqrt : d * Real.sqrt Real.pi / ε ≤ Real.sqrt r :=
    (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hr1.le)
  have ht1 : Real.sqrt Real.pi / (ε * Real.sqrt r) ≤ 1 / d := by
    rw [div_le_div_iff₀ (mul_pos hε (Real.sqrt_pos.mpr (hd.trans hr2))) hd]
    linarith [(div_le_iff₀' hε).mp hsqrt]
  exact (add_le_add ht1 (one_div_le_one_div_of_le hd hr2.le)).trans_eq (by ring)

private lemma norm_compResolvent_diffComplexGen_le_half {ε M_A : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C)
    (hMA : ∀ w : ℂ, 0 < w.re → ‖w • diffComplexResolvent ε w‖ ≤ M_A) (hMA0 : 0 < M_A) :
    let Cκ : ℝ := 2 * convCompDiffKappa C hC * (1 + M_A)
    let r₀ : ℝ := max ((2 * Cκ * Real.sqrt Real.pi / ε) ^ 2) (2 * Cκ) + 1
    ∀ {z : ℂ} (hz0 : 0 < z.re), r₀ < z.re →
      ‖(diffComplexGen ε).compResolvent (convComplexGen C hC) z
          (mem_resolventSet_diffComplexGen ε hz0)
          (domain_diffComplexGen_le_convComplexGen hε C hC)
          (continuous_convComplexGen_compResolvent_diffComplexGen hε C hC hz0)‖ ≤ 1 / 2 := by
  intro Cκ r₀ z hz0 hz
  have hCκ : 0 < Cκ := by have := convCompDiffKappa_pos C hC; positivity
  have hsum := sqrt_pi_div_add_one_div_le hε (by positivity)
    (by dsimp only [r₀] at hz; linarith :
      max ((2 * Cκ * Real.sqrt Real.pi / ε) ^ 2) (2 * Cκ) < z.re)
  have hbd := norm_convComplexGen_compResolvent_diffComplexGen_le hε C hC hMA hz0
  rw [show convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt z.re) + 1 / z.re) *
      (1 + M_A) = (Cκ / 2) * (Real.sqrt Real.pi / (ε * Real.sqrt z.re) + 1 / z.re) by
    dsimp only [Cκ]; ring] at hbd
  calc ‖(diffComplexGen ε).compResolvent (convComplexGen C hC) z _ _ _‖
      ≤ (Cκ / 2) * (Real.sqrt Real.pi / (ε * Real.sqrt z.re) + 1 / z.re) := hbd
    _ ≤ (Cκ / 2) * (2 / (2 * Cκ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 / 2 := by field_simp [hCκ.ne']

/-- Uniform right half-plane resolvent estimate for `diffComplexGen ε + convComplexGen C hC`:
there exist `r₀ > 0` and `M > 0` such that `{z | r₀ < z.re} ⊆ ρ(A_ℂ + B_{y,ℂ})` and
`‖z • (z I - (A_ℂ + B_{y,ℂ}))⁻¹‖ ≤ M` for all `z` with `r₀ < z.re`. -/
theorem exists_re_gt_subset_resolventSet_diffComplexGen_add {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) :
    ∃ r₀ M : ℝ, 0 < r₀ ∧ 0 < M ∧
      {z : ℂ | r₀ < z.re} ⊆ (diffComplexGen ε + convComplexGen C hC).resolventSet ∧
      ∀ z : ℂ, r₀ < z.re →
        ‖z • (diffComplexGen ε + convComplexGen C hC).resolvent z‖ ≤ M := by
  obtain ⟨M_A, hMA_pos, hMA⟩ := exists_norm_smul_diffComplexResolvent_le hε
  let Cκ : ℝ := 2 * convCompDiffKappa C hC * (1 + M_A)
  let r₀ : ℝ := max ((2 * Cκ * Real.sqrt Real.pi / ε) ^ 2) (2 * Cκ) + 1
  have hr₀ : 0 < r₀ := by positivity
  refine ⟨r₀, 2 * M_A, hr₀, by positivity, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hz0 : 0 < z.re := hr₀.trans hz
    exact (diffComplexGen ε).mem_resolventSet_add_of_norm_compResolvent_lt_one
      (mem_resolventSet_diffComplexGen ε hz0) (domain_diffComplexGen_le_convComplexGen hε C hC)
      (continuous_convComplexGen_compResolvent_diffComplexGen hε C hC hz0)
      ((norm_compResolvent_diffComplexGen_le_half hε C hC hMA hMA_pos hz0 hz).trans_lt
        (by norm_num))
  · have hz0 : 0 < z.re := hr₀.trans hz
    have hres_add := (diffComplexGen ε).norm_resolvent_add_le
      (mem_resolventSet_diffComplexGen ε hz0) (domain_diffComplexGen_le_convComplexGen hε C hC)
      (continuous_convComplexGen_compResolvent_diffComplexGen hε C hC hz0)
      (norm_compResolvent_diffComplexGen_le_half hε C hC hMA hMA_pos hz0 hz) (by norm_num)
    rw [norm_smul]
    calc ‖z‖ * ‖(diffComplexGen ε + convComplexGen C hC).resolvent z‖
        ≤ ‖z‖ * (‖(diffComplexGen ε).resolvent z‖ / (1 - (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hres_add (norm_nonneg z)
      _ = 2 * ‖z • diffComplexResolvent ε z‖ := by
          rw [← diffComplexResolvent_def, norm_smul]; ring
      _ ≤ 2 * M_A := mul_le_mul_of_nonneg_left (hMA z hz0) zero_le_two

/-! ### Section 3: Conjugation symmetry, descent to `L¹(ℝ²)`, and `TH3.9` -/

private noncomputable def conjComplexL1R2 :
    Complexification L1R2 ≃L[ℝ] Complexification L1R2 where
  toFun := Complexification.conj L1R2
  invFun := Complexification.conj L1R2
  left_inv := Complexification.conj_conj
  right_inv := Complexification.conj_conj
  map_add' := (Complexification.conj L1R2).map_add
  map_smul' r z := by rw [RingHom.id_apply]; apply Complexification.ext <;> simp
  continuous_toFun := by
    rw [← Complexification.coe_conjCLE (X := L1R2)]
    exact (Complexification.conjCLE L1R2).continuous
  continuous_invFun := by
    rw [← Complexification.coe_conjCLE (X := L1R2)]
    exact (Complexification.conjCLE L1R2).continuous

private lemma conjComplexL1R2_apply (z : Complexification L1R2) :
    conjComplexL1R2 z = Complexification.conj L1R2 z := rfl

private lemma exists_fullComplexSemigroup {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) :
    ∃ (S : StronglyContinuousSemigroup (Complexification L1R2)) (hS : S.IsComplexLinear),
      S.IsAnalyticSemigroup hS ∧
        S.complexGenerator hS = diffComplexGen ε + convComplexGen C hC := by
  obtain ⟨r₀, M, _, _, hres, hbound⟩ :=
    exists_re_gt_subset_resolventSet_diffComplexGen_add hε C hC
  have hdense : Dense ((diffComplexGen ε + convComplexGen C hC).domain :
      Set (Complexification L1R2)) := by
    rw [LinearPMap.add_domain_eq_left (domain_diffComplexGen_le_convComplexGen hε C hC)]
    exact dense_diffComplexGen_domain ε
  exact StronglyContinuousSemigroup.exists_stronglyContinuousSemigroup_isAnalyticSemigroup_of_re_gt
    hdense hres ⟨M, hbound⟩

private noncomputable def fullComplexSemigroup {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) : StronglyContinuousSemigroup (Complexification L1R2) :=
  (exists_fullComplexSemigroup hε C hC).choose

private lemma isComplexLinear_fullComplexSemigroup {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) : (fullComplexSemigroup hε C hC).IsComplexLinear :=
  (exists_fullComplexSemigroup hε C hC).choose_spec.choose

private lemma isAnalyticSemigroup_fullComplexSemigroup {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) :
    (fullComplexSemigroup hε C hC).IsAnalyticSemigroup
      (isComplexLinear_fullComplexSemigroup hε C hC) :=
  (exists_fullComplexSemigroup hε C hC).choose_spec.choose_spec.1

private lemma complexGenerator_fullComplexSemigroup {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) :
    (fullComplexSemigroup hε C hC).complexGenerator
        (isComplexLinear_fullComplexSemigroup hε C hC) =
      diffComplexGen ε + convComplexGen C hC :=
  (exists_fullComplexSemigroup hε C hC).choose_spec.choose_spec.2

private lemma fullComplexSemigroup_comm_conj {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (t : ℝ≥0) (z : Complexification L1R2) :
    fullComplexSemigroup hε C hC t (Complexification.conj L1R2 z) =
      Complexification.conj L1R2 (fullComplexSemigroup hε C hC t z) := by
  let S := fullComplexSemigroup hε C hC
  have hgen : S.generator = (diffConvGen hε C hC).complexify.restrictScalars ℝ := by
    rw [← S.complexGenerator_restrictScalars (isComplexLinear_fullComplexSemigroup hε C hC),
      complexGenerator_fullComplexSemigroup hε C hC, complexify_diffConvGen hε C hC]
  have hdom : ∀ w : Complexification L1R2, conjComplexL1R2 w ∈ S.domain ↔ w ∈ S.domain := fun w ↦ by
    rw [← S.generator_domain, hgen, LinearPMap.mem_restrictScalars_domain,
      LinearPMap.mem_restrictScalars_domain, conjComplexL1R2_apply]
    exact (diffConvGen hε C hC).conj_mem_domain_complexify_iff w
  have hcomm : ∀ (w : Complexification L1R2) (hw : w ∈ S.generator.domain),
      S.generator ⟨conjComplexL1R2 w, by
        rw [S.generator_domain, hdom, ← S.generator_domain]; exact hw⟩ =
      conjComplexL1R2 (S.generator ⟨w, hw⟩) := fun w hw ↦ by
    have hw' : w ∈ (diffConvGen hε C hC).complexify.domain := by
      rwa [hgen, LinearPMap.mem_restrictScalars_domain] at hw
    have hcw' : Complexification.conj L1R2 w ∈ (diffConvGen hε C hC).complexify.domain :=
      ((diffConvGen hε C hC).conj_mem_domain_complexify_iff w).mpr hw'
    have h1 := LinearPMap.congr_fun_restrictScalars ℝ hgen
      (by rw [S.generator_domain, hdom, ← S.generator_domain]; exact hw)
      (by rw [conjComplexL1R2_apply]; exact hcw')
    have h2 := LinearPMap.congr_fun_restrictScalars ℝ hgen hw hw'
    have h3 : (diffConvGen hε C hC).complexify ⟨conjComplexL1R2 w,
        by rw [conjComplexL1R2_apply]; exact hcw'⟩ =
        (diffConvGen hε C hC).complexify ⟨Complexification.conj L1R2 w, hcw'⟩ :=
      congrArg (diffConvGen hε C hC).complexify (Subtype.ext (conjComplexL1R2_apply w))
    rw [h1, h3, h2, conjComplexL1R2_apply]
    exact (diffConvGen hε C hC).complexify_conj ⟨w, hw'⟩
  exact S.map_comm_of_generator_comm conjComplexL1R2 hdom hcomm t z

private lemma fullComplexSemigroup_ofReal_eq_ofReal {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (t : ℝ≥0) (x : L1R2) :
    fullComplexSemigroup hε C hC t (Complexification.ofReal x) =
      Complexification.ofReal
        (fullComplexSemigroup hε C hC t (Complexification.ofReal x)).re := by
  apply Complexification.ext
  · rw [Complexification.ofReal_re]
  · rw [Complexification.ofReal_im]
    have hconj := fullComplexSemigroup_comm_conj hε C hC t (Complexification.ofReal x)
    rw [Complexification.conj_ofReal] at hconj
    have him := congrArg Complexification.im hconj.symm
    rw [Complexification.conj_im] at him
    have h2 : (2 : ℝ) • (fullComplexSemigroup hε C hC t (Complexification.ofReal x)).im = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr him.symm
    simpa using congrArg ((2⁻¹ : ℝ) • ·) h2

/-- The strongly continuous semigroup `{T_{A + B_y}(t)}_{t ≥ 0}` on `L¹(ℝ²)` generated by
`diffConvGen = A + B_y` (`TH3.9`). -/
def fullSemigroup {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    StronglyContinuousSemigroup L1R2 where
  toFun t :=
    (Complexification.reCLM L1R2).comp
      ((fullComplexSemigroup hε C hC t).comp
        (Complexification.ofRealLI L1R2).toContinuousLinearMap)
  map_zero' := by
    ext1 x
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      Complexification.ofRealLI_apply, Complexification.reCLM_apply,
      StronglyContinuousSemigroup.map_zero, ContinuousLinearMap.id_apply,
      Complexification.ofReal_re]
  map_add' s t := by
    ext1 x
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      Complexification.ofRealLI_apply, Complexification.reCLM_apply,
      StronglyContinuousSemigroup.map_add_apply]
    conv_lhs => rw [fullComplexSemigroup_ofReal_eq_ofReal hε C hC t x]
  continuousAt_zero' x := by
    have hcont := (Complexification.reCLM L1R2).continuous.continuousAt.comp
      ((fullComplexSemigroup hε C hC).continuousAt_zero (Complexification.ofReal x))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, Complexification.ofRealLI_apply,
      Complexification.reCLM_apply, Complexification.ofReal_re] using hcont

private lemma fullSemigroup_apply_apply {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (t : ℝ≥0) (x : L1R2) :
    fullSemigroup hε C hC t x =
      (fullComplexSemigroup hε C hC t (Complexification.ofReal x)).re := by
  change (Complexification.reCLM L1R2)
      ((fullComplexSemigroup hε C hC t)
        ((Complexification.ofRealLI L1R2).toContinuousLinearMap x)) = _
  rw [LinearIsometry.coe_toContinuousLinearMap, Complexification.ofRealLI_apply,
    Complexification.reCLM_apply]

/-- Real-time solution operator `T_{A + B_y}(t)` on `L¹(ℝ²)` (`TH3.9`), extended by `id` for
`t ≤ 0`. -/
def fullOp {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C) (t : ℝ) :
    L1R2 →L[ℝ] L1R2 :=
  (fullSemigroup hε C hC).realOperator t

theorem fullOp_def {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C) (t : ℝ) :
    fullOp hε C hC t = (fullSemigroup hε C hC).realOperator t := (rfl)

@[simp]
theorem fullOp_zero {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    fullOp hε C hC 0 = ContinuousLinearMap.id ℝ L1R2 :=
  (fullSemigroup hε C hC).realOperator_zero

theorem fullOp_zero_apply {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (u : L1R2) : fullOp hε C hC 0 u = u := by simp

theorem fullOp_of_nonpos {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {t : ℝ} (ht : t ≤ 0) : fullOp hε C hC t = ContinuousLinearMap.id ℝ L1R2 :=
  (fullSemigroup hε C hC).realOperator_of_nonpos ht

theorem fullOp_of_nonneg {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {t : ℝ} (ht : 0 ≤ t) : fullOp hε C hC t = fullSemigroup hε C hC ⟨t, ht⟩ := by
  rw [fullOp_def, StronglyContinuousSemigroup.realOperator_def]
  congr 1; exact Subtype.ext (Real.coe_toNNReal t ht)

theorem fullOp_add {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    fullOp hε C hC (s + t) = (fullOp hε C hC s).comp (fullOp hε C hC t) :=
  (fullSemigroup hε C hC).realOperator_add s t hs ht

theorem fullOp_add_apply {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u : L1R2) :
    fullOp hε C hC (s + t) u = fullOp hε C hC s (fullOp hε C hC t u) :=
  (fullSemigroup hε C hC).realOperator_add_apply s t hs ht u

theorem continuous_fullOp_apply {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (u : L1R2) : Continuous (fun t : ℝ ↦ fullOp hε C hC t u) :=
  (fullSemigroup hε C hC).continuous_realOperator_apply u

private lemma fullSemigroup_complexify_eq {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) :
    (fullSemigroup hε C hC).complexify = fullComplexSemigroup hε C hC := by
  ext1 t; ext1 z
  have hlhs : (fullSemigroup hε C hC).complexify t z =
      Complexification.ofReal (fullSemigroup hε C hC t z.re) +
        Complex.I • Complexification.ofReal (fullSemigroup hε C hC t z.im) := by
    apply Complexification.ext <;>
      simp only [StronglyContinuousSemigroup.complexify_apply_re,
        StronglyContinuousSemigroup.complexify_apply_im, Complexification.add_re,
        Complexification.add_im, Complexification.smul_re, Complexification.smul_im,
        Complexification.ofReal_re, Complexification.ofReal_im, Complex.I_re, Complex.I_im,
        zero_smul, one_smul, sub_zero, add_zero, zero_add]
  have hrhs : fullComplexSemigroup hε C hC t z =
      Complexification.ofReal (fullSemigroup hε C hC t z.re) +
        Complex.I • Complexification.ofReal (fullSemigroup hε C hC t z.im) := by
    conv_lhs => rw [← Complexification.re_add_I_smul_im z]
    rw [(fullComplexSemigroup hε C hC t).map_add,
      (isComplexLinear_fullComplexSemigroup hε C hC).map_smul, fullSemigroup_apply_apply,
      fullSemigroup_apply_apply, ← fullComplexSemigroup_ofReal_eq_ofReal hε C hC t z.re,
      ← fullComplexSemigroup_ofReal_eq_ofReal hε C hC t z.im]
  exact hlhs.trans hrhs.symm

private lemma complexGenerator_complexify_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (S : StronglyContinuousSemigroup X) :
    S.complexify.complexGenerator S.isComplexLinear_complexify = S.generator.complexify := by
  apply LinearPMap.eq_of_eq_graph; ext ⟨z, w⟩
  rw [StronglyContinuousSemigroup.mem_complexify_complexGenerator_graph_iff,
    LinearPMap.mem_graph_complexify_iff]

/-- Generator identification of `TH3.9`: the infinitesimal generator of `fullSemigroup` on
`L¹(ℝ²)` equals `diffConvGen hε C hC = A + B_y`. -/
theorem fullSemigroup_generator {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) :
    (fullSemigroup hε C hC).generator = diffConvGen hε C hC := by
  apply LinearPMap.complexify_injective
  rw [← complexGenerator_complexify_eq (fullSemigroup hε C hC),
    complexify_diffConvGen hε C hC, ← complexGenerator_fullComplexSemigroup hε C hC]
  exact complexGenerator_congr (fullSemigroup_complexify_eq hε C hC) _ _

private lemma isAnalyticSemigroup_congr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S₁ S₂ : StronglyContinuousSemigroup (Complexification X)} (h : S₁ = S₂)
    (h₁ : S₁.IsComplexLinear) (h₂ : S₂.IsComplexLinear) (ha : S₁.IsAnalyticSemigroup h₁) :
    S₂.IsAnalyticSemigroup h₂ := by
  subst h; exact ha

/-- Analyticity part of `TH3.9`: `fullSemigroup` complexifies to an analytic `C₀`-semigroup on
`(L¹(ℝ²))_ℂ`. -/
theorem fullSemigroup_complexify_isAnalyticSemigroup {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) :
    (fullSemigroup hε C hC).complexify.IsAnalyticSemigroup
      (fullSemigroup hε C hC).isComplexLinear_complexify :=
  isAnalyticSemigroup_congr (fullSemigroup_complexify_eq hε C hC).symm _ _
    (isAnalyticSemigroup_fullComplexSemigroup hε C hC)

/-- The semigroup orbit `t ↦ fullOp hε C hC t v₀` is a mild solution of `(3.14)` (`TH3.9`). -/
theorem isFullMildSol_fullOp {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (v₀ : L1R2) :
    IsFullMildSol hε C hC v₀ (fun t ↦ fullOp hε C hC t v₀) := by
  rw [isFullMildSol_def, ← fullSemigroup_generator hε C hC]
  exact (fullSemigroup hε C hC).isMildSolution_realOperator v₀

/-- Uniqueness of mild solutions on `[0, ∞)` (`TH3.9`). -/
theorem eqOn_fullOp_of_isFullMildSol {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {v₀ : L1R2} {v : ℝ → L1R2}
    (hv : IsFullMildSol hε C hC v₀ v) :
    Set.EqOn v (fun t ↦ fullOp hε C hC t v₀) (Set.Ici 0) := by
  rw [isFullMildSol_def, ← fullSemigroup_generator hε C hC] at hv
  exact fun _ ht ↦ hv.eq_realOperator ht

/-- Existence and uniqueness of the mild solution of `(3.14)` (`TH3.9`, `Magal-article.tex:920-926`)
under standard Lean axioms. -/
theorem existsUnique_isFullMildSol {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (v₀ : L1R2) :
    IsFullMildSol hε C hC v₀ (fun t ↦ fullOp hε C hC t v₀) ∧
      ∀ v : ℝ → L1R2, IsFullMildSol hε C hC v₀ v →
        Set.EqOn v (fun t ↦ fullOp hε C hC t v₀) (Set.Ici 0) :=
  ⟨isFullMildSol_fullOp hε C hC v₀, fun _ hv ↦ eqOn_fullOp_of_isFullMildSol hε C hC hv⟩

/-! ### Section 4: Resolvent Neumann series (`LE3.10`) -/

/-- Bounded operator `B_y (λ I - A)⁻¹ : L¹(ℝ²) →L[ℝ] L¹(ℝ²)` for `λ > 0` (`LE3.10`). -/
def convResolventCompDiff {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) : L1R2 →L[ℝ] L1R2 :=
  (diffGen ε).compResolvent (convGen C hC) lambda (mem_resolventSet_diffGen ε lambda hlam)
    (domain_diffGen_le_convGen hε C hC) (continuous_convGen_compResolvent_diffGen hε C hC hlam)

theorem convResolventCompDiff_def {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) :
    convResolventCompDiff hε C hC hlam =
      (diffGen ε).compResolvent (convGen C hC) lambda (mem_resolventSet_diffGen ε lambda hlam)
        (domain_diffGen_le_convGen hε C hC)
        (continuous_convGen_compResolvent_diffGen hε C hC hlam) := (rfl)

@[simp]
theorem convResolventCompDiff_apply {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) (u : L1R2) :
    convResolventCompDiff hε C hC hlam u =
      convGen C hC ⟨diffResolvent ε lambda hlam u,
        domain_diffGen_le_convGen hε C hC (diffResolvent_mem_domain ε lambda hlam u)⟩ := by
  rw [convResolventCompDiff_def, LinearPMap.compResolvent_apply]
  exact congrArg (convGen C hC)
    (Subtype.ext (congrArg (fun T : L1R2 →L[ℝ] L1R2 ↦ T u)
      (linearPMap_resolvent_diffGen_eq ε lambda hlam)))

theorem norm_convResolventCompDiff_le {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) :
    ‖convResolventCompDiff hε C hC hlam‖ ≤
      convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt lambda) + 1 / lambda) :=
  norm_convGen_compResolvent_diffGen_le hε C hC hlam

theorem norm_convResolventCompDiff_le_of_le {ε α₀ lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα₀ : 0 < α₀) (hlam_ge : α₀ ≤ lambda) :
    ‖convResolventCompDiff hε C hC (hα₀.trans_le hlam_ge)‖ ≤
      convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt α₀) + 1 / α₀) := by
  have ht1 : Real.sqrt Real.pi / (ε * Real.sqrt lambda) ≤
      Real.sqrt Real.pi / (ε * Real.sqrt α₀) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (mul_pos hε (Real.sqrt_pos.mpr hα₀))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlam_ge) hε.le)
  exact (norm_convResolventCompDiff_le hε C hC (hα₀.trans_le hlam_ge)).trans
    (mul_le_mul_of_nonneg_left (add_le_add ht1 (one_div_le_one_div_of_le hα₀ hlam_ge))
      (convCompDiffKappa_pos C hC).le)

/-- Existence of `α₀ > 0` satisfying `K(α₀) < 1` (`Magal-article.tex:908-915`). -/
theorem exists_pos_convResolventBound_lt_one {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) :
    ∃ α₀ : ℝ, 0 < α₀ ∧
      convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt α₀) + 1 / α₀) < 1 := by
  let κ : ℝ := convCompDiffKappa C hC
  have hκ : 0 < κ := convCompDiffKappa_pos C hC
  let α₀ : ℝ := max ((3 * κ * Real.sqrt Real.pi / ε) ^ 2) (3 * κ) + 1
  refine ⟨α₀, by positivity, ?_⟩
  have hsum := sqrt_pi_div_add_one_div_le hε (by positivity)
    (by dsimp only [α₀]; linarith : max ((3 * κ * Real.sqrt Real.pi / ε) ^ 2) (3 * κ) < α₀)
  calc κ * (Real.sqrt Real.pi / (ε * Real.sqrt α₀) + 1 / α₀)
      ≤ κ * (2 / (3 * κ)) := mul_le_mul_of_nonneg_left hsum hκ.le
    _ = 2 / 3 := by field_simp [hκ.ne']
    _ < 1 := by norm_num

private lemma norm_convResolventCompDiff_lt_one {ε α₀ lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα₀ : 0 < α₀)
    (hK : convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt α₀) + 1 / α₀) < 1)
    (hlam_gt : α₀ < lambda) :
    ‖convResolventCompDiff hε C hC (hα₀.trans hlam_gt)‖ < 1 :=
  (norm_convResolventCompDiff_le_of_le hε C hC hα₀ hlam_gt.le).trans_lt hK

/-- Resolvent-set inclusion of `LE3.10` (`Magal-article.tex:945-947`): if `α₀ > 0` satisfies
`K(α₀) < 1`, then `(α₀, +∞) ⊆ ρ(A + B_y)`. -/
theorem mem_resolventSet_diffConvGen {ε α₀ lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα₀ : 0 < α₀)
    (hK : convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt α₀) + 1 / α₀) < 1)
    (hlam_gt : α₀ < lambda) :
    lambda ∈ LinearPMap.resolventSet (diffConvGen hε C hC) := by
  rw [diffConvGen_def]
  exact (diffGen ε).mem_resolventSet_add_of_norm_compResolvent_lt_one
    (mem_resolventSet_diffGen ε lambda (hα₀.trans hlam_gt)) (domain_diffGen_le_convGen hε C hC)
    (continuous_convGen_compResolvent_diffGen hε C hC (hα₀.trans hlam_gt))
    (norm_convResolventCompDiff_lt_one hε C hC hα₀ hK hlam_gt)

theorem Ioi_subset_resolventSet_diffConvGen {ε α₀ : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα₀ : 0 < α₀)
    (hK : convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt α₀) + 1 / α₀) < 1) :
    Set.Ioi α₀ ⊆ LinearPMap.resolventSet (diffConvGen hε C hC) :=
  fun _ hlam ↦ mem_resolventSet_diffConvGen hε C hC hα₀ hK hlam

/-- Neumann-series `HasSum` expansion of `(λ I - A - B_y)⁻¹ v` (`LE3.10`,
`Magal-article.tex:948-950`). -/
theorem le3_10_hasSum {ε α₀ lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα₀ : 0 < α₀)
    (hK : convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt α₀) + 1 / α₀) < 1)
    (hlam_gt : α₀ < lambda) (v : L1R2) :
    HasSum (fun k : ℕ ↦ diffResolvent ε lambda (hα₀.trans hlam_gt)
        ((convResolventCompDiff hε C hC (hα₀.trans hlam_gt) ^ k) v))
      (LinearPMap.resolvent (diffConvGen hε C hC) lambda v) := by
  have hlam : 0 < lambda := hα₀.trans hlam_gt
  have hnorm := norm_convResolventCompDiff_lt_one hε C hC hα₀ hK hlam_gt
  have hmul := (hasSum_geom_series_inverse (convResolventCompDiff hε C hC hlam) hnorm).mul_left
    (diffResolvent ε lambda hlam)
  have heval := (ContinuousLinearMap.apply ℝ L1R2 v).hasSum hmul
  have hres : LinearPMap.resolvent (diffConvGen hε C hC) lambda =
      diffResolvent ε lambda hlam * Ring.inverse (1 - convResolventCompDiff hε C hC hlam) := by
    rw [diffConvGen_def, LinearPMap.resolvent_add_eq_resolvent_mul_ringInverse
      (mem_resolventSet_diffGen ε lambda hlam) (domain_diffGen_le_convGen hε C hC)
      (continuous_convGen_compResolvent_diffGen hε C hC hlam) hnorm,
      linearPMap_resolvent_diffGen_eq ε lambda hlam, convResolventCompDiff_def]
  rw [hres]
  simpa only [ContinuousLinearMap.apply_apply, mul_apply_eq_comp] using heval

theorem resolvent_diffConvGen_eq_tsum {ε α₀ lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα₀ : 0 < α₀)
    (hK : convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt α₀) + 1 / α₀) < 1)
    (hlam_gt : α₀ < lambda) (v : L1R2) :
    LinearPMap.resolvent (diffConvGen hε C hC) lambda v =
      ∑' k : ℕ, diffResolvent ε lambda (hα₀.trans hlam_gt)
        ((convResolventCompDiff hε C hC (hα₀.trans hlam_gt) ^ k) v) :=
  (le3_10_hasSum hε C hC hα₀ hK hlam_gt v).tsum_eq.symm

theorem resolvent_diffConvGen_eq_diffResolvent_tsum {ε α₀ lambda : ℝ} (hε : 0 < ε)
    (C : R2 → R2) (hC : IsAdmissibleVelocity C) (hα₀ : 0 < α₀)
    (hK : convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt α₀) + 1 / α₀) < 1)
    (hlam_gt : α₀ < lambda) (v : L1R2) :
    LinearPMap.resolvent (diffConvGen hε C hC) lambda v =
      diffResolvent ε lambda (hα₀.trans hlam_gt)
        (∑' k : ℕ, (convResolventCompDiff hε C hC (hα₀.trans hlam_gt) ^ k) v) := by
  have hlam : 0 < lambda := hα₀.trans hlam_gt
  have hgeom := hasSum_geom_series_inverse (convResolventCompDiff hε C hC hlam)
    (norm_convResolventCompDiff_lt_one hε C hC hα₀ hK hlam_gt)
  have hsummable : Summable (fun k : ℕ ↦ (convResolventCompDiff hε C hC hlam ^ k) v) := by
    simpa only [ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℝ L1R2 v).hasSum hgeom).summable
  rw [resolvent_diffConvGen_eq_tsum hε C hC hα₀ hK hlam_gt v,
    (diffResolvent ε lambda hlam).map_tsum hsummable]

/-- Equivalence of `LE3.10` (`Magal-article.tex:948-950`): for `λ > α₀` and `u ∈ D(A + B_y)`,
`(λ I - A - B_y) u = v` if and only if `u = (λ I - A)⁻¹ ∑_{k ≥ 0} [B_y (λ I - A)⁻¹]^k v`. -/
theorem smul_sub_diffConvGen_eq_iff {ε α₀ lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα₀ : 0 < α₀)
    (hK : convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt α₀) + 1 / α₀) < 1)
    (hlam_gt : α₀ < lambda) (u : (diffConvGen hε C hC).domain) (v : L1R2) :
    lambda • (u : L1R2) - diffConvGen hε C hC u = v ↔
      (u : L1R2) = diffResolvent ε lambda (hα₀.trans hlam_gt)
        (∑' k : ℕ, (convResolventCompDiff hε C hC (hα₀.trans hlam_gt) ^ k) v) := by
  have hres := mem_resolventSet_diffConvGen hε C hC hα₀ hK hlam_gt
  rw [← resolvent_diffConvGen_eq_diffResolvent_tsum hε C hC hα₀ hK hlam_gt v]
  constructor
  · intro huv
    have := congrArg (LinearPMap.resolvent (diffConvGen hε C hC) lambda) huv
    rwa [LinearPMap.resolvent_smul_sub_apply hres u] at this
  · intro hu_eq
    rw [show u = ⟨LinearPMap.resolvent (diffConvGen hε C hC) lambda v,
      LinearPMap.resolvent_mem_domain hres v⟩ from Subtype.ext hu_eq]
    exact LinearPMap.smul_sub_apply_resolvent hres v

end Papers.arxiv_2309_17030

end
