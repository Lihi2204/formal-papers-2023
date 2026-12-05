module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Dykhovychnyi, Alexander
   Panchenko, "Energy-efficient flocking with nonlinear navigational feedback",
   arXiv:2311.05181, https://arxiv.org/abs/2311.05181, DOI:
   https://doi.org/10.1007/s11071-024-10527-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05181.NonDissipativeFlocking

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Assumption-2-Compliant Counterexample to the Theorem 6 Center-of-Mass Bound

Formalizes a counterexample (`counterexample_thm6_com_bound`) to the unguarded Theorem 6
center-of-mass velocity bound of Dykhovychnyi and Panchenko
(`arXiv:2311.05181`) satisfying all standing hypotheses, including Assumption 2
(`HasApproxLinearForces`) and Assumption 4 (`IsBoundedVelNonlinJacobian` with
`0 < Kv - C3Const 2 CdV`), under standard Lean axioms.

## Main declarations

- `counterexample_thm6_com_bound`: explicit `N = 2, d = 2` full `IsModelSolution` with
  `HasApproxLinearForces`, `IsBoundedLeaderAcc`, `HasSpatialStabilization`,
  `IsBoundedVelNonlinJacobian`, `0 < Kv - C3Const 2 CdV`, vanishing relative velocities, and
  center-of-mass speed `‖w̄(t)‖ = 25` exceeding `1 + 2 (√2 C_{δV} + M C_l) / K_v` at
  arbitrarily large times.

## Source correspondence

- `sections/05_non-dissipative.tex`: `\label{non-diss:assmp:sp-forces-are-approx-linear}`,
  `\label{non-diss:thm:com}`.
-/

namespace Papers.arxiv_2311_05181

open Filter Topology Set

public section

/-! ### 1. Basis vectors, Hermite bump derivatives, and parameter profile -/

private noncomputable def comUnitVec1 : AgentVec 2 :=
  EuclideanSpace.single (0 : Fin 2) 1

private noncomputable def comUnitVec2 : AgentVec 2 :=
  EuclideanSpace.single (1 : Fin 2) 1

private lemma norm_comUnitVec1 : ‖comUnitVec1‖ = 1 := by
  simp [comUnitVec1, PiLp.norm_single]

private lemma norm_comUnitVec2 : ‖comUnitVec2‖ = 1 := by
  simp [comUnitVec2, PiLp.norm_single]

private lemma norm_smul_comUnitVec1 {s : ℝ} (hs : 0 ≤ s) : ‖s • comUnitVec1‖ = s := by
  rw [norm_smul, Real.norm_of_nonneg hs, norm_comUnitVec1, mul_one]

private lemma inner_comUnitVec1_2 : inner ℝ comUnitVec1 comUnitVec2 = 0 := by
  rw [comUnitVec1, comUnitVec2, EuclideanSpace.inner_single_left]
  simp

private lemma norm_sq_comVec (a b : ℝ) :
    ‖a • comUnitVec1 + b • comUnitVec2‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_comUnitVec1, norm_comUnitVec2, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
    inner_comUnitVec1_2]
  ring

private lemma hasDerivAt_of_Iic_Ici_com {f : ℝ → ℝ} {d c : ℝ}
    (hle : HasDerivWithinAt f d (Iic c) c) (hge : HasDerivWithinAt f d (Ici c) c) :
    HasDerivAt f d c := by
  have hu := hle.union hge
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu

private lemma hermiteBump_one_lt_one_com {s r₀ : ℝ} (hs : r₀ < s) :
    hermiteBump 1 (s - r₀) < 1 := by
  rw [hermiteBump_def]
  split_ifs with h1 h2
  · linarith
  · exact zero_lt_one
  · push Not at h1 h2
    linarith [mul_pos (sq_pos_of_pos h1) (show 0 < 3 - 2 * (s - r₀) by linarith),
      show 1 - (1 - 3 * ((s - r₀) / 1) ^ 2 + 2 * ((s - r₀) / 1) ^ 3) =
        (s - r₀) ^ 2 * (3 - 2 * (s - r₀)) by ring]

private lemma strictMonoOn_kCom :
    StrictMonoOn (fun s : ℝ ↦ s * (1 - hermiteBump 1 (s - 100))) (Ioi 100) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have hs₁_pos : 0 < s₁ := lt_of_le_of_lt (by norm_num) hs₁
  have h1_pos : 0 < 1 - hermiteBump 1 (s₁ - 100) :=
    sub_pos.mpr (hermiteBump_one_lt_one_com (mem_Ioi.mp hs₁))
  have hanti : hermiteBump 1 (s₂ - 100) ≤ hermiteBump 1 (s₁ - 100) :=
    hermiteBump_antitoneOn zero_lt_one (sub_nonneg.mpr (mem_Ioi.mp hs₁).le)
      (sub_nonneg.mpr (mem_Ioi.mp hs₂).le) (by linarith)
  calc s₁ * (1 - hermiteBump 1 (s₁ - 100))
      < s₂ * (1 - hermiteBump 1 (s₁ - 100)) := mul_lt_mul_of_pos_right h12 h1_pos
    _ ≤ s₂ * (1 - hermiteBump 1 (s₂ - 100)) :=
        mul_le_mul_of_nonneg_left (by linarith) (lt_trans hs₁_pos h12).le

private lemma hermiteBump_antitone_all {r : ℝ} (hr : 0 < r) : Antitone (hermiteBump r) := by
  intro a b hab
  by_cases hb : b ≤ 0
  · have ha : a ≤ 0 := hab.trans hb
    simp [hermiteBump_def, ha, hb]
  · push Not at hb
    by_cases ha : a ≤ 0
    · have ha1 : hermiteBump r a = 1 := by simp [hermiteBump_def, ha]
      rw [ha1]
      exact hermiteBump_le_one r b
    · push Not at ha
      exact hermiteBump_antitoneOn hr ha.le hb.le hab

private lemma pCom_pos {s : ℝ} (hs : 0 < s) :
    0 < s * (10 - 6 * hermiteBump 2500 (s - 25)) := by
  have hle : hermiteBump 2500 (s - 25) ≤ 1 := hermiteBump_le_one 2500 (s - 25)
  exact mul_pos hs (by linarith)

private lemma strictMonoOn_pCom :
    StrictMonoOn (fun s : ℝ ↦ s * (10 - 6 * hermiteBump 2500 (s - 25))) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ h12
  have hanti : hermiteBump 2500 (s₂ - 25) ≤ hermiteBump 2500 (s₁ - 25) :=
    hermiteBump_antitone_all (by norm_num) (by linarith)
  have hpos : 0 < 10 - 6 * hermiteBump 2500 (s₁ - 25) := by
    linarith [hermiteBump_le_one 2500 (s₁ - 25)]
  calc s₁ * (10 - 6 * hermiteBump 2500 (s₁ - 25))
      < s₂ * (10 - 6 * hermiteBump 2500 (s₁ - 25)) := mul_lt_mul_of_pos_right h12 hpos
    _ ≤ s₂ * (10 - 6 * hermiteBump 2500 (s₂ - 25)) :=
        mul_le_mul_of_nonneg_left (by linarith) (lt_trans (mem_Ioi.mp hs₁) h12).le

private noncomputable def comParams : FlockingParams where
  M := 1
  hM := zero_lt_one
  A := 1
  hA := zero_lt_one
  rC := 1
  hrC := zero_lt_one
  wC := hermiteBump 1
  hwC_nonneg := fun s _ ↦ hermiteBump_nonneg 1 s
  hwC_le_one := fun s _ ↦ hermiteBump_le_one 1 s
  hwC_anti := hermiteBump_antitoneOn zero_lt_one
  hwC_c1 := hermiteBump_contDiff zero_lt_one
  hwC_supp := fun _ hs ↦ hermiteBump_eq_zero_of_ge zero_lt_one hs
  B := 1
  hB := zero_lt_one
  rD := 1
  hrD := zero_lt_one
  wD := hermiteBump 1
  hwD_nonneg := fun s _ ↦ hermiteBump_nonneg 1 s
  hwD_le_one := fun s _ ↦ hermiteBump_le_one 1 s
  hwD_anti := hermiteBump_antitoneOn zero_lt_one
  hwD_c1 := hermiteBump_contDiff zero_lt_one
  hwD_supp := fun _ hs ↦ hermiteBump_eq_zero_of_ge zero_lt_one hs
  α := 1
  hα := zero_le_one
  r0 := 100
  hr0 := by norm_num
  k := fun s ↦ s * (1 - hermiteBump 1 (s - 100))
  hk_pos := fun s hs ↦ mul_pos (by linarith) (sub_pos.mpr (hermiteBump_one_lt_one_com hs))
  hk_mono := strictMonoOn_kCom
  β := 1
  hβ := zero_le_one
  v0 := 0
  hv0 := le_rfl
  p := fun s ↦ s * (10 - 6 * hermiteBump 2500 (s - 25))
  hp_pos := fun _ hs ↦ pCom_pos hs
  hp_mono := strictMonoOn_pCom

/-! ### 2. Generating-function, force, and Assumption 2 properties of `comParams` -/

private lemma hGen_comParams_eq :
    hGen comParams = fun s ↦ 1 - hermiteBump 1 (s - 100) := by
  ext s
  rw [hGen_def]
  change (if s ≤ 100 then 0 else 1 * (s * (1 - hermiteBump 1 (s - 100)) / s)) = _
  split_ifs with hs
  · have hb : hermiteBump 1 (s - 100) = 1 := by
      rw [hermiteBump_def]; simp [sub_nonpos.mpr hs]
    rw [hb, sub_self]
  · have hs_pos : (0 : ℝ) < s := by linarith
    rw [one_mul, mul_div_cancel_left₀ _ hs_pos.ne']

private lemma contDiff_hGen_comParams : ContDiff ℝ 1 (hGen comParams) := by
  rw [hGen_comParams_eq]
  exact contDiff_const.sub
    ((hermiteBump_contDiff zero_lt_one).comp (contDiff_id.sub contDiff_const))

private lemma posAlignmentForce_comParams (y : AgentVec 2) :
    posAlignmentForce comParams y = -(1 - hermiteBump 1 (‖y‖ - 100)) • y := by
  rw [posAlignmentForce_def, hGen_comParams_eq]

private lemma velNonlinPart_comParams (y : AgentVec 2) :
    velNonlinPart comParams 10 y = (6 * hermiteBump 2500 (‖y‖ - 25)) • y := by
  by_cases hy : y = 0
  · subst hy; simp [velNonlinPart_apply, velAlignmentForce_def]
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [velNonlinPart_apply, velAlignmentForce_def,
      gGen_of_gt comParams (by simpa [comParams] using hpos)]
    change -(1 * (‖y‖ * (10 - 6 * hermiteBump 2500 (‖y‖ - 25)) / ‖y‖)) • y + (10 : ℝ) • y = _
    rw [one_mul, mul_div_cancel_left₀ _ hpos.ne', neg_smul, ← neg_smul, ← add_smul]
    congr 1; ring

private lemma velAlignmentForce_comParams_of_norm_le {y : AgentVec 2} (hy : ‖y‖ ≤ 25) :
    velAlignmentForce comParams y = (-4 : ℝ) • y := by
  have hb : hermiteBump 2500 (‖y‖ - 25) = 1 := by
    rw [hermiteBump_def]; simp [sub_nonpos.mpr hy]
  have hnl := velNonlinPart_comParams y
  rw [velNonlinPart_apply, hb, mul_one] at hnl
  have hsub : velAlignmentForce comParams y = (6 : ℝ) • y - (10 : ℝ) • y :=
    eq_sub_of_add_eq hnl
  rw [hsub, ← sub_smul]
  congr 1; norm_num

private lemma hasApproxLinearForces_comParams :
    HasApproxLinearForces comParams 2 1 101 10 (6 * 2525) := by
  rw [hasApproxLinearForces_iff, isApproxLinear_iff, isApproxLinear_iff]
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num, fun y ↦ ?_⟩,
    ⟨by norm_num, by norm_num, fun y ↦ ?_⟩⟩
  · have hsub : posAlignmentForce comParams y - (-1 : ℝ) • y =
        (hermiteBump 1 (‖y‖ - 100)) • y := by
      rw [posAlignmentForce_comParams, neg_smul, neg_smul, sub_neg_eq_add, ← neg_smul, ← add_smul]
      congr 1; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (hermiteBump_nonneg 1 _)]
    by_cases hy : ‖y‖ ≤ 101
    · calc hermiteBump 1 (‖y‖ - 100) * ‖y‖
          ≤ 1 * 101 := mul_le_mul (hermiteBump_le_one 1 _) hy (norm_nonneg _) zero_le_one
        _ = 101 := one_mul _
    · push Not at hy
      rw [hermiteBump_eq_zero_of_ge zero_lt_one (by linarith), zero_mul]
      norm_num
  · have hsub : velAlignmentForce comParams y - (-10 : ℝ) • y =
        (6 * hermiteBump 2500 (‖y‖ - 25)) • y := by
      rw [← velNonlinPart_comParams y, velNonlinPart_apply, neg_smul, sub_neg_eq_add]
    rw [hsub, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (hermiteBump_nonneg 2500 _))]
    by_cases hy : ‖y‖ ≤ 2525
    · calc 6 * hermiteBump 2500 (‖y‖ - 25) * ‖y‖
          ≤ 6 * 1 * 2525 := mul_le_mul
              (mul_le_mul_of_nonneg_left (hermiteBump_le_one 2500 _) (by norm_num))
              hy (norm_nonneg _) (by norm_num)
        _ = 6 * 2525 := by ring
    · push Not at hy
      rw [hermiteBump_eq_zero_of_ge (by norm_num) (by linarith), mul_zero, zero_mul]
      norm_num

/-! ### 3. Assumption 4 (`IsBoundedVelNonlinJacobian comParams 2 10 6`) -/

private noncomputable def hermiteDeriv2500 (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 2500 ≤ s then 0 else -6 * s * (2500 - s) / 2500 ^ 3

private lemma hasDerivAt_hermite2500_cubic (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 - 3 * (x / 2500) ^ 2 + 2 * (x / 2500) ^ 3)
      (-6 * s * (2500 - s) / 2500 ^ 3) s := by
  have hrew : (fun x : ℝ ↦ 1 - 3 * (x / 2500) ^ 2 + 2 * (x / 2500) ^ 3) =
      fun x ↦ 1 - 3 * (x ^ 2 / 2500 ^ 2) + 2 * (x ^ 3 / 2500 ^ 3) := funext fun x ↦ by ring
  rw [hrew]
  refine (((hasDerivAt_const s (1 : ℝ)).sub
    (((hasDerivAt_pow 2 s).div_const (2500 ^ 2)).const_mul 3)).add
    (((hasDerivAt_pow 3 s).div_const (2500 ^ 3)).const_mul 2)).congr_deriv ?_
  ring

private lemma hasDerivAt_hermite2500 (s : ℝ) :
    HasDerivAt (hermiteBump 2500) (hermiteDeriv2500 s) s := by
  have hr : (0 : ℝ) < 2500 := by norm_num
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · rw [show hermiteDeriv2500 s = 0 by simp [hermiteDeriv2500, hs_neg.le]]
    refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hs_neg] with x hx; simp [hermiteBump_def, hx.le]
  · rw [show hermiteDeriv2500 0 = 0 by simp [hermiteDeriv2500]]
    refine hasDerivAt_of_Iic_Ici_com
      ((hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (1 : ℝ)).congr
        (fun x hx ↦ by simp [hermiteBump_def, mem_Iic.mp hx]) (by simp [hermiteBump_def])) ?_
    have hcub := ((hasDerivAt_hermite2500_cubic 0).congr_deriv
      (by ring : -6 * (0 : ℝ) * (2500 - 0) / 2500 ^ 3 = 0)).hasDerivWithinAt (s := Ici 0)
    refine hcub.congr_of_eventuallyEq ?_ (by simp [hermiteBump_def])
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hr), self_mem_nhdsWithin] with x hxr hx0
    rcases eq_or_lt_of_le (mem_Ici.mp hx0) with rfl | hx_pos
    · simp [hermiteBump_def]
    · simp [hermiteBump_def, not_le.mpr hx_pos, not_le.mpr hxr]
  · rcases lt_trichotomy s 2500 with hsr | rfl | hrs
    · rw [show hermiteDeriv2500 s = -6 * s * (2500 - s) / 2500 ^ 3 by
        simp [hermiteDeriv2500, not_le.mpr hs_pos, not_le.mpr hsr]]
      refine (hasDerivAt_hermite2500_cubic s).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hs_pos, gt_mem_nhds hsr] with x hx0 hxr
      simp [hermiteBump_def, not_le.mpr hx0, not_le.mpr hxr]
    · rw [show hermiteDeriv2500 2500 = 0 by simp [hermiteDeriv2500]]
      have hself : hermiteBump 2500 2500 = 1 - 3 * (2500 / 2500) ^ 2 + 2 * (2500 / 2500) ^ 3 := by
        rw [hermiteBump_eq_zero_of_ge hr le_rfl]; norm_num
      refine hasDerivAt_of_Iic_Ici_com ?_
        ((hasDerivWithinAt_const (2500 : ℝ) (Ici (2500 : ℝ)) (0 : ℝ)).congr
          (fun x hx ↦ hermiteBump_eq_zero_of_ge hr (mem_Ici.mp hx))
          (hermiteBump_eq_zero_of_ge hr le_rfl))
      have hcub := ((hasDerivAt_hermite2500_cubic 2500).congr_deriv
        (by ring : -6 * (2500 : ℝ) * (2500 - 2500) / 2500 ^ 3 = 0)).hasDerivWithinAt
        (s := Iic 2500)
      refine hcub.congr_of_eventuallyEq ?_ hself
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hr), self_mem_nhdsWithin] with x hx0 hxs
      rcases eq_or_lt_of_le (mem_Iic.mp hxs) with rfl | hx_lt
      · exact hself
      · simp [hermiteBump_def, not_le.mpr hx0, not_le.mpr hx_lt]
    · rw [show hermiteDeriv2500 s = 0 by simp [hermiteDeriv2500, not_le.mpr hs_pos, hrs.le]]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hrs] with x hrx; exact hermiteBump_eq_zero_of_ge hr hrx.le

private lemma hasFDerivAt_norm_com {y : AgentVec 2} (hy : y ≠ 0) :
    HasFDerivAt (fun z : AgentVec 2 ↦ ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hsq : HasFDerivAt (fun z : AgentVec 2 ↦ ‖z‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖y‖ ^ 2))) (‖y‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_pos hpos 2).ne'
  have hcomp := hrt.comp_hasFDerivAt y hsq
  have hfn : (Real.sqrt ∘ fun z : AgentVec 2 ↦ ‖z‖ ^ 2) = fun z ↦ ‖z‖ := by
    ext z; exact Real.sqrt_sq (norm_nonneg z)
  have hder : (1 / (2 * Real.sqrt (‖y‖ ^ 2))) • (2 • innerSL ℝ y) = ‖y‖⁻¹ • innerSL ℝ y := by
    rw [Real.sqrt_sq hpos.le, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
    congr 1; push_cast; field_simp [hpos.ne']
  rwa [hfn, hder] at hcomp

private lemma radial_scalar_bound (s : ℝ) :
    let a := 6 * hermiteBump 2500 (s - 25)
    let b := s * (6 * hermiteDeriv2500 (s - 25))
    |a| ≤ 6 ∧ |a + b| ≤ 6 := by
  intro a b
  have ha_nn : 0 ≤ a := mul_nonneg (by norm_num) (hermiteBump_nonneg 2500 _)
  have ha_le : a ≤ 6 := by linarith [hermiteBump_le_one 2500 (s - 25)]
  refine ⟨abs_le.mpr ⟨by linarith, ha_le⟩, ?_⟩
  by_cases h25 : s ≤ 25
  · have hb0 : b = 0 := by
      simp [b, hermiteDeriv2500, sub_nonpos.mpr h25]
    rw [hb0, add_zero]
    exact abs_le.mpr ⟨by linarith, ha_le⟩
  · push Not at h25
    by_cases h2525 : 2525 ≤ s
    · have ha0 : a = 0 := by
        dsimp [a]
        rw [hermiteBump_eq_zero_of_ge (by norm_num : (0 : ℝ) < 2500) (by linarith), mul_zero]
      have hb0 : b = 0 := by
        simp [b, hermiteDeriv2500, not_le.mpr (by linarith : 0 < s - 25),
          show (2500 : ℝ) ≤ s - 25 by linarith]
      rw [ha0, hb0, add_zero, abs_zero]
      norm_num
    · push Not at h2525
      let u : ℝ := (s - 25) / 2500
      have hu0 : 0 < u := div_pos (by linarith) (by norm_num)
      have hu1 : u < 1 := (div_lt_one (by norm_num)).mpr (by linarith)
      have hpos_sub : ¬ s - 25 ≤ 0 := not_le.mpr (by linarith)
      have hlt_sub : ¬ (2500 : ℝ) ≤ s - 25 := not_le.mpr (by linarith)
      have ha_eq : a = 6 * (1 - 3 * u ^ 2 + 2 * u ^ 3) := by
        dsimp [a, u]
        simp only [hermiteBump_def, hpos_sub, hlt_sub, ↓reduceIte]
      have hb_eq : b = 6 * (-6 * (u + 1 / 100) * u * (1 - u)) := by
        dsimp [b, u]
        simp only [hermiteDeriv2500, hpos_sub, hlt_sub, ↓reduceIte]
        ring
      have hpoly_pos : 0 ≤ (4 * u - 3) ^ 2 * (u + 3 / 8) / 2 :=
        div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
      have hcubic_nn : 0 ≤ u ^ 2 * (3 - 2 * u) :=
        mul_nonneg (sq_nonneg u) (by linarith)
      have hrem_nn : 0 ≤ (u + 1 / 100) * u * (1 - u) :=
        mul_nonneg (mul_nonneg (by linarith) hu0.le) (by linarith)
      have hu_sq : 0 ≤ u ^ 2 := sq_nonneg u
      have hid : 8 * u ^ 3 - 9 * u ^ 2 + 27 / 16 = (4 * u - 3) ^ 2 * (u + 3 / 8) / 2 := by ring
      have hmid : (1 - 3 * u ^ 2 + 2 * u ^ 3) - 6 * (u + 1 / 100) * u * (1 - u) =
          (8 * u ^ 3 - 9 * u ^ 2) + 1 - 3 / 50 * u + 3 / 50 * u ^ 2 := by ring
      have hupper : (1 - 3 * u ^ 2 + 2 * u ^ 3) - 6 * (u + 1 / 100) * u * (1 - u) ≤ 1 := by
        linarith
      have hlower : -1 ≤ (1 - 3 * u ^ 2 + 2 * u ^ 3) - 6 * (u + 1 / 100) * u * (1 - u) := by
        linarith
      rw [ha_eq, hb_eq]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma isBoundedVelNonlinJacobian_comParams :
    IsBoundedVelNonlinJacobian comParams 2 10 6 := by
  rw [isBoundedVelNonlinJacobian_iff]
  have hrad : ∀ y : AgentVec 2,
      ∃ L : AgentVec 2 →L[ℝ] AgentVec 2,
        HasFDerivAt (velNonlinPart (d :=
          2) comParams 10) L y ∧ ∀ v : AgentVec 2, ‖L v‖ ≤ 6 * ‖v‖ := by
    intro y
    by_cases hy25 : ‖y‖ < 25
    · refine ⟨(6 : ℝ) • ContinuousLinearMap.id ℝ (AgentVec 2), ?_, fun v ↦ ?_⟩
      · have hev : velNonlinPart (d :=
        2) comParams 10 =ᶠ[𝓝 y] fun z : AgentVec 2 ↦ (6 : ℝ) • z := by
          filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hy25)] with z hz
          have hb : hermiteBump 2500 (‖z‖ - 25) = 1 := by
            rw [hermiteBump_def]; simp [sub_nonpos.mpr hz.le]
          rw [velNonlinPart_comParams z, hb, mul_one]
        exact ((hasFDerivAt_id y).const_smul (6 : ℝ)).congr_of_eventuallyEq hev
      · rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
          Real.norm_of_nonneg (by norm_num)]
    · have hy0 : y ≠ 0 := fun h ↦ by subst h; norm_num at hy25
      have hs_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let φ : ℝ → ℝ := fun s ↦ 6 * hermiteBump 2500 (s - 25)
      let φ' : ℝ → ℝ := fun s ↦ 6 * hermiteDeriv2500 (s - 25)
      have hφ_deriv : HasDerivAt φ (φ' ‖y‖) ‖y‖ := by
        have hsub : HasDerivAt (fun s : ℝ ↦ s - 25) 1 ‖y‖ :=
          (hasDerivAt_id' ‖y‖).sub_const 25
        exact (((hasDerivAt_hermite2500 (‖y‖ - 25)).comp ‖y‖ hsub).const_mul 6).congr_deriv
          (by simp [φ'])
      have hφ_fderiv :
          HasFDerivAt (fun z : AgentVec 2 ↦ φ ‖z‖) ((φ' ‖y‖ * ‖y‖⁻¹) • innerSL ℝ y) y := by
        have hc := hφ_deriv.comp_hasFDerivAt y (hasFDerivAt_norm_com hy0)
        rw [smul_smul] at hc
        exact hc
      let L : AgentVec 2 →L[ℝ] AgentVec 2 :=
        φ ‖y‖ • ContinuousLinearMap.id ℝ (AgentVec 2) +
          (((φ' ‖y‖ * ‖y‖⁻¹) • innerSL ℝ y).smulRight y)
      refine ⟨L, ?_, fun v ↦ ?_⟩
      · have hsmul := hφ_fderiv.smul (hasFDerivAt_id y)
        have hfn : ((fun z : AgentVec 2 ↦ φ ‖z‖) • id) = velNonlinPart (d := 2) comParams 10 :=
          funext fun z ↦ (velNonlinPart_comParams z).symm
        rwa [hfn] at hsmul
      · let s : ℝ := ‖y‖
        let a : ℝ := φ s
        let b : ℝ := s * φ' s
        let c : ℝ := inner ℝ y v / s
        have hLv : L v = a • v + (b * c / s) • y := by
          simp only [L, FunLike.coe_add, FunLike.coe_smul,
            Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
          congr 2
          simp only [b, c, s, smul_eq_mul]
          field_simp [hs_pos.ne']
        have hc_sq : c ^ 2 ≤ ‖v‖ ^ 2 := by
          have hcs : |inner ℝ y v| ≤ s * ‖v‖ := abs_real_inner_le_norm y v
          have hdiv : |c| ≤ ‖v‖ := by
            rw [show |c| = |inner ℝ y v| / s by
              simp only [c, abs_div]; rw [abs_of_pos hs_pos]]
            exact (div_le_iff₀ hs_pos).mpr (by linarith)
          nlinarith [sq_abs c, abs_nonneg c, norm_nonneg v]
        have hinner_yv : inner ℝ y v = s * c := by
          dsimp [c]; exact (mul_div_cancel₀ _ hs_pos.ne').symm
        have hnorm_sq : ‖L v‖ ^ 2 = a ^ 2 * (‖v‖ ^ 2 - c ^ 2) + (a + b) ^ 2 * c ^ 2 := by
          rw [hLv, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
            real_inner_comm y v, hinner_yv]
          change a ^ 2 * ‖v‖ ^ 2 + 2 * (a * ((b * c / s) * (s * c))) + (b * c / s) ^ 2 * s ^ 2 = _
          have hs_ne : s ≠ 0 := hs_pos.ne'
          field_simp [hs_ne]
          ring
        obtain ⟨ha_bd, hab_bd⟩ := radial_scalar_bound s
        have ha_sq : a ^ 2 ≤ 36 := by
          have := sq_le_sq.mpr (show |a| ≤ |(6 : ℝ)| by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 6)]; exact ha_bd)
          linarith
        have hab_sq : (a + b) ^ 2 ≤ 36 := by
          have := sq_le_sq.mpr (show |a + b| ≤ |(6 : ℝ)| by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 6)]; exact hab_bd)
          linarith
        have hle_sq : ‖L v‖ ^ 2 ≤ (6 * ‖v‖) ^ 2 := by
          rw [hnorm_sq]
          have h1 : a ^ 2 * (‖v‖ ^ 2 - c ^ 2) ≤ 36 * (‖v‖ ^ 2 - c ^ 2) :=
            mul_le_mul_of_nonneg_right ha_sq (sub_nonneg.mpr hc_sq)
          have h2 : (a + b) ^ 2 * c ^ 2 ≤ 36 * c ^ 2 :=
            mul_le_mul_of_nonneg_right hab_sq (sq_nonneg c)
          linarith
        exact le_of_sq_le_sq hle_sq (mul_nonneg (by norm_num) (norm_nonneg v))
  refine ⟨by norm_num, fun y ↦ (hrad y).choose_spec.1.differentiableAt, fun y ↦ ?_⟩
  obtain ⟨L, hL_deriv, hL_bd⟩ := hrad y
  rw [hL_deriv.fderiv]
  exact ContinuousLinearMap.opNorm_le_bound L (by norm_num) hL_bd

private lemma pair_com_forces_zero {x y : ℝ} (hy : 1 / 2 ≤ y) (hxy : x ^ 2 + y ^ 2 ≤
    comParams.r0 ^ 2)
    (W : AgentConfig 2 2) (i : Fin 2) :
    let X : AgentConfig 2 2 :=
      ![x • comUnitVec1 + y • comUnitVec2, x • comUnitVec1 - y • comUnitVec2]
    conservativeForce comParams X i = 0 ∧
      dissipativeForce comParams X W i = 0 ∧ ‖X i‖ ≤ comParams.r0 := by
  intro X
  have hdiff : X 0 - X 1 = (2 * y) • comUnitVec2 := by
    simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [two_mul, add_smul]; abel
  have hdn : ‖X 0 - X 1‖ = 2 * y := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith), norm_comUnitVec2, mul_one]
  have hge1 : ∀ k ∈ Finset.univ.erase i, 1 ≤ ‖X i - X k‖ := fun k hk ↦ by
    have hne := Finset.ne_of_mem_erase hk
    fin_cases i <;> fin_cases k <;> dsimp at hne ⊢
    · exact absurd rfl hne
    · linarith
    · rw [norm_sub_rev]; linarith
    · exact absurd rfl hne
  refine ⟨?_, ?_, ?_⟩
  · rw [conservativeForce_def]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [pairConservativeForce_def,
        comParams.hwC_supp _ (by change (1 : ℝ) ≤ ‖X i - X k‖; exact hge1 k hk),
        mul_zero, zero_smul]
  · rw [dissipativeForce_def]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [pairDissipativeForce_def,
        comParams.hwD_supp _ (by change (1 : ℝ) ≤ ‖X i - X k‖; exact hge1 k hk),
        mul_zero, neg_zero, zero_smul]
  · rw [← Real.sqrt_sq comParams.hr0]
    refine (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr ?_
    fin_cases i <;> dsimp [X]
    · rwa [norm_sq_comVec]
    · rwa [sub_eq_add_neg, ← neg_smul, norm_sq_comVec, neg_sq]

/-! ### 4. Main Theorem 6 counterexample with Assumption 2 -/

/-- Counterexample to Theorem 6: an explicit full
`IsModelSolution` (`N = 2, d = 2`, `P.α, P.β > 0`) satisfying Assumptions 1, 2
(`HasApproxLinearForces`), and 4 (`IsBoundedVelNonlinJacobian` with `0 < Kv - C3Const 2 CdV`),
together with `C^1` virtual leader, `HasSpatialStabilization`, and vanishing CoM-relative
velocities (`ŵ_i(t) → 0`), yet `‖w̄(t)‖ = 25 > 23.6` exceeds
`1 + 2 (√2 C_{δV} + M C_l) / K_v` at `t = 2 k π` for arbitrarily large `t`. -/
theorem counterexample_thm6_com_bound :
    ∃ (P : FlockingParams) (Kp Cp Kv Cv CdV Cl : ℝ) (ql vl fL : ℝ → AgentVec 2)
      (Q V : ℝ → AgentConfig 2 2),
      let What : ℝ → AgentConfig 2 2 := fun t ↦ relCenterVel (fun i ↦ V t i - vl t)
      let xbar : ℝ → AgentVec 2 := fun t ↦ centerOfMassPos (fun i ↦ Q t i - ql t)
      let wbar : ℝ → AgentVec 2 := fun t ↦ centerOfMassVel (fun i ↦ V t i - vl t)
      0 < P.α ∧ 0 < P.β ∧ 0 < Kv ∧ ContDiff ℝ 1 (hGen P) ∧
      IsVirtualLeader ql vl fL ∧ IsBoundedLeaderAcc fL Cl ∧
      HasApproxLinearForces P 2 Kp Cp Kv Cv ∧
      IsModelSolution P ql vl Q V ∧
      HasSpatialStabilization P (fun t i ↦ Q t i - ql t) 0 ∧
      IsBoundedVelNonlinJacobian P 2 Kv CdV ∧ 0 < Kv - C3Const 2 CdV ∧
      IsComPostStabSolution P Kv 0 fL What xbar wbar ∧
      (∀ i : Fin 2, Tendsto (fun t ↦ ‖What t i‖) atTop (𝓝 0)) ∧
      ∀ t₁ ≥ 0, ∃ t ≥ t₁, 1 + 2 * (Real.sqrt 2 * CdV + P.M * Cl) / Kv < ‖wbar t‖ := by
  let P : FlockingParams := comParams
  have hPM : P.M = 1 := rfl
  have hPα : P.α = 1 := rfl
  have hPβ : P.β = 1 := rfl
  let e1 : AgentVec 2 := comUnitVec1
  let fL : ℝ → AgentVec 2 := fun t ↦ (25 * Real.sin t - 100 * Real.cos t) • e1
  let vl : ℝ → AgentVec 2 := fun t ↦ (-25 * Real.cos t - 100 * Real.sin t) • e1
  let ql : ℝ → AgentVec 2 := fun t ↦ (-25 * Real.sin t + 100 * Real.cos t) • e1
  let X : ℝ → AgentConfig 2 2 := fun t ↦
    ![(25 * Real.sin t) • e1 + (2 : ℝ) • comUnitVec2,
      (25 * Real.sin t) • e1 - (2 : ℝ) • comUnitVec2]
  let W : ℝ → AgentConfig 2 2 := fun t _ ↦ (25 * Real.cos t) • e1
  let Q : ℝ → AgentConfig 2 2 := fun t i ↦ ql t + X t i
  let V : ℝ → AgentConfig 2 2 := fun t i ↦ vl t + W t i
  have hL : IsVirtualLeader ql vl fL := by
    refine (isVirtualLeader_iff ql vl fL).mpr
      ⟨((contDiff_const.mul Real.contDiff_sin).sub
        (contDiff_const.mul Real.contDiff_cos)).smul contDiff_const, fun t _ ↦ ⟨?_, ?_⟩⟩
    · exact ((((Real.hasDerivAt_sin t).const_mul (-25 : ℝ)).add
        ((Real.hasDerivAt_cos t).const_mul (100 : ℝ))).smul_const e1).congr_deriv (by
        congr 1; ring)
    · exact ((((Real.hasDerivAt_cos t).const_mul (-25 : ℝ)).sub
        ((Real.hasDerivAt_sin t).const_mul (100 : ℝ))).smul_const e1).congr_deriv (by
        congr 1; ring)
  have hfL : IsBoundedLeaderAcc fL 104 := (isBoundedLeaderAcc_iff fL 104).mpr ⟨by norm_num,
    fun t _ ↦ by
      change ‖(25 * Real.sin t - 100 * Real.cos t) • e1‖ ≤ 104
      rw [norm_smul, Real.norm_eq_abs, norm_comUnitVec1, mul_one]
      have hsq : (25 * Real.sin t - 100 * Real.cos t) ^ 2 ≤ (104 : ℝ) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (100 * Real.sin t + 25 * Real.cos t)]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))⟩
  have hxy : ∀ t : ℝ, (25 * Real.sin t) ^ 2 + (2 : ℝ) ^ 2 ≤ P.r0 ^ 2 := fun t ↦ by
    change (25 * Real.sin t) ^ 2 + 2 ^ 2 ≤ (100 : ℝ) ^ 2; nlinarith [Real.sin_sq_le_one t]
  have hmov : IsMovingFrameSolution P fL X W := by
    rw [isMovingFrameSolution_iff]
    intro t _ i
    obtain ⟨hc0, hd0, hx_le⟩ := pair_com_forces_zero (by norm_num) (hxy t) (W t) i
    have hp0 : posAlignmentForce P (X t i) = 0 := posAlignmentForce_of_norm_le P hx_le
    have hW_le25 : ‖W t i‖ ≤ 25 := by
      change ‖(25 * Real.cos t) • e1‖ ≤ 25
      rw [norm_smul, Real.norm_eq_abs, norm_comUnitVec1, mul_one]
      calc |25 * Real.cos t| = 25 * |Real.cos t| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
        _ ≤ 25 * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (by norm_num)
        _ = 25 := mul_one 25
    have hv0 : velAlignmentForce P (W t i) = (-4 : ℝ) • W t i :=
      velAlignmentForce_comParams_of_norm_le hW_le25
    refine ⟨?_, ?_⟩
    · have hx := ((Real.hasDerivAt_sin t).const_mul 25).smul_const e1
      fin_cases i <;> dsimp [X, W]
      · exact hx.add_const ((2 : ℝ) • comUnitVec2)
      · exact hx.sub_const ((2 : ℝ) • comUnitVec2)
    · have hw := (((Real.hasDerivAt_cos t).const_mul 25).smul_const e1).congr_deriv
        (by congr 1; ring : (25 * -Real.sin t) • e1 = (-25 * Real.sin t) • e1)
      rw [hc0, hd0, hp0, hv0, hPM, inv_one, one_smul]
      refine hw.congr_deriv ?_
      change (-25 * Real.sin t) • e1 = 0 + 0 + 0 + (-4 : ℝ) • ((25 * Real.cos t) • e1) -
        (25 * Real.sin t - 100 * Real.cos t) • e1
      simp only [zero_add, smul_smul, ← sub_smul]; congr 1; ring
  have hsol : IsModelSolution P ql vl Q V :=
    (isModelSolution_iff_isMovingFrameSolution P hL Q V).mpr (by simpa [Q, V] using hmov)
  have hstabX : HasSpatialStabilization P X 0 :=
    (hasSpatialStabilization_iff P X 0).mpr ⟨le_rfl, fun t _ i ↦
      (pair_com_forces_zero (by norm_num) (hxy t) (W t) i).2.2⟩
  have hcom := centerOfMass_ode_after_stabilization (by decide : 0 < 2) 10 hmov hstabX
  have hwbar_eq : ∀ t, centerOfMassVel (fun i ↦ V t i - vl t) = (25 * Real.cos t) • e1 :=
    fun t ↦ by
      rw [show (fun i ↦ V t i - vl t) = W t from funext fun i ↦ by simp [V],
        centerOfMassVel_def, Fin.sum_univ_two]
      simp only [W, ← two_smul ℝ ((25 * Real.cos t) • e1), smul_smul]; congr 1; ring
  have hWhat_zero : ∀ t i, relCenterVel (fun j ↦ V t j - vl t) i = 0 := fun t i ↦ by
    rw [relCenterVel_apply, hwbar_eq t]; simp [V, W]
  have hKhat : 0 < (10 : ℝ) - C3Const 2 6 := by
    rw [C3Const_def]
    have hsq2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    norm_num; nlinarith
  refine ⟨P, 1, 101, 10, 6 * 2525, 6, 104, ql, vl, fL, Q, V,
    by norm_num [hPα], by norm_num [hPβ], by norm_num, contDiff_hGen_comParams, hL, hfL,
    hasApproxLinearForces_comParams, hsol, by simpa [Q] using hstabX,
    isBoundedVelNonlinJacobian_comParams, hKhat, by simpa [Q, V] using hcom,
    fun i ↦ by simp only [hWhat_zero, norm_zero, tendsto_const_nhds], fun t₁ _ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (t₁ / (2 * Real.pi))
  let t : ℝ := (k : ℝ) * (2 * Real.pi)
  have ht_ge : t₁ ≤ t := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk
  have hcos : Real.cos t = 1 := by simp [t, Real.cos_nat_mul_two_pi]
  have hw_norm : ‖centerOfMassVel (fun i ↦ V t i - vl t)‖ = 25 := by
    rw [hwbar_eq t, hcos, mul_one]; exact norm_smul_comUnitVec1 (by norm_num)
  have hsq2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨t, ht_ge, by rw [hw_norm, hPM]; linarith⟩

end

end Papers.arxiv_2311_05181
