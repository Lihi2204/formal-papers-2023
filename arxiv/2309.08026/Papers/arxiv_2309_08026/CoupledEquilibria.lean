module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Determinants of
   successful mitigation in coupled social-climate dynamics", arXiv:2309.08026 (v1),
   https://arxiv.org/abs/2309.08026v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2309_08026.Defs
public import Papers.arxiv_2309_08026.HumanReplicator
public import Papers.arxiv_2309_08026.UncoupledBifurcation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled Social-Climate Nullclines, Bifurcations, and Linear Stability

Formalizes the equilibrium factorization, nullcline geometry, `x = 0` and `x = 1` saddle-node
bifurcations, 2D Fréchet Jacobian, and local linear stability classification of the coupled
social-climate model of Shu and Fu (2023), `arXiv:2309.08026v1`, under standard Lean axioms.

## Main declarations

- Nullcline factorization and inverse curve: `coupledVegetationRhs_eq_zero_iff`,
  `coupledForestFactor_eq_linear`, `coupledForestFactor_eq`, `mitigationThreshold_mem_Icc`,
  `mitigationThreshold_strictAntiOn`, `coupledForestFactor_eq_zero_iff`, `nullclineX`,
  `coupledForestFactor_eq_zero_iff_eq_nullclineX`,
  `coupledForestFactor_pos_iff_nullclineX_lt`,
  `coupledForestFactor_neg_iff_lt_nullclineX`, `coupledForestFactor_sign_iff`,
  `coupledForestFactor_le_neg_one_fifth`, `coupledForestFactor_mono_x`.
- `x = 0` and `x = 1` bifurcations: `coupled_bifurcation_x_zero`,
  `coupled_bifurcation_x_one`.
- Coupled Jacobian and linear stability: `vegEig`, `mitEig`,
  `hasFDerivAt_coupledSteadyField`, `IsLinearlyStableCoupledEq`,
  `IsLinearlyUnstableCoupledEq`, `vegEig_zero`, `vegEig_of_coupledForestFactor_eq_zero`,
  `nullcline_branch_vegEig_sign`, `mitEig_zero`, `mitEig_one`, `mitEig_steady`.
-/

public section

namespace Papers.arxiv_2309_08026

open Real Set

/-! ### 1. Nullcline Factorization and Explicit Inverse Curve -/

/-- The coupled vegetation RHS vanishes iff `v = 0` or `coupledForestFactor Tv v x = 0`. -/
theorem coupledVegetationRhs_eq_zero_iff (Tv v x : ℝ) :
    coupledVegetationRhs Tv v x = 0 ↔ v = 0 ∨ coupledForestFactor Tv v x = 0 := by
  rw [coupledVegetationRhs_apply, mul_eq_zero]

/-- Linear factorization of `coupledForestFactor Tv v x` in terms of `phiUncoupled Tv v`. -/
theorem coupledForestFactor_eq_linear (Tv v x : ℝ) :
    coupledForestFactor Tv v x = (2 / 5 + (4 / 5) * x) * phiUncoupled Tv v - 1 / 5 := by
  rw [coupledForestFactor_apply, mitigationFactor_apply, phiUncoupled_apply]
  ring

/-- Factorization of `coupledForestFactor Tv v x` around `mitigationThreshold x` for
`-1 / 2 < x`. -/
theorem coupledForestFactor_eq {Tv v x : ℝ} (hx : -(1 / 2 : ℝ) < x) :
    coupledForestFactor Tv v x =
      (2 / 5 + (4 / 5) * x) * (phiUncoupled Tv v - mitigationThreshold x) := by
  rw [coupledForestFactor_eq_linear, mitigationThreshold_apply]
  have hden : 2 + 4 * x ≠ 0 := by linarith
  field_simp

/-- For `x ∈ [0, 1]`, the effective threshold `mitigationThreshold x` lies in `[1 / 6, 1 / 2]`.
-/
theorem mitigationThreshold_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    mitigationThreshold x ∈ Icc (1 / 6 : ℝ) (1 / 2) := by
  rw [mitigationThreshold_apply]
  exact ⟨(one_div_le_one_div (by norm_num) (by linarith [hx.1])).mpr (by linarith [hx.2]),
    (one_div_le_one_div (by linarith [hx.1]) (by norm_num)).mpr (by linarith [hx.1])⟩

/-- On `[-1 / 4, ∞)`, `mitigationThreshold` is strictly decreasing. -/
theorem mitigationThreshold_strictAntiOn :
    StrictAntiOn mitigationThreshold (Ici (-(1 / 4 : ℝ))) := by
  intro a ha b hb hab
  rw [mitigationThreshold_apply, mitigationThreshold_apply,
    one_div_lt_one_div (by linarith [show -(1 / 4 : ℝ) ≤ b from hb])
      (by linarith [show -(1 / 4 : ℝ) ≤ a from ha])]
  linarith

/-- For `-1 / 2 < x`, `coupledForestFactor Tv v x = 0` iff
`phiUncoupled Tv v = mitigationThreshold x`. -/
theorem coupledForestFactor_eq_zero_iff {Tv v x : ℝ} (hx : -(1 / 2 : ℝ) < x) :
    coupledForestFactor Tv v x = 0 ↔ phiUncoupled Tv v = mitigationThreshold x := by
  rw [coupledForestFactor_eq hx, mul_eq_zero, sub_eq_zero]
  simp [(by linarith : 0 < 2 / 5 + (4 / 5) * x).ne']

/-- Explicit nullcline curve `x = 1 / (4 \phi(v, T_v)) - 1 / 2` solving `h(v, x, T_v) = 0`. -/
noncomputable def nullclineX (Tv v : ℝ) : ℝ :=
  1 / (4 * phiUncoupled Tv v) - 1 / 2

/-- Definitional equality for `nullclineX`. -/
theorem nullclineX_def :
    nullclineX = fun Tv v : ℝ ↦ 1 / (4 * phiUncoupled Tv v) - 1 / 2 := by rfl

/-- Evaluation lemma for `nullclineX`. -/
@[simp]
theorem nullclineX_apply (Tv v : ℝ) :
    nullclineX Tv v = 1 / (4 * phiUncoupled Tv v) - 1 / 2 := by rfl

private theorem mitigationThreshold_eq_iff_eq_nullclineX {Tv v x : ℝ}
    (hphi : 0 < phiUncoupled Tv v) (hx : -(1 / 2 : ℝ) < x) :
    phiUncoupled Tv v = mitigationThreshold x ↔ x = nullclineX Tv v := by
  rw [mitigationThreshold_apply, nullclineX_apply]
  have hden : 2 + 4 * x ≠ 0 := by linarith
  constructor
  · intro h
    have hmul : phiUncoupled Tv v * (2 + 4 * x) = 1 := by rw [h, one_div_mul_cancel hden]
    field_simp [hphi.ne']; linarith
  · intro h; rw [h]; field_simp [hphi.ne']; ring

/-- Equivalence `mitigationThreshold x < phiUncoupled Tv v ↔ nullclineX Tv v < x` when
`0 < phiUncoupled Tv v` and `-1 / 2 < x`. -/
theorem mitigationThreshold_lt_iff_nullclineX_lt {Tv v x : ℝ}
    (hphi : 0 < phiUncoupled Tv v) (hx : -(1 / 2 : ℝ) < x) :
    mitigationThreshold x < phiUncoupled Tv v ↔ nullclineX Tv v < x := by
  rw [mitigationThreshold_apply, nullclineX_apply,
    div_lt_iff₀ (by linarith), sub_lt_iff_lt_add, div_lt_iff₀' (by linarith)]
  constructor <;> intro h <;> linarith

/-- Equivalence `phiUncoupled Tv v < mitigationThreshold x ↔ x < nullclineX Tv v` when
`0 < phiUncoupled Tv v` and `-1 / 2 < x`. -/
theorem lt_mitigationThreshold_iff_lt_nullclineX {Tv v x : ℝ}
    (hphi : 0 < phiUncoupled Tv v) (hx : -(1 / 2 : ℝ) < x) :
    phiUncoupled Tv v < mitigationThreshold x ↔ x < nullclineX Tv v := by
  rw [mitigationThreshold_apply, nullclineX_apply,
    lt_div_iff₀ (by linarith), lt_sub_iff_add_lt, lt_div_iff₀' (by linarith)]
  constructor <;> intro h <;> linarith

/-- When `0 < phiUncoupled Tv v` and `-1 / 2 < x`, `coupledForestFactor Tv v x = 0` iff
`x = nullclineX Tv v`. -/
theorem coupledForestFactor_eq_zero_iff_eq_nullclineX {Tv v x : ℝ}
    (hphi : 0 < phiUncoupled Tv v) (hx : -(1 / 2 : ℝ) < x) :
    coupledForestFactor Tv v x = 0 ↔ x = nullclineX Tv v :=
  (coupledForestFactor_eq_zero_iff hx).trans (mitigationThreshold_eq_iff_eq_nullclineX hphi hx)

/-- When `0 < phiUncoupled Tv v` and `-1 / 2 < x`, `0 < coupledForestFactor Tv v x` iff
`nullclineX Tv v < x`. -/
theorem coupledForestFactor_pos_iff_nullclineX_lt {Tv v x : ℝ}
    (hphi : 0 < phiUncoupled Tv v) (hx : -(1 / 2 : ℝ) < x) :
    0 < coupledForestFactor Tv v x ↔ nullclineX Tv v < x := by
  rw [coupledForestFactor_eq hx, mul_pos_iff_of_pos_left (by linarith), sub_pos]
  exact mitigationThreshold_lt_iff_nullclineX_lt hphi hx

/-- When `0 < phiUncoupled Tv v` and `-1 / 2 < x`, `coupledForestFactor Tv v x < 0` iff
`x < nullclineX Tv v`. -/
theorem coupledForestFactor_neg_iff_lt_nullclineX {Tv v x : ℝ}
    (hphi : 0 < phiUncoupled Tv v) (hx : -(1 / 2 : ℝ) < x) :
    coupledForestFactor Tv v x < 0 ↔ x < nullclineX Tv v := by
  rw [coupledForestFactor_eq hx, ← lt_mitigationThreshold_iff_lt_nullclineX hphi hx]
  constructor <;> intro h <;> nlinarith

/-- Inside/outside parabola sign characterization for `coupledForestFactor Tv v x` when
`-1 / 2 < x`: `h > 0` iff `phiUncoupled Tv v > 0` and `x > nullclineX Tv v`, and `h < 0` iff
`phiUncoupled Tv v ≤ 0` or `x < nullclineX Tv v`. -/
theorem coupledForestFactor_sign_iff {Tv v x : ℝ} (hx : -(1 / 2 : ℝ) < x) :
    (0 < coupledForestFactor Tv v x ↔ 0 < phiUncoupled Tv v ∧ nullclineX Tv v < x) ∧
    (coupledForestFactor Tv v x < 0 ↔ phiUncoupled Tv v ≤ 0 ∨ x < nullclineX Tv v) := by
  rcases le_or_gt (phiUncoupled Tv v) 0 with hle | hpos
  · have hneg : coupledForestFactor Tv v x < 0 := by
      rw [coupledForestFactor_eq_linear]; nlinarith [show 0 < 2 / 5 + (4 / 5) * x by linarith]
    exact ⟨⟨fun h ↦ False.elim (by linarith), fun h ↦ False.elim (by linarith [h.1])⟩,
      ⟨fun _ ↦ Or.inl hle, fun _ ↦ hneg⟩⟩
  · constructor
    · rw [coupledForestFactor_pos_iff_nullclineX_lt hpos hx]
      exact ⟨fun h ↦ ⟨hpos, h⟩, fun h ↦ h.2⟩
    · rw [coupledForestFactor_neg_iff_lt_nullclineX hpos hx]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun hle ↦ False.elim (by linarith)) id⟩

/-- When `phiUncoupled Tv v ≤ 0` and `x ∈ [0, 1]`, `coupledForestFactor Tv v x ≤ -1 / 5`. -/
theorem coupledForestFactor_le_neg_one_fifth {Tv v x : ℝ}
    (hphi : phiUncoupled Tv v ≤ 0) (hx : x ∈ Icc (0 : ℝ) 1) :
    coupledForestFactor Tv v x ≤ -(1 / 5 : ℝ) := by
  rw [coupledForestFactor_eq_linear]; nlinarith [hx.1]

/-- Monotonicity of `coupledForestFactor Tv v x` in `x` when `v ≤ 1` and the thermal factor
`1 - 0.01 (T_v - 23 - 5 v)^2` is nonnegative. -/
theorem coupledForestFactor_mono_x {Tv v x₁ x₂ : ℝ} (hv : v ≤ 1)
    (hphi : 0 ≤ 1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v) ^ 2) (hx : x₁ ≤ x₂) :
    coupledForestFactor Tv v x₁ ≤ coupledForestFactor Tv v x₂ := by
  rw [coupledForestFactor_eq_linear, coupledForestFactor_eq_linear]
  have hphi_nn : 0 ≤ phiUncoupled Tv v := by
    rw [phiUncoupled_apply]; exact mul_nonneg (sub_nonneg.mpr hv) hphi
  nlinarith

/-! ### 2. `x = 0` and `x = 1` Bifurcations -/

/-- Any value of `phiUncoupled Tv` on `[0, 1]` is bounded above by its supremum on `[0, 1]`. -/
theorem phiUncoupled_peak_ge_val (Tv v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    phiUncoupled Tv v ≤ sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1) :=
  le_csSup (isCompact_Icc.image_of_continuousOn
    (continuous_iff_continuousAt.mpr
      fun x ↦ (hasDerivAt_phiUncoupled Tv x).continuousAt).continuousOn).bddAbove ⟨v, hv, rfl⟩

/-- Uniform upper bound on `phiUncoupled Tv` over `[0, 1]` from tangent bounds at `0` and `1`
when `28 < Tv`. -/
theorem phiUncoupled_le_of_tangent_bound {Tv v₀ b : ℝ} (h28 : 28 < Tv)
    (hv₀ : v₀ ∈ Icc (0 : ℝ) 1)
    (hb0 : phiUncoupled Tv v₀ - deriv (phiUncoupled Tv) v₀ * v₀ ≤ b)
    (hb1 : phiUncoupled Tv v₀ + deriv (phiUncoupled Tv) v₀ * (1 - v₀) ≤ b) :
    ∀ v ∈ Icc (0 : ℝ) 1, phiUncoupled Tv v ≤ b := fun v hv ↦ by
  have htan := phiUncoupled_le_tangent h28 hv₀ hv
  have hlin : phiUncoupled Tv v₀ + deriv (phiUncoupled Tv) v₀ * (v - v₀) =
      (1 - v) * (phiUncoupled Tv v₀ - deriv (phiUncoupled Tv) v₀ * v₀) +
        v * (phiUncoupled Tv v₀ + deriv (phiUncoupled Tv) v₀ * (1 - v₀)) := by ring
  nlinarith [hv.1, hv.2]

/-- Supremum upper bound on `phiUncoupled Tv '' [0, 1]` from tangent bounds at `0` and `1`
when `28 < Tv`. -/
theorem phiUncoupled_sSup_le_of_tangent {Tv v₀ b : ℝ} (h28 : 28 < Tv)
    (hv₀ : v₀ ∈ Icc (0 : ℝ) 1)
    (hb0 : phiUncoupled Tv v₀ - deriv (phiUncoupled Tv) v₀ * v₀ ≤ b)
    (hb1 : phiUncoupled Tv v₀ + deriv (phiUncoupled Tv) v₀ * (1 - v₀) ≤ b) :
    sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1) ≤ b :=
  csSup_le ⟨phiUncoupled Tv 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    fun _ ⟨v, hv, hy⟩ ↦ hy ▸ phiUncoupled_le_of_tangent_bound h28 hv₀ hb0 hb1 v hv

private theorem phiUncoupled_peak_lt_half_302 :
    sSup (phiUncoupled (302 / 10 : ℝ) '' Icc (0 : ℝ) 1) < 1 / 2 :=
  (phiUncoupled_sSup_le_of_tangent (Tv := 302 / 10) (v₀ := 13 / 100) (b := 997 / 2000)
    (by norm_num) (by norm_num)
    (by rw [phiUncoupled_apply, (hasDerivAt_phiUncoupled _ _).deriv]; norm_num)
    (by rw [phiUncoupled_apply, (hasDerivAt_phiUncoupled _ _).deriv]; norm_num)).trans_lt
    (by norm_num)

/-- At `Tv = 33.7`, the peak of `phiUncoupled` on `[0, 1]` is strictly below `1 / 6`. -/
theorem phiUncoupled_peak_lt_sixth_337 :
    sSup (phiUncoupled (337 / 10 : ℝ) '' Icc (0 : ℝ) 1) < 1 / 6 :=
  (phiUncoupled_sSup_le_of_tangent (Tv := 337 / 10) (v₀ := 68 / 125) (b := 166 / 1000)
    (by norm_num) (by norm_num)
    (by rw [phiUncoupled_apply, (hasDerivAt_phiUncoupled _ _).deriv]; norm_num)
    (by rw [phiUncoupled_apply, (hasDerivAt_phiUncoupled _ _).deriv]; norm_num)).trans_lt
    (by norm_num)

private theorem coupled_bifurcation_const {c x lo hi : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2)
    (hx_gt : -(1 / 2 : ℝ) < x) (hmt : mitigationThreshold x = c)
    (h28_lo : 28 ≤ lo) (hlo_hi : lo ≤ hi) (hlo : lo ≤ 23 + Real.sqrt (100 * (1 - c)))
    (hhi : hi ≤ 38) (hpeak_hi : sSup (phiUncoupled hi '' Icc (0 : ℝ) 1) < c) :
    (∀ Tv : ℝ, c < phiUncoupled Tv 0 ↔
      23 - Real.sqrt (100 * (1 - c)) < Tv ∧ Tv < 23 + Real.sqrt (100 * (1 - c))) ∧
    (∃! Tv_sn ∈ Ioo lo hi,
      sSup (phiUncoupled Tv_sn '' Icc (0 : ℝ) 1) = c ∧
      23 + Real.sqrt (100 * (1 - c)) < Tv_sn ∧
      (∀ Tv ∈ Ioo (23 + Real.sqrt (100 * (1 - c))) Tv_sn,
        ∃ v_low v_high : ℝ, 0 < v_low ∧ v_low < v_high ∧ v_high < 1 ∧
          (∀ v ∈ Icc (0 : ℝ) 1, coupledForestFactor Tv v x = 0 ↔ v = v_low ∨ v = v_high) ∧
          0 < deriv (phiUncoupled Tv) v_low ∧ deriv (phiUncoupled Tv) v_high < 0) ∧
      (∀ Tv : ℝ, Tv_sn < Tv → ∀ v ∈ Icc (0 : ℝ) 1, coupledForestFactor Tv v x < 0)) := by
  have hsqrt7 : 7 ≤ Real.sqrt (100 * (1 - c)) := (Real.le_sqrt' (by norm_num)).mpr (by linarith)
  obtain ⟨Tv_sn, ⟨hsn_mem, hsn_eq⟩, hsn_uniq⟩ := existsUnique_saddleNode_Tv hc0 hc1
  have hsn_28 : Tv_sn ∈ Icc (28 : ℝ) 38 := ⟨by linarith [hsn_mem.1], hsn_mem.2.le⟩
  have hsn_lt_hi : Tv_sn < hi := not_le.mp fun hle ↦ by
    rcases hle.lt_or_eq with hlt | rfl
    · linarith [phiUncoupled_sSup_strictAntiOn ⟨by linarith, hhi⟩ hsn_28 hlt, hpeak_hi, hsn_eq]
    · linarith
  have htwo : ∀ Tv ∈ Ioo (23 + Real.sqrt (100 * (1 - c))) Tv_sn,
      ∃ v_low v_high : ℝ, 0 < v_low ∧ v_low < v_high ∧ v_high < 1 ∧
        (∀ v ∈ Icc (0 : ℝ) 1, coupledForestFactor Tv v x = 0 ↔ v = v_low ∨ v = v_high) ∧
        0 < deriv (phiUncoupled Tv) v_low ∧ deriv (phiUncoupled Tv) v_high < 0 := by
    intro Tv hTv
    have h28 : 28 < Tv := by linarith [hTv.1]
    have hpeak : c < sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1) := by
      linarith [phiUncoupled_sSup_strictAntiOn ⟨h28.le, hTv.2.le.trans hsn_mem.2.le⟩
        hsn_28 hTv.2, hsn_eq]
    obtain ⟨v_low, v_high, hv1, hv2, hv3, _, _, hiff, _, _, _, hder1, hder2⟩ :=
      phiUncoupled_two_roots_of_saddleNode_window hTv.1 hc0 hpeak h28
    exact ⟨v_low, v_high, hv1, hv2, hv3,
      fun v hv ↦ by rw [coupledForestFactor_eq_zero_iff hx_gt, hmt]; exact hiff v hv, hder1, hder2⟩
  have hnone : ∀ Tv : ℝ, Tv_sn < Tv → ∀ v ∈ Icc (0 : ℝ) 1, coupledForestFactor Tv v x < 0 := by
    intro Tv hTv v hv
    rw [coupledForestFactor_eq hx_gt, hmt]
    have hphi_lt : phiUncoupled Tv v < c := by
      rcases eq_or_lt_of_le hv.2 with rfl | hv_lt1
      · rw [phiUncoupled_at_one]; exact hc0
      · have hlt := strictAntiOn_phiUncoupled_Tv ⟨hv.1, hv_lt1⟩ hsn_28.1
          (hsn_28.1.trans hTv.le) hTv
        linarith [phiUncoupled_peak_ge_val Tv_sn v hv]
    nlinarith
  refine ⟨fun Tv ↦ phiUncoupled_gt_iff (by linarith), Tv_sn,
    ⟨⟨by linarith [hsn_mem.1], hsn_lt_hi⟩, hsn_eq, hsn_mem.1, htwo, hnone⟩, ?_⟩
  rintro T' ⟨hT'_Ioo, hT'_eq, _⟩
  refine hsn_uniq T' ⟨⟨?_, by linarith [hT'_Ioo.2]⟩, hT'_eq⟩
  by_contra hle
  have hT'_le := not_lt.mp hle
  have hphi_gt : c < phiUncoupled T' (1 / 10 : ℝ) := by
    rw [phiUncoupled_apply]
    have hsq : (T' - 23 - 5 * (1 / 10 : ℝ)) ^ 2 ≤ (Real.sqrt (100 * (1 - c)) - 1 / 2) ^ 2 := by
      nlinarith [hT'_Ioo.1]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 100 * (1 - c) by linarith)]
  linarith [phiUncoupled_peak_ge_val T' (1 / 10 : ℝ) (by norm_num)]

/-- Saddle-node bifurcation at `x = 0` (`c = 1 / 2`): unique `Tv_sn0 ∈ (30, 30.2)` (with
`23 + √50 < Tv_sn0`), `v = 0` transcritical window `(23 - √50, 23 + √50)`, two roots on
`(23 + √50, Tv_sn0)` with `deriv > 0` at `v_low` and `deriv < 0` at `v_high`, and zero roots
in `[0, 1]` for `Tv > Tv_sn0`. -/
theorem coupled_bifurcation_x_zero :
    (∀ Tv : ℝ, (1 / 2 : ℝ) < phiUncoupled Tv 0 ↔
      23 - Real.sqrt 50 < Tv ∧ Tv < 23 + Real.sqrt 50) ∧
    (∃! Tv_sn0 ∈ Ioo (30 : ℝ) (302 / 10),
      sSup (phiUncoupled Tv_sn0 '' Icc (0 : ℝ) 1) = 1 / 2 ∧
      23 + Real.sqrt 50 < Tv_sn0 ∧
      (∀ Tv ∈ Ioo (23 + Real.sqrt 50) Tv_sn0,
        ∃ v_low v_high : ℝ, 0 < v_low ∧ v_low < v_high ∧ v_high < 1 ∧
          (∀ v ∈ Icc (0 : ℝ) 1, coupledForestFactor Tv v 0 = 0 ↔ v = v_low ∨ v = v_high) ∧
          0 < deriv (phiUncoupled Tv) v_low ∧ deriv (phiUncoupled Tv) v_high < 0) ∧
      (∀ Tv : ℝ, Tv_sn0 < Tv → ∀ v ∈ Icc (0 : ℝ) 1, coupledForestFactor Tv v 0 < 0)) := by
  have h50 : (100 * (1 - (1 / 2 : ℝ))) = 50 := by norm_num
  have hsqrt50 : 7 < Real.sqrt 50 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h := coupled_bifurcation_const (c := 1 / 2) (x := 0) (lo := 30) (hi := 302 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by rw [mitigationThreshold_apply]; norm_num)
    (by norm_num) (by norm_num) (by rw [h50]; linarith) (by norm_num)
    phiUncoupled_peak_lt_half_302
  simpa only [h50] using h

/-- Saddle-node bifurcation at `x = 1` (`c = 1 / 6`): unique `Tv_sn1 ∈ (32.1, 33.7)` (with
`23 + √(500 / 6) < Tv_sn1 < 34`), `v = 0` transcritical window
`(23 - √(500 / 6), 23 + √(500 / 6))`, two roots on `(23 + √(500 / 6), Tv_sn1)` with `deriv > 0`
at `v_low` and `deriv < 0` at `v_high`, and zero roots in `[0, 1]` for `Tv > Tv_sn1`. -/
theorem coupled_bifurcation_x_one :
    (∀ Tv : ℝ, (1 / 6 : ℝ) < phiUncoupled Tv 0 ↔
      23 - Real.sqrt (500 / 6) < Tv ∧ Tv < 23 + Real.sqrt (500 / 6)) ∧
    (∃! Tv_sn1 ∈ Ioo (321 / 10 : ℝ) (337 / 10),
      sSup (phiUncoupled Tv_sn1 '' Icc (0 : ℝ) 1) = 1 / 6 ∧
      23 + Real.sqrt (500 / 6) < Tv_sn1 ∧ Tv_sn1 < 34 ∧
      (∀ Tv ∈ Ioo (23 + Real.sqrt (500 / 6)) Tv_sn1,
        ∃ v_low v_high : ℝ, 0 < v_low ∧ v_low < v_high ∧ v_high < 1 ∧
          (∀ v ∈ Icc (0 : ℝ) 1, coupledForestFactor Tv v 1 = 0 ↔ v = v_low ∨ v = v_high) ∧
          0 < deriv (phiUncoupled Tv) v_low ∧ deriv (phiUncoupled Tv) v_high < 0) ∧
      (∀ Tv : ℝ, Tv_sn1 < Tv → ∀ v ∈ Icc (0 : ℝ) 1, coupledForestFactor Tv v 1 < 0)) := by
  have h500 : (100 * (1 - (1 / 6 : ℝ))) = 500 / 6 := by norm_num
  have hsqrt500 : (91 / 10 : ℝ) < Real.sqrt (500 / 6) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h := coupled_bifurcation_const (c := 1 / 6) (x := 1) (lo := 321 / 10) (hi := 337 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by rw [mitigationThreshold_apply]; norm_num)
    (by norm_num) (by norm_num) (by rw [h500]; linarith) (by norm_num)
    phiUncoupled_peak_lt_sixth_337
  rw [h500] at h
  obtain ⟨hiff, Tv_sn1, ⟨hmem, h1, h2, h3, h4⟩, huniq⟩ := h
  exact ⟨hiff, Tv_sn1, ⟨hmem, h1, h2, by linarith [hmem.2], h3, h4⟩,
    fun T' ⟨a1, a2, a3, _, a5, a6⟩ ↦ huniq T' ⟨a1, a2, a3, a5, a6⟩⟩

/-! ### 3. Coupled Jacobian and Linear Stability Classification -/

/-- Upper-left diagonal eigenvalue of the Jacobian of `coupledSteadyField Tv Tc` at `(v, x)`. -/
noncomputable def vegEig (Tv v x : ℝ) : ℝ :=
  coupledForestFactor Tv v x + v * (2 / 5 + (4 / 5) * x) * deriv (phiUncoupled Tv) v

/-- Definitional equality for `vegEig`. -/
theorem vegEig_def :
    vegEig = fun Tv v x : ℝ ↦
      coupledForestFactor Tv v x + v * (2 / 5 + (4 / 5) * x) * deriv (phiUncoupled Tv) v := by
  rfl

/-- Evaluation lemma for `vegEig`. -/
@[simp]
theorem vegEig_apply (Tv v x : ℝ) :
    vegEig Tv v x =
      coupledForestFactor Tv v x + v * (2 / 5 + (4 / 5) * x) * deriv (phiUncoupled Tv) v := by
  rfl

/-- Lower-right diagonal eigenvalue of the Jacobian of `coupledSteadyField Tv Tc` at `(v, x)`. -/
noncomputable def mitEig (Tc x : ℝ) : ℝ :=
  2 * ((1 - 2 * x) * (x - steadyMitigatorEq Tc) + x * (1 - x))

/-- Definitional equality for `mitEig`. -/
theorem mitEig_def :
    mitEig = fun Tc x : ℝ ↦
      2 * ((1 - 2 * x) * (x - steadyMitigatorEq Tc) + x * (1 - x)) := by rfl

/-- Evaluation lemma for `mitEig`. -/
@[simp]
theorem mitEig_apply (Tc x : ℝ) :
    mitEig Tc x = 2 * ((1 - 2 * x) * (x - steadyMitigatorEq Tc) + x * (1 - x)) := by rfl

/-- Exact upper-triangular 2D Fréchet derivative of `coupledSteadyField Tv Tc` at `(v, x)`. -/
theorem hasFDerivAt_coupledSteadyField (Tv Tc v x : ℝ) :
    HasFDerivAt (coupledSteadyField Tv Tc)
      (ContinuousLinearMap.prod
        ((vegEig Tv v x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (v * (4 / 5) * phiUncoupled Tv v) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((mitEig Tc x) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (v, x) := by
  have hfun : coupledSteadyField Tv Tc =
      fun p : ℝ × ℝ ↦ (coupledVegetationRhs Tv p.1 p.2, coupledMitigationRhs Tc p.2 0 0) := by
    ext p <;> simp only [coupledSteadyField_apply]
    rw [coupledMitigationRhs_self, coupledMitigationRhs_self]
  rw [hfun]
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (v, x) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (v, x) :=
    hasFDerivAt_snd
  have hphi_deriv : HasDerivAt (phiUncoupled Tv) (deriv (phiUncoupled Tv) v) v := by
    have hd := hasDerivAt_phiUncoupled Tv v
    exact hd.deriv.symm ▸ hd
  have hphi : HasFDerivAt (fun p : ℝ × ℝ ↦ phiUncoupled Tv p.1)
      ((deriv (phiUncoupled Tv) v) • ContinuousLinearMap.fst ℝ ℝ ℝ) (v, x) :=
    hphi_deriv.comp_hasFDerivAt (v, x) hfst
  have heta : HasFDerivAt (fun p : ℝ × ℝ ↦ (2 / 5 : ℝ) + (4 / 5) * p.2)
      ((4 / 5 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (v, x) := by
    convert (hasFDerivAt_const (2 / 5 : ℝ) (v, x)).add
      ((hasFDerivAt_const (4 / 5 : ℝ) (v, x)).mul hsnd) using 1
    exact ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp
  have hfac : HasFDerivAt (fun p : ℝ × ℝ ↦ coupledForestFactor Tv p.1 p.2)
      (((2 / 5 + (4 / 5) * x) * deriv (phiUncoupled Tv) v) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((4 / 5) * phiUncoupled Tv v) • ContinuousLinearMap.snd ℝ ℝ ℝ) (v, x) := by
    rw [show (fun p : ℝ × ℝ ↦ coupledForestFactor Tv p.1 p.2) =
        fun p : ℝ × ℝ ↦ ((2 / 5 : ℝ) + (4 / 5) * p.2) * phiUncoupled Tv p.1 - 1 / 5 from
      funext fun p ↦ coupledForestFactor_eq_linear Tv p.1 p.2]
    convert (heta.mul hphi).sub_const (1 / 5 : ℝ) using 1
    exact ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp; ring
  have hveg : HasFDerivAt (fun p : ℝ × ℝ ↦ coupledVegetationRhs Tv p.1 p.2)
      ((vegEig Tv v x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (v * (4 / 5) * phiUncoupled Tv v) • ContinuousLinearMap.snd ℝ ℝ ℝ) (v, x) := by
    rw [show (fun p : ℝ × ℝ ↦ coupledVegetationRhs Tv p.1 p.2) =
        fun p : ℝ × ℝ ↦ p.1 * coupledForestFactor Tv p.1 p.2 from
      funext fun p ↦ coupledVegetationRhs_apply Tv p.1 p.2]
    convert hfst.mul hfac using 1
    exact ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp [vegEig_apply]; ring
  have hmit : HasFDerivAt (fun p : ℝ × ℝ ↦ coupledMitigationRhs Tc p.2 0 0)
      ((mitEig Tc x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (v, x) := by
    have hd := hasDerivAt_coupledMitigationRhs_self Tc 0 x
    change HasDerivAt (fun y ↦ coupledMitigationRhs Tc y 0 0) (mitEig Tc x) x at hd
    exact hd.comp_hasFDerivAt (v, x) hsnd
  exact hveg.prodMk hmit

/-- Linear stability predicate for an equilibrium of `coupledSteadyField Tv Tc` (both diagonal
Jacobian eigenvalues strictly negative). -/
def IsLinearlyStableCoupledEq (Tv Tc v x : ℝ) : Prop :=
  IsCoupledEquilibrium Tv Tc v x ∧ vegEig Tv v x < 0 ∧ mitEig Tc x < 0

/-- Definitional equality for `IsLinearlyStableCoupledEq`. -/
theorem isLinearlyStableCoupledEq_def (Tv Tc v x : ℝ) :
    IsLinearlyStableCoupledEq Tv Tc v x =
      (IsCoupledEquilibrium Tv Tc v x ∧ vegEig Tv v x < 0 ∧ mitEig Tc x < 0) := by rfl

/-- Characterization of `IsLinearlyStableCoupledEq`. -/
@[simp]
theorem isLinearlyStableCoupledEq_iff {Tv Tc v x : ℝ} :
    IsLinearlyStableCoupledEq Tv Tc v x ↔
      IsCoupledEquilibrium Tv Tc v x ∧ vegEig Tv v x < 0 ∧ mitEig Tc x < 0 := by exact Iff.rfl

/-- Linear instability predicate for an equilibrium of `coupledSteadyField Tv Tc` (at least one
diagonal Jacobian eigenvalue strictly positive). -/
def IsLinearlyUnstableCoupledEq (Tv Tc v x : ℝ) : Prop :=
  IsCoupledEquilibrium Tv Tc v x ∧ (0 < vegEig Tv v x ∨ 0 < mitEig Tc x)

/-- Definitional equality for `IsLinearlyUnstableCoupledEq`. -/
theorem isLinearlyUnstableCoupledEq_def (Tv Tc v x : ℝ) :
    IsLinearlyUnstableCoupledEq Tv Tc v x =
      (IsCoupledEquilibrium Tv Tc v x ∧ (0 < vegEig Tv v x ∨ 0 < mitEig Tc x)) := by rfl

/-- Characterization of `IsLinearlyUnstableCoupledEq`. -/
@[simp]
theorem isLinearlyUnstableCoupledEq_iff {Tv Tc v x : ℝ} :
    IsLinearlyUnstableCoupledEq Tv Tc v x ↔
      IsCoupledEquilibrium Tv Tc v x ∧ (0 < vegEig Tv v x ∨ 0 < mitEig Tc x) := by exact Iff.rfl

/-- At `v = 0`, `vegEig Tv 0 x` reduces to `coupledForestFactor Tv 0 x`. -/
theorem vegEig_zero (Tv x : ℝ) : vegEig Tv 0 x = coupledForestFactor Tv 0 x := by
  rw [vegEig_apply]; ring

/-- Along the nullcline `coupledForestFactor Tv v x = 0`, `vegEig` simplifies to
`v * (2 / 5 + 4 / 5 * x) * deriv (phiUncoupled Tv) v`. -/
theorem vegEig_of_coupledForestFactor_eq_zero {Tv v x : ℝ}
    (h : coupledForestFactor Tv v x = 0) :
    vegEig Tv v x = v * (2 / 5 + (4 / 5) * x) * deriv (phiUncoupled Tv) v := by
  rw [vegEig_apply, h, zero_add]

/-- Along the nullcline `coupledForestFactor Tv v x = 0` with `0 < v` and `-1 / 2 < x`, the
sign of `vegEig Tv v x` matches the sign of `deriv (phiUncoupled Tv) v`. -/
theorem nullcline_branch_vegEig_sign {Tv v x : ℝ} (hv : 0 < v) (hx : -(1 / 2 : ℝ) < x)
    (hfac : coupledForestFactor Tv v x = 0) :
    (0 < deriv (phiUncoupled Tv) v ↔ 0 < vegEig Tv v x) ∧
      (deriv (phiUncoupled Tv) v < 0 ↔ vegEig Tv v x < 0) := by
  rw [vegEig_of_coupledForestFactor_eq_zero hfac]
  have hpos : 0 < v * (2 / 5 + (4 / 5) * x) := by nlinarith
  exact ⟨(mul_pos_iff_of_pos_left hpos).symm,
    ⟨fun h ↦ mul_neg_of_pos_of_neg hpos h, fun h ↦ by nlinarith⟩⟩

/-- At `x = 0`, `mitEig Tc 0 = -2 * steadyMitigatorEq Tc`. -/
theorem mitEig_zero (Tc : ℝ) : mitEig Tc 0 = -2 * steadyMitigatorEq Tc := by
  rw [mitEig_apply]; ring

/-- At `x = 1`, `mitEig Tc 1 = -2 * (1 - steadyMitigatorEq Tc)`. -/
theorem mitEig_one (Tc : ℝ) : mitEig Tc 1 = -2 * (1 - steadyMitigatorEq Tc) := by
  rw [mitEig_apply]; ring

/-- At `x = steadyMitigatorEq Tc`, `mitEig Tc (steadyMitigatorEq Tc)` equals
`2 * steadyMitigatorEq Tc * (1 - steadyMitigatorEq Tc)`. -/
theorem mitEig_steady (Tc : ℝ) :
    mitEig Tc (steadyMitigatorEq Tc) =
      2 * steadyMitigatorEq Tc * (1 - steadyMitigatorEq Tc) := by
  rw [mitEig_apply]; ring

/-! ### 4. Equilibrium Decomposition and Local Stability Helpers -/

/-- Case decomposition of `IsCoupledEquilibrium Tv Tc v x` when `steadyMitigatorEq Tc ∈ (0, 1)`. -/
theorem isCoupledEquilibrium_iff_cases {Tv Tc v x : ℝ}
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) :
    IsCoupledEquilibrium Tv Tc v x ↔
      (v = 0 ∧ (x = 0 ∨ x = steadyMitigatorEq Tc ∨ x = 1)) ∨
      (v ∈ Ioo (0 : ℝ) 1 ∧ (x = 0 ∨ x = steadyMitigatorEq Tc ∨ x = 1) ∧
        phiUncoupled Tv v = mitigationThreshold x) := by
  rw [isCoupledEquilibrium_iff, coupledSteadyField_apply, Prod.mk.injEq,
    coupledVegetationRhs_eq_zero_iff, coupledMitigationRhs_self_eq_zero_iff]
  constructor
  · rintro ⟨hv, hx, hv_eq, hx_eq⟩
    have hx_c : x = 0 ∨ x = steadyMitigatorEq Tc ∨ x = 1 := by tauto
    rcases hv_eq with rfl | hfac
    · exact Or.inl ⟨rfl, hx_c⟩
    · rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
      · exact Or.inl ⟨rfl, hx_c⟩
      · have hphi := (coupledForestFactor_eq_zero_iff (by linarith [hx.1])).mp hfac
        have hv_lt1 : v < 1 := lt_of_le_of_ne hv.2 fun hv1 ↦ by
          rw [hv1, phiUncoupled_at_one] at hphi; linarith [(mitigationThreshold_mem_Icc hx).1]
        exact Or.inr ⟨⟨hv_pos, hv_lt1⟩, hx_c, hphi⟩
  · rintro (⟨rfl, hx_c⟩ | ⟨hv, hx_c, hphi⟩)
    · have hx_m : x ∈ Icc (0 : ℝ) 1 := by
        rcases hx_c with rfl | rfl | rfl <;> [norm_num; exact ⟨hTc.1.le, hTc.2.le⟩; norm_num]
      exact ⟨⟨le_rfl, zero_le_one⟩, hx_m, Or.inl rfl, by tauto⟩
    · have hx_m : x ∈ Icc (0 : ℝ) 1 := by
        rcases hx_c with rfl | rfl | rfl <;> [norm_num; exact ⟨hTc.1.le, hTc.2.le⟩; norm_num]
      exact ⟨⟨hv.1.le, hv.2.le⟩, hx_m,
        Or.inr ((coupledForestFactor_eq_zero_iff (by linarith [hx_m.1])).mpr hphi), by tauto⟩

/-- Linear instability implies negation of linear stability. -/
theorem not_stable_of_unstable {Tv Tc v x : ℝ}
    (h : IsLinearlyUnstableCoupledEq Tv Tc v x) : ¬ IsLinearlyStableCoupledEq Tv Tc v x :=
  fun hs ↦ by rcases h.2 with h1 | h2 <;> linarith [hs.2.1, hs.2.2]

/-- Linear stability of `(0, 0)` when `phiUncoupled Tv 0 < 1 / 2` and `x* ∈ (0, 1)`. -/
theorem stable_zero_zero {Tv Tc : ℝ} (hphi : phiUncoupled Tv 0 < 1 / 2)
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) : IsLinearlyStableCoupledEq Tv Tc 0 0 := by
  refine ⟨(isCoupledEquilibrium_iff_cases hTc).mpr (Or.inl ⟨rfl, Or.inl rfl⟩), ?_, ?_⟩
  · rw [vegEig_zero, coupledForestFactor_eq (by norm_num), mitigationThreshold_apply]; nlinarith
  · rw [mitEig_zero]; linarith [hTc.1]

/-- Linear instability of `(0, 0)` when `1 / 2 < phiUncoupled Tv 0` and `x* ∈ (0, 1)`. -/
theorem unstable_zero_zero {Tv Tc : ℝ} (hphi : (1 / 2 : ℝ) < phiUncoupled Tv 0)
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) : IsLinearlyUnstableCoupledEq Tv Tc 0 0 := by
  refine ⟨(isCoupledEquilibrium_iff_cases hTc).mpr (Or.inl ⟨rfl, Or.inl rfl⟩), Or.inl ?_⟩
  rw [vegEig_zero, coupledForestFactor_eq (by norm_num), mitigationThreshold_apply]; nlinarith

/-- Linear instability of `(0, steadyMitigatorEq Tc)` when `x* ∈ (0, 1)`. -/
theorem unstable_zero_steady {Tv Tc : ℝ} (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) :
    IsLinearlyUnstableCoupledEq Tv Tc 0 (steadyMitigatorEq Tc) :=
  ⟨(isCoupledEquilibrium_iff_cases hTc).mpr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩),
    Or.inr (by rw [mitEig_steady]; nlinarith [hTc.1, hTc.2])⟩

/-- Linear stability of `(0, 1)` when `phiUncoupled Tv 0 < 1 / 6` and `x* ∈ (0, 1)`. -/
theorem stable_zero_one {Tv Tc : ℝ} (hphi : phiUncoupled Tv 0 < 1 / 6)
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) : IsLinearlyStableCoupledEq Tv Tc 0 1 := by
  refine ⟨(isCoupledEquilibrium_iff_cases hTc).mpr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩), ?_, ?_⟩
  · rw [vegEig_zero, coupledForestFactor_eq (by norm_num), mitigationThreshold_apply]; nlinarith
  · rw [mitEig_one]; linarith [steadyMitigatorEq_lt_one Tc]

/-- Linear instability of `(0, 1)` when `1 / 6 < phiUncoupled Tv 0` and `x* ∈ (0, 1)`. -/
theorem unstable_zero_one {Tv Tc : ℝ} (hphi : (1 / 6 : ℝ) < phiUncoupled Tv 0)
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) : IsLinearlyUnstableCoupledEq Tv Tc 0 1 := by
  refine ⟨(isCoupledEquilibrium_iff_cases hTc).mpr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩), Or.inl ?_⟩
  rw [vegEig_zero, coupledForestFactor_eq (by norm_num), mitigationThreshold_apply]; nlinarith

/-- Linear stability of `(v, 0)` along `phiUncoupled Tv v = 1 / 2` with `deriv < 0`. -/
theorem stable_pos_zero {Tv Tc v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (hphi : phiUncoupled Tv v = 1 / 2) (hder : deriv (phiUncoupled Tv) v < 0)
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) : IsLinearlyStableCoupledEq Tv Tc v 0 := by
  have hmt : phiUncoupled Tv v = mitigationThreshold 0 := by
    rw [hphi, mitigationThreshold_apply]; norm_num
  have hfac := (coupledForestFactor_eq_zero_iff (by norm_num)).mpr hmt
  refine ⟨(isCoupledEquilibrium_iff_cases hTc).mpr (Or.inr ⟨hv, Or.inl rfl, hmt⟩), ?_, ?_⟩
  · rw [vegEig_of_coupledForestFactor_eq_zero hfac]; nlinarith [hv.1]
  · rw [mitEig_zero]; linarith [hTc.1]

/-- Linear instability of `(v, steadyMitigatorEq Tc)` along the interior nullcline. -/
theorem unstable_pos_steady {Tv Tc v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (hphi : phiUncoupled Tv v = mitigationThreshold (steadyMitigatorEq Tc))
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) :
    IsLinearlyUnstableCoupledEq Tv Tc v (steadyMitigatorEq Tc) :=
  ⟨(isCoupledEquilibrium_iff_cases hTc).mpr (Or.inr ⟨hv, Or.inr (Or.inl rfl), hphi⟩),
    Or.inr (by rw [mitEig_steady]; nlinarith [hTc.1, hTc.2])⟩

/-- Linear stability of `(v, 1)` along `phiUncoupled Tv v = 1 / 6` with `deriv < 0`. -/
theorem stable_pos_one {Tv Tc v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (hphi : phiUncoupled Tv v = 1 / 6) (hder : deriv (phiUncoupled Tv) v < 0)
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) : IsLinearlyStableCoupledEq Tv Tc v 1 := by
  have hmt : phiUncoupled Tv v = mitigationThreshold 1 := by
    rw [hphi, mitigationThreshold_apply]; norm_num
  have hfac := (coupledForestFactor_eq_zero_iff (by norm_num)).mpr hmt
  refine ⟨(isCoupledEquilibrium_iff_cases hTc).mpr (Or.inr ⟨hv, Or.inr (Or.inr rfl), hmt⟩), ?_, ?_⟩
  · rw [vegEig_of_coupledForestFactor_eq_zero hfac]; nlinarith [hv.1]
  · rw [mitEig_one]; linarith [steadyMitigatorEq_lt_one Tc]

/-- Linear instability of `(v, 1)` along `phiUncoupled Tv v = 1 / 6` with `0 < deriv`. -/
theorem unstable_pos_one {Tv Tc v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (hphi : phiUncoupled Tv v = 1 / 6) (hder : 0 < deriv (phiUncoupled Tv) v)
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) : IsLinearlyUnstableCoupledEq Tv Tc v 1 := by
  have hmt : phiUncoupled Tv v = mitigationThreshold 1 := by
    rw [hphi, mitigationThreshold_apply]; norm_num
  have hfac := (coupledForestFactor_eq_zero_iff (by norm_num)).mpr hmt
  refine ⟨(isCoupledEquilibrium_iff_cases hTc).mpr (Or.inr ⟨hv, Or.inr (Or.inr rfl), hmt⟩),
    Or.inl ?_⟩
  rw [vegEig_of_coupledForestFactor_eq_zero hfac]; nlinarith [hv.1]

/-- Unique root characterization on `(0, 1)` when `0 < c < phiUncoupled Tv 0`. -/
theorem phiUncoupled_sign_uniq_of_gt {Tv c : ℝ} (hc0 : 0 < c)
    (hphi0 : c < phiUncoupled Tv 0) :
    ∃ v_star ∈ Ioo (0 : ℝ) 1, phiUncoupled Tv v_star = c ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, phiUncoupled Tv v = c ↔ v = v_star) ∧
      (∀ v ∈ Ico (0 : ℝ) v_star, c < phiUncoupled Tv v) ∧
      (∀ v ∈ Ioc v_star 1, phiUncoupled Tv v < c) ∧
      deriv (phiUncoupled Tv) v_star < 0 := by
  obtain ⟨v_star, hv_Ioo, hv_eq, hleft, hright, hder⟩ := phiUncoupled_sign_of_gt hc0 hphi0
  refine ⟨v_star, hv_Ioo, hv_eq, fun v hv ↦ ⟨fun heq ↦ ?_, fun h ↦ h ▸ hv_eq⟩,
    hleft, hright, hder⟩
  rcases lt_trichotomy v v_star with hlt | rfl | hgt
  · exfalso; linarith [hleft v ⟨hv.1.le, hlt⟩]
  · rfl
  · exfalso; linarith [hright v ⟨hgt, hv.2.le⟩]

/-- Two-root characterization on `(0, 1)` when `28 < Tv`, `0 < c < 1`, `phiUncoupled Tv 0 < c`,
and `c < sSup (phiUncoupled Tv '' [0, 1])`. -/
theorem phiUncoupled_two_roots_Ioo {Tv c : ℝ} (h28 : 28 < Tv) (hc0 : 0 < c) (hc1 : c < 1)
    (hphi0 : phiUncoupled Tv 0 < c) (hpeak : c < sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1)) :
    ∃ v_low v_high : ℝ, 0 < v_low ∧ v_low < v_high ∧ v_high < 1 ∧
      phiUncoupled Tv v_low = c ∧ phiUncoupled Tv v_high = c ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, phiUncoupled Tv v = c ↔ v = v_low ∨ v = v_high) ∧
      (∀ v ∈ Ico (0 : ℝ) v_low, phiUncoupled Tv v < c) ∧
      (∀ v ∈ Ioo v_low v_high, c < phiUncoupled Tv v) ∧
      (∀ v ∈ Ioc v_high 1, phiUncoupled Tv v < c) ∧
      0 < deriv (phiUncoupled Tv) v_low ∧ deriv (phiUncoupled Tv) v_high < 0 := by
  rw [phiUncoupled_at_zero] at hphi0
  have hsqrt : Real.sqrt (100 * (1 - c)) < Tv - 23 :=
    (Real.sqrt_lt' (by linarith)).mpr (by linarith)
  obtain ⟨v_low, v_high, h1, h2, h3, h4, h5, hiff, h6, h7, h8, h9, h10⟩ :=
    phiUncoupled_two_roots_of_saddleNode_window (by linarith) hc0 hpeak h28
  exact ⟨v_low, v_high, h1, h2, h3, h4, h5, fun v hv ↦ hiff v ⟨hv.1.le, hv.2.le⟩,
    h6, h7, h8, h9, h10⟩

/-- Cardinality `3` for three distinct boundary equilibria on `v = 0`. -/
theorem set_three_ncard {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ({(0, 0), (0, x), (0, 1)} : Set (ℝ × ℝ)).ncard = 3 := by
  repeat rw [Set.ncard_insert_of_notMem]
  · simp only [Set.ncard_singleton]
  all_goals simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or]
  all_goals (repeat' constructor) <;> (rintro ⟨_, _⟩; linarith)

/-- Cardinality `4` for three boundary equilibria plus one interior-`v` equilibrium. -/
theorem set_four_ncard {x v1 b1 : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hv1 : 0 < v1) :
    ({(0, 0), (0, x), (0, 1), (v1, b1)} : Set (ℝ × ℝ)).ncard = 4 := by
  repeat rw [Set.ncard_insert_of_notMem]
  · simp only [Set.ncard_singleton]
  all_goals simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or]
  all_goals (repeat' constructor) <;> (rintro ⟨_, _⟩; linarith)

/-- Cardinality `5` for three boundary equilibria plus two ordered interior-`v` equilibria. -/
theorem set_five_ncard {x v1 v2 b1 b2 : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hv1 : 0 < v1) (hv12 : v1 < v2) :
    ({(0, 0), (0, x), (0, 1), (v1, b1), (v2, b2)} : Set (ℝ × ℝ)).ncard = 5 := by
  repeat rw [Set.ncard_insert_of_notMem]
  · simp only [Set.ncard_singleton]
  all_goals simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or]
  all_goals (repeat' constructor) <;> (rintro ⟨_, _⟩; linarith)

/-- Cardinality `6` for three boundary equilibria plus three ordered interior-`v` equilibria. -/
theorem set_six_ncard {x v1 v2 v3 b1 b2 b3 : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hv1 : 0 < v1) (hv12 : v1 < v2) (hv23 : v2 < v3) :
    ({(0, 0), (0, x), (0, 1), (v1, b1), (v2, b2), (v3, b3)} : Set (ℝ × ℝ)).ncard = 6 := by
  repeat rw [Set.ncard_insert_of_notMem]
  · simp only [Set.ncard_singleton]
  all_goals simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or]
  all_goals (repeat' constructor) <;> (rintro ⟨_, _⟩; linarith)

/-- Cardinality `7` for three boundary equilibria plus four ordered interior-`v` equilibria. -/
theorem set_seven_ncard {x vx1 vx2 v11 v12 : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (h01 : 0 < v11) (h1x : v11 < vx1) (hxx : vx1 < vx2) (hx2 : vx2 < v12) :
    ({(0, 0), (0, x), (0, 1), (vx1, x), (vx2, x), (v11, 1), (v12, 1)} :
      Set (ℝ × ℝ)).ncard = 7 := by
  repeat rw [Set.ncard_insert_of_notMem]
  · simp only [Set.ncard_singleton]
  all_goals simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or]
  all_goals (repeat' constructor) <;> (rintro ⟨_, _⟩; linarith)

/-- Branch-by-branch characterization of `IsCoupledEquilibrium` from root predicates on
`x = 0`, `x = steadyMitigatorEq Tc`, and `x = 1`. -/
theorem eq_set_eq_of_roots {Tv Tc : ℝ} (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1)
    {P0 Px P1 : ℝ → Prop}
    (h0 : ∀ v ∈ Ioo (0 : ℝ) 1, phiUncoupled Tv v = 1 / 2 ↔ P0 v)
    (hx : ∀ v ∈ Ioo (0 : ℝ) 1,
      phiUncoupled Tv v = mitigationThreshold (steadyMitigatorEq Tc) ↔ Px v)
    (h1 : ∀ v ∈ Ioo (0 : ℝ) 1, phiUncoupled Tv v = 1 / 6 ↔ P1 v)
    (h0_Ioo : ∀ v, P0 v → v ∈ Ioo (0 : ℝ) 1)
    (hx_Ioo : ∀ v, Px v → v ∈ Ioo (0 : ℝ) 1)
    (h1_Ioo : ∀ v, P1 v → v ∈ Ioo (0 : ℝ) 1) :
    ∀ v x : ℝ, IsCoupledEquilibrium Tv Tc v x ↔
      (v = 0 ∧ (x = 0 ∨ x = steadyMitigatorEq Tc ∨ x = 1)) ∨
      (x = 0 ∧ P0 v) ∨ (x = steadyMitigatorEq Tc ∧ Px v) ∨ (x = 1 ∧ P1 v) := by
  intro v x
  rw [isCoupledEquilibrium_iff_cases hTc]
  have hm0 : mitigationThreshold (0 : ℝ) = 1 / 2 := by rw [mitigationThreshold_apply]; norm_num
  have hm1 : mitigationThreshold (1 : ℝ) = 1 / 6 := by rw [mitigationThreshold_apply]; norm_num
  constructor
  · rintro (h | ⟨hv, hx_c, hphi⟩)
    · exact Or.inl h
    · rcases hx_c with rfl | rfl | rfl
      · rw [hm0, h0 v hv] at hphi; exact Or.inr (Or.inl ⟨rfl, hphi⟩)
      · rw [hx v hv] at hphi; exact Or.inr (Or.inr (Or.inl ⟨rfl, hphi⟩))
      · rw [hm1, h1 v hv] at hphi; exact Or.inr (Or.inr (Or.inr ⟨rfl, hphi⟩))
  · rintro (h | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h0_Ioo v hp, Or.inl rfl, by rw [hm0]; exact (h0 v (h0_Ioo v hp)).mpr hp⟩
    · exact Or.inr ⟨hx_Ioo v hp, Or.inr (Or.inl rfl), (hx v (hx_Ioo v hp)).mpr hp⟩
    · exact Or.inr ⟨h1_Ioo v hp, Or.inr (Or.inr rfl),
        by rw [hm1]; exact (h1 v (h1_Ioo v hp)).mpr hp⟩

/-- When `phiUncoupled Tv v < 1 / 6` for all `v ∈ (0, 1)`, only the 3 boundary equilibria on
`v = 0` exist. -/
theorem three_eq_iff_of_phi_lt_sixth {Tv Tc : ℝ}
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1)
    (hphi_v : ∀ v ∈ Ioo (0 : ℝ) 1, phiUncoupled Tv v < 1 / 6) :
    (∀ v x : ℝ, IsCoupledEquilibrium Tv Tc v x ↔
      v = 0 ∧ (x = 0 ∨ x = steadyMitigatorEq Tc ∨ x = 1)) ∧
    {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 3 := by
  have hmtx := (mitigationThreshold_mem_Icc ⟨hTc.1.le, hTc.2.le⟩).1
  have hiff : ∀ v x : ℝ, IsCoupledEquilibrium Tv Tc v x ↔
      v = 0 ∧ (x = 0 ∨ x = steadyMitigatorEq Tc ∨ x = 1) := fun v x ↦ by
    rw [eq_set_eq_of_roots hTc (P0 := fun _ ↦ False) (Px := fun _ ↦ False) (P1 := fun _ ↦ False)
      (fun v hv ↦ ⟨fun h ↦ by linarith [hphi_v v hv], False.elim⟩)
      (fun v hv ↦ ⟨fun h ↦ by linarith [hphi_v v hv], False.elim⟩)
      (fun v hv ↦ ⟨fun h ↦ by linarith [hphi_v v hv], False.elim⟩)
      (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)]
    tauto
  have hset : {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2} =
      {(0, 0), (0, steadyMitigatorEq Tc), (0, 1)} := by
    ext ⟨v, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, hiff]
    tauto
  exact ⟨hiff, by rw [hset]; exact set_three_ncard hTc.1 hTc.2⟩

/-- Non-strict upper bound `phiUncoupled Tv 0 ≤ c` below the lower threshold
`23 - √(100 (1 - c))`. -/
theorem phiUncoupled_le_zero_thresh {Tv c : ℝ} (hc : c < 1)
    (hTv : Tv ≤ 23 - Real.sqrt (100 * (1 - c))) : phiUncoupled Tv 0 ≤ c := by
  by_contra hlt; have := (phiUncoupled_gt_iff hc).mp (not_le.mp hlt); linarith

/-- Strict upper bound `phiUncoupled Tv 0 < c` strictly below the lower threshold
`23 - √(100 (1 - c))`. -/
theorem phiUncoupled_lt_zero_thresh {Tv c : ℝ} (hc : c < 1)
    (hTv : Tv < 23 - Real.sqrt (100 * (1 - c))) : phiUncoupled Tv 0 < c := by
  rcases (phiUncoupled_le_zero_thresh hc hTv.le).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso; rw [phiUncoupled_at_zero] at heq
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 100 * (1 - c) by linarith)
    nlinarith [Real.sqrt_nonneg (100 * (1 - c))]

/-- Five-equilibrium classification when the `x = 0` branch has no interior roots while the
`x = steadyMitigatorEq Tc` and `x = 1` branches each have a unique interior root. -/
theorem equilibria_five_upper {Tv Tc : ℝ} (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1)
    (hphi0_le : phiUncoupled Tv 0 ≤ 1 / 2)
    (hno0 : ∀ v ∈ Ioo (0 : ℝ) 1, phiUncoupled Tv v < 1 / 2)
    (hphix_lt : mitigationThreshold (steadyMitigatorEq Tc) < phiUncoupled Tv 0) :
    ∃ vx v1 : ℝ, 0 < vx ∧ vx < v1 ∧ v1 < 1 ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2} =
        {(0, 0), (0, steadyMitigatorEq Tc), (0, 1), (vx, steadyMitigatorEq Tc), (v1, 1)} ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 5 ∧
      (vegEig Tv 0 0 ≤ 0 ∧ mitEig Tc 0 < 0) ∧
      (∀ v x : ℝ, IsLinearlyStableCoupledEq Tv Tc v x ↔
        (phiUncoupled Tv 0 < 1 / 2 ∧ v = 0 ∧ x = 0) ∨ (v = v1 ∧ x = 1)) ∧
      IsLinearlyUnstableCoupledEq Tv Tc 0 (steadyMitigatorEq Tc) ∧
      IsLinearlyUnstableCoupledEq Tv Tc 0 1 ∧
      IsLinearlyUnstableCoupledEq Tv Tc vx (steadyMitigatorEq Tc) := by
  have hmtx_lo : (1 / 6 : ℝ) < mitigationThreshold (steadyMitigatorEq Tc) := by
    rw [mitigationThreshold_apply, lt_div_iff₀ (by linarith [hTc.1])]; linarith [hTc.2]
  have hphi0_gt : (1 / 6 : ℝ) < phiUncoupled Tv 0 := hmtx_lo.trans hphix_lt
  obtain ⟨vx, hvx_Ioo, hphix, huniqx, _, _, _⟩ :=
    phiUncoupled_sign_uniq_of_gt (Tv := Tv) (c := mitigationThreshold (steadyMitigatorEq Tc))
      (by linarith) hphix_lt
  obtain ⟨v1, hv1_Ioo, hphi1, huniq1, _, hright1, hder1⟩ :=
    phiUncoupled_sign_uniq_of_gt (Tv := Tv) (c := 1 / 6) (by norm_num) hphi0_gt
  have hlt_x1 : vx < v1 := not_le.mp fun hle ↦ by
    rcases hle.lt_or_eq with hgt | rfl <;> [linarith [hright1 vx ⟨hgt, hvx_Ioo.2.le⟩]; linarith]
  have hset : {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2} =
      {(0, 0), (0, steadyMitigatorEq Tc), (0, 1), (vx, steadyMitigatorEq Tc), (v1, 1)} := by
    ext ⟨v, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      eq_set_eq_of_roots hTc (P0 := fun _ ↦ False) (Px := (· = vx)) (P1 := (· = v1))
        (fun v hv ↦ ⟨fun h ↦ by linarith [hno0 v hv], False.elim⟩) huniqx huniq1
        (fun _ h ↦ h.elim) (fun _ h ↦ h ▸ hvx_Ioo) (fun _ h ↦ h ▸ hv1_Ioo)]
    tauto
  have hnc : {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 5 := by
    rw [hset]; exact set_five_ncard hTc.1 hTc.2 hvx_Ioo.1 hlt_x1
  have h00_le : vegEig Tv 0 0 ≤ 0 ∧ mitEig Tc 0 < 0 := by
    rw [vegEig_zero, coupledForestFactor_eq (by norm_num), mitigationThreshold_apply, mitEig_zero]
    exact ⟨by nlinarith, by linarith [hTc.1]⟩
  have hu0x := unstable_zero_steady (Tv := Tv) hTc
  have hu01 := unstable_zero_one hphi0_gt hTc
  have huxx := unstable_pos_steady hvx_Ioo hphix hTc
  have hsv1 := stable_pos_one hv1_Ioo hphi1 hder1 hTc
  refine ⟨vx, v1, hvx_Ioo.1, hlt_x1, hv1_Ioo.2, hset, hnc, h00_le, fun v x ↦ ?_, hu0x, hu01, huxx⟩
  refine ⟨fun hst ↦ ?_, by rintro (⟨hlt, rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    [exact stable_zero_zero hlt hTc; exact hsv1]⟩
  have hmem := (Set.ext_iff.mp hset (v, x)).mp hst.1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; refine ⟨?_, rfl, rfl⟩
    have hv := hst.2.1
    rw [vegEig_zero, coupledForestFactor_eq (by norm_num), mitigationThreshold_apply] at hv
    linarith
  · exact False.elim (not_stable_of_unstable hu0x hst)
  · exact False.elim (not_stable_of_unstable hu01 hst)
  · exact False.elim (not_stable_of_unstable huxx hst)
  · exact Or.inr ⟨rfl, rfl⟩

end Papers.arxiv_2309_08026

end
