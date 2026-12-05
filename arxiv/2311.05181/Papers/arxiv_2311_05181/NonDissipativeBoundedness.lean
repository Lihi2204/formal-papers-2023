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

public import Papers.arxiv_2311_05181.Model

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundedness of Solutions in Non-Dissipative Flocking Dynamics

Formalizes Section 5.1 of Dykhovychnyi and Panchenko
(`arXiv:2311.05181`), establishing global boundedness, absorbing balls, and approximate
flocking for multi-agent dynamics with bounded virtual-leader acceleration and approximately
linear navigational feedback forces, under standard Lean axioms.

## Main declarations

- **Weights and genuine `FlockingParams` constructors**: `hermiteBump`,
  `mkLinearFlockingParams`, `mkSmoothApproxLinearParams`.
- **Assumptions and reduced system**: `IsBoundedLeaderAcc`,
  `IsApproxLinear`, `posNonlinPart`, `velNonlinPart`,
  `HasApproxLinearForces`,
  `totalPerturbation`, `C1Const`, `sum_norm_sq_totalPerturbation_le`,
  `IsReducedMovingFrameSolution`, `reducedEnergy`.
- **Energy and modified-Lyapunov boundedness**: `reducedEnergy_le_and_integral_bound` (repaired
  `\label{non-diss:lemma:w-reduced-decay}` and `\label{non-diss:eq:energy-estimate-4}`),
  `modifiedEnergy`, `full_system_lyapunov_eventual_bounds`
  (repaired `\label{non-diss:lemma:w-full-bdd}`), `exhibitsApproxFlocking_of_approxLinear`
  (Corollary 1, first part), `IsMovingFrameSolutionWithRandomForce`,
  `exhibitsApproxFlocking_with_randomForce`, and
  `global_absorbing_ball`.

## Source correspondence

- `sections/05_non-dissipative.tex` (lines 1–414): `\label{non-diss:assmp:fl-is-bdd}`, Corollary
  1 (first claim), `\label{non-diss:rmrk:global}`.

## Formalization notes

Statement discrepancies in Section 5.1 (`\label{non-diss:lemma:w-reduced-decay}`, and the second
claim of
Corollary 1) are documented in `README.md` (`## Formalization Notes` and
`## Refuted Key Results`) with compiling counterexamples and sharp repaired theorems in
`NonDissipativeBounds.lean` and `NonDissipativeBoundsCounterexamples.lean`.
-/

namespace Papers.arxiv_2311_05181

open Filter Topology MeasureTheory intervalIntegral Set

public section

/-! ### 1. Hermite bump weights and genuine parameter constructors -/

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {d c : ℝ}
    (hle : HasDerivWithinAt f d (Iic c) c) (hge : HasDerivWithinAt f d (Ici c) c) :
    HasDerivAt f d c := by
  have hunion := hle.union hge
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

/-- Cubic Hermite `C^1` cut-off weight `w(s) = 1 - 3(s/r)^2 + 2(s/r)^3` on `(0, r)`, equal to `1`
on `(-∞, 0]` and `0` on `[r, ∞)`. -/
noncomputable def hermiteBump (r s : ℝ) : ℝ :=
  if s ≤ 0 then 1 else if r ≤ s then 0 else 1 - 3 * (s / r) ^ 2 + 2 * (s / r) ^ 3

lemma hermiteBump_def (r s : ℝ) :
    hermiteBump r s =
      if s ≤ 0 then 1 else if r ≤ s then 0 else 1 - 3 * (s / r) ^ 2 + 2 * (s / r) ^ 3 := by rfl

/-- Non-negativity of `hermiteBump r`. -/
theorem hermiteBump_nonneg (r s : ℝ) : 0 ≤ hermiteBump r s := by
  rw [hermiteBump]; split_ifs with hs hrs
  · exact zero_le_one
  · exact le_rfl
  · push Not at hs hrs
    have hu0 : 0 < s / r := div_pos hs (lt_trans hs hrs)
    rw [show 1 - 3 * (s / r) ^ 2 + 2 * (s / r) ^ 3 =
      (1 - s / r) ^ 2 * (1 + 2 * (s / r)) by ring]
    exact mul_nonneg (sq_nonneg _) (by linarith)

/-- Upper bound `hermiteBump r s ≤ 1`. -/
theorem hermiteBump_le_one (r s : ℝ) : hermiteBump r s ≤ 1 := by
  rw [hermiteBump]; split_ifs with hs hrs
  · exact le_rfl
  · exact zero_le_one
  · push Not at hs hrs
    have hu1 : s / r < 1 := (div_lt_one (lt_trans hs hrs)).mpr hrs
    have hdiff : 1 - (1 - 3 * (s / r) ^ 2 + 2 * (s / r) ^ 3) =
        (s / r) ^ 2 * (3 - 2 * (s / r)) := by ring
    linarith [mul_nonneg (sq_nonneg (s / r)) (show 0 ≤ 3 - 2 * (s / r) by linarith)]

/-- Support cut-off `hermiteBump r s = 0` for `s ≥ r > 0`. -/
theorem hermiteBump_eq_zero_of_ge {r s : ℝ} (hr : 0 < r) (hs : r ≤ s) :
    hermiteBump r s = 0 := by
  simp [hermiteBump, not_le.mpr (lt_of_lt_of_le hr hs), hs]

/-- Strict positivity `0 < hermiteBump r s` for `s < r` when `0 < r`. -/
theorem hermiteBump_pos_of_lt {r s : ℝ} (hr : 0 < r) (hs : s < r) :
    0 < hermiteBump r s := by
  rw [hermiteBump]; split_ifs with hs0 hrs
  · exact zero_lt_one
  · linarith
  · push Not at hs0
    have hu0 : 0 < s / r := div_pos hs0 hr
    have hu1 : s / r < 1 := (div_lt_one hr).mpr hs
    rw [show 1 - 3 * (s / r) ^ 2 + 2 * (s / r) ^ 3 =
      (1 - s / r) ^ 2 * (1 + 2 * (s / r)) by ring]
    exact mul_pos (pow_pos (by linarith) 2) (by linarith)

private noncomputable def hermiteBumpDeriv (r s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if r ≤ s then 0 else -6 * s * (r - s) / r ^ 3

private lemma hasDerivAt_hermiteBump_cubic (r s : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x ↦ 1 - 3 * (x / r) ^ 2 + 2 * (x / r) ^ 3)
      (-6 * s * (r - s) / r ^ 3) s := by
  have hrew : (fun x : ℝ ↦ 1 - 3 * (x / r) ^ 2 + 2 * (x / r) ^ 3) =
      fun x ↦ 1 - 3 * (x ^ 2 / r ^ 2) + 2 * (x ^ 3 / r ^ 3) := funext fun x ↦ by ring
  rw [hrew]
  refine (((hasDerivAt_const s (1 : ℝ)).sub
    (((hasDerivAt_pow 2 s).div_const (r ^ 2)).const_mul 3)).add
    (((hasDerivAt_pow 3 s).div_const (r ^ 3)).const_mul 2)).congr_deriv ?_
  field_simp [hr]; ring

private lemma hasDerivAt_hermiteBump {r : ℝ} (hr : 0 < r) (s : ℝ) :
    HasDerivAt (hermiteBump r) (hermiteBumpDeriv r s) s := by
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · rw [show hermiteBumpDeriv r s = 0 by simp [hermiteBumpDeriv, hs_neg.le]]
    refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hs_neg] with x hx; simp [hermiteBump, hx.le]
  · rw [show hermiteBumpDeriv r 0 = 0 by simp [hermiteBumpDeriv]]
    refine hasDerivAt_of_Iic_Ici
      ((hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (1 : ℝ)).congr
        (fun x hx ↦ by simp [hermiteBump, mem_Iic.mp hx]) (by simp [hermiteBump])) ?_
    have hcub := ((hasDerivAt_hermiteBump_cubic r 0 hr.ne').congr_deriv
      (by ring : -6 * (0 : ℝ) * (r - 0) / r ^ 3 = 0)).hasDerivWithinAt (s := Ici 0)
    refine hcub.congr_of_eventuallyEq ?_ (by simp [hermiteBump])
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hr), self_mem_nhdsWithin] with x hxr hx0
    rcases eq_or_lt_of_le (mem_Ici.mp hx0) with rfl | hx_pos
    · simp [hermiteBump]
    · simp [hermiteBump, not_le.mpr hx_pos, not_le.mpr hxr]
  · rcases lt_trichotomy s r with hsr | rfl | hrs
    · rw [show hermiteBumpDeriv r s = -6 * s * (r - s) / r ^ 3 by
        simp [hermiteBumpDeriv, not_le.mpr hs_pos, not_le.mpr hsr]]
      refine (hasDerivAt_hermiteBump_cubic r s hr.ne').congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hs_pos, gt_mem_nhds hsr] with x hx0 hxr
      simp [hermiteBump, not_le.mpr hx0, not_le.mpr hxr]
    · rw [show hermiteBumpDeriv s s = 0 by simp [hermiteBumpDeriv, not_le.mpr hs_pos]]
      have hself : hermiteBump s s = 1 - 3 * (s / s) ^ 2 + 2 * (s / s) ^ 3 := by
        rw [div_self hs_pos.ne', hermiteBump_eq_zero_of_ge hs_pos le_rfl]; ring
      refine hasDerivAt_of_Iic_Ici ?_
        ((hasDerivWithinAt_const s (Ici s) (0 : ℝ)).congr
          (fun x hx ↦ hermiteBump_eq_zero_of_ge hs_pos (mem_Ici.mp hx))
          (hermiteBump_eq_zero_of_ge hs_pos le_rfl))
      have hcub := ((hasDerivAt_hermiteBump_cubic s s hs_pos.ne').congr_deriv
        (by ring : -6 * s * (s - s) / s ^ 3 = 0)).hasDerivWithinAt (s := Iic s)
      refine hcub.congr_of_eventuallyEq ?_ hself
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hs_pos), self_mem_nhdsWithin] with x hx0 hxs
      rcases eq_or_lt_of_le (mem_Iic.mp hxs) with rfl | hx_lt
      · exact hself
      · simp [hermiteBump, not_le.mpr hx0, not_le.mpr hx_lt]
    · rw [show hermiteBumpDeriv r s = 0 by simp [hermiteBumpDeriv, not_le.mpr hs_pos, hrs.le]]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hrs] with x hrx; exact hermiteBump_eq_zero_of_ge hr hrx.le

/-- `C^1` smoothness of `hermiteBump r` on `ℝ` for `0 < r`. -/
theorem hermiteBump_contDiff {r : ℝ} (hr : 0 < r) : ContDiff ℝ 1 (hermiteBump r) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_hermiteBump hr s).differentiableAt, ?_⟩
  rw [show deriv (hermiteBump r) = hermiteBumpDeriv r from
    funext fun s ↦ (hasDerivAt_hermiteBump hr s).deriv]
  have hcont_inner : Continuous (fun s : ℝ ↦
      if r ≤ s then (0 : ℝ) else -6 * s * (r - s) / r ^ 3) :=
    continuous_if_le continuous_const continuous_id continuousOn_const
      ((((continuous_const.mul continuous_id).mul
        (continuous_const.sub continuous_id)).div_const (r ^ 3)).continuousOn)
      (fun x hx ↦ by subst hx; ring)
  exact continuous_if_le continuous_id continuous_const continuousOn_const
    hcont_inner.continuousOn (fun x hx ↦ by subst hx; simp [not_le.mpr hr])

/-- Monotone non-increasing property of `hermiteBump r` on `[0, ∞)` for `0 < r`. -/
theorem hermiteBump_antitoneOn {r : ℝ} (hr : 0 < r) : AntitoneOn (hermiteBump r) (Ici 0) := by
  refine (antitone_of_deriv_nonpos (fun s ↦ (hasDerivAt_hermiteBump hr s).differentiableAt)
    fun s ↦ ?_).antitoneOn _
  rw [(hasDerivAt_hermiteBump hr s).deriv]; simp only [hermiteBumpDeriv]
  split_ifs with hs0 hrs
  · exact le_rfl
  · exact le_rfl
  · push Not at hs0 hrs; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (pow_pos hr 3).le

/-- Canonical `FlockingParams` constructor with Hermite cut-off weights, `r_0 = 0`, linear
profiles `k(s) = s` and `p(s) = s`, and velocity threshold `v_0 ≥ 0`. -/
noncomputable def mkLinearFlockingParams (M A rC B rD α β v0 : ℝ)
    (hM : 0 < M) (hA : 0 < A) (hrC : 0 < rC) (hB : 0 < B) (hrD : 0 < rD)
    (hα : 0 < α) (hβ : 0 < β) (hv0 : 0 ≤ v0) : FlockingParams where
  M := M; hM := hM; A := A; hA := hA; rC := rC; hrC := hrC
  wC := hermiteBump rC; hwC_nonneg := fun s _ ↦ hermiteBump_nonneg rC s
  hwC_le_one := fun s _ ↦ hermiteBump_le_one rC s; hwC_anti := hermiteBump_antitoneOn hrC
  hwC_c1 := hermiteBump_contDiff hrC
  hwC_supp := fun _ hs ↦ hermiteBump_eq_zero_of_ge hrC hs
  B := B; hB := hB; rD := rD; hrD := hrD
  wD := hermiteBump rD; hwD_nonneg := fun s _ ↦ hermiteBump_nonneg rD s
  hwD_le_one := fun s _ ↦ hermiteBump_le_one rD s; hwD_anti := hermiteBump_antitoneOn hrD
  hwD_c1 := hermiteBump_contDiff hrD
  hwD_supp := fun _ hs ↦ hermiteBump_eq_zero_of_ge hrD hs
  α := α; hα := hα.le; r0 := 0; hr0 := le_rfl
  k := fun s ↦ s; hk_pos := fun _ hs ↦ hs; hk_mono := strictMono_id.strictMonoOn _
  β := β; hβ := hβ.le; v0 := v0; hv0 := hv0
  p := fun s ↦ s; hp_pos := fun _ hs ↦ lt_of_le_of_lt hv0 hs
  hp_mono := strictMono_id.strictMonoOn _

@[simp]
lemma posAlignmentForce_mkLinearFlockingParams {d : ℕ}
    (M A rC B rD α β v0 : ℝ) (hM : 0 < M) (hA : 0 < A) (hrC : 0 < rC)
    (hB : 0 < B) (hrD : 0 < rD) (hα : 0 < α) (hβ : 0 < β) (hv0 : 0 ≤ v0) (y : AgentVec d) :
    posAlignmentForce (mkLinearFlockingParams M A rC B rD α β v0 hM hA hrC hB hrD hα hβ hv0) y =
      -α • y := by
  by_cases hy : y = 0
  · subst hy; simp [posAlignmentForce_def]
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [posAlignmentForce_def, hGen_of_gt _ hpos]
    change -(α * (‖y‖ / ‖y‖)) • y = -α • y
    rw [div_self hpos.ne', mul_one, neg_smul]

@[simp]
lemma velAlignmentForce_mkLinearFlockingParams_zero {d : ℕ}
    (M A rC B rD α β : ℝ) (hM : 0 < M) (hA : 0 < A) (hrC : 0 < rC)
    (hB : 0 < B) (hrD : 0 < rD) (hα : 0 < α) (hβ : 0 < β) (y : AgentVec d) :
    velAlignmentForce
        (mkLinearFlockingParams M A rC B rD α β 0 hM hA hrC hB hrD hα hβ le_rfl) y =
      -β • y := by
  by_cases hy : y = 0
  · subst hy; simp [velAlignmentForce_def]
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [velAlignmentForce_def, gGen_of_gt _ hpos]
    change -(β * (‖y‖ / ‖y‖)) • y = -β • y
    rw [div_self hpos.ne', mul_one, neg_smul]

private lemma strictMonoOn_smoothRationalProfile {ε : ℝ} (hε : 0 < ε) :
    StrictMonoOn (fun s : ℝ ↦ s ^ 3 / (ε ^ 2 + s ^ 2)) (Ioi 0) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 3 / (ε ^ 2 + x ^ 2))
      (s ^ 2 * (3 * ε ^ 2 + s ^ 2) / (ε ^ 2 + s ^ 2) ^ 2) s := fun s ↦ by
    have hden_pos : 0 < ε ^ 2 + s ^ 2 := by positivity
    refine ((hasDerivAt_pow 3 s).div ((hasDerivAt_pow 2 s).const_add (ε ^ 2))
      hden_pos.ne').congr_deriv ?_
    field_simp [hden_pos.ne']; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x _ ↦ (hderiv x).differentiableAt.continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hx_pos : 0 < x := mem_Ioi.mp hx
  rw [(hderiv x).deriv]; positivity

private lemma contDiff_smoothRationalGen {γ ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (fun s : ℝ ↦ if s ≤ 0 then 0 else γ * (s ^ 3 / (ε ^ 2 + s ^ 2) / s)) := by
  let d : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else 2 * γ * ε ^ 2 * s / (ε ^ 2 + s ^ 2) ^ 2
  have hrat_deriv : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ γ * x ^ 2 / (ε ^ 2 + x ^ 2))
      (2 * γ * ε ^ 2 * s / (ε ^ 2 + s ^ 2) ^ 2) s := fun s ↦ by
    have hden_pos : 0 < ε ^ 2 + s ^ 2 := by positivity
    refine (((hasDerivAt_pow 2 s).const_mul γ).div
      ((hasDerivAt_pow 2 s).const_add (ε ^ 2)) hden_pos.ne').congr_deriv ?_
    field_simp [hden_pos.ne']; ring
  have hhas : ∀ s : ℝ, HasDerivAt
      (fun x : ℝ ↦ if x ≤ 0 then 0 else γ * (x ^ 3 / (ε ^ 2 + x ^ 2) / x)) (d s) s := fun s ↦ by
    rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · rw [show d s = 0 by simp [d, hs_neg.le]]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hs_neg] with x hx; simp [hx.le]
    · rw [show d 0 = 0 by simp [d]]
      refine hasDerivAt_of_Iic_Ici
        ((hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr
          (fun x hx ↦ by simp [mem_Iic.mp hx]) (by simp)) ?_
      have hr0 := ((hrat_deriv 0).congr_deriv
        (by ring : 2 * γ * ε ^ 2 * 0 / (ε ^ 2 + 0 ^ 2) ^ 2 = 0)).hasDerivWithinAt (s := Ici 0)
      refine hr0.congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [self_mem_nhdsWithin] with x hx
      rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
      · simp
      · simp only [not_le.mpr hx_pos, ↓reduceIte]; field_simp [hx_pos.ne']
    · rw [show d s = 2 * γ * ε ^ 2 * s / (ε ^ 2 + s ^ 2) ^ 2 by simp [d, not_le.mpr hs_pos]]
      refine (hrat_deriv s).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hs_pos] with x hx_pos
      simp only [not_le.mpr hx_pos, ↓reduceIte]; field_simp [hx_pos.ne']
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hhas s).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ ↦ if x ≤ 0 then 0 else γ * (x ^ 3 / (ε ^ 2 + x ^ 2) / x)) = d from
    funext fun s ↦ (hhas s).deriv]
  refine continuous_if_le continuous_id continuous_const continuousOn_const ?_
    (fun x hx ↦ by subst hx; simp)
  exact ((continuous_const.mul continuous_id).div
    ((continuous_const.add (continuous_id.pow 2)).pow 2)
    (fun x ↦ by dsimp; positivity)).continuousOn

/-- Smooth `C^1`-generating `FlockingParams` constructor with rational profiles
`k(s) = p(s) = s^3 / (ε^2 + s^2)` (`r_0 = v_0 = 0`, `ε > 0`), satisfying both
`HasSmoothGeneratingFuncs` and `HasApproxLinearForces`. -/
noncomputable def mkSmoothApproxLinearParams (M A rC B rD α β ε : ℝ)
    (hM : 0 < M) (hA : 0 < A) (hrC : 0 < rC) (hB : 0 < B) (hrD : 0 < rD)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) : FlockingParams where
  M := M; hM := hM; A := A; hA := hA; rC := rC; hrC := hrC
  wC := hermiteBump rC; hwC_nonneg := fun s _ ↦ hermiteBump_nonneg rC s
  hwC_le_one := fun s _ ↦ hermiteBump_le_one rC s; hwC_anti := hermiteBump_antitoneOn hrC
  hwC_c1 := hermiteBump_contDiff hrC
  hwC_supp := fun _ hs ↦ hermiteBump_eq_zero_of_ge hrC hs
  B := B; hB := hB; rD := rD; hrD := hrD
  wD := hermiteBump rD; hwD_nonneg := fun s _ ↦ hermiteBump_nonneg rD s
  hwD_le_one := fun s _ ↦ hermiteBump_le_one rD s; hwD_anti := hermiteBump_antitoneOn hrD
  hwD_c1 := hermiteBump_contDiff hrD
  hwD_supp := fun _ hs ↦ hermiteBump_eq_zero_of_ge hrD hs
  α := α; hα := hα.le; r0 := 0; hr0 := le_rfl
  k := fun s ↦ s ^ 3 / (ε ^ 2 + s ^ 2)
  hk_pos := fun _ hs ↦ by positivity
  hk_mono := strictMonoOn_smoothRationalProfile hε
  β := β; hβ := hβ.le; v0 := 0; hv0 := le_rfl
  p := fun s ↦ s ^ 3 / (ε ^ 2 + s ^ 2)
  hp_pos := fun _ hs ↦ by positivity
  hp_mono := strictMonoOn_smoothRationalProfile hε

/-- `C^1` regularity of `hGen` and `gGen` for `mkSmoothApproxLinearParams`. -/
theorem hasSmoothGeneratingFuncs_mkSmoothApproxLinearParams
    (M A rC B rD α β ε : ℝ) (hM : 0 < M) (hA : 0 < A) (hrC : 0 < rC)
    (hB : 0 < B) (hrD : 0 < rD) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    HasSmoothGeneratingFuncs
      (mkSmoothApproxLinearParams M A rC B rD α β ε hM hA hrC hB hrD hα hβ hε) := by
  rw [hasSmoothGeneratingFuncs_iff]
  have hh : hGen (mkSmoothApproxLinearParams M A rC B rD α β ε hM hA hrC hB hrD hα hβ hε) =
      fun s ↦ if s ≤ 0 then 0 else α * (s ^ 3 / (ε ^ 2 + s ^ 2) / s) := by
    ext s; rw [hGen_def]; rfl
  have hg : gGen (mkSmoothApproxLinearParams M A rC B rD α β ε hM hA hrC hB hrD hα hβ hε) =
      fun s ↦ if s ≤ 0 then 0 else β * (s ^ 3 / (ε ^ 2 + s ^ 2) / s) := by
    ext s; rw [gGen_def]; rfl
  rw [hh, hg]
  exact ⟨(contDiff_smoothRationalGen hε).contDiffOn, (contDiff_smoothRationalGen hε).contDiffOn⟩

lemma posAlignmentForce_mkSmoothApproxLinearParams {d : ℕ}
    (M A rC B rD α β ε : ℝ) (hM : 0 < M) (hA : 0 < A) (hrC : 0 < rC)
    (hB : 0 < B) (hrD : 0 < rD) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (y : AgentVec d) :
    posAlignmentForce
        (mkSmoothApproxLinearParams M A rC B rD α β ε hM hA hrC hB hrD hα hβ hε) y =
      -(α * ‖y‖ ^ 2 / (ε ^ 2 + ‖y‖ ^ 2)) • y := by
  by_cases hy : y = 0
  · subst hy; simp [posAlignmentForce_def]
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [posAlignmentForce_def, hGen_of_gt _ hpos]
    change -(α * (‖y‖ ^ 3 / (ε ^ 2 + ‖y‖ ^ 2) / ‖y‖)) • y = _
    congr 2; field_simp [hpos.ne']

lemma velAlignmentForce_mkSmoothApproxLinearParams {d : ℕ}
    (M A rC B rD α β ε : ℝ) (hM : 0 < M) (hA : 0 < A) (hrC : 0 < rC)
    (hB : 0 < B) (hrD : 0 < rD) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (y : AgentVec d) :
    velAlignmentForce
        (mkSmoothApproxLinearParams M A rC B rD α β ε hM hA hrC hB hrD hα hβ hε) y =
      -(β * ‖y‖ ^ 2 / (ε ^ 2 + ‖y‖ ^ 2)) • y := by
  by_cases hy : y = 0
  · subst hy; simp [velAlignmentForce_def]
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [velAlignmentForce_def, gGen_of_gt _ hpos]
    change -(β * (‖y‖ ^ 3 / (ε ^ 2 + ‖y‖ ^ 2) / ‖y‖)) • y = _
    congr 2; field_simp [hpos.ne']

/-! ### 2. Bounded acceleration, approximately linear forces, and reduced system -/

/-- Assumption 1: bounded virtual-leader acceleration
`‖f^L(t)‖ ≤ C_l` for all `t ≥ 0`. -/
def IsBoundedLeaderAcc {d : ℕ} (fL : ℝ → AgentVec d) (Cl : ℝ) : Prop :=
  0 ≤ Cl ∧ ∀ t ≥ 0, ‖fL t‖ ≤ Cl

@[simp]
lemma isBoundedLeaderAcc_iff {d : ℕ} (fL : ℝ → AgentVec d) (Cl : ℝ) :
    IsBoundedLeaderAcc fL Cl ↔ 0 ≤ Cl ∧ ∀ t ≥ 0, ‖fL t‖ ≤ Cl := by rfl

/-- Definition 3: a vector field `f : ℝ^d → ℝ^d` is
approximately linear with slope `K ≠ 0` and perturbation bound `C > 0` if `‖f(y) - K y‖ ≤ C`
everywhere. -/
def IsApproxLinear {d : ℕ} (f : AgentVec d → AgentVec d) (K C : ℝ) : Prop :=
  K ≠ 0 ∧ 0 < C ∧ ∀ y : AgentVec d, ‖f y - K • y‖ ≤ C

@[simp]
lemma isApproxLinear_iff {d : ℕ} (f : AgentVec d → AgentVec d) (K C : ℝ) :
    IsApproxLinear f K C ↔ K ≠ 0 ∧ 0 < C ∧ ∀ y : AgentVec d, ‖f y - K • y‖ ≤ C := by rfl

/-- Nonlinear residual `δu^P(y) = u^P(y) + K_p y` of the position alignment force. -/
noncomputable def posNonlinPart {d : ℕ} (P : FlockingParams) (Kp : ℝ)
    (y : AgentVec d) : AgentVec d :=
  posAlignmentForce P y + Kp • y

/-- Nonlinear residual `δu^V(y) = u^V(y) + K_v y` of the velocity alignment force. -/
noncomputable def velNonlinPart {d : ℕ} (P : FlockingParams) (Kv : ℝ)
    (y : AgentVec d) : AgentVec d :=
  velAlignmentForce P y + Kv • y

lemma posNonlinPart_def {d : ℕ} (P : FlockingParams) (Kp : ℝ) :
    posNonlinPart (d := d) P Kp = fun y ↦ posAlignmentForce P y + Kp • y := by rfl

lemma velNonlinPart_def {d : ℕ} (P : FlockingParams) (Kv : ℝ) :
    velNonlinPart (d := d) P Kv = fun y ↦ velAlignmentForce P y + Kv • y := by rfl

@[simp]
lemma posNonlinPart_apply {d : ℕ} (P : FlockingParams) (Kp : ℝ) (y : AgentVec d) :
    posNonlinPart P Kp y = posAlignmentForce P y + Kp • y := by rfl

@[simp]
lemma velNonlinPart_apply {d : ℕ} (P : FlockingParams) (Kv : ℝ) (y : AgentVec d) :
    velNonlinPart P Kv y = velAlignmentForce P y + Kv • y := by rfl

/-- Assumption 2: position and velocity
alignment forces are approximately linear with gains `-K_p, -K_v` (`K_p, K_v > 0`) and bounds
`C_p, C_v > 0`. -/
def HasApproxLinearForces (P : FlockingParams) (d : ℕ) (Kp Cp Kv Cv : ℝ) : Prop :=
  0 < Kp ∧ 0 < Kv ∧
    IsApproxLinear (posAlignmentForce (d := d) P) (-Kp) Cp ∧
    IsApproxLinear (velAlignmentForce (d := d) P) (-Kv) Cv

@[simp]
lemma hasApproxLinearForces_iff (P : FlockingParams) (d : ℕ) (Kp Cp Kv Cv : ℝ) :
    HasApproxLinearForces P d Kp Cp Kv Cv ↔
      0 < Kp ∧ 0 < Kv ∧
        IsApproxLinear (posAlignmentForce (d := d) P) (-Kp) Cp ∧
        IsApproxLinear (velAlignmentForce (d := d) P) (-Kv) Cv := by rfl

/-- Verification of Assumption 2 (`HasApproxLinearForces`) for `mkSmoothApproxLinearParams`. -/
theorem hasApproxLinearForces_mkSmoothApproxLinearParams {d : ℕ}
    (M A rC B rD Kp Kv ε Cp Cv : ℝ)
    (hM : 0 < M) (hA : 0 < A) (hrC : 0 < rC) (hB : 0 < B) (hrD : 0 < rD)
    (hKp : 0 < Kp) (hKv : 0 < Kv) (hε : 0 < ε) (hCp : 0 < Cp) (hCv : 0 < Cv)
    (hεp : Kp * ε / 2 ≤ Cp) (hεv : Kv * ε / 2 ≤ Cv) :
    HasApproxLinearForces
      (mkSmoothApproxLinearParams M A rC B rD Kp Kv ε hM hA hrC hB hrD hKp hKv hε)
      d Kp Cp Kv Cv := by
  have hrat_bound : ∀ {γ C : ℝ}, 0 < γ → γ * ε / 2 ≤ C → ∀ y : AgentVec d,
      ‖-(γ * ‖y‖ ^ 2 / (ε ^ 2 + ‖y‖ ^ 2)) • y - (-γ) • y‖ ≤ C := fun {γ C} hγ hγC y ↦ by
    have hden_pos : 0 < ε ^ 2 + ‖y‖ ^ 2 := by positivity
    have hsub : -(γ * ‖y‖ ^ 2 / (ε ^ 2 + ‖y‖ ^ 2)) • y - (-γ) • y =
        (γ * ε ^ 2 / (ε ^ 2 + ‖y‖ ^ 2)) • y := by
      have hsc : -(γ * ‖y‖ ^ 2 / (ε ^ 2 + ‖y‖ ^ 2)) - (-γ) = γ * ε ^ 2 / (ε ^ 2 + ‖y‖ ^ 2) := by
        field_simp [hden_pos.ne']; ring
      rw [← hsc]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : 2 * ε * ‖y‖ ≤ ε ^ 2 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (ε - ‖y‖)]
    have hγε : 0 < γ * ε := mul_pos hγ hε
    exact ((div_mul_eq_mul_div _ _ _).trans_le
      ((div_le_div_iff₀ hden_pos two_pos).mpr (by nlinarith))).trans hγC
  refine ⟨hKp, hKv, ⟨neg_ne_zero.mpr hKp.ne', hCp, fun y ↦ ?_⟩,
    ⟨neg_ne_zero.mpr hKv.ne', hCv, fun y ↦ ?_⟩⟩
  · rw [posAlignmentForce_mkSmoothApproxLinearParams]; exact hrat_bound hKp hεp y
  · rw [velAlignmentForce_mkSmoothApproxLinearParams]; exact hrat_bound hKv hεv y

/-- Total non-homogeneous perturbation force `F_i(t) = δu^P(x_i(t)) + δu^V(w_i(t)) - M f^L(t)`
in `\label{non-diss:eq:dynamics-full}`. -/
noncomputable def totalPerturbation {N d : ℕ} (P : FlockingParams) (Kp Kv : ℝ)
    (fL : ℝ → AgentVec d) (X W : ℝ → AgentConfig N d) (t : ℝ) (i : Fin N) : AgentVec d :=
  posNonlinPart P Kp (X t i) + velNonlinPart P Kv (W t i) - P.M • fL t

lemma totalPerturbation_def {N d : ℕ} (P : FlockingParams) (Kp Kv : ℝ)
    (fL : ℝ → AgentVec d) (X W : ℝ → AgentConfig N d) :
    totalPerturbation P Kp Kv fL X W =
      fun t i ↦ posNonlinPart P Kp (X t i) + velNonlinPart P Kv (W t i) - P.M • fL t := by rfl

@[simp]
lemma totalPerturbation_apply {N d : ℕ} (P : FlockingParams) (Kp Kv : ℝ)
    (fL : ℝ → AgentVec d) (X W : ℝ → AgentConfig N d) (t : ℝ) (i : Fin N) :
    totalPerturbation P Kp Kv fL X W t i =
      posNonlinPart P Kp (X t i) + velNonlinPart P Kv (W t i) - P.M • fL t := by rfl

/-- Collective perturbation bound `C_1 = N^{1/2} (C_p + C_v + M C_l)` in
`\label{non-diss:eq:f-bound}`. -/
noncomputable def C1Const (N : ℕ) (M Cp Cv Cl : ℝ) : ℝ :=
  Real.sqrt (N : ℝ) * (Cp + Cv + M * Cl)

lemma C1Const_def (N : ℕ) (M Cp Cv Cl : ℝ) :
    C1Const N M Cp Cv Cl = Real.sqrt (N : ℝ) * (Cp + Cv + M * Cl) := by rfl

/-- Componentwise perturbation bound `‖F_i(t)‖ ≤ C_p + C_v + M C_l`. -/
theorem norm_totalPerturbation_le {N d : ℕ} {P : FlockingParams} {Kp Cp Kv Cv Cl : ℝ}
    {fL : ℝ → AgentVec d} (hfL : IsBoundedLeaderAcc fL Cl)
    (hal : HasApproxLinearForces P d Kp Cp Kv Cv)
    (X W : ℝ → AgentConfig N d) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    ‖totalPerturbation P Kp Kv fL X W t i‖ ≤ Cp + Cv + P.M * Cl := by
  have hp : ‖posNonlinPart P Kp (X t i)‖ ≤ Cp := by
    simpa [posNonlinPart, sub_neg_eq_add, neg_smul] using hal.2.2.1.2.2 (X t i)
  have hv : ‖velNonlinPart P Kv (W t i)‖ ≤ Cv := by
    simpa [velNonlinPart, sub_neg_eq_add, neg_smul] using hal.2.2.2.2.2 (W t i)
  have hl : ‖P.M • fL t‖ ≤ P.M * Cl := by
    rw [norm_smul, Real.norm_of_nonneg P.hM.le]
    exact mul_le_mul_of_nonneg_left (hfL.2 t ht) P.hM.le
  exact ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans (by linarith)

/-- Collective perturbation norm-square bound `∑_i ‖F_i(t)‖^2 ≤ C_1^2`. -/
theorem sum_norm_sq_totalPerturbation_le {N d : ℕ} {P : FlockingParams} {Kp Cp Kv Cv Cl : ℝ}
    {fL : ℝ → AgentVec d} (hfL : IsBoundedLeaderAcc fL Cl)
    (hal : HasApproxLinearForces P d Kp Cp Kv Cv)
    (X W : ℝ → AgentConfig N d) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i : Fin N, ‖totalPerturbation P Kp Kv fL X W t i‖ ^ 2 ≤
      (C1Const N P.M Cp Cv Cl) ^ 2 := by
  calc ∑ i : Fin N, ‖totalPerturbation P Kp Kv fL X W t i‖ ^ 2
      ≤ ∑ _i : Fin N, (Cp + Cv + P.M * Cl) ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_totalPerturbation_le hfL hal X W ht i) 2
    _ = (C1Const N P.M Cp Cv Cl) ^ 2 := by simp [C1Const, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Equivalent decomposed form `\label{non-diss:eq:dynamics-full}` of `IsMovingFrameSolution`. -/
theorem isMovingFrameSolution_iff_perturbed {N d : ℕ} (P : FlockingParams) (Kp Kv : ℝ)
    (fL : ℝ → AgentVec d) (X W : ℝ → AgentConfig N d) :
    IsMovingFrameSolution P fL X W ↔
      ∀ t ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun τ ↦ X τ i) (W t i) t ∧
        HasDerivAt (fun τ ↦ W τ i)
          (P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i -
            Kp • X t i - Kv • W t i + totalPerturbation P Kp Kv fL X W t i)) t := by
  rw [isMovingFrameSolution_iff]
  refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ forall_congr' fun i ↦ and_congr_right' ?_
  have hM_inv : P.M⁻¹ • (P.M • fL t) = fL t := inv_smul_smul₀ P.hM.ne' (fL t)
  have hforce : P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
      posAlignmentForce P (X t i) + velAlignmentForce P (W t i)) - fL t =
      P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i -
        Kp • X t i - Kv • W t i + totalPerturbation P Kp Kv fL X W t i) := by
    simp only [totalPerturbation_apply, posNonlinPart_apply, velNonlinPart_apply]
    conv_lhs => rw [← hM_inv]
    rw [← smul_sub]; congr 1; abel
  rw [hforce]

/-- Homogeneous reduced moving-frame system. -/
def IsReducedMovingFrameSolution {N d : ℕ} (P : FlockingParams) (Kp Kv : ℝ)
    (X W : ℝ → AgentConfig N d) : Prop :=
  ∀ t ≥ 0, ∀ i : Fin N,
    HasDerivAt (fun τ ↦ X τ i) (W t i) t ∧
    HasDerivAt (fun τ ↦ W τ i)
      (P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i -
        Kp • X t i - Kv • W t i)) t

lemma isReducedMovingFrameSolution_iff {N d : ℕ} (P : FlockingParams) (Kp Kv : ℝ)
    (X W : ℝ → AgentConfig N d) :
    IsReducedMovingFrameSolution P Kp Kv X W ↔
      ∀ t ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun τ ↦ X τ i) (W t i) t ∧
        HasDerivAt (fun τ ↦ W τ i)
          (P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i -
            Kp • X t i - Kv • W t i)) t := by rfl

/-- Mechanical energy `E_r(X, W) = (1/2) M ∑ ‖W_i‖^2 + U(X) + (1/2) K_p ∑ ‖X_i‖^2` of the
reduced system. -/
noncomputable def reducedEnergy {N d : ℕ} (P : FlockingParams) (Kp : ℝ)
    (X W : AgentConfig N d) : ℝ :=
  (1 / 2 : ℝ) * P.M * ∑ i : Fin N, ‖W i‖ ^ 2 +
    repulsivePotential P X +
    (1 / 2 : ℝ) * Kp * ∑ i : Fin N, ‖X i‖ ^ 2

lemma reducedEnergy_def {N d : ℕ} (P : FlockingParams) (Kp : ℝ) (X W : AgentConfig N d) :
    reducedEnergy P Kp X W =
      (1 / 2 : ℝ) * P.M * ∑ i : Fin N, ‖W i‖ ^ 2 +
        repulsivePotential P X +
        (1 / 2 : ℝ) * Kp * ∑ i : Fin N, ‖X i‖ ^ 2 := by rfl

lemma reducedEnergy_nonneg {N d : ℕ} (P : FlockingParams) {Kp : ℝ} (hKp : 0 ≤ Kp)
    (X W : AgentConfig N d) :
    0 ≤ reducedEnergy P Kp X W := by
  rw [reducedEnergy]
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) P.hM.le)
      (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖W i‖),
    repulsivePotential_nonneg P X,
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hKp)
      (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖X i‖)]

/-- Modified Lyapunov functional `V(X, W) = E_r(X, W) + ε M ∑_i ⟨X_i, W_i⟩`. -/
noncomputable def modifiedEnergy {N d : ℕ} (P : FlockingParams) (Kp ε : ℝ)
    (X W : AgentConfig N d) : ℝ :=
  reducedEnergy P Kp X W + ε * P.M * ∑ i : Fin N, inner ℝ (X i) (W i)

lemma modifiedEnergy_def {N d : ℕ} (P : FlockingParams) (Kp ε : ℝ)
    (X W : AgentConfig N d) :
    modifiedEnergy P Kp ε X W =
      reducedEnergy P Kp X W + ε * P.M * ∑ i : Fin N, inner ℝ (X i) (W i) := by rfl

/-! ### 3. Repulsive potential differentiation and repaired Lemma 3 -/

private lemma sum_inner_skew_eq {N d : ℕ} (Y : AgentConfig N d)
    (F : Fin N → Fin N → AgentVec d) (hskew : ∀ i j, F j i = -F i j) :
    2 * ∑ i : Fin N, ∑ j : Fin N, inner ℝ (Y i) (F i j) =
      ∑ i : Fin N, ∑ j : Fin N, inner ℝ (Y i - Y j) (F i j) := by
  have hswap : ∑ i : Fin N, ∑ j : Fin N, inner ℝ (Y j) (F i j) =
      - ∑ i : Fin N, ∑ j : Fin N, inner ℝ (Y i) (F i j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hskew i j, inner_neg_right]
  simp_rw [inner_sub_left, Finset.sum_sub_distrib]; linarith

private lemma pairRepulsivePotential_eq_sq_integral (P : FlockingParams) {s : ℝ} (hs : 0 ≤ s) :
    pairRepulsivePotential P s =
      (1 / 2 : ℝ) * P.A * ∫ ξ in (s ^ 2)..(P.rC ^ 2), P.wC (Real.sqrt ξ) := by
  have hw_cont : Continuous (fun ξ : ℝ ↦ P.wC (Real.sqrt ξ)) :=
    P.hwC_c1.continuous.comp Real.continuous_sqrt
  have htrunc : pairRepulsivePotential P s = P.A * ∫ r in s..P.rC, P.wC r * r := by
    rw [pairRepulsivePotential_def]
    rcases le_or_gt s P.rC with hle | hgt
    · rw [max_eq_right hle]
    · rw [max_eq_left hgt.le, integral_same, mul_zero, eq_comm, mul_eq_zero]; right
      rw [integral_symm, neg_eq_zero, integral_of_le hgt.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by rw [P.hwC_supp r hr.1.le, zero_mul]
  rw [htrunc]
  let g : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * P.A * ∫ ξ in (r ^ 2)..(P.rC ^ 2), P.wC (Real.sqrt ξ)
  have hg_deriv : ∀ r ∈ uIcc s P.rC, HasDerivAt g (-(P.A * (P.wC r * r))) r := fun r hr ↦ by
    have hr_nonneg : 0 ≤ r := le_trans (le_min hs P.hrC.le) hr.1
    have hint : HasDerivAt (fun u ↦ ∫ ξ in u..(P.rC ^ 2), P.wC (Real.sqrt ξ))
        (-P.wC (Real.sqrt (r ^ 2))) (r ^ 2) :=
      integral_hasDerivAt_left (hw_cont.intervalIntegrable (r ^ 2) (P.rC ^ 2))
        (hw_cont.stronglyMeasurableAtFilter volume (𝓝 (r ^ 2))) hw_cont.continuousAt
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).congr_deriv (by ring)
    exact ((HasDerivAt.comp (h := fun x : ℝ ↦ x ^ 2) r hint hpow).const_mul
      ((1 / 2 : ℝ) * P.A)).congr_deriv (by rw [Real.sqrt_sq hr_nonneg]; ring)
  have hcont_f : Continuous (fun r : ℝ ↦ -(P.A * (P.wC r * r))) :=
    ((P.hwC_c1.continuous.mul continuous_id).const_mul P.A).neg
  have hftc := integral_eq_sub_of_hasDerivAt hg_deriv (hcont_f.intervalIntegrable s P.rC)
  have hg_rC : g P.rC = 0 := by simp [g]
  rw [hg_rC, zero_sub, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, neg_inj] at hftc
  exact hftc

private lemma hasDerivAt_repulsivePotential {N d : ℕ} (P : FlockingParams)
    {Q W : ℝ → AgentConfig N d} {t : ℝ}
    (hQ : ∀ i : Fin N, HasDerivAt (fun τ ↦ Q τ i) (W t i) t) :
    HasDerivAt (fun τ ↦ repulsivePotential P (Q τ))
      (- ∑ i : Fin N, inner ℝ (W t i) (conservativeForce P (Q t) i)) t := by
  have hw_cont : Continuous (fun ξ : ℝ ↦ P.wC (Real.sqrt ξ)) :=
    P.hwC_c1.continuous.comp Real.continuous_sqrt
  have hpair : ∀ i j : Fin N,
      HasDerivAt (fun τ ↦ pairRepulsivePotential P ‖Q τ i - Q τ j‖)
        (- inner ℝ (W t i - W t j) (pairConservativeForce P (Q t i) (Q t j))) t := fun i j ↦ by
    rw [show (fun τ ↦ pairRepulsivePotential P ‖Q τ i - Q τ j‖) = fun τ ↦ (1 / 2 : ℝ) * P.A *
        ∫ ξ in (‖Q τ i - Q τ j‖ ^ 2)..(P.rC ^ 2), P.wC (Real.sqrt ξ) from
      funext fun τ ↦ pairRepulsivePotential_eq_sq_integral P (norm_nonneg _)]
    have hnsq : HasDerivAt (fun τ ↦ ‖Q τ i - Q τ j‖ ^ 2)
        (2 * inner ℝ (Q t i - Q t j) (W t i - W t j)) t := ((hQ i).sub (hQ j)).norm_sq
    have hint : HasDerivAt (fun u ↦ ∫ ξ in u..(P.rC ^ 2), P.wC (Real.sqrt ξ))
        (-P.wC (Real.sqrt (‖Q t i - Q t j‖ ^ 2))) (‖Q t i - Q t j‖ ^ 2) :=
      integral_hasDerivAt_left
        (hw_cont.intervalIntegrable (‖Q t i - Q t j‖ ^ 2) (P.rC ^ 2))
        (hw_cont.stronglyMeasurableAtFilter volume (𝓝 (‖Q t i - Q t j‖ ^ 2))) hw_cont.continuousAt
    exact ((hint.comp t hnsq).const_mul ((1 / 2 : ℝ) * P.A)).congr_deriv (by
      rw [Real.sqrt_sq (norm_nonneg _), pairConservativeForce_def, inner_smul_right,
        real_inner_comm (W t i - W t j)]; ring)
  rw [show (fun τ ↦ repulsivePotential P (Q τ)) = fun τ ↦ (1 / 2 : ℝ) * ∑ i : Fin N,
      ∑ j ∈ Finset.univ.erase i, pairRepulsivePotential P ‖Q τ i - Q τ j‖ from
    funext fun τ ↦ repulsivePotential_def P (Q τ)]
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ.erase i) fun j _ ↦ hpair i j).const_mul
    (1 / 2 : ℝ)).congr_deriv ?_
  have huniv : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (- inner ℝ (W t i - W t j) (pairConservativeForce P (Q t i) (Q t j))) =
      - ∑ j : Fin N, inner ℝ (W t i - W t j) (pairConservativeForce P (Q t i) (Q t j)) := fun i ↦ by
    rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp [pairConservativeForce_self]
  simp_rw [huniv, Finset.sum_neg_distrib, conservativeForce_eq_sum_univ, inner_sum]
  linarith [sum_inner_skew_eq (W t) (fun i j ↦ pairConservativeForce P (Q t i) (Q t j))
    (fun i j ↦ pairConservativeForce_skew P (Q t i) (Q t j))]

private lemma hasDerivAt_modifiedEnergy {N d : ℕ} {P : FlockingParams} {Kp Kv ε : ℝ}
    {F X W : ℝ → AgentConfig N d} {s : ℝ}
    (hXs : ∀ i : Fin N, HasDerivAt (fun τ ↦ X τ i) (W s i) s)
    (hWs : ∀ i : Fin N, HasDerivAt (fun τ ↦ W τ i)
      (P.M⁻¹ • (conservativeForce P (X s) i + dissipativeForce P (X s) (W s) i -
        Kp • X s i - Kv • W s i + F s i)) s) :
    HasDerivAt (fun τ ↦ modifiedEnergy P Kp ε (X τ) (W τ))
      ((∑ i : Fin N, inner ℝ (W s i) (dissipativeForce P (X s) (W s) i)) -
        Kv * (∑ i : Fin N, ‖W s i‖ ^ 2) + (∑ i : Fin N, inner ℝ (W s i) (F s i)) +
        ε * P.M * (∑ i : Fin N, ‖W s i‖ ^ 2) +
        ε * (∑ i : Fin N, inner ℝ (X s i) (conservativeForce P (X s) i)) +
        ε * (∑ i : Fin N, inner ℝ (X s i) (dissipativeForce P (X s) (W s) i)) -
        ε * Kp * (∑ i : Fin N, ‖X s i‖ ^ 2) -
        ε * Kv * (∑ i : Fin N, inner ℝ (X s i) (W s i)) +
        ε * (∑ i : Fin N, inner ℝ (X s i) (F s i))) s := by
  have hkin := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hWs i).norm_sq).const_mul
    ((1 / 2 : ℝ) * P.M)
  have hpot := hasDerivAt_repulsivePotential P hXs
  have hpos := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hXs i).norm_sq).const_mul
    ((1 / 2 : ℝ) * Kp)
  have hcross := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hXs i).inner ℝ (hWs i)).const_mul (ε * P.M)
  rw [show (fun τ ↦ modifiedEnergy P Kp ε (X τ) (W τ)) = fun τ ↦
      ((1 / 2 : ℝ) * P.M * (∑ i : Fin N, ‖W τ i‖ ^ 2) + repulsivePotential P (X τ) +
        (1 / 2 : ℝ) * Kp * (∑ i : Fin N, ‖X τ i‖ ^ 2)) +
      ε * P.M * (∑ i : Fin N, inner ℝ (X τ i) (W τ i)) from
    funext fun τ ↦ by rw [modifiedEnergy_def, reducedEnergy_def]]
  refine (((hkin.add hpot).add hpos).add hcross).congr_deriv ?_
  have hM_ne : P.M ≠ 0 := P.hM.ne'
  have hk_eq : (1 / 2 : ℝ) * P.M * ∑ i : Fin N,
      2 * inner ℝ (W s i) (P.M⁻¹ • (conservativeForce P (X s) i +
        dissipativeForce P (X s) (W s) i - Kp • X s i - Kv • W s i + F s i)) =
      ∑ i : Fin N, (inner ℝ (W s i) (conservativeForce P (X s) i) +
        inner ℝ (W s i) (dissipativeForce P (X s) (W s) i) -
        Kp * inner ℝ (X s i) (W s i) - Kv * ‖W s i‖ ^ 2 + inner ℝ (W s i) (F s i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, inner_add_right, inner_sub_right, inner_sub_right, inner_add_right,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (W s i) (X s i)]
    field_simp [hM_ne]
  have hc_eq : ε * P.M * ∑ i : Fin N,
      (inner ℝ (X s i) (P.M⁻¹ • (conservativeForce P (X s) i +
        dissipativeForce P (X s) (W s) i - Kp • X s i - Kv • W s i + F s i)) +
      inner ℝ (W s i) (W s i)) =
      ∑ i : Fin N, (ε * P.M * ‖W s i‖ ^ 2 +
        ε * inner ℝ (X s i) (conservativeForce P (X s) i) +
        ε * inner ℝ (X s i) (dissipativeForce P (X s) (W s) i) -
        ε * Kp * ‖X s i‖ ^ 2 - ε * Kv * inner ℝ (X s i) (W s i) +
        ε * inner ℝ (X s i) (F s i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_self_eq_norm_sq, inner_smul_right, inner_add_right, inner_sub_right,
      inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [hM_ne]; ring
  rw [hk_eq, hc_eq, Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- Exact energy dissipation identity `\label{non-diss:eq:energy-estimate}` for solutions of the
reduced system `\label{non-diss:eq:dynamics-reduced}`. -/
theorem hasDerivAt_reducedEnergy {N d : ℕ} {P : FlockingParams} {Kp Kv : ℝ}
    {X W : ℝ → AgentConfig N d} (hsol : IsReducedMovingFrameSolution P Kp Kv X W)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun τ ↦ reducedEnergy P Kp (X τ) (W τ))
      ((∑ i : Fin N, inner ℝ (W t i) (dissipativeForce P (X t) (W t) i)) -
        Kv * ∑ i : Fin N, ‖W t i‖ ^ 2) t := by
  have hd := hasDerivAt_modifiedEnergy (ε := 0) (F := fun _ _ ↦ 0)
    (fun i ↦ (hsol t ht i).1) (fun i ↦ by simpa using (hsol t ht i).2)
  rw [show (fun τ ↦ modifiedEnergy P Kp 0 (X τ) (W τ)) = fun τ ↦ reducedEnergy P Kp (X τ) (W τ)
    from funext fun τ ↦ by simp [modifiedEnergy_def]] at hd
  exact hd.congr_deriv (by simp)

/-- Repaired Lemma 3 (`\label{non-diss:lemma:w-reduced-decay}` and
`\label{non-diss:eq:energy-estimate-4}`): for any solution of the reduced system with
`K_p, K_v > 0` and `0 ≤ t_0 ≤ t`, `E_r(t) ≤ E_r(t_0)` and the velocity `L^2` integral obeys the
exact exponential bound `(E_r(t_0) / K_v) (1 - exp(-(2 K_v / M)(t - t_0)))`. -/
theorem reducedEnergy_le_and_integral_bound {N d : ℕ} {P : FlockingParams} {Kp Kv : ℝ}
    (hKp : 0 < Kp) (hKv : 0 < Kv) {X W : ℝ → AgentConfig N d}
    (hsol : IsReducedMovingFrameSolution P Kp Kv X W) {t₀ t : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) :
    reducedEnergy P Kp (X t) (W t) ≤ reducedEnergy P Kp (X t₀) (W t₀) ∧
      ∫ τ in t₀..t, (∑ i : Fin N, ‖W τ i‖ ^ 2) ≤
        (reducedEnergy P Kp (X t₀) (W t₀) / Kv) *
          (1 - Real.exp (-(2 * Kv / P.M) * (t - t₀))) := by
  let E : ℝ → ℝ := fun τ ↦ reducedEnergy P Kp (X τ) (W τ)
  let S : ℝ → ℝ := fun τ ↦ ∑ i : Fin N, ‖W τ i‖ ^ 2
  let Sext : ℝ → ℝ := fun τ ↦ S (max τ t₀)
  have hS_cont : ContinuousOn S (Ici t₀) := fun τ hτ ↦
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((hsol τ (le_trans ht₀ hτ) i).2).norm_sq).continuousAt.continuousWithinAt
  have hSext_cont : Continuous Sext :=
    continuousOn_univ.mp (hS_cont.comp (continuous_id.max continuous_const).continuousOn
      fun x _ ↦ le_max_right x t₀)
  let Λ : ℝ → ℝ := fun u ↦ ∫ τ in t₀..u, Sext τ
  have hΛ_deriv : ∀ u, HasDerivAt Λ (Sext u) u := fun u ↦
    integral_hasDerivAt_right (hSext_cont.intervalIntegrable t₀ u)
      (hSext_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hSext_cont.continuousAt
  have hΛ_eq : ∀ u ≥ t₀, Λ u = ∫ τ in t₀..u, S τ := fun u hu ↦
    integral_congr fun τ hτ ↦ by rw [uIcc_of_le hu] at hτ; simp [Sext, max_eq_left hτ.1]
  let Φ : ℝ → ℝ := fun u ↦ E u + Kv * Λ u
  have hΦ_deriv : ∀ u ∈ Ici t₀, HasDerivAt Φ
      (∑ i : Fin N, inner ℝ (W u i) (dissipativeForce P (X u) (W u) i)) u := fun u hu ↦ by
    have hSe : Sext u = S u := by simp [Sext, max_eq_left (mem_Ici.mp hu)]
    exact ((hasDerivAt_reducedEnergy hsol (le_trans ht₀ hu)).add
      ((hΛ_deriv u).const_mul Kv)).congr_deriv (by rw [hSe]; simp [S])
  have hΦ_le : ∀ s ≥ t₀, Φ s ≤ Φ t₀ := fun s hs ↦ by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (fun u hu ↦ (hΦ_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hΦ_deriv u hu).hasDerivWithinAt)
      (fun u _ ↦ by linarith [inner_dissipativeForce_nonpos P (X u) (W u)]) hs
  have hΛ_t₀ : Λ t₀ = 0 := by simp [Λ]
  have hΛ_nonneg : 0 ≤ Λ t := integral_nonneg ht fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨by have h := hΦ_le t ht; simp only [Φ, hΛ_t₀, mul_zero, add_zero] at h
             linarith [mul_nonneg hKv.le hΛ_nonneg], ?_⟩
  rw [← hΛ_eq t ht]
  have hμ : 0 < 2 * Kv / P.M := div_pos (mul_pos two_pos hKv) P.hM
  have hΛ_ineq : ∀ u ∈ Ici t₀, Sext u ≤ -(2 * Kv / P.M) * Λ u + (2 / P.M) * E t₀ := fun u hu ↦ by
    have hu_ge : t₀ ≤ u := mem_Ici.mp hu
    rw [show Sext u = S u by simp [Sext, max_eq_left hu_ge]]
    have hphi := hΦ_le u hu_ge; simp only [Φ, hΛ_t₀, mul_zero, add_zero] at hphi
    have hkin_le : (1 / 2 : ℝ) * P.M * S u ≤ E u := by
      simp only [E, S, reducedEnergy_def]
      linarith [repulsivePotential_nonneg P (X u),
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hKp.le)
          (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖X u i‖)]
    have h2 := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) * P.M * S u ≤ E t₀ - Kv * Λ u by
      linarith) (div_pos two_pos P.hM).le
    have hM_ne : P.M ≠ 0 := P.hM.ne'
    have lhs_eq : 2 / P.M * (1 / 2 * P.M * S u) = S u := by field_simp [hM_ne]
    have rhs_eq : 2 / P.M * (E t₀ - Kv * Λ u) = -(2 * Kv / P.M) * Λ u + 2 / P.M * E t₀ := by
      field_simp [hM_ne]; ring
    linarith
  have hcomp := ODE.le_affine_exp_of_hasDerivWithinAt_le hμ
    (fun u _ ↦ (hΛ_deriv u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hΛ_deriv u).hasDerivWithinAt) hΛ_ineq ht
  rw [hΛ_t₀, zero_mul, zero_add,
    show 2 / P.M * E t₀ / (2 * Kv / P.M) = E t₀ / Kv by field_simp [P.hM.ne', hKv.ne']] at hcomp
  exact hcomp

/-! ### 4. Modified-Lyapunov global boundedness, approximate flocking, and absorbing balls -/

/-- Cross-term coupling parameter `ε = min(K_v / (4(M + K_v^2 / K_p)), (1/2)√(K_p / M))`. -/
noncomputable def lyapunovEps (P : FlockingParams) (Kp Kv : ℝ) : ℝ :=
  min (Kv / (4 * (P.M + Kv ^ 2 / Kp))) (Real.sqrt (Kp / P.M) / 2)

lemma lyapunovEps_def (P : FlockingParams) (Kp Kv : ℝ) :
    lyapunovEps P Kp Kv =
      min (Kv / (4 * (P.M + Kv ^ 2 / Kp))) (Real.sqrt (Kp / P.M) / 2) := by rfl

lemma lyapunovEps_pos (P : FlockingParams) {Kp Kv : ℝ} (hKp : 0 < Kp) (hKv : 0 < Kv) :
    0 < lyapunovEps P Kp Kv := by
  rw [lyapunovEps]; have hM := P.hM
  exact lt_min (by positivity) (div_pos (Real.sqrt_pos.mpr (div_pos hKp hM)) two_pos)

/-- Uniform upper bound `U(X) ≤ (1/4) N (N - 1) A r_C^2` on the collective repulsive potential. -/
theorem repulsivePotential_le {N d : ℕ} (P : FlockingParams) (X : AgentConfig N d) :
    repulsivePotential P X ≤
      (1 / 4 : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * P.A * P.rC ^ 2 := by
  have hpair_le : ∀ s : ℝ, 0 ≤ s → pairRepulsivePotential P s ≤ (1 / 2 : ℝ) * P.A * P.rC ^ 2 :=
    fun s hs ↦ by
      rw [pairRepulsivePotential_def]
      rcases le_or_gt s P.rC with hle | hgt
      · rw [max_eq_right hle]
        have hint : ∫ r in s..P.rC, P.wC r * r ≤ ∫ r in s..P.rC, r :=
          integral_mono_on hle
            ((P.hwC_c1.continuous.mul continuous_id).intervalIntegrable s P.rC)
            (continuous_id.intervalIntegrable s P.rC) fun r hr ↦ by
              nlinarith [P.hwC_le_one r (le_trans hs hr.1), le_trans hs hr.1]
        have hid : ∫ r in s..P.rC, r = (P.rC ^ 2 - s ^ 2) / 2 := by
          have hftc := integral_eq_sub_of_hasDerivAt
            (f := fun x : ℝ ↦ x ^ 2 / 2) (f' := fun r : ℝ ↦ r)
            (fun r _ ↦ ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring))
            (continuous_id'.intervalIntegrable s P.rC)
          linarith
        rw [hid] at hint
        linarith [mul_le_mul_of_nonneg_left
          (hint.trans (show (P.rC ^ 2 - s ^ 2) / 2 ≤ P.rC ^ 2 / 2 by nlinarith [sq_nonneg s]))
          P.hA.le]
      · rw [max_eq_left hgt.le, integral_same, mul_zero]; have := P.hA; have := P.hrC; positivity
  rw [repulsivePotential_def]
  have hsum_le : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, pairRepulsivePotential P ‖X i - X j‖ ≤
      (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * P.A * P.rC ^ 2) := by
    calc ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, pairRepulsivePotential P ‖X i - X j‖
        ≤ ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (1 / 2 : ℝ) * P.A * P.rC ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun _ _ ↦ hpair_le _ (norm_nonneg _)
      _ = (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * P.A * P.rC ^ 2) := by simp [mul_assoc]
  linarith

/-- Quadratic sandwich inequality for `modifiedEnergy` whenever `0 ≤ ε ≤ (1/2) √(K_p / M)`. -/
theorem modifiedEnergy_quad_bounds {N d : ℕ} (P : FlockingParams) {Kp ε : ℝ}
    (hKp : 0 < Kp) (hε0 : 0 ≤ ε) (hε : ε ≤ Real.sqrt (Kp / P.M) / 2)
    (X W : AgentConfig N d) :
    (1 / 4 : ℝ) * P.M * (∑ i : Fin N, ‖W i‖ ^ 2) +
        (1 / 4 : ℝ) * Kp * (∑ i : Fin N, ‖X i‖ ^ 2) + repulsivePotential P X ≤
      modifiedEnergy P Kp ε X W ∧
    modifiedEnergy P Kp ε X W ≤
      (3 / 4 : ℝ) * P.M * (∑ i : Fin N, ‖W i‖ ^ 2) +
        (3 / 4 : ℝ) * Kp * (∑ i : Fin N, ‖X i‖ ^ 2) + repulsivePotential P X := by
  have hM := P.hM
  have hεM : ε * P.M ≤ (1 / 2 : ℝ) * Real.sqrt (P.M * Kp) := by
    calc ε * P.M ≤ (Real.sqrt (Kp / P.M) / 2) * P.M := mul_le_mul_of_nonneg_right hε hM.le
      _ = (1 / 2 : ℝ) * (Real.sqrt (Kp / P.M) * Real.sqrt (P.M ^ 2)) := by
          rw [Real.sqrt_sq hM.le]; ring
      _ = (1 / 2 : ℝ) * Real.sqrt (P.M * Kp) := by
          rw [← Real.sqrt_mul (div_nonneg hKp.le hM.le)]; congr 1; field_simp [hM.ne']
  have hcross : ∀ i : Fin N, |ε * P.M * inner ℝ (X i) (W i)| ≤
      (1 / 4 : ℝ) * P.M * ‖W i‖ ^ 2 + (1 / 4 : ℝ) * Kp * ‖X i‖ ^ 2 := fun i ↦ by
    have h1 : |ε * P.M * inner ℝ (X i) (W i)| ≤
        (1 / 2 : ℝ) * Real.sqrt (P.M * Kp) * (‖X i‖ * ‖W i‖) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hε0 hM.le)]
      exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
        (mul_nonneg hε0 hM.le)).trans
        (mul_le_mul_of_nonneg_right hεM (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    have hexp : ((1 / 2 : ℝ) * Real.sqrt P.M * ‖W i‖ -
        (1 / 2 : ℝ) * Real.sqrt Kp * ‖X i‖) ^ 2 =
        (1 / 4 : ℝ) * P.M * ‖W i‖ ^ 2 + (1 / 4 : ℝ) * Kp * ‖X i‖ ^ 2 -
          (1 / 2 : ℝ) * Real.sqrt (P.M * Kp) * (‖X i‖ * ‖W i‖) := by
      calc ((1 / 2 : ℝ) * Real.sqrt P.M * ‖W i‖ - (1 / 2 : ℝ) * Real.sqrt Kp * ‖X i‖) ^ 2
          = (1 / 4 : ℝ) * (Real.sqrt P.M * Real.sqrt P.M) * ‖W i‖ ^ 2 +
              (1 / 4 : ℝ) * (Real.sqrt Kp * Real.sqrt Kp) * ‖X i‖ ^ 2 -
              (1 / 2 : ℝ) * (Real.sqrt P.M * Real.sqrt Kp) * (‖X i‖ * ‖W i‖) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hM.le, Real.mul_self_sqrt hKp.le, Real.sqrt_mul hM.le]
    linarith [sq_nonneg ((1 / 2 : ℝ) * Real.sqrt P.M * ‖W i‖ -
      (1 / 2 : ℝ) * Real.sqrt Kp * ‖X i‖)]
  have hsum_abs : |ε * P.M * ∑ i : Fin N, inner ℝ (X i) (W i)| ≤
      (1 / 4 : ℝ) * P.M * (∑ i : Fin N, ‖W i‖ ^ 2) +
        (1 / 4 : ℝ) * Kp * (∑ i : Fin N, ‖X i‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hcross i).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [modifiedEnergy_def, reducedEnergy_def]
  have habs := abs_le.mp hsum_abs
  constructor <;> linarith

/-- Exponential decay rate `μ = min((2/3) K_v / M, (2/3) ε)` for `modifiedEnergy`. -/
noncomputable def lyapunovRate (P : FlockingParams) (Kp Kv : ℝ) : ℝ :=
  min ((2 / 3 : ℝ) * (Kv / P.M)) ((2 / 3 : ℝ) * lyapunovEps P Kp Kv)

lemma lyapunovRate_def (P : FlockingParams) (Kp Kv : ℝ) :
    lyapunovRate P Kp Kv =
      min ((2 / 3 : ℝ) * (Kv / P.M)) ((2 / 3 : ℝ) * lyapunovEps P Kp Kv) := by rfl

lemma lyapunovRate_pos (P : FlockingParams) {Kp Kv : ℝ} (hKp : 0 < Kp) (hKv : 0 < Kv) :
    0 < lyapunovRate P Kp Kv := by
  rw [lyapunovRate]; have := lyapunovEps_pos P hKp hKv; have := P.hM
  exact lt_min (by positivity) (by positivity)

/-- Additive constant `C_lyap` in `V'(t) ≤ -μ V(t) + C_lyap` under `∑_i ‖F_i(t)‖^2 ≤ C_F^2`. -/
noncomputable def lyapunovConst (N : ℕ) (P : FlockingParams) (Kp Kv CF : ℝ) : ℝ :=
  let ε := lyapunovEps P Kp Kv
  let μ := lyapunovRate P Kp Kv
  μ * ((1 / 4 : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * P.A * P.rC ^ 2) +
    (1 / 2 : ℝ) * ε * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * P.A * P.rC ^ 2 +
    (1 / 8 : ℝ) * ε ^ 2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * P.B * P.rD ^ 2 +
    (1 / Kv + ε / Kp) * CF ^ 2

lemma lyapunovConst_nonneg (N : ℕ) (P : FlockingParams) {Kp Kv : ℝ}
    (hKp : 0 < Kp) (hKv : 0 < Kv) (CF : ℝ) :
    0 ≤ lyapunovConst N P Kp Kv CF := by
  simp only [lyapunovConst]
  have := (lyapunovEps_pos P hKp hKv).le; have := (lyapunovRate_pos P hKp hKv).le
  have := P.hA.le; have := P.hrC.le; have := P.hB.le; have := P.hrD.le; positivity

private lemma weight_mul_norm_sq_le {d : ℕ} {w : ℝ → ℝ} {C r : ℝ}
    (hC : 0 < C) (hr : 0 < r) (hw1 : ∀ s ≥ 0, w s ≤ 1) (hsupp : ∀ s ≥ r, w s = 0)
    (u : AgentVec d) : C * w ‖u‖ * ‖u‖ ^ 2 ≤ C * r ^ 2 := by
  by_cases hle : ‖u‖ ≤ r
  · calc C * w ‖u‖ * ‖u‖ ^ 2 ≤ C * 1 * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hw1 _ (norm_nonneg _)) hC.le) (sq_nonneg _)
      _ ≤ C * 1 * r ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (by positivity)
      _ = C * r ^ 2 := by ring
  · push Not at hle; rw [hsupp _ hle.le, mul_zero, zero_mul]; positivity

private lemma inner_conservativeForce_le {N d : ℕ} (P : FlockingParams) (X : AgentConfig N d) :
    ∑ i : Fin N, inner ℝ (X i) (conservativeForce P X i) ≤
      (1 / 2 : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * P.A * P.rC ^ 2 := by
  have htwo : 2 * ∑ i : Fin N, inner ℝ (X i) (conservativeForce P X i) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        P.A * P.wC ‖X i - X j‖ * ‖X i - X j‖ ^ 2 := by
    simp_rw [conservativeForce_eq_sum_univ, inner_sum]
    rw [sum_inner_skew_eq X (fun i j ↦ pairConservativeForce P (X i) (X j))
      (fun i j ↦ pairConservativeForce_skew P (X i) (X j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [sub_self, inner_zero_left, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [pairConservativeForce_def, inner_smul_right, real_inner_self_eq_norm_sq]
  have hsum : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      P.A * P.wC ‖X i - X j‖ * ‖X i - X j‖ ^ 2 ≤
      (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (P.A * P.rC ^ 2) := by
    calc ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, P.A * P.wC ‖X i - X j‖ * ‖X i - X j‖ ^ 2
        ≤ ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, P.A * P.rC ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            weight_mul_norm_sq_le P.hA P.hrC P.hwC_le_one P.hwC_supp (X i - X j)
      _ = (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (P.A * P.rC ^ 2) := by simp [mul_assoc]
  linarith

private lemma dissipative_cross_absorb {N d : ℕ} (P : FlockingParams) {ε : ℝ} (hε : 0 ≤ ε)
    (X W : AgentConfig N d) :
    (∑ i : Fin N, inner ℝ (W i) (dissipativeForce P X W i)) +
        ε * (∑ i : Fin N, inner ℝ (X i) (dissipativeForce P X W i)) ≤
      (1 / 8 : ℝ) * ε ^ 2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * P.B * P.rD ^ 2 := by
  have hW_quad : ∑ i : Fin N, inner ℝ (W i) (dissipativeForce P X W i) =
      -(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, proximityWeight P X i j * ‖W i - W j‖ ^ 2 := by
    linarith [inner_dissipativeForce_eq_quadForm P X W]
  have hX_quad : ∑ i : Fin N, inner ℝ (X i) (dissipativeForce P X W i) =
      -(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        proximityWeight P X i j * inner ℝ (X i - X j) (W i - W j) := by
    have htwo : 2 * ∑ i : Fin N, inner ℝ (X i) (dissipativeForce P X W i) =
        ∑ i : Fin N, ∑ j : Fin N,
          inner ℝ (X i - X j) (pairDissipativeForce P (X i) (X j) (W i) (W j)) := by
      simp_rw [dissipativeForce_eq_sum_univ, inner_sum]
      exact sum_inner_skew_eq X (fun i j ↦ pairDissipativeForce P (X i) (X j) (W i) (W j))
        (fun i j ↦ pairDissipativeForce_skew P (X i) (X j) (W i) (W j))
    have hterm : ∀ i j : Fin N,
        inner ℝ (X i - X j) (pairDissipativeForce P (X i) (X j) (W i) (W j)) =
          - proximityWeight P X i j * inner ℝ (X i - X j) (W i - W j) := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [proximityWeight_def]
      · simp [proximityWeight_def, hij, pairDissipativeForce_def, neg_smul, inner_smul_right,
          neg_mul]
    simp_rw [hterm, neg_mul, Finset.sum_neg_distrib] at htwo; linarith
  rw [hW_quad, hX_quad, show -(1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N,
        proximityWeight P X i j * ‖W i - W j‖ ^ 2) +
      ε * (-(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        proximityWeight P X i j * inner ℝ (X i - X j) (W i - W j)) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        proximityWeight P X i j * (- ‖W i - W j‖ ^ 2 - ε * inner ℝ (X i - X j) (W i - W j)) by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [proximityWeight_def, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by ring]
  have hpair : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
      proximityWeight P X i j * (- ‖W i - W j‖ ^ 2 - ε * inner ℝ (X i - X j) (W i - W j)) ≤
        (1 / 4 : ℝ) * ε ^ 2 * (P.B * P.rD ^ 2) := fun i j hj ↦ by
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [show proximityWeight P X i j = P.B * P.wD ‖X i - X j‖ by simp [proximityWeight_def, hij]]
    have hpw_nn : 0 ≤ P.B * P.wD ‖X i - X j‖ :=
      mul_nonneg P.hB.le (P.hwD_nonneg _ (norm_nonneg _))
    have hyoung : - ‖W i - W j‖ ^ 2 - ε * inner ℝ (X i - X j) (W i - W j) ≤
        (1 / 4 : ℝ) * ε ^ 2 * ‖X i - X j‖ ^ 2 := by
      have h1 : - ε * inner ℝ (X i - X j) (W i - W j) ≤ ε * (‖X i - X j‖ * ‖W i - W j‖) := by
        nlinarith [neg_le_abs (inner ℝ (X i - X j) (W i - W j)),
          abs_real_inner_le_norm (X i - X j) (W i - W j)]
      nlinarith [sq_nonneg (‖W i - W j‖ - (1 / 2 : ℝ) * ε * ‖X i - X j‖)]
    nlinarith [mul_le_mul_of_nonneg_left hyoung hpw_nn,
      weight_mul_norm_sq_le P.hB P.hrD P.hwD_le_one P.hwD_supp (X i - X j)]
  have hsum : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      proximityWeight P X i j * (- ‖W i - W j‖ ^ 2 - ε * inner ℝ (X i - X j) (W i - W j)) ≤
      (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) * ε ^ 2 * (P.B * P.rD ^ 2)) := by
    calc ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          proximityWeight P X i j * (- ‖W i - W j‖ ^ 2 - ε * inner ℝ (X i - X j) (W i - W j))
        ≤ ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (1 / 4 : ℝ) * ε ^ 2 * (P.B * P.rD ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hpair i j hj
      _ = (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) * ε ^ 2 * (P.B * P.rD ^ 2)) := by
          simp [mul_assoc]
  linarith

private lemma sum_inner_le_quad {N d : ℕ} {α : ℝ} (hα : 0 < α) (U V : AgentConfig N d) :
    ∑ i : Fin N, inner ℝ (U i) (V i) ≤
      (α / 4) * (∑ i : Fin N, ‖U i‖ ^ 2) + (1 / α) * (∑ i : Fin N, ‖V i‖ ^ 2) := by
  have hterm : ∀ i : Fin N, inner ℝ (U i) (V i) ≤
      (α / 4) * ‖U i‖ ^ 2 + (1 / α) * ‖V i‖ ^ 2 := fun i ↦ by
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (U i) (V i))
    have hnn : 0 ≤ (1 / (4 * α)) * (α * ‖U i‖ - 2 * ‖V i‖) ^ 2 := by positivity
    have hid : (1 / (4 * α)) * (α * ‖U i‖ - 2 * ‖V i‖) ^ 2 =
        (α / 4) * ‖U i‖ ^ 2 + (1 / α) * ‖V i‖ ^ 2 - ‖U i‖ * ‖V i‖ := by
      field_simp [hα.ne']; ring
    linarith
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Moving-frame governing system augmented by an external `C^1` bounded random-force realization
`f_i^R(t)`. -/
def IsMovingFrameSolutionWithRandomForce {N d : ℕ} (P : FlockingParams)
    (fL : ℝ → AgentVec d) (fR : ℝ → AgentConfig N d)
    (X W : ℝ → AgentConfig N d) : Prop :=
  ∀ t ≥ 0, ∀ i : Fin N,
    HasDerivAt (fun τ ↦ X τ i) (W t i) t ∧
    HasDerivAt (fun τ ↦ W τ i)
      (P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
        posAlignmentForce P (X t i) + velAlignmentForce P (W t i) + fR t i) - fL t) t

/-- Regularity and uniform norm bound for a random-force realization `f_i^R(t)`. -/
def IsBoundedRandomForce {N d : ℕ} (fR : ℝ → AgentConfig N d) (CR : ℝ) : Prop :=
  0 ≤ CR ∧ (∀ i : Fin N, ContDiff ℝ 1 (fun t ↦ fR t i)) ∧ ∀ t ≥ 0, ∀ i : Fin N, ‖fR t i‖ ≤ CR

lemma isMovingFrameSolutionWithRandomForce_iff {N d : ℕ} (P : FlockingParams)
    (fL : ℝ → AgentVec d) (fR : ℝ → AgentConfig N d) (X W : ℝ → AgentConfig N d) :
    IsMovingFrameSolutionWithRandomForce P fL fR X W ↔
      ∀ t ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun τ ↦ X τ i) (W t i) t ∧
        HasDerivAt (fun τ ↦ W τ i)
          (P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
            posAlignmentForce P (X t i) + velAlignmentForce P (W t i) + fR t i) - fL t) t := by
  rfl

@[simp]
lemma isBoundedRandomForce_iff {N d : ℕ} (fR : ℝ → AgentConfig N d) (CR : ℝ) :
    IsBoundedRandomForce fR CR ↔
      0 ≤ CR ∧ (∀ i : Fin N, ContDiff ℝ 1 (fun t ↦ fR t i)) ∧
        ∀ t ≥ 0, ∀ i : Fin N, ‖fR t i‖ ≤ CR := by
  rfl

private lemma lyapunov_exp_bound_core {N d : ℕ} {P : FlockingParams} {Kp Kv CF : ℝ}
    (hKp : 0 < Kp) (hKv : 0 < Kv) {F X W : ℝ → AgentConfig N d}
    (hsol : ∀ t ≥ 0, ∀ i : Fin N,
      HasDerivAt (fun τ ↦ X τ i) (W t i) t ∧
      HasDerivAt (fun τ ↦ W τ i)
        (P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i -
          Kp • X t i - Kv • W t i + F t i)) t)
    (hF : ∀ t ≥ 0, ∑ i : Fin N, ‖F t i‖ ^ 2 ≤ CF ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    let ε := lyapunovEps P Kp Kv
    let μ := lyapunovRate P Kp Kv
    let Clyap := lyapunovConst N P Kp Kv CF
    modifiedEnergy P Kp ε (X t) (W t) ≤
      modifiedEnergy P Kp ε (X 0) (W 0) * Real.exp (-μ * t) +
        (Clyap / μ) * (1 - Real.exp (-μ * t)) := by
  intro ε μ Clyap
  have hε_pos : 0 < ε := lyapunovEps_pos P hKp hKv
  have hμ_pos : 0 < μ := lyapunovRate_pos P hKp hKv
  have hε_le1 : ε ≤ Kv / (4 * (P.M + Kv ^ 2 / Kp)) := min_le_left _ _
  have hε_le2 : ε ≤ Real.sqrt (Kp / P.M) / 2 := min_le_right _ _
  let V : ℝ → ℝ := fun τ ↦ modifiedEnergy P Kp ε (X τ) (W τ)
  let V' : ℝ → ℝ := fun τ ↦
    (∑ i : Fin N, inner ℝ (W τ i) (dissipativeForce P (X τ) (W τ) i)) -
      Kv * (∑ i : Fin N, ‖W τ i‖ ^ 2) + (∑ i : Fin N, inner ℝ (W τ i) (F τ i)) +
      ε * P.M * (∑ i : Fin N, ‖W τ i‖ ^ 2) +
      ε * (∑ i : Fin N, inner ℝ (X τ i) (conservativeForce P (X τ) i)) +
      ε * (∑ i : Fin N, inner ℝ (X τ i) (dissipativeForce P (X τ) (W τ) i)) -
      ε * Kp * (∑ i : Fin N, ‖X τ i‖ ^ 2) -
      ε * Kv * (∑ i : Fin N, inner ℝ (X τ i) (W τ i)) +
      ε * (∑ i : Fin N, inner ℝ (X τ i) (F τ i))
  have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt V (V' s) s := fun s hs ↦
    hasDerivAt_modifiedEnergy (fun i ↦ (hsol s (mem_Ici.mp hs) i).1)
      (fun i ↦ (hsol s (mem_Ici.mp hs) i).2)
  have hV_ineq : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -μ * V s + Clyap := fun s hs ↦ by
    have hs0 : 0 ≤ s := mem_Ici.mp hs
    set SX := ∑ i : Fin N, ‖X s i‖ ^ 2
    set SW := ∑ i : Fin N, ‖W s i‖ ^ 2
    set SF := ∑ i : Fin N, ‖F s i‖ ^ 2
    have hSF : SF ≤ CF ^ 2 := hF s hs0
    have hC_le := mul_le_mul_of_nonneg_left (inner_conservativeForce_le P (X s)) hε_pos.le
    have hD_le := dissipative_cross_absorb P hε_pos.le (X s) (W s)
    have hy_XW : - (ε * Kv * ∑ i : Fin N, inner ℝ (X s i) (W s i)) ≤
        (ε * Kp / 4) * SX + (ε * Kv ^ 2 / Kp) * SW := by
      have hq := mul_le_mul_of_nonneg_left
        (sum_inner_le_quad (div_pos hKp hKv) (X s) (fun i ↦ -W s i)) (mul_pos hε_pos hKv).le
      simp only [inner_neg_right, Finset.sum_neg_distrib, norm_neg] at hq
      have h1 : ε * Kv * ((Kp / Kv / 4) * SX + (1 / (Kp / Kv)) * SW) =
          (ε * Kp / 4) * SX + (ε * Kv ^ 2 / Kp) * SW := by field_simp [hKp.ne', hKv.ne']
      linarith
    have hy_WF := sum_inner_le_quad hKv (W s) (F s)
    have hy_XF : ε * ∑ i : Fin N, inner ℝ (X s i) (F s i) ≤
        (ε * Kp / 4) * SX + (ε / Kp) * SF := by
      have hq := mul_le_mul_of_nonneg_left (sum_inner_le_quad hKp (X s) (F s)) hε_pos.le
      linarith [show ε * ((Kp / 4) * SX + (1 / Kp) * SF) = (ε * Kp / 4) * SX + (ε / Kp) * SF
        by ring]
    have hSW_coeff : ε * P.M + ε * Kv ^ 2 / Kp ≤ Kv / 4 := by
      have hden_pos : 0 < 4 * (P.M + Kv ^ 2 / Kp) := by have := P.hM; positivity
      linarith [(le_div_iff₀ hden_pos).mp hε_le1,
        show ε * P.M + ε * Kv ^ 2 / Kp = ε * (P.M + Kv ^ 2 / Kp) by ring]
    have hSW_nn : 0 ≤ SW := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSX_nn : 0 ≤ SX := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSW_term : (-Kv + ε * P.M + ε * Kv ^ 2 / Kp + Kv / 4) * SW ≤ -(1 / 2 : ℝ) * Kv * SW :=
      mul_le_mul_of_nonneg_right (by linarith) hSW_nn
    have hV_upper : V s ≤ (3 / 4 : ℝ) * P.M * SW + (3 / 4 : ℝ) * Kp * SX +
        (1 / 4 : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * P.A * P.rC ^ 2 := by
      have := (modifiedEnergy_quad_bounds P hKp hε_pos.le hε_le2 (X s) (W s)).2
      have := repulsivePotential_le P (X s); simp only [V, SW, SX]; linarith
    have hμ_le1 : μ ≤ (2 / 3 : ℝ) * (Kv / P.M) := min_le_left _ _
    have hμ_le2 : μ ≤ (2 / 3 : ℝ) * ε := min_le_right _ _
    have hμW : μ * ((3 / 4 : ℝ) * P.M) ≤ (1 / 2 : ℝ) * Kv := by
      have hM_pos := P.hM
      have h1 := mul_le_mul_of_nonneg_right hμ_le1 (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) * P.M)
      have h2 : (2 / 3 : ℝ) * (Kv / P.M) * ((3 / 4 : ℝ) * P.M) = (1 / 2 : ℝ) * Kv := by
        field_simp [P.hM.ne']; ring
      linarith
    have hμX : μ * ((3 / 4 : ℝ) * Kp) ≤ (1 / 2 : ℝ) * ε * Kp := by nlinarith
    have hquad_le : -(1 / 2 : ℝ) * Kv * SW - (1 / 2 : ℝ) * ε * Kp * SX ≤
        -μ * V s + μ * ((1 / 4 : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * P.A * P.rC ^ 2) := by
      linarith [mul_le_mul_of_nonneg_right hμW hSW_nn, mul_le_mul_of_nonneg_right hμX hSX_nn,
        mul_le_mul_of_nonneg_left hV_upper hμ_pos.le]
    have hSF_mul : (1 / Kv + ε / Kp) * SF ≤ (1 / Kv + ε / Kp) * CF ^ 2 :=
      mul_le_mul_of_nonneg_left hSF (by positivity)
    have hClyap_eq : Clyap =
        μ * ((1 / 4 : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * P.A * P.rC ^ 2) +
          (1 / 2 : ℝ) * ε * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * P.A * P.rC ^ 2 +
          (1 / 8 : ℝ) * ε ^ 2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * P.B * P.rD ^ 2 +
          (1 / Kv + ε / Kp) * CF ^ 2 := rfl
    simp only [V', V]; linarith
  exact ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hμ_pos
    (fun s hs ↦ (hVd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hVd s hs).hasDerivWithinAt) hV_ineq ht

private lemma sum_sq_bounds_of_modifiedEnergy_le {N d : ℕ} {P : FlockingParams}
    {Kp Kv E : ℝ} (hKp : 0 < Kp) (hKv : 0 < Kv) {X W : AgentConfig N d}
    (hV : modifiedEnergy P Kp (lyapunovEps P Kp Kv) X W ≤ E) :
    (∑ i : Fin N, ‖X i‖ ^ 2 ≤ (4 / Kp) * E) ∧ (∑ i : Fin N, ‖W i‖ ^ 2 ≤ (4 / P.M) * E) := by
  have hε_pos := lyapunovEps_pos P hKp hKv
  have hquad := (modifiedEnergy_quad_bounds P hKp hε_pos.le (min_le_right _ _) X W).1
  have hU_nn := repulsivePotential_nonneg P X
  have hSX_nn : 0 ≤ ∑ i : Fin N, ‖X i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSW_nn : 0 ≤ ∑ i : Fin N, ‖W i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hM := P.hM
  constructor
  · have h2 := mul_le_mul_of_nonneg_left
      (show (1 / 4 : ℝ) * Kp * ∑ i : Fin N, ‖X i‖ ^ 2 ≤ E by nlinarith)
      (div_pos (by norm_num : (0 : ℝ) < 4) hKp).le
    linarith [show (4 / Kp) * ((1 / 4 : ℝ) * Kp * ∑ i : Fin N, ‖X i‖ ^ 2) =
      ∑ i : Fin N, ‖X i‖ ^ 2 by field_simp [hKp.ne']]
  · have h2 := mul_le_mul_of_nonneg_left
      (show (1 / 4 : ℝ) * P.M * ∑ i : Fin N, ‖W i‖ ^ 2 ≤ E by nlinarith)
      (div_pos (by norm_num : (0 : ℝ) < 4) hM).le
    linarith [show (4 / P.M) * ((1 / 4 : ℝ) * P.M * ∑ i : Fin N, ‖W i‖ ^ 2) =
      ∑ i : Fin N, ‖W i‖ ^ 2 by field_simp [hM.ne']]

private lemma exists_time_mul_exp_lt (V₀ : ℝ) {μ ε₀ : ℝ} (hμ : 0 < μ) (hε₀ : 0 < ε₀) :
    ∃ T ≥ 0, ∀ t ≥ T, V₀ * Real.exp (-μ * t) < ε₀ := by
  have htend : Tendsto (fun t : ℝ ↦ V₀ * Real.exp (-μ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))).const_mul V₀
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε₀))
  exact ⟨max T₀ 0, le_max_right T₀ 0, fun t ht ↦ hT₀ t (le_trans (le_max_left T₀ 0) ht)⟩

/-- Repaired Lemma 4: every solution `(X, W)` of the full
moving-frame system under Assumptions 1 and 2 satisfies explicit eventual `L^2` bounds on both
positions `X` and velocities `W` for all `K_p, K_v > 0`. -/
theorem full_system_lyapunov_eventual_bounds {N d : ℕ} {P : FlockingParams}
    {Kp Cp Kv Cv Cl : ℝ} {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P fL X W)
    (hfL : IsBoundedLeaderAcc fL Cl)
    (hal : HasApproxLinearForces P d Kp Cp Kv Cv) :
    let μ := lyapunovRate P Kp Kv
    let Clyap := lyapunovConst N P Kp Kv (C1Const N P.M Cp Cv Cl)
    ∀ ε₀ > 0, ∃ t₀ ≥ 0, ∀ t ≥ t₀,
      (∑ i : Fin N, ‖X t i‖ ^ 2 ≤ (4 / Kp) * (Clyap / μ + ε₀)) ∧
      (∑ i : Fin N, ‖W t i‖ ^ 2 ≤ (4 / P.M) * (Clyap / μ + ε₀)) := by
  intro μ Clyap ε₀ hε₀
  have hKp := hal.1; have hKv := hal.2.1; have hμ_pos := lyapunovRate_pos P hKp hKv
  obtain ⟨t₀, ht₀, hexp⟩ := exists_time_mul_exp_lt
    (modifiedEnergy P Kp (lyapunovEps P Kp Kv) (X 0) (W 0)) hμ_pos hε₀
  refine ⟨t₀, ht₀, fun t ht ↦ sum_sq_bounds_of_modifiedEnergy_le hKp hKv ?_⟩
  have hV_le := lyapunov_exp_bound_core hKp hKv
    ((isMovingFrameSolution_iff_perturbed P Kp Kv fL X W).mp hsol)
    (fun s hs ↦ sum_norm_sq_totalPerturbation_le hfL hal X W hs) (le_trans ht₀ ht)
  have hC_nn := div_nonneg (lyapunovConst_nonneg N P hKp hKv (C1Const N P.M Cp Cv Cl)) hμ_pos.le
  linarith [hexp t ht, mul_nonneg hC_nn (Real.exp_pos (-μ * t)).le]

/-- Global absorbing ball: for all `K_p, K_v > 0` and any
`η > 0`, there exists a fixed bounded set in `(ℝ^d)^{2N}` that absorbs every trajectory starting
in any bounded initial set `‖X_i(0)‖ ≤ R_0, ‖W_i(0)‖ ≤ R_0` after a uniform time `t_1(R_0) ≥ 0`. -/
theorem global_absorbing_ball {N d : ℕ} (P : FlockingParams)
    {Kp Cp Kv Cv Cl : ℝ} (hal : HasApproxLinearForces P d Kp Cp Kv Cv)
    {η : ℝ} (hη : 0 < η) :
    let μ := lyapunovRate P Kp Kv
    let Clyap := lyapunovConst N P Kp Kv (C1Const N P.M Cp Cv Cl)
    let Rx := Real.sqrt ((4 / Kp) * (Clyap / μ + η))
    let Rw := Real.sqrt ((4 / P.M) * (Clyap / μ + η))
    0 < Rx ∧ 0 < Rw ∧ ∀ R₀ ≥ 0, ∃ t₁ ≥ 0,
      ∀ (fL : ℝ → AgentVec d) (X W : ℝ → AgentConfig N d),
        IsBoundedLeaderAcc fL Cl → IsMovingFrameSolution P fL X W →
        (∀ i : Fin N, ‖X 0 i‖ ≤ R₀ ∧ ‖W 0 i‖ ≤ R₀) →
        ∀ t ≥ t₁, ∀ i : Fin N, ‖X t i‖ ≤ Rx ∧ ‖W t i‖ ≤ Rw := by
  intro μ Clyap Rx Rw
  have hKp := hal.1; have hKv := hal.2.1; have hM := P.hM
  have hε_pos := lyapunovEps_pos P hKp hKv; have hμ_pos := lyapunovRate_pos P hKp hKv
  have hC_nn := div_nonneg (lyapunovConst_nonneg N P hKp hKv (C1Const N P.M Cp Cv Cl)) hμ_pos.le
  let E_lim := Clyap / μ + η
  have hElim_pos : 0 < E_lim := by linarith
  refine ⟨Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr (by positivity), fun R₀ _ ↦ ?_⟩
  let V_max := (3 / 4 : ℝ) * (P.M + Kp) * ((N : ℝ) * R₀ ^ 2) +
    (1 / 4 : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * P.A * P.rC ^ 2
  obtain ⟨t₁, ht₁, hexp⟩ := exists_time_mul_exp_lt V_max hμ_pos hη
  refine ⟨t₁, ht₁, fun fL X W hfL hsol hinit t ht i ↦ ?_⟩
  have hV_le := lyapunov_exp_bound_core hKp hKv
    ((isMovingFrameSolution_iff_perturbed P Kp Kv fL X W).mp hsol)
    (fun s hs ↦ sum_norm_sq_totalPerturbation_le hfL hal X W hs) (le_trans ht₁ ht)
  have hV0_le : modifiedEnergy P Kp (lyapunovEps P Kp Kv) (X 0) (W 0) ≤ V_max := by
    have hup := (modifiedEnergy_quad_bounds P hKp hε_pos.le (min_le_right _ _) (X 0) (W 0)).2
    have hU := repulsivePotential_le P (X 0)
    have hX0 : ∑ j : Fin N, ‖X 0 j‖ ^ 2 ≤ (N : ℝ) * R₀ ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hinit j).1 2).trans (by simp)
    have hW0 : ∑ j : Fin N, ‖W 0 j‖ ^ 2 ≤ (N : ℝ) * R₀ ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hinit j).2 2).trans (by simp)
    simp only [V_max]; nlinarith
  have hVt_le : modifiedEnergy P Kp (lyapunovEps P Kp Kv) (X t) (W t) ≤ E_lim := by
    linarith [mul_le_mul_of_nonneg_right hV0_le (Real.exp_pos (-μ * t)).le, hexp t ht,
      mul_nonneg hC_nn (Real.exp_pos (-μ * t)).le]
  obtain ⟨hSX, hSW⟩ := sum_sq_bounds_of_modifiedEnergy_le hKp hKv hVt_le
  exact ⟨(Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
      ((Finset.single_le_sum (f := fun j : Fin N ↦ ‖X t j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hSX),
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
      ((Finset.single_le_sum (f := fun j : Fin N ↦ ‖W t j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hSW)⟩

/-- Corollary 1 (first claim, unconditional): under Assumptions 1 and 2, every trajectory of the
system exhibits approximate flocking (`MovingFrameApproxFlocking` and `ExhibitsApproxFlocking`)
for all `K_p, K_v > 0`. -/
theorem exhibitsApproxFlocking_of_approxLinear {N d : ℕ} {P : FlockingParams}
    {Kp Cp Kv Cv Cl : ℝ} {ql vl fL : ℝ → AgentVec d} {Q V : ℝ → AgentConfig N d}
    (hL : IsVirtualLeader ql vl fL)
    (hsol : IsModelSolution P ql vl Q V)
    (hfL : IsBoundedLeaderAcc fL Cl)
    (hal : HasApproxLinearForces P d Kp Cp Kv Cv) :
    MovingFrameApproxFlocking (fun t i ↦ Q t i - ql t) (fun t i ↦ V t i - vl t) ∧
      ExhibitsApproxFlocking ql vl Q V := by
  have hmov := (isModelSolution_iff_isMovingFrameSolution P hL Q V).mp hsol
  obtain ⟨hRx, hRw, hball⟩ := global_absorbing_ball (Cl := Cl) P hal zero_lt_one
  let R₀ := ∑ j : Fin N, (‖Q 0 j - ql 0‖ + ‖V 0 j - vl 0‖)
  obtain ⟨T, hT, habs⟩ := hball R₀
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hinit : ∀ i : Fin N, ‖Q 0 i - ql 0‖ ≤ R₀ ∧ ‖V 0 i - vl 0‖ ≤ R₀ := fun i ↦ by
    have hle := Finset.single_le_sum (f := fun j : Fin N ↦ ‖Q 0 j - ql 0‖ + ‖V 0 j - vl 0‖)
      (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)
    exact ⟨by linarith [norm_nonneg (V 0 i - vl 0)], by linarith [norm_nonneg (Q 0 i - ql 0)]⟩
  have hmf : MovingFrameApproxFlocking (fun t i ↦ Q t i - ql t) (fun t i ↦ V t i - vl t) := by
    rw [movingFrameApproxFlocking_iff]
    exact ⟨_, hRx, _, hRw, T, hT, fun t ht i ↦ habs fL _ _ hfL hmov hinit t ht i⟩
  exact ⟨hmf, (exhibitsApproxFlocking_iff_movingFrame ql vl Q V).mpr hmf⟩

/-- Remark 6: adding a bounded `C^1` random-force realization
`f_i^R(t)` (`‖f_i^R(t)‖ ≤ C_R`) preserves global boundedness and approximate flocking. -/
theorem exhibitsApproxFlocking_with_randomForce {N d : ℕ} {P : FlockingParams}
    {Kp Cp Kv Cv Cl CR : ℝ} {fL : ℝ → AgentVec d} {fR X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolutionWithRandomForce P fL fR X W)
    (hfL : IsBoundedLeaderAcc fL Cl)
    (hal : HasApproxLinearForces P d Kp Cp Kv Cv)
    (hfR : IsBoundedRandomForce fR CR) :
    MovingFrameApproxFlocking X W := by
  have hKp := hal.1; have hKv := hal.2.1; have hM := P.hM
  have hμ_pos := lyapunovRate_pos P hKp hKv
  let CF := Real.sqrt (N : ℝ) * (Cp + Cv + P.M * Cl + CR)
  let F : ℝ → AgentConfig N d := fun t i ↦ totalPerturbation P Kp Kv fL X W t i + fR t i
  have hpert : ∀ t ≥ 0, ∀ i : Fin N,
      HasDerivAt (fun τ ↦ X τ i) (W t i) t ∧
      HasDerivAt (fun τ ↦ W τ i)
        (P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i -
          Kp • X t i - Kv • W t i + F t i)) t := fun t ht i ↦ by
    obtain ⟨hx, hw⟩ := hsol t ht i
    have hM_inv : P.M⁻¹ • (P.M • fL t) = fL t := inv_smul_smul₀ hM.ne' (fL t)
    have hforce : P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
        posAlignmentForce P (X t i) + velAlignmentForce P (W t i) + fR t i) - fL t =
        P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i -
          Kp • X t i - Kv • W t i + F t i) := by
      simp only [F, totalPerturbation_apply, posNonlinPart_apply, velNonlinPart_apply]
      conv_lhs => rw [← hM_inv]
      rw [← smul_sub]; congr 1; abel
    exact ⟨hx, hforce ▸ hw⟩
  have hF_sq : ∀ t ≥ 0, ∑ i : Fin N, ‖F t i‖ ^ 2 ≤ CF ^ 2 := fun t ht ↦ by
    calc ∑ i : Fin N, ‖F t i‖ ^ 2
        ≤ ∑ _i : Fin N, (Cp + Cv + P.M * Cl + CR) ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
            (add_le_add (norm_totalPerturbation_le hfL hal X W ht i) (hfR.2.2 t ht i))) 2
      _ = CF ^ 2 := by simp [CF, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  let μ := lyapunovRate P Kp Kv
  let Clyap := lyapunovConst N P Kp Kv CF
  obtain ⟨T₀, hT₀, hexp⟩ := exists_time_mul_exp_lt
    (modifiedEnergy P Kp (lyapunovEps P Kp Kv) (X 0) (W 0)) hμ_pos zero_lt_one
  let E_lim := Clyap / μ + 1
  have hC_nn := div_nonneg (lyapunovConst_nonneg N P hKp hKv CF) hμ_pos.le
  have hElim_pos : 0 < E_lim := by linarith
  rw [movingFrameApproxFlocking_iff]
  refine ⟨Real.sqrt ((4 / Kp) * E_lim), Real.sqrt_pos.mpr (by positivity),
    Real.sqrt ((4 / P.M) * E_lim), Real.sqrt_pos.mpr (by positivity), T₀, hT₀, fun t ht i ↦ ?_⟩
  have hV_le := lyapunov_exp_bound_core hKp hKv hpert hF_sq (le_trans hT₀ ht)
  have hVt_le : modifiedEnergy P Kp (lyapunovEps P Kp Kv) (X t) (W t) ≤ E_lim := by
    linarith [hexp t ht, mul_nonneg hC_nn (Real.exp_pos (-μ * t)).le]
  obtain ⟨hSX, hSW⟩ := sum_sq_bounds_of_modifiedEnergy_le hKp hKv hVt_le
  exact ⟨(Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
      ((Finset.single_le_sum (f := fun j : Fin N ↦ ‖X t j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hSX),
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
      ((Finset.single_le_sum (f := fun j : Fin N ↦ ‖W t j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hSW)⟩

end

end Papers.arxiv_2311_05181
