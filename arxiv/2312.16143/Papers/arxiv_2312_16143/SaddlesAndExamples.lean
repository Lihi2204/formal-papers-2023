module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierfrancesco Beneventano, "On the
   Trajectories of SGD Without Replacement", arXiv:2312.16143 (v1),
   https://arxiv.org/abs/2312.16143. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2312_16143.Defs
public import Papers.arxiv_2312_16143.Schedules
public import Papers.arxiv_2312_16143.Discretization
public import Papers.arxiv_2312_16143.ImplicitBiasOps
public import Papers.arxiv_2312_16143.FlatAreas

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Saddle Escape Speed and Appendix B.6 Tables (`prop:strict_saddles`, `prop:saddles`)

This module formalizes Propositions `prop:strict_saddles` and `prop:saddles` (§6) together with the
saddle dynamics tables (`tab:sad_1`–`tab:sad_4`) in Appendix B.6 of Pierfrancesco Beneventano,
*"On the Trajectories of SGD Without Replacement"* (`arXiv:2312.16143v1`):

- **Strict saddles (`prop:strict_saddles`)**: `prop_strict_saddles_repaired` derives the exact
  Hilbert-space geometric eigenmode recurrence `(1 - η λ)^{km}` of `linearizedBiasEpochIter` and
  objective decrease of `batchLoss L D`, while `prop_strict_saddles_counterexample` (2D strict
  loss increase at `m = 1` full epoch) and `prop_strict_saddles_small_eig_counterexample` (1D
  arbitrarily small decrease at `m = 1` full epoch as `λ → 0⁻`) refute the unadjusted bound in the
  small-step full-epoch regime (`c = 1/2 < 1`, `k * b = |D|`),
- **High-order saddles (`prop:saddles`)**: `prop_saddles_repaired` proves order-independent
  saddle escape of `batchLoss L D` along aligned kernel escaping rays on `E`, while
  `prop_saddles_counterexample` exhibits a 1D cubic saddle where `u = -1 ≠ 0` drives SGD uphill
  for every without-replacement schedule,
- **Appendix B.6 tables (`tab:sad_1`–`tab:sad_4`)**: repaired quadratic Taylor/recurrence
  identities (`sad_table1_table2_repaired_and_counterexample`, `geomLinearizedOrbit_closed`) and
  compiling counterexamples to `tab:sad_1`, `tab:sad_2`, `deriv^[3]` in `tab:sad_3`, and the
  dangling index `j` in `tab:sad_4`.

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

public section

noncomputable section

open Finset Function
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2312_16143

open TauCeti (hessianOperator fderiv_gradient)

private abbrev sadE2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def sadP0 : sadE2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0

private noncomputable def sadP1 : sadE2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1

/-! ### Strict and high-order saddles (`prop:strict_saddles` & `prop:saddles`) -/

section Saddles

variable {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact second-order Taylor identity on a real Hilbert space `E` for any `C^2` function `f`
whose `hessianOperator` is globally constant. -/
theorem eq_add_inner_hessian_of_const {f : E → ℝ} {θ : E}
    (hf : ContDiff ℝ 2 f) (hconst : ∀ x, hessianOperator f x = hessianOperator f θ) (x : E) :
    f x = f θ + ⟪gradient f θ, x - θ⟫ + (1 / 2 : ℝ) * ⟪hessianOperator f θ (x - θ), x - θ⟫ := by
  let w := x - θ
  let φ : ℝ → ℝ := fun t =>
    f (θ + t • w) -
      (f θ + t * ⟪gradient f θ, w⟫ + (1 / 2 : ℝ) * t ^ 2 * ⟪hessianOperator f θ w, w⟫)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ 0 t := fun t => by
    have hray : HasDerivAt (fun s : ℝ => θ + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add θ
    have hf_at : HasFDerivAt f (fderiv ℝ f (θ + t • w)) (θ + t • w) :=
      (hf.differentiable (by norm_num) (θ + t • w)).hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => f (θ + s • w)) ⟪gradient f (θ + t • w), w⟫ t := by
      have hc := hf_at.comp_hasDerivAt t hray
      rwa [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hc
    have hgw : ⟪gradient f (θ + t • w), w⟫ =
        ⟪gradient f θ, w⟫ + t * ⟪hessianOperator f θ w, w⟫ := by
      have hg := gradient_eq_add_hessian_of_const hf hconst (θ + t • w)
      rw [add_sub_cancel_left, map_smul] at hg
      rw [hg, inner_add_left, real_inner_smul_left]
    have hpoly : HasDerivAt
        (fun s : ℝ =>
          f θ + s * ⟪gradient f θ, w⟫ + (1 / 2 : ℝ) * s ^ 2 * ⟪hessianOperator f θ w, w⟫)
        (⟪gradient f θ, w⟫ + t * ⟪hessianOperator f θ w, w⟫) t := by
      have h1 : HasDerivAt (fun s : ℝ => s * ⟪gradient f θ, w⟫) ⟪gradient f θ, w⟫ t := by
        simpa using (hasDerivAt_id t).mul_const ⟪gradient f θ, w⟫
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have h3 : HasDerivAt
          (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2 * ⟪hessianOperator f θ w, w⟫)
          (t * ⟪hessianOperator f θ w, w⟫) t := by
        convert (h2.const_mul (1 / 2 : ℝ)).mul_const ⟪hessianOperator f θ w, w⟫ using 1
        ring
      simpa only [zero_add] using ((hasDerivAt_const t (f θ)).fun_add h1).fun_add h3
    rw [hgw] at hcomp
    simpa [φ] using hcomp.fun_sub hpoly
  have hconst_φ : φ 1 = φ 0 :=
    is_const_of_deriv_eq_zero (fun t => (hφ_deriv t).differentiableAt)
      (fun t => (hφ_deriv t).deriv) 1 0
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = f x - (f θ + ⟪gradient f θ, w⟫ + (1 / 2 : ℝ) * ⟪hessianOperator f θ w, w⟫) := by
    simp [φ, w]
  linarith

/-- Repaired strict-saddle escape (`prop:strict_saddles`) on any real Hilbert space `E`: for a
`C^2` empirical loss `batchLoss L D` with constant Hessian around a stationary point `θ`, unit
negative eigenvector `v` (`hessianOperator (batchLoss L D) θ v = lam • v`, `lam < 0`), and
non-zero implicit-bias projection `δ = ⟪biasMainSum L η D k θ, v⟫ ≠ 0` (`η > 0`, `k ≥ 1`), the
`m`-epoch linearized bias-drift trajectory `linearizedBiasEpochIter L η D k θ m` grows along `v`
exactly as `geomLinearizedOrbit ((1 - η * lam)^k) δ m`, strictly decreasing `batchLoss L D` below
`batchLoss L D θ - target` along the `v`-projection (and on the full iterate whenever
`biasMainSum L η D k θ = δ • v`) once `m` exceeds the repaired logarithmic threshold. -/
theorem prop_strict_saddles_repaired (L : Z → E → ℝ) (D : Finset Z) {η lam target : ℝ}
    (hη : 0 < η) (hlam : lam < 0) (htarget : 0 < target) {k : ℕ} (hk : 1 ≤ k)
    (θ v : E) (hv : ‖v‖ = 1)
    (hL : ∀ z ∈ D, ContDiff ℝ 2 (L z))
    (hconst : ∀ x, hessianOperator (batchLoss L D) x = hessianOperator (batchLoss L D) θ)
    (hstat : gradient (batchLoss L D) θ = 0)
    (heig : hessianOperator (batchLoss L D) θ v = lam • v)
    (hδ : ⟪biasMainSum L η D k θ, v⟫ ≠ 0) :
    let r := 1 - η * lam
    let a := r ^ k
    let δ := ⟪biasMainSum L η D k θ, v⟫
    1 < r ∧ 1 < a ∧
      (∀ m : ℕ, ⟪linearizedBiasEpochIter L η D k θ m - θ, v⟫ = geomLinearizedOrbit a δ m) ∧
      (∀ m : ℕ, (a - 1)⁻¹ * (a ^ m - 1) * |δ| =
        |⟪linearizedBiasEpochIter L η D k θ m - θ, v⟫|) ∧
      ∀ m : ℕ,
        Real.log (1 + (a - 1) * Real.sqrt (2 * target / (-lam)) / |δ|) /
            ((k : ℝ) * Real.log r) < (m : ℝ) →
          batchLoss L D (θ + ⟪linearizedBiasEpochIter L η D k θ m - θ, v⟫ • v) <
              batchLoss L D θ - target ∧
            (biasMainSum L η D k θ = δ • v →
              batchLoss L D (linearizedBiasEpochIter L η D k θ m) <
                batchLoss L D θ - target) := by
  intro r a δ
  have hr : 1 < r := by dsimp [r]; nlinarith
  have ha : 1 < a := one_lt_pow₀ hr (by omega)
  have horbit : ∀ m : ℕ,
      ⟪linearizedBiasEpochIter L η D k θ m - θ, v⟫ = geomLinearizedOrbit a δ m :=
    inner_linearizedBiasEpochIter_eigenvector L η D k θ v (fun z hz => (hL z hz).contDiffAt) heig
  have habs : ∀ m : ℕ,
      (a - 1)⁻¹ * (a ^ m - 1) * |δ| = |geomLinearizedOrbit a δ m| := fun m => by
    have hcl := congrArg abs (geomLinearizedOrbit_closed a δ m)
    rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr ha),
      abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ ha.le))] at hcl
    have ha1 : a - 1 ≠ 0 := (sub_pos.mpr ha).ne'
    calc (a - 1)⁻¹ * (a ^ m - 1) * |δ|
        = (a - 1)⁻¹ * ((a ^ m - 1) * |δ|) := by ring
      _ = (a - 1)⁻¹ * ((a - 1) * |geomLinearizedOrbit a δ m|) := by rw [hcl]
      _ = |geomLinearizedOrbit a δ m| := by field_simp
  refine ⟨hr, ha, horbit, fun m => by rw [horbit m, habs m], fun m hm => ?_⟩
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hden : 0 < (k : ℝ) * Real.log r := mul_pos hk_pos hlogr
  have hmul : Real.log (1 + (a - 1) * Real.sqrt (2 * target / (-lam)) / |δ|) <
      (m : ℝ) * ((k : ℝ) * Real.log r) := (div_lt_iff₀ hden).mp hm
  have hlog_pow : Real.log (a ^ m) = (m : ℝ) * ((k : ℝ) * Real.log r) := by
    dsimp [a]
    rw [Real.log_pow, Real.log_pow]
  rw [← hlog_pow] at hmul
  have h1pos : 0 < 1 + (a - 1) * Real.sqrt (2 * target / (-lam)) / |δ| := by
    have : 0 ≤ (a - 1) * Real.sqrt (2 * target / (-lam)) / |δ| := by positivity
    linarith
  have hpow : 1 + (a - 1) * Real.sqrt (2 * target / (-lam)) / |δ| < a ^ m :=
    (Real.log_lt_log_iff h1pos (pow_pos (by linarith) m)).mp hmul
  have hsqrt_lt : Real.sqrt (2 * target / (-lam)) < |geomLinearizedOrbit a δ m| := by
    rw [← habs m]
    have ha1 : 0 < a - 1 := sub_pos.mpr ha
    have hδp : 0 < |δ| := abs_pos.mpr hδ
    have hdiff : (a - 1) * Real.sqrt (2 * target / (-lam)) / |δ| < a ^ m - 1 := by linarith
    have hdiff2 : Real.sqrt (2 * target / (-lam)) * (a - 1) < (a ^ m - 1) * |δ| := by
      rw [div_lt_iff₀ hδp] at hdiff
      linarith
    calc Real.sqrt (2 * target / (-lam))
        < (a ^ m - 1) * |δ| * (a - 1)⁻¹ := (lt_mul_inv_iff₀ ha1).mpr hdiff2
      _ = (a - 1)⁻¹ * (a ^ m - 1) * |δ| := by ring
  have hneglam : 0 < -lam := neg_pos.mpr hlam
  have hsq_lt : 2 * target / (-lam) < (geomLinearizedOrbit a δ m) ^ 2 := by
    have h0 : 0 ≤ Real.sqrt (2 * target / (-lam)) := Real.sqrt_nonneg _
    have hsq := sq_lt_sq' (by linarith) hsqrt_lt
    rwa [Real.sq_sqrt (div_nonneg (by positivity) hneglam.le), sq_abs] at hsq
  have hmul_lam : (1 / 2 : ℝ) * lam * (geomLinearizedOrbit a δ m) ^ 2 < -target := by
    have hlt := (div_lt_iff₀ hneglam).mp hsq_lt
    linarith
  have hbatch_c2 : ContDiff ℝ 2 (batchLoss L D) := contDiff_batchLoss L D hL
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hquad_ray : ∀ t : ℝ,
      batchLoss L D (θ + t • v) = batchLoss L D θ + (1 / 2 : ℝ) * lam * t ^ 2 := fun t => by
    rw [eq_add_inner_hessian_of_const hbatch_c2 hconst (θ + t • v), add_sub_cancel_left, hstat,
      inner_zero_left, add_zero, map_smul, heig, smul_smul, real_inner_smul_left,
      real_inner_smul_right, hvv]
    ring
  have hproj : batchLoss L D (θ + ⟪linearizedBiasEpochIter L η D k θ m - θ, v⟫ • v) <
      batchLoss L D θ - target := by
    rw [horbit m, hquad_ray]
    linarith
  refine ⟨hproj, fun halign => ?_⟩
  rw [linearizedBiasEpochIter_eq_of_biasMainSum_smul L η D k θ v heig halign m, ← horbit m]
  exact hproj

private def sadStrictSign (z : ℕ) : ℝ := if z < 2 then 1 else -1

private def sadStrict1D (lam : ℝ) (z : ℕ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (lam + 6 * sadStrictSign z) * t ^ 2 + 6 * sadStrictSign z * t

private noncomputable def sadStrict2DHop (s : ℝ) : sadE2 →L[ℝ] sadE2 :=
  sadP0.smulRight !₂[-1 + 6 * s, (0 : ℝ)] + sadP1.smulRight !₂[(0 : ℝ), 2 + 6 * s]

private theorem sadStrict1D_calc (lam : ℝ) :
    let D : Finset ℕ := {0, 1, 2, 3}
    (∀ z, ContDiff ℝ 2 (sadStrict1D lam z) ∧
      (∀ t, gradient (sadStrict1D lam z) t =
        (lam + 6 * sadStrictSign z) * t + 6 * sadStrictSign z) ∧
      (∀ t, hessianOperator (sadStrict1D lam z) t =
        (lam + 6 * sadStrictSign z) • (1 : ℝ →L[ℝ] ℝ))) ∧
    (∀ t, batchLoss (sadStrict1D lam) D t = (1 / 2 : ℝ) * lam * t ^ 2) ∧
    (∀ B ∈ withoutReplacementSchedules D 2 2,
      sgdEpoch (sadStrict1D lam) (1 / 4) B 0 =
        (3 / 8 : ℝ) * lam * empAvg (B 0) sadStrictSign -
          (9 / 4 : ℝ) * (empAvg (B 0) sadStrictSign) ^ 2) ∧
    wrExpectation D 2 2 (fun B => empAvg (B 0) sadStrictSign) = 0 ∧
    wrExpectation D 2 2 (fun B => (empAvg (B 0) sadStrictSign) ^ 2) = 1 / 3 ∧
    wrExpectation D 2 2 (fun B => sgdEpoch (sadStrict1D lam) (1 / 4) B 0) = -(3 / 4) := by
  intro D
  have hD_card : D.card = 4 := by decide
  have hs_sq : ∀ z, sadStrictSign z ^ 2 = 1 := fun z => by
    dsimp only [sadStrictSign]; split_ifs <;> norm_num
  have hs_sum : ∑ z ∈ D, sadStrictSign z = 0 := by
    dsimp only [D]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp [sadStrictSign]
  have hs_avg : empAvg D sadStrictSign = 0 := by rw [empAvg_def, hs_sum, smul_zero]
  have hdiff : ∀ z, ContDiff ℝ 2 (sadStrict1D lam z) ∧
      (∀ t, gradient (sadStrict1D lam z) t =
        (lam + 6 * sadStrictSign z) * t + 6 * sadStrictSign z) ∧
      (∀ t, hessianOperator (sadStrict1D lam z) t =
        (lam + 6 * sadStrictSign z) • (1 : ℝ →L[ℝ] ℝ)) := fun z => by
    have hc : ContDiff ℝ 2 (sadStrict1D lam z) :=
      (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)
    have hgf : ∀ y : ℝ, gradient (sadStrict1D lam z) y =
        (lam + 6 * sadStrictSign z) * y + 6 * sadStrictSign z := fun y => by
      have hd : HasDerivAt (sadStrict1D lam z)
          ((lam + 6 * sadStrictSign z) * y + 6 * sadStrictSign z) y := by
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
        convert (h2.const_mul ((1 / 2 : ℝ) * (lam + 6 * sadStrictSign z))).fun_add
          ((hasDerivAt_id y).const_mul (6 * sadStrictSign z)) using 1
        · ext x; simp [sadStrict1D]
        · ring
      rw [gradient_eq_deriv', hd.deriv]
    have hhs : ∀ t : ℝ, hessianOperator (sadStrict1D lam z) t =
        (lam + 6 * sadStrictSign z) • (1 : ℝ →L[ℝ] ℝ) := fun t => by
      have hd2 : HasDerivAt
          (fun y => (lam + 6 * sadStrictSign z) * y + 6 * sadStrictSign z)
          (lam + 6 * sadStrictSign z) t := by
        convert ((hasDerivAt_id t).const_mul (lam + 6 * sadStrictSign z)).fun_add
          (hasDerivAt_const t (6 * sadStrictSign z)) using 1
        · ext x; simp
        · ring
      ext
      rw [← fderiv_gradient, show gradient (sadStrict1D lam z) =
        fun y => (lam + 6 * sadStrictSign z) * y + 6 * sadStrictSign z from funext hgf,
        hd2.hasFDerivAt.fderiv]
      simp [smul_eq_mul]
    exact ⟨hc, hgf, hhs⟩
  have hbatch : ∀ t : ℝ, batchLoss (sadStrict1D lam) D t = (1 / 2 : ℝ) * lam * t ^ 2 := fun t => by
    simp only [batchLoss_def, empAvg_def, hD_card, sadStrict1D, smul_eq_mul]
    have hsum : ∑ z ∈ D, ((1 / 2 : ℝ) * (lam + 6 * sadStrictSign z) * t ^ 2 +
          6 * sadStrictSign z * t) =
        ∑ z ∈ D, ((1 / 2 : ℝ) * lam * t ^ 2 + sadStrictSign z * (3 * t ^ 2 + 6 * t)) :=
      Finset.sum_congr rfl fun z _ => by ring
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, hD_card, nsmul_eq_mul,
      ← Finset.sum_mul, hs_sum, zero_mul, add_zero]
    ring
  have hb_neg : ∀ B ∈ withoutReplacementSchedules D 2 2,
      empAvg (B 1) sadStrictSign = -empAvg (B 0) sadStrictSign := fun B hB => by
    have hBdisj := (mem_withoutReplacementSchedules.mp hB).2 (by decide : (0 : Fin 2) ≠ 1)
    have hB0_card : (B 0).card = 2 := ((mem_withoutReplacementSchedules.mp hB).1 0).2
    have hB1_card : (B 1).card = 2 := ((mem_withoutReplacementSchedules.mp hB).1 1).2
    have hunion : B 0 ∪ B 1 = D := Finset.eq_of_subset_of_card_le
      (Finset.union_subset ((mem_withoutReplacementSchedules.mp hB).1 0).1
        ((mem_withoutReplacementSchedules.mp hB).1 1).1)
      (by rw [Finset.card_union_of_disjoint hBdisj, hB0_card, hB1_card, hD_card])
    rw [empAvg_def, empAvg_def, hB0_card, hB1_card]
    have htot := Finset.sum_union hBdisj (f := sadStrictSign)
    rw [hunion, hs_sum] at htot
    simp only [smul_eq_mul]
    linarith
  have hepoch : ∀ B ∈ withoutReplacementSchedules D 2 2,
      sgdEpoch (sadStrict1D lam) (1 / 4) B 0 =
        (3 / 8 : ℝ) * lam * empAvg (B 0) sadStrictSign -
          (9 / 4 : ℝ) * (empAvg (B 0) sadStrictSign) ^ 2 := fun B hB => by
    have hB1_card : (B 1).card = 2 := ((mem_withoutReplacementSchedules.mp hB).1 1).2
    have hstep0 : sgdStep (sadStrict1D lam) (1 / 4) (B 0) 0 =
        -(3 / 2 : ℝ) * empAvg (B 0) sadStrictSign := by
      rw [sgdStep_def, gradient_batchLoss (sadStrict1D lam) (B 0) 0
        fun z _ => (hdiff z).1.differentiable (by norm_num) 0]
      simp_rw [(hdiff _).2.1 0, mul_zero, zero_add]
      simp only [empAvg_def, smul_eq_mul, ← Finset.mul_sum]; ring
    let t₁ := -(3 / 2 : ℝ) * empAvg (B 0) sadStrictSign
    have hgrad1 : gradient (batchLoss (sadStrict1D lam) (B 1)) t₁ =
        (lam + 6 * empAvg (B 1) sadStrictSign) * t₁ + 6 * empAvg (B 1) sadStrictSign := by
      rw [gradient_batchLoss (sadStrict1D lam) (B 1) t₁
        fun z _ => (hdiff z).1.differentiable (by norm_num) t₁]
      simp_rw [(hdiff _).2.1 t₁]
      simp only [empAvg_def, hB1_card, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [sgdEpoch_def, Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero]
    change sgdStep (sadStrict1D lam) (1 / 4) (B 1) (sgdStep (sadStrict1D lam) (1 / 4) (B 0) 0) = _
    rw [hstep0, sgdStep_def, hgrad1, hb_neg B hB]
    dsimp only [t₁]
    simp only [smul_eq_mul]
    ring
  have hexp1 : wrExpectation D 2 2 (fun B => empAvg (B 0) sadStrictSign) = 0 := by
    rw [wrExpectation_empAvg_batch (D := D) (k := 2) (b := 2) (by decide) (by decide) 0
      sadStrictSign, hs_avg]
  have hexp2 : wrExpectation D 2 2 (fun B => (empAvg (B 0) sadStrictSign) ^ 2) = 1 / 3 := by
    have htwo := wrExpectation_two_batches_inner (D := D) (k := 2) (b := 2) (by decide)
      (by decide) (by decide) (by decide : (0 : Fin 2) ≠ 1) (1 : ℝ →L[ℝ] ℝ)
      sadStrictSign sadStrictSign
    have hcov : empCovWeighted D (1 : ℝ →L[ℝ] ℝ) sadStrictSign sadStrictSign = 1 := by
      rw [empCovWeighted_def, hs_avg]
      simp only [sub_zero, one_apply_eq_self, RCLike.inner_apply, conj_trivial]
      have h1 : ∀ z ∈ D, sadStrictSign z * sadStrictSign z = 1 := fun z _ => by
        simpa [sq] using hs_sq z
      rw [empAvg_def, Finset.sum_congr rfl h1, Finset.sum_const, hD_card, nsmul_eq_mul]
      norm_num
    rw [hs_avg, hD_card, hcov] at htwo
    simp only [one_apply_eq_self, RCLike.inner_apply, conj_trivial, mul_zero, sub_zero] at htwo
    have hcongr : wrExpectation D 2 2 (fun B => (empAvg (B 0) sadStrictSign) ^ 2) =
        -wrExpectation D 2 2
          (fun B => empAvg (B 0) sadStrictSign * empAvg (B 1) sadStrictSign) := by
      rw [wrExpectation_def, empAvg_def, wrExpectation_def, empAvg_def, smul_eq_mul, smul_eq_mul,
        neg_mul_eq_mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [hb_neg B hB]; ring
    linarith
  have hexp_ep : wrExpectation D 2 2 (fun B => sgdEpoch (sadStrict1D lam) (1 / 4) B 0) =
      -(3 / 4) := by
    have hcongr : wrExpectation D 2 2 (fun B => sgdEpoch (sadStrict1D lam) (1 / 4) B 0) =
        wrExpectation D 2 2 (fun B =>
          ((3 / 8 : ℝ) * lam) • empAvg (B 0) sadStrictSign -
            (9 / 4 : ℝ) • (empAvg (B 0) sadStrictSign) ^ 2) := by
      rw [wrExpectation_def, empAvg_def, wrExpectation_def, empAvg_def]
      congr 1
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [hepoch B hB]; simp [smul_eq_mul]
    rw [hcongr, wrExpectation_sub, wrExpectation_smul, wrExpectation_smul, hexp1, hexp2]
    norm_num
  exact ⟨hdiff, hbatch, hepoch, hexp1, hexp2, hexp_ep⟩

/-- Counterexample to `prop:strict_saddles` at `m = 1` full epoch on a 2D strict-saddle quadratic
in the small effective-step regime (`c = η k = 1/2 < 1`): on `EuclideanSpace ℝ (Fin 2)` with
`D = {0, 1, 2, 3}`, `k = 2, b = 2` (`k * b = D.card`), `η = 1/4`, `θ = 0`, `v = !₂[1, 0]`, and
`lam = -1 < 0` (with stable orthogonal eigenvalue `+2`, `η * 2 = 1/2 < 1`, `M₃ = 0`), we have
`u = 36 ≠ 0` and `paperBound = -4 ln(9/8) < 0 < 1`, yet after `m = 1` full epoch (`1 > paperBound`),
`wrEpochIter L η D 2 2 1 0 = !₂[-3/4, -3/4]` strictly increases `batchLoss L D` from `0` to
`9/32 > 0` (and expected post-epoch loss equals `129/128 > 0`). -/
theorem prop_strict_saddles_counterexample :
    let D : Finset ℕ := {0, 1, 2, 3}
    let s : ℕ → ℝ := fun z => if z < 2 then 1 else -1
    let L : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun z x =>
      (1 / 2 : ℝ) * (-1 + 6 * s z) * (x 0) ^ 2 +
        (1 / 2 : ℝ) * (2 + 6 * s z) * (x 1) ^ 2 + 6 * s z * (x 0 + x 1)
    let η : ℝ := 1 / 4
    let k : ℕ := 2
    let b : ℕ := 2
    let c : ℝ := η * k
    let θ : EuclideanSpace ℝ (Fin 2) := 0
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let lam : ℝ := -1
    let u := empAvg D fun z => ⟪v, hessianOperator (L z) θ (gradient (L z) θ)⟫
    let paperBound := 2 * (Real.log η + Real.log |u| + 2 * Real.log c - Real.log b) / (c * lam)
    (k * b = D.card ∧ c = 1 / 2 ∧ c < 1) ∧
      (‖v‖ = 1 ∧ gradient (batchLoss L D) θ = 0 ∧
        hessianOperator (batchLoss L D) θ v = lam • v ∧
        hessianOperator (batchLoss L D) θ !₂[0, 1] = (2 : ℝ) • !₂[0, 1]) ∧
      (u = 36 ∧ paperBound < (0 : ℝ) ∧ paperBound < (1 : ℝ)) ∧
      wrEpochIter L η D k b 1 θ = !₂[-(3 / 4), -(3 / 4)] ∧
      batchLoss L D (wrEpochIter L η D k b 1 θ) = 9 / 32 ∧
      batchLoss L D θ < batchLoss L D (wrEpochIter L η D k b 1 θ) ∧
      wrExpectation D k b (fun B => batchLoss L D (sgdEpoch L η B θ)) = 129 / 128 ∧
      batchLoss L D θ < wrExpectation D k b (fun B => batchLoss L D (sgdEpoch L η B θ)) := by
  intro D s L η k b c θ v lam u paperBound
  have hD_card : D.card = 4 := by decide
  have hs_eq : s = sadStrictSign := rfl
  have hL_eq : ∀ z (x : sadE2), L z x = sadStrict1D (-1) z (x 0) + sadStrict1D 2 z (x 1) :=
    fun z x => by dsimp only [L, sadStrict1D]; rw [hs_eq]; ring
  have hc0 := sadStrict1D_calc (-1)
  have hc1 := sadStrict1D_calc 2
  have hs_sum : ∑ z ∈ D, s z = 0 := by
    dsimp only [D]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp [s]
  have hs_sq : ∀ z, s z ^ 2 = 1 := fun z => by dsimp only [s]; split_ifs <;> norm_num
  have hbatch : ∀ x : sadE2, batchLoss L D x = -(1 / 2 : ℝ) * (x 0) ^ 2 + (x 1) ^ 2 := fun x => by
    have h0 := hc0.2.1 (x 0)
    have h1 := hc1.2.1 (x 1)
    simp only [batchLoss_def, empAvg_def, smul_eq_mul] at h0 h1 ⊢
    have hsum : ∑ z ∈ D, L z x = ∑ z ∈ D, sadStrict1D (-1) z (x 0) +
        ∑ z ∈ D, sadStrict1D 2 z (x 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => hL_eq z x
    rw [hsum, mul_add]
    dsimp only [D] at h0 h1 ⊢
    linarith
  have hL_calc : ∀ z : ℕ, ContDiff ℝ 2 (L z) ∧
      (∀ x : sadE2, gradient (L z) x =
        !₂[(-1 + 6 * s z) * x 0 + 6 * s z, (2 + 6 * s z) * x 1 + 6 * s z]) ∧
      (∀ x : sadE2, hessianOperator (L z) x = sadStrict2DHop (s z)) := fun z => by
    have hp0c : ContDiff ℝ 2 sadP0 := sadP0.contDiff
    have hp1c : ContDiff ℝ 2 sadP1 := sadP1.contDiff
    have hc : ContDiff ℝ 2 (L z) := by
      change ContDiff ℝ 2 (fun x : sadE2 =>
        (1 / 2 : ℝ) * (-1 + 6 * s z) * (sadP0 x) ^ 2 +
          (1 / 2 : ℝ) * (2 + 6 * s z) * (sadP1 x) ^ 2 + 6 * s z * (sadP0 x + sadP1 x))
      exact ((contDiff_const.mul (hp0c.pow 2)).add (contDiff_const.mul (hp1c.pow 2))).add
        (contDiff_const.mul (hp0c.add hp1c))
    have hgr : ∀ x : sadE2, gradient (L z) x =
        !₂[(-1 + 6 * s z) * x 0 + 6 * s z, (2 + 6 * s z) * x 1 + 6 * s z] := fun x => by
      have hd0 := sadP0.hasFDerivAt (x := x)
      have hd1 := sadP1.hasFDerivAt (x := x)
      have hq0 := ((hd0.fun_mul hd0).const_mul ((1 / 2 : ℝ) * (-1 + 6 * s z))).fun_add
        ((hd0.const_mul (6 * s z)))
      have hq1 := ((hd1.fun_mul hd1).const_mul ((1 / 2 : ℝ) * (2 + 6 * s z))).fun_add
        ((hd1.const_mul (6 * s z)))
      have hgrad : HasGradientAt (L z)
          !₂[(-1 + 6 * s z) * x 0 + 6 * s z, (2 + 6 * s z) * x 1 + 6 * s z] x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hq0.fun_add hq1 using 1
        · ext y
          simp only [L, sadP0, sadP1, PiLp.proj_apply]
          ring
        · ext w
          simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
            add_apply, smul_apply, sadP0, sadP1, PiLp.proj_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial,
            smul_eq_mul]
          ring
      exact hgrad.gradient
    have hhs : ∀ x : sadE2, hessianOperator (L z) x = sadStrict2DHop (s z) := fun x => by
      have hrew : gradient (L z) = fun y => sadStrict2DHop (s z) y + !₂[6 * s z, 6 * s z] := by
        ext y i; fin_cases i <;> simp [hgr y, sadStrict2DHop, sadP0, sadP1, PiLp.proj_apply] <;>
          ring
      rw [← fderiv_gradient, hrew,
        ((sadStrict2DHop (s z)).hasFDerivAt (x := x) |>.add_const
          (!₂[6 * s z, 6 * s z] : sadE2)).fderiv]
    exact ⟨hc, hgr, hhs⟩
  have hv_norm : ‖v‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v]
  have hg0 : gradient (batchLoss L D) θ = 0 := by
    rw [gradient_batchLoss L D θ fun z _ => (hL_calc z).1.differentiable (by norm_num) θ]
    simp_rw [(hL_calc _).2.1 θ]
    rw [empAvg_def, hD_card]
    ext i; fin_cases i <;> simp [θ, ← Finset.mul_sum, hs_sum]
  have hHbar : hessianOperator (batchLoss L D) θ = sadStrict2DHop 0 := by
    rw [hessian_batchLoss L D θ fun z _ => (hL_calc z).1.contDiffAt]
    simp_rw [(hL_calc _).2.2 θ]
    have hsplit : ∀ z, sadStrict2DHop (s z) = sadStrict2DHop 0 +
        s z • (sadP0.smulRight !₂[(6 : ℝ), 0] + sadP1.smulRight !₂[(0 : ℝ), 6]) := fun z => by
      ext w i; fin_cases i <;> simp [sadStrict2DHop, sadP0, sadP1, PiLp.proj_apply] <;> ring
    simp_rw [hsplit]
    rw [empAvg_def, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_smul, hs_sum,
      zero_smul, add_zero, hD_card, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (by norm_num), one_smul]
  have heig_v : hessianOperator (batchLoss L D) θ v = lam • v := by
    rw [hHbar]; ext i; fin_cases i <;> simp [sadStrict2DHop, v, lam, sadP0, sadP1, PiLp.proj_apply]
  have heig_orth : hessianOperator (batchLoss L D) θ !₂[0, 1] = (2 : ℝ) • !₂[0, 1] := by
    rw [hHbar]; ext i; fin_cases i <;> simp [sadStrict2DHop, sadP0, sadP1, PiLp.proj_apply]
  have hu_eq : u = 36 := by
    dsimp only [u]
    simp_rw [(hL_calc _).2.1 θ, (hL_calc _).2.2 θ]
    have hterm : ∀ z ∈ D, ⟪v, sadStrict2DHop (s z)
        !₂[(-1 + 6 * s z) * θ 0 + 6 * s z, (2 + 6 * s z) * θ 1 + 6 * s z]⟫ =
        -6 * s z + 36 := fun z _ => by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, v, θ, sadStrict2DHop, add_apply, ContinuousLinearMap.smulRight_apply,
        sadP0, sadP1, PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
        conj_trivial, smul_eq_mul, mul_zero, zero_add, add_zero, mul_one]
      calc (6 * s z) * (-1 + 6 * s z)
          = -6 * s z + 36 * s z ^ 2 := by ring
        _ = -6 * s z + 36 := by rw [hs_sq z]; ring
    rw [empAvg_def, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      ← Finset.mul_sum, hs_sum, mul_zero, zero_add, hD_card, nsmul_eq_mul]
    norm_num
  have hpbound : paperBound < 0 := by
    have hc_eq : c = 1 / 2 := by norm_num [c, η, k]
    have hu_abs : |u| = 36 := by rw [hu_eq]; norm_num
    have hnum_eq : Real.log η + Real.log |u| + 2 * Real.log c - Real.log b =
        Real.log (9 / 8) := by
      rw [hc_eq, hu_abs]
      have h1 : Real.log (1 / 4 : ℝ) + Real.log 36 = Real.log 9 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h2 : 2 * Real.log (1 / 2 : ℝ) = Real.log (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
      have h3 : Real.log (9 : ℝ) + Real.log (1 / 4) = Real.log (9 / 4) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h4 : Real.log (9 / 4 : ℝ) - Real.log (2 : ℝ) = Real.log (9 / 8) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      dsimp only [η, b]
      norm_num
      linarith
    have hlog_pos : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
    have hden_neg : c * lam < 0 := by rw [hc_eq]; norm_num [lam]
    dsimp only [paperBound]
    rw [hnum_eq]
    exact div_neg_of_pos_of_neg (by linarith) hden_neg
  have hstep_coord : ∀ (S : Finset ℕ) (x : sadE2),
      sgdStep L η S x =
        !₂[sgdStep (sadStrict1D (-1)) η S (x 0), sgdStep (sadStrict1D 2) η S (x 1)] :=
    fun S x => by
      rw [sgdStep_def, sgdStep_def, sgdStep_def,
        gradient_batchLoss L S x fun z _ => (hL_calc z).1.differentiable (by norm_num) x,
        gradient_batchLoss (sadStrict1D (-1)) S (x 0)
          fun z _ => (hc0.1 z).1.differentiable (by norm_num) (x 0),
        gradient_batchLoss (sadStrict1D 2) S (x 1)
          fun z _ => (hc1.1 z).1.differentiable (by norm_num) (x 1)]
      ext i; fin_cases i
      · dsimp
        have hlin := empAvg_linear_apply sadP0.toLinearMap S (fun z => gradient (L z) x)
        simp only [ContinuousLinearMap.coe_coe, sadP0, PiLp.proj_apply] at hlin
        rw [hlin]
        congr 2
        rw [empAvg_def, empAvg_def]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        simp [(hL_calc z).2.1 x, (hc0.1 z).2.1 (x 0), hs_eq]
      · dsimp
        have hlin := empAvg_linear_apply sadP1.toLinearMap S (fun z => gradient (L z) x)
        simp only [ContinuousLinearMap.coe_coe, sadP1, PiLp.proj_apply] at hlin
        rw [hlin]
        congr 2
        rw [empAvg_def, empAvg_def]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        simp [(hL_calc z).2.1 x, (hc1.1 z).2.1 (x 1), hs_eq]
  have hepoch_coord : ∀ B : Fin 2 → Finset ℕ,
      sgdEpoch L η B θ =
        !₂[sgdEpoch (sadStrict1D (-1)) η B 0, sgdEpoch (sadStrict1D 2) η B 0] := fun B => by
    rw [sgdEpoch_def, sgdEpoch_def, sgdEpoch_def,
      Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero,
      Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero,
      Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero]
    change sgdStep L η (B 1) (sgdStep L η (B 0) θ) = _
    rw [hstep_coord (B 0) θ, hstep_coord (B 1)]
    simp [θ]
  have hiter1 : wrEpochIter L η D k b 1 θ = !₂[-(3 / 4), -(3 / 4)] := by
    rw [wrEpochIter_succ, wrEpochIter_zero]
    ext i; fin_cases i
    · dsimp
      have hlin := wrExpectation_linear_apply sadP0.toLinearMap D k b (fun B => sgdEpoch L η B θ)
      simp only [ContinuousLinearMap.coe_coe, sadP0, PiLp.proj_apply] at hlin
      rw [hlin]
      simp_rw [hepoch_coord]
      exact hc0.2.2.2.2.2
    · dsimp
      have hlin := wrExpectation_linear_apply sadP1.toLinearMap D k b (fun B => sgdEpoch L η B θ)
      simp only [ContinuousLinearMap.coe_coe, sadP1, PiLp.proj_apply] at hlin
      rw [hlin]
      simp_rw [hepoch_coord]
      exact hc1.2.2.2.2.2
  have hloss_iter1 : batchLoss L D (wrEpochIter L η D k b 1 θ) = 9 / 32 := by
    rw [hiter1, hbatch]
    norm_num
  have hloss0 : batchLoss L D θ = 0 := by rw [hbatch]; simp [θ]
  have hexp_loss : wrExpectation D k b (fun B => batchLoss L D (sgdEpoch L η B θ)) = 129 / 128 := by
    have hcube : ∀ B ∈ withoutReplacementSchedules D 2 2,
        (empAvg (B 0) sadStrictSign) ^ 3 = empAvg (B 0) sadStrictSign := fun B hB => by
      have hB0_card : (B 0).card = 2 := ((mem_withoutReplacementSchedules.mp hB).1 0).2
      obtain ⟨z₁, z₂, hz_ne, hB0_eq⟩ := Finset.card_eq_two.mp hB0_card
      have havg : empAvg (B 0) sadStrictSign =
          (2 : ℝ)⁻¹ * (sadStrictSign z₁ + sadStrictSign z₂) := by
        rw [empAvg_def, hB0_eq, Finset.card_pair hz_ne, Finset.sum_pair hz_ne, smul_eq_mul]
        norm_num
      have hpoly : ((2 : ℝ)⁻¹ * (sadStrictSign z₁ + sadStrictSign z₂)) ^ 3 -
          (2 : ℝ)⁻¹ * (sadStrictSign z₁ + sadStrictSign z₂) =
          (8 : ℝ)⁻¹ * ((sadStrictSign z₁ ^ 2 - 1) * (sadStrictSign z₁ + 3 * sadStrictSign z₂) +
            (sadStrictSign z₂ ^ 2 - 1) * (3 * sadStrictSign z₁ + sadStrictSign z₂)) := by ring
      have h1 : sadStrictSign z₁ ^ 2 = 1 := hs_sq z₁
      have h2 : sadStrictSign z₂ ^ 2 = 1 := hs_sq z₂
      rw [h1, h2] at hpoly
      rw [havg]
      linarith
    have hloss_B : ∀ B ∈ withoutReplacementSchedules D 2 2,
        batchLoss L D (sgdEpoch L η B θ) =
          (-(135 / 32 : ℝ)) • empAvg (B 0) sadStrictSign +
            (387 / 128 : ℝ) • (empAvg (B 0) sadStrictSign) ^ 2 := fun B hB => by
      rw [hepoch_coord B, hbatch]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      have he0 := hc0.2.2.1 B hB
      have he1 := hc1.2.2.1 B hB
      dsimp only [η]
      rw [he0, he1]
      have hc3 := hcube B hB
      have hc4 : (empAvg (B 0) sadStrictSign) ^ 4 = (empAvg (B 0) sadStrictSign) ^ 2 := by
        calc (empAvg (B 0) sadStrictSign) ^ 4
            = empAvg (B 0) sadStrictSign * (empAvg (B 0) sadStrictSign) ^ 3 := by ring
          _ = empAvg (B 0) sadStrictSign * empAvg (B 0) sadStrictSign := by rw [hc3]
          _ = (empAvg (B 0) sadStrictSign) ^ 2 := by ring
      linear_combination (-(27 / 32 : ℝ) - 27 / 8) * hc3 + (-(81 / 32 : ℝ) + 81 / 16) * hc4
    have hcongr : wrExpectation D k b (fun B => batchLoss L D (sgdEpoch L η B θ)) =
        wrExpectation D 2 2 (fun B =>
          (-(135 / 32 : ℝ)) • empAvg (B 0) sadStrictSign +
            (387 / 128 : ℝ) • (empAvg (B 0) sadStrictSign) ^ 2) := by
      dsimp only [k, b]
      rw [wrExpectation_def, empAvg_def, wrExpectation_def, empAvg_def]
      congr 1
      exact Finset.sum_congr rfl hloss_B
    rw [hcongr, wrExpectation_add, wrExpectation_smul, wrExpectation_smul,
      hc0.2.2.2.1, hc0.2.2.2.2.1]
    norm_num
  refine ⟨⟨by decide, by norm_num [c, η, k], by norm_num [c, η, k]⟩,
    ⟨hv_norm, hg0, heig_v, heig_orth⟩,
    ⟨hu_eq, hpbound, by linarith⟩,
    hiter1, hloss_iter1, by rw [hloss0, hloss_iter1]; norm_num,
    hexp_loss, by rw [hloss0, hexp_loss]; norm_num⟩

/-- 1D strict-saddle family counterexample to `prop:strict_saddles` at `m = 1` full epoch: for
`D = {0, 1, 2, 3}`, `k = 2, b = 2`, `η = 1/4` (`c = 1/2 < 1`), and any `lam < 0`, omitting `|lam|`
inside the logarithm makes `paperBound = 4 ln(9/8) / lam < 0 < 1`, whereas after `m = 1` full epoch
`wrEpochIter` lands at `-3/4` with loss decrease `(9/32) * (-lam) → 0` as `lam → 0⁻` (rather than an
`Ω(1)` decrease). -/
theorem prop_strict_saddles_small_eig_counterexample {lam : ℝ} (hlam : lam < 0) :
    let D : Finset ℕ := {0, 1, 2, 3}
    let s : ℕ → ℝ := fun z => if z < 2 then 1 else -1
    let L : ℕ → ℝ → ℝ := fun z t => (1 / 2 : ℝ) * (lam + 6 * s z) * t ^ 2 + 6 * s z * t
    let η : ℝ := 1 / 4
    let k : ℕ := 2
    let b : ℕ := 2
    let c : ℝ := η * k
    let u := empAvg D fun z => ⟪(1 : ℝ), hessianOperator (L z) 0 (gradient (L z) 0)⟫
    let paperBound := 2 * (Real.log η + Real.log |u| + 2 * Real.log c - Real.log b) / (c * lam)
    gradient (batchLoss L D) 0 = 0 ∧
      hessianOperator (batchLoss L D) 0 1 = lam • (1 : ℝ) ∧
      u = 36 ∧
      paperBound < (1 : ℝ) ∧
      wrEpochIter L η D k b 1 0 = -(3 / 4) ∧
      batchLoss L D 0 - batchLoss L D (wrEpochIter L η D k b 1 0) = (9 / 32 : ℝ) * (-lam) := by
  intro D s L η k b c u paperBound
  have hD_card : D.card = 4 := by decide
  have hL_eq : L = sadStrict1D lam := rfl
  have hc := sadStrict1D_calc lam
  have hs_sum : ∑ z ∈ D, s z = 0 := by
    dsimp only [D]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp [s]
  have hs_sq : ∀ z, s z ^ 2 = 1 := fun z => by dsimp only [s]; split_ifs <;> norm_num
  have hg0 : gradient (batchLoss L D) 0 = 0 := by
    have hfun : batchLoss L D = fun t => (1 / 2 : ℝ) * lam * t ^ 2 := funext hc.2.1
    have hd : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * lam * t ^ 2) 0 0 := by
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * (0 : ℝ)) 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      convert h2.const_mul ((1 / 2 : ℝ) * lam) using 1
      ring
    rw [hfun, gradient_eq_deriv', hd.deriv]
  have hH0 : hessianOperator (batchLoss L D) 0 1 = lam • (1 : ℝ) := by
    rw [hL_eq, hessian_batchLoss (sadStrict1D lam) D 0 fun z _ => (hc.1 z).1.contDiffAt]
    simp only [empAvg_def, hD_card, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    simp_rw [(hc.1 _).2.2 0]
    have hs_eq : sadStrictSign = s := rfl
    simp only [hs_eq, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one, Finset.sum_add_distrib,
      Finset.sum_const, hD_card, nsmul_eq_mul, ← Finset.mul_sum, hs_sum, mul_zero, add_zero]
    ring
  have hu_eq : u = 36 := by
    dsimp only [u]
    rw [hL_eq]
    simp_rw [(hc.1 _).2.1 0, (hc.1 _).2.2 0]
    have hs_eq : sadStrictSign = s := rfl
    simp only [hs_eq, mul_zero, zero_add, smul_apply, one_apply_eq_self, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    have hterm : ∀ z ∈ D, (lam + 6 * s z) * (6 * s z) * 1 = 6 * lam * s z + 36 := fun z _ => by
      calc (lam + 6 * s z) * (6 * s z) * 1
          = 6 * lam * s z + 36 * s z ^ 2 := by ring
        _ = 6 * lam * s z + 36 := by rw [hs_sq z]; ring
    rw [empAvg_def, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      ← Finset.mul_sum, hs_sum, mul_zero, zero_add, hD_card, nsmul_eq_mul]
    norm_num
  have hpbound : paperBound < 1 := by
    have hc_eq : c = 1 / 2 := by norm_num [c, η, k]
    have hu_abs : |u| = 36 := by rw [hu_eq]; norm_num
    have hnum_eq : Real.log η + Real.log |u| + 2 * Real.log c - Real.log b =
        Real.log (9 / 8) := by
      rw [hc_eq, hu_abs]
      have h1 : Real.log (1 / 4 : ℝ) + Real.log 36 = Real.log 9 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h2 : 2 * Real.log (1 / 2 : ℝ) = Real.log (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
      have h3 : Real.log (9 : ℝ) + Real.log (1 / 4) = Real.log (9 / 4) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h4 : Real.log (9 / 4 : ℝ) - Real.log (2 : ℝ) = Real.log (9 / 8) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      dsimp only [η, b]
      norm_num
      linarith
    have hlog_pos : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
    have hden_neg : c * lam < 0 := by rw [hc_eq]; linarith
    have hneg : paperBound < 0 := by
      dsimp only [paperBound]; rw [hnum_eq]; exact div_neg_of_pos_of_neg (by linarith) hden_neg
    linarith
  have hiter1 : wrEpochIter L η D k b 1 0 = -(3 / 4) := by
    rw [wrEpochIter_succ, wrEpochIter_zero, hL_eq]
    exact hc.2.2.2.2.2
  have hdec : batchLoss L D 0 - batchLoss L D (wrEpochIter L η D k b 1 0) =
      (9 / 32 : ℝ) * (-lam) := by
    rw [hiter1, hL_eq, hc.2.1 0, hc.2.1 (-(3 / 4))]
    ring
  exact ⟨hg0, hH0, hu_eq, hpbound, hiter1, hdec⟩

/-- Repaired high-order flat saddle escape (`prop:saddles`) on any real Hilbert space `E`: at a
stationary point `θ` (`∇L(D, θ) = 0`) with unit kernel direction `v ∈ ker(∇²L(D, θ))` satisfying
`hcomm`, when `u = empAvg D (fun z => ⟪v, ∇²L(z, θ) ∇L(z, θ)⟫) < 0` aligns `biasMainSum` with the
order-`p` escaping ray `+v` (`deriv^[p] (s ↦ batchLoss L D (θ + s • v)) 0 < 0`), for every radius
`r > 0` (in particular `r = 1`, giving the order-independent epoch threshold
`2(|D| - 1) / (η² k (k - 1) |u|)`), `m` epochs push `linearizedBiasEpochIter` past `r` along `v`
and strictly decrease `batchLoss L D` by at least
`(-deriv^[p] (s ↦ batchLoss L D (θ + s • v)) 0 / p!) * r^p`. -/
theorem prop_saddles_repaired (L : Z → E → ℝ) (D : Finset Z) (hD : 2 ≤ D.card)
    {k : ℕ} (hk : 2 ≤ k) {η : ℝ} (hη : η ≠ 0) (θ v : E)
    (hL : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) θ)
    (hstat : gradient (batchLoss L D) θ = 0)
    (hv_ker : hessianOperator (batchLoss L D) θ v = 0)
    (hcomm : ∀ z ∈ D, hessianOperator (batchLoss L D) θ (hessianOperator (L z) θ v) = 0)
    (hu_neg : empAvg D (fun z => ⟪v, hessianOperator (L z) θ (gradient (L z) θ)⟫) < 0)
    (halign : biasMainSum L η D k θ = ⟪biasMainSum L η D k θ, v⟫ • v)
    {p : ℕ} (hp : 1 ≤ p)
    (hesc_neg : deriv^[p] (fun s : ℝ => batchLoss L D (θ + s • v)) 0 < 0)
    (hesc_le : ∀ t : ℝ, 0 ≤ t →
      batchLoss L D (θ + t • v) ≤
        batchLoss L D θ +
          (deriv^[p] (fun s : ℝ => batchLoss L D (θ + s • v)) 0 / (p.factorial : ℝ)) * t ^ p) :
    let u := empAvg D fun z => ⟪v, hessianOperator (L z) θ (gradient (L z) θ)⟫
    let c_p := -deriv^[p] (fun s : ℝ => batchLoss L D (θ + s • v)) 0 / (p.factorial : ℝ)
    0 < c_p ∧
      ∀ r : ℝ, 0 < r → ∀ m : ℕ,
        2 * r * ((D.card : ℝ) - 1) / (η ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * |u|) < (m : ℝ) →
          r < ⟪linearizedBiasEpochIter L η D k θ m - θ, v⟫ ∧
            batchLoss L D (linearizedBiasEpochIter L η D k θ m) <
              batchLoss L D θ - c_p * r ^ p := by
  intro u c_p
  have hfac_pos : (0 : ℝ) < p.factorial := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hcp_pos : 0 < c_p := div_pos (neg_pos.mpr hesc_neg) hfac_pos
  refine ⟨hcp_pos, fun r hr m hm => ?_⟩
  have hch : (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hnat := Nat.choose_two_right k
    have h2 : (2 * Nat.choose k 2 : ℕ) = k * (k - 1) := by
      rw [hnat]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    have hcast : (2 : ℝ) * (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have hk1 : 1 ≤ k := by omega
      have hcast' : (2 * Nat.choose k 2 : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast [hk1] at hcast'
      exact hcast'
    linarith
  have hn1 : (0 : ℝ) < (D.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D.card := by exact_mod_cast hD
    linarith
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hu_abs : |u| = -u := abs_of_neg hu_neg
  have hu_pos : 0 < |u| := by rw [hu_abs]; linarith
  have hden : 0 < η ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * |u| :=
    mul_pos (mul_pos (mul_pos (sq_pos_iff.mpr hη) hk0) hk1) hu_pos
  have hmul : 2 * r * ((D.card : ℝ) - 1) <
      (m : ℝ) * (η ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * |u|) := (div_lt_iff₀ hden).mp hm
  have hker := inner_biasMainSum_ker_repaired L η D k θ v hL hstat hv_ker hcomm
  dsimp only at hker
  have heig0 : hessianOperator (batchLoss L D) θ v = (0 : ℝ) • v := by simp [hv_ker]
  have horbit := inner_linearizedBiasEpochIter_eigenvector L η D k θ v hL heig0 m
  rw [mul_zero, sub_zero, one_pow, geomLinearizedOrbit_one] at horbit
  have hdisp_eq : ⟪linearizedBiasEpochIter L η D k θ m - θ, v⟫ =
      (m : ℝ) * (((D.card : ℝ) - 1)⁻¹ * η ^ 2 * (Nat.choose k 2 : ℝ) * |u|) := by
    rw [horbit, hker, hu_abs]
    ring
  have hr_lt : r < ⟪linearizedBiasEpochIter L η D k θ m - θ, v⟫ := by
    rw [hdisp_eq, hch]
    have hdiv : r < (m : ℝ) * (η ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * |u|) /
        (2 * ((D.card : ℝ) - 1)) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    refine hdiv.trans_eq ?_
    field_simp [hn1.ne']
  refine ⟨hr_lt, ?_⟩
  let t_m := ⟪linearizedBiasEpochIter L η D k θ m - θ, v⟫
  have htm_pos : 0 < t_m := hr.trans hr_lt
  have hiter_eq : linearizedBiasEpochIter L η D k θ m = θ + t_m • v := by
    have hsm := linearizedBiasEpochIter_eq_of_biasMainSum_smul L η D k θ v heig0 halign m
    rw [mul_zero, sub_zero, one_pow, geomLinearizedOrbit_one] at hsm
    rwa [← horbit] at hsm
  have hpow_lt : r ^ p < t_m ^ p := pow_lt_pow_left₀ hr_lt hr.le (by omega)
  have hesc_m := hesc_le t_m htm_pos.le
  have hc_rew : (deriv^[p] (fun s : ℝ => batchLoss L D (θ + s • v)) 0 / (p.factorial : ℝ)) *
      t_m ^ p = -(c_p * t_m ^ p) := by
    dsimp [c_p]; ring
  rw [hc_rew] at hesc_m
  rw [hiter_eq]
  have hmul_cp : c_p * r ^ p < c_p * t_m ^ p := mul_lt_mul_of_pos_left hpow_lt hcp_pos
  linarith

/-- Counterexample to `prop:saddles`: for the 1D cubic saddle `L(z, θ) = (1/6) θ³ + (1/2) h_z θ² +
g_z θ` with `D = {0, 1, 2, 3}`, `h = (1, 1, -1, -1)`, `g = (-1, -1, 1, 1)`, `k = 2, b = 2, η = 1`:
`θ = 0` is a degenerate stationary point (`∇L(0) = 0, ∇²L(0) = 0`), `v = -1` is the escaping
direction, `u = empAvg D (h_z g_z) = -1 ≠ 0`, yet `biasMainSum = +1/3 > 0` AND every
without-replacement schedule ends at `sgdEpoch L η B 0 ∈ {0, 1/2}` (`E[θ_2^{SGD}] = 1/6 > 0`),
strictly increasing the full-batch loss `batchLoss L D (sgdEpoch L 1 B 0) ≥ 0 = batchLoss L D 0`
rather than decreasing it. -/
theorem prop_saddles_counterexample :
    let h : ℕ → ℝ := fun z => if z < 2 then 1 else -1
    let g : ℕ → ℝ := fun z => if z < 2 then -1 else 1
    let L : ℕ → ℝ → ℝ := fun z θ => (1 / 6 : ℝ) * θ ^ 3 + (1 / 2 : ℝ) * h z * θ ^ 2 + g z * θ
    let D : Finset ℕ := {0, 1, 2, 3}
    let η : ℝ := 1
    let k : ℕ := 2
    let b : ℕ := 2
    (∀ θ, batchLoss L D θ = (1 / 6 : ℝ) * θ ^ 3) ∧
      gradient (batchLoss L D) 0 = 0 ∧
      hessianOperator (batchLoss L D) 0 = 0 ∧
      empAvg D (fun z => ⟪(1 : ℝ), hessianOperator (L z) 0 (gradient (L z) 0)⟫) = -1 ∧
      biasMainSum L η D k 0 = 1 / 3 ∧
      0 < wrExpectation D k b (fun B => sgdEpoch L η B 0) ∧
      ∀ B ∈ withoutReplacementSchedules D k b,
        batchLoss L D 0 ≤ batchLoss L D (sgdEpoch L η B 0) := by
  intro h g L D η k b
  have hD_card : D.card = 4 := by decide
  have heh : ∑ z ∈ D, h z = 0 := by
    dsimp only [D]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp [h]
  have heg : ∑ z ∈ D, g z = 0 := by
    dsimp only [D]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp [g]
  have hbatch : ∀ θ : ℝ, batchLoss L D θ = (1 / 6 : ℝ) * θ ^ 3 := fun θ => by
    simp only [batchLoss_def, empAvg_def, hD_card, L, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, heh, heg]
    ring
  have hL_diff : ∀ z θ, ContDiff ℝ 2 (L z) ∧
      gradient (L z) θ = (1 / 2 : ℝ) * θ ^ 2 + h z * θ + g z ∧
      hessianOperator (L z) θ = (θ + h z) • (1 : ℝ →L[ℝ] ℝ) := fun z θ => by
    have hc : ContDiff ℝ 2 (L z) :=
      ((contDiff_const.mul (contDiff_id.pow 3)).add
        (contDiff_const.mul (contDiff_id.pow 2))).add (contDiff_const.mul contDiff_id)
    have hgf : ∀ y : ℝ, gradient (L z) y = (1 / 2 : ℝ) * y ^ 2 + h z * y + g z := fun y => by
      have hd : HasDerivAt (L z) ((1 / 2 : ℝ) * y ^ 2 + h z * y + g z) y := by
        have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * y ^ 2) y := by simpa using hasDerivAt_pow 3 y
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
        convert ((h3.const_mul (1 / 6 : ℝ)).fun_add (h2.const_mul ((1 / 2 : ℝ) * h z))).fun_add
          ((hasDerivAt_id y).const_mul (g z)) using 1
        · ext x; simp [L]
        · ring
      rw [gradient_eq_deriv', hd.deriv]
    have hhs : hessianOperator (L z) θ = (θ + h z) • (1 : ℝ →L[ℝ] ℝ) := by
      have hd2 : HasDerivAt (fun y => (1 / 2 : ℝ) * y ^ 2 + h z * y + g z) (θ + h z) θ := by
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * θ) θ := by simpa using hasDerivAt_pow 2 θ
        convert ((h2.const_mul (1 / 2 : ℝ)).fun_add ((hasDerivAt_id θ).const_mul (h z))).fun_add
          (hasDerivAt_const θ (g z)) using 1
        · ext x; simp
        · ring
      ext
      rw [← fderiv_gradient,
        show gradient (L z) = fun y => (1 / 2 : ℝ) * y ^ 2 + h z * y + g z from funext hgf,
        hd2.hasFDerivAt.fderiv]
      simp [smul_eq_mul]
    exact ⟨hc, hgf θ, hhs⟩
  have hg0 : gradient (batchLoss L D) 0 = 0 := by
    have hfun : batchLoss L D = fun θ => (1 / 6 : ℝ) * θ ^ 3 := funext hbatch
    have hd : HasDerivAt (fun θ : ℝ => (1 / 6 : ℝ) * θ ^ 3) 0 0 := by
      have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * (0 : ℝ) ^ 2) 0 := by
        simpa using hasDerivAt_pow 3 (0 : ℝ)
      convert h3.const_mul (1 / 6 : ℝ) using 1
      ring
    rw [hfun, gradient_eq_deriv', hd.deriv]
  have hH0 : hessianOperator (batchLoss L D) 0 = 0 := by
    rw [hessian_batchLoss L D 0 fun z _ => (hL_diff z 0).1.contDiffAt]
    ext
    simp only [empAvg_def, hD_card, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply]
    simp_rw [(hL_diff _ 0).2.2]
    simp [heh]
  have hu : empAvg D (fun z => ⟪(1 : ℝ), hessianOperator (L z) 0 (gradient (L z) 0)⟫) = -1 := by
    simp_rw [(hL_diff _ 0).2.1, (hL_diff _ 0).2.2]
    simp only [empAvg_def, hD_card, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add, smul_apply, one_apply_eq_self, smul_eq_mul, RCLike.inner_apply,
      conj_trivial]
    dsimp only [D]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp [h, g]; norm_num
  have hbias := inner_biasMainSum_ker_repaired L η D k 0 (1 : ℝ)
    (fun z _ => (hL_diff z 0).1.contDiffAt) hg0 (by simp [hH0]) (fun z _ => by simp [hH0])
  rw [show ⟪biasMainSum L η D k 0, (1 : ℝ)⟫ = biasMainSum L η D k 0 by simp, hu, hD_card] at hbias
  have hbias_val : biasMainSum L η D k 0 = 1 / 3 := by
    rw [hbias]; norm_num [η, k]
  have hsgd_nonneg : ∀ B ∈ withoutReplacementSchedules D k b,
      sgdEpoch L η B 0 = (1 / 2 : ℝ) * (empAvg (B 0) g) ^ 2 := fun B hB => by
    have hBdisj := (mem_withoutReplacementSchedules.mp hB).2 (by decide : (0 : Fin 2) ≠ 1)
    have hB0_card : (B 0).card = 2 := (mem_withoutReplacementSchedules.mp hB).1 0 |>.2
    have hB1_card : (B 1).card = 2 := (mem_withoutReplacementSchedules.mp hB).1 1 |>.2
    have hB0_sub : B 0 ⊆ D := ((mem_withoutReplacementSchedules.mp hB).1 0).1
    have hB1_sub : B 1 ⊆ D := ((mem_withoutReplacementSchedules.mp hB).1 1).1
    have hunion : B 0 ∪ B 1 = D := Finset.eq_of_subset_of_card_le
      (Finset.union_subset hB0_sub hB1_sub) (by
        rw [Finset.card_union_of_disjoint hBdisj, hB0_card, hB1_card, hD_card])
    have hsum_g : empAvg (B 0) g + empAvg (B 1) g = 0 := by
      rw [empAvg_def, empAvg_def, hB0_card, hB1_card]
      have htot := Finset.sum_union hBdisj (f := g)
      rw [hunion, heg] at htot
      simp only [smul_eq_mul]
      linarith
    have hgh : ∀ z : ℕ, h z = -g z := fun z => by dsimp only [h, g]; split_ifs <;> norm_num
    have havg_h1 : empAvg (B 1) h = empAvg (B 0) g := by
      have hg1 : empAvg (B 1) g = -empAvg (B 0) g := by linarith
      rw [show empAvg (B 1) h = -empAvg (B 1) g from by
        simp_rw [empAvg_def, hgh, Finset.sum_neg_distrib, smul_neg]]
      linarith
    have hstep1 : sgdStep L η (B 0) 0 = -empAvg (B 0) g := by
      rw [sgdStep_def, gradient_batchLoss L (B 0) 0 fun z _ =>
        (hL_diff z 0).1.differentiable (by norm_num) 0]
      simp_rw [(hL_diff _ 0).2.1]
      simp [η]
    have hgrad2 : gradient (batchLoss L (B 1)) (-empAvg (B 0) g) =
        (1 / 2 : ℝ) * (-empAvg (B 0) g) ^ 2 + empAvg (B 1) h * (-empAvg (B 0) g) +
          empAvg (B 1) g := by
      rw [gradient_batchLoss L (B 1) _ fun z _ => (hL_diff z 0).1.differentiable (by norm_num) _]
      simp_rw [(hL_diff _ (-empAvg (B 0) g)).2.1]
      simp only [empAvg_def, hB1_card, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.sum_mul]
      ring
    have hg1 : empAvg (B 1) g = -empAvg (B 0) g := by linarith
    dsimp only [k] at B ⊢
    rw [sgdEpoch_def, Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero]
    change sgdStep L η (B 1) (sgdStep L η (B 0) 0) = _
    rw [hstep1, sgdStep_def, hgrad2, havg_h1, hg1]
    simp only [η, one_smul]
    ring
  have hloss_nonneg : ∀ B ∈ withoutReplacementSchedules D k b,
      batchLoss L D 0 ≤ batchLoss L D (sgdEpoch L η B 0) := fun B hB => by
    rw [hsgd_nonneg B hB, hbatch, hbatch]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hwr_pos : 0 < wrExpectation D k b (fun B => sgdEpoch L η B 0) := by
    have hS : (withoutReplacementSchedules D k b).Nonempty :=
      withoutReplacementSchedules_nonempty (by decide : k * b ≤ D.card)
    let B0 : Fin 2 → Finset ℕ := fun i => if i = 0 then {0, 1} else {2, 3}
    have hB0_mem : B0 ∈ withoutReplacementSchedules D k b :=
      mem_withoutReplacementSchedules.mpr ⟨fun i => by fin_cases i <;> decide,
        fun {i j} hij => by
          dsimp only [B0]
          fin_cases i <;> fin_cases j <;> simp only [Fin.isValue] at hij ⊢ <;>
            first | exact absurd rfl hij | decide⟩
    have hB0_pos : 0 < sgdEpoch L η B0 0 := by
      rw [hsgd_nonneg B0 hB0_mem]
      have hgB0 : empAvg (B0 0) g = -1 := by
        simp [B0, empAvg_def, g]; norm_num
      rw [hgB0]
      norm_num
    rw [wrExpectation_def, empAvg_def, smul_eq_mul]
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hS.card_pos)) ?_
    have hle : sgdEpoch L η B0 0 ≤ ∑ B ∈ withoutReplacementSchedules D k b, sgdEpoch L η B 0 :=
      Finset.single_le_sum (f := fun B => sgdEpoch L η B 0)
        (fun B hB => by rw [hsgd_nonneg B hB]; positivity) hB0_mem
    linarith
  exact ⟨hbatch, hg0, hH0, hu, hbias_val, hwr_pos, hloss_nonneg⟩

end Saddles

/-! ### Appendix B.6 tables (`tab:sad_1`–`tab:sad_4`) -/

section AppendixTables

/-- Repaired quadratic Taylor difference for `tab:sad_1` and `tab:sad_2`: for `L(x) = (1/2) λ x² +
g x`, `L(x + δ) - L(x) = (λ x + g) δ + (λ/2) δ²`, with coefficient `λ/2` rather than `3λ/2`;
even at `λ = 1, g = 0, x = 0, δ = 1`, `L(1) - L(0) = 1/2 ≠ 3/2`, and at `m = 2, θ₀ = 0, θ₁ = 1,
θ₂ = 2`, `tab:sad_2`'s `(3λ/2)(‖θ₁ - θ₀‖² + ‖θ₂ - θ₁‖²) = 3 ≠ 2 = L(2) - L(0)`. -/
theorem sad_table1_table2_repaired_and_counterexample (lam g x δ : ℝ) :
    let L : ℝ → ℝ := fun y => (1 / 2 : ℝ) * lam * y ^ 2 + g * y
    (L (x + δ) - L x = (lam * x + g) * δ + (lam / 2) * δ ^ 2) ∧
      ((fun y => (1 / 2 : ℝ) * y ^ 2) 1 - (fun y => (1 / 2 : ℝ) * y ^ 2) 0 = 1 / 2 ∧
        (3 * (1 : ℝ) / 2) * 1 ^ 2 = 3 / 2 ∧ (1 / 2 : ℝ) ≠ 3 / 2) ∧
      ((fun y => (1 / 2 : ℝ) * y ^ 2) 2 - (fun y => (1 / 2 : ℝ) * y ^ 2) 0 = 2 ∧
        (3 * (1 : ℝ) / 2) * ((1 - 0) ^ 2 + (2 - 1) ^ 2) = 3 ∧ (2 : ℝ) ≠ 3) := by
  refine ⟨by dsimp; ring, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-- Counterexample to the `(-2α)^{h - j}` term in `tab:sad_3`: for `L(x) = x⁴ / 24`, `i = 4, j =
3`, `α = 1/10, c = 1`, `θ₁ = -α, θ₂ = -2α - c(θ₁³ / 6)`, the exact third derivative difference
`(deriv^[3] L) θ₂ - (deriv^[3] L) 0 = -2α + c α³ / 6 = -1199/6000`, whereas `tab:sad_3`'s
expression `(1 + 2^{i - j}) (-α)^{i - j} / (i - j)! + ∑_{h=1}^{j-1} (-α)^{i - h} (-2α)^{h - j} /
(i - h)!` evaluates to `-79/240 ≠ -1199/6000` (with negative exponents `h - j < 0`). -/
theorem sad_table3_counterexample :
    let α : ℝ := 1 / 10
    let c : ℝ := 1
    let θ₁ : ℝ := -α
    let θ₂ : ℝ := -2 * α - c * (θ₁ ^ 3 / 6)
    let L : ℝ → ℝ := fun x => x ^ 4 / 24
    let tab3Expr : ℝ :=
      (1 + 2 ^ (4 - 3)) * ((-α) ^ (4 - 3) / (Nat.factorial (4 - 3) : ℝ)) +
        ∑ h ∈ Finset.Icc (1 : ℕ) 2,
          ((-α) ^ (4 - h) / (Nat.factorial (4 - h) : ℝ)) * (-2 * α) ^ ((h : ℤ) - 3)
    (deriv^[3] L) θ₂ - (deriv^[3] L) 0 = -(1199 / 6000) ∧
      tab3Expr = -(79 / 240) ∧
      (deriv^[3] L) θ₂ - (deriv^[3] L) 0 ≠ tab3Expr := by
  intro α c θ₁ θ₂ L tab3Expr
  have hd1 : deriv L = fun x => x ^ 3 / 6 := by
    ext x
    have h4 : HasDerivAt (fun y : ℝ => y ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
    have hd : HasDerivAt L (x ^ 3 / 6) x := by
      convert h4.const_mul (1 / 24 : ℝ) using 1
      · ext y; dsimp [L]; ring
      · ring
    exact hd.deriv
  have hd2 : deriv (fun x : ℝ => x ^ 3 / 6) = fun x => x ^ 2 / 2 := by
    ext x
    have h3 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    have hd : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x := by
      convert h3.const_mul (1 / 6 : ℝ) using 1
      · ext y; ring
      · ring
    exact hd.deriv
  have hd3 : deriv (fun x : ℝ => x ^ 2 / 2) = fun x => x := by
    ext x
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hd : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      convert h2.const_mul (1 / 2 : ℝ) using 1
      · ext y; ring
      · ring
    exact hd.deriv
  have hiter : deriv^[3] L = fun x => x := by
    change deriv (deriv (deriv L)) = fun x => x
    rw [hd1, hd2, hd3]
  have h1 : (deriv^[3] L) θ₂ - (deriv^[3] L) 0 = -(1199 / 6000) := by
    rw [hiter]
    dsimp [θ₂, θ₁, α, c]; norm_num
  have h2 : tab3Expr = -(79 / 240) := by
    dsimp [tab3Expr]
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} from by decide, Finset.sum_pair (by decide)]
    norm_num [α]
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Counterexample to the dangling index `j` in `tab:sad_4`'s `L(θ_t) - L` entry:
`(-α)^i ∑_{h=0}^i (∇^i L / h!) (1 + ∑_{l=2}^m (l-1)^{i-h} l^{h - j})` depends on the free index
`j` (differing between `j = 1` vs `j = 0` for `L(x) = x² / 2, i = 2, m = 2, α = 1`: `5 ≠ 15/2`,
and neither matches `L(-2α) - L(0) = 2`). -/
theorem sad_table4_counterexample :
    let tab4Expr (j : ℤ) : ℝ :=
      (-1 : ℝ) ^ 2 * ∑ h ∈ Finset.range 3, ((1 : ℝ) / (Nat.factorial h : ℝ)) *
        (1 + ((2 - 1 : ℝ) ^ (2 - h) * (2 : ℝ) ^ ((h : ℤ) - j)))
    tab4Expr 0 = 15 / 2 ∧
      tab4Expr 1 = 5 ∧
      (1 / 2 : ℝ) * (-2 : ℝ) ^ 2 = 2 ∧
      tab4Expr 1 ≠ tab4Expr 0 ∧
      tab4Expr 0 ≠ (1 / 2 : ℝ) * (-2 : ℝ) ^ 2 := by
  intro tab4Expr
  have hr3 : Finset.range 3 = {0, 1, 2} := by decide
  have h0 : tab4Expr 0 = 15 / 2 := by
    dsimp [tab4Expr]
    rw [hr3]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    norm_num
  have h1 : tab4Expr 1 = 5 := by
    dsimp [tab4Expr]
    rw [hr3]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    norm_num
  refine ⟨h0, h1, by norm_num, ?_, ?_⟩
  · rw [h0, h1]; norm_num
  · rw [h0]; norm_num

end AppendixTables

end Papers.arxiv_2312_16143
