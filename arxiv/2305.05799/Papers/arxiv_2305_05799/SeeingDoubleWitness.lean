module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Flynn, Vassilios A. Tsachouridis,
   Andreas Amann, "Seeing double with a multifunctional reservoir computer", arXiv:2305.05799,
   https://arxiv.org/abs/2305.05799. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.EchoState
public import Papers.arxiv_2305_05799.OrbitGeometry
public import Papers.arxiv_2305_05799.RidgeAndRC
public import Papers.arxiv_2305_05799.SeeingDouble

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2305_05799.SeeingDoubleTrapping
import Papers.arxiv_2305_05799.Witnesses

/-!
# Concrete Seeing-Double Coexisting Counter-Rotating Limit-Cycle Witness

This module completes the non-vacuity proof for the seeing-double criterion under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) for Flynn, Tsachouridis, and Amann,
*Seeing double with a multifunctional reservoir computer* (`arXiv:2305.05799`):

1. **Compact forward-trapping annulus (`sdKA`)**: proves that for the seven-neuron reservoir
   computer `(rcDecayRate, 32, sdM, sdWin, sdWout)` (with analytically constructed readout `sdWout`
   and input strength `σ = 32`) at complete overlap (`xcen = 0`), the compact annular trapping
   region `sdKA ⊆ unitCube 7` is strictly forward-invariant (`φ 1 '' sdKA ⊆ interior sdKA`),
   yielding a compact attracting set `sdSA ⊆ sdKA` via
   `isAttractingSet_iInter_nat_image_of_trapping`.
2. **Counter-rotating circular reconstruction (`witness_seeingDoubleSolution`)**: lifts the polar
   angle along an invariant trajectory in `sdSA` to prove Hausdorff distance `≤ 1 / 2` to
   `orbitCA 0`, establishes strictly positive projected angular momentum everywhere on `sdSA`,
   transfers all properties via the isometric involution `sdTau` to `sdSB = sdTau '' sdSA` with
   strictly negative projected angular momentum on `orbitCB 0`, and concludes
   `IsSeeingDoubleSolution`, `IsMultifunctionalRC`, and `¬ HasGlobalESP`.

## Source correspondence (`MAIN_rev2_2.tex`)

* Sec. III.A (lines 298–322), Appendix B.1 (lines 950–982): `witness_seeingDoubleSolution`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_05799

open Filter Finset Function Set Topology
open scoped Matrix NNReal

/-! ### 1. Scalar Hyperbolic Tangent Remainder Estimates -/

section TanhEstimates

private lemma abs_tanh_le_abs (z : ℝ) : |Real.tanh z| ≤ |z| := by
  wlog hz : 0 ≤ z generalizing z
  · simpa [Real.tanh_neg, abs_neg] using this (-z) (by linarith)
  rw [abs_of_nonneg (Real.tanh_nonneg hz), abs_of_nonneg hz]
  let f : ℝ → ℝ := fun x ↦ x - Real.tanh x
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_id.sub Real.continuous_tanh).continuousOn
      (fun x _ ↦
        ((hasDerivAt_id x).sub (Real.hasDerivAt_tanh x)).differentiableAt.differentiableWithinAt)
      fun x _ ↦ ?_
    have hd : HasDerivAt f (1 - 1 / Real.cosh x ^ 2) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_tanh x)
    rw [hd.deriv]
    have h1 : 1 / Real.cosh x ^ 2 ≤ 1 := by
      rw [one_div, inv_le_one₀ (by positivity)]; exact one_le_pow₀ (Real.one_le_cosh x)
    linarith
  have h0 : f 0 ≤ f z := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  dsimp [f] at h0; simp only [Real.tanh_zero, sub_zero] at h0; linarith

private lemma tanh_ge_sub_cubic_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    z - z ^ 3 / 3 ≤ Real.tanh z := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 / 3 - (x - Real.tanh x)
  have hf_cont : Continuous f :=
    ((continuous_pow 3).div_const 3).sub (continuous_id.sub Real.continuous_tanh)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (x ^ 2 - Real.tanh x ^ 2) x := fun x ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (x ^ 2) x := by
      simpa [mul_comm] using ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ s - Real.tanh s) (1 - 1 / Real.cosh x ^ 2) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_tanh x)
    refine (hd1.sub hd2).congr_deriv ?_
    have hsq := Real.one_sub_tanh_sq x; linarith
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont.continuousOn
      (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hf_deriv x).deriv]
    have hx0 : 0 ≤ x := interior_subset hx
    have h1 := Real.tanh_nonneg hx0
    have h2 : Real.tanh x ≤ x := by
      have habs := abs_tanh_le_abs x
      rwa [abs_of_nonneg h1, abs_of_nonneg hx0] at habs
    nlinarith
  have hle : 0 ≤ f z := by
    simpa [f, Real.tanh_zero] using hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  dsimp [f] at hle; linarith

private lemma abs_tanh_sub_cubic_le (z : ℝ) :
    |Real.tanh z - (z - z ^ 3 / 3)| ≤ (2 / 15 : ℝ) * |z| ^ 5 := by
  wlog hz : 0 ≤ z generalizing z
  · have h := this (-z) (by linarith)
    have heq : Real.tanh z - (z - z ^ 3 / 3) =
        -(Real.tanh (-z) - (-z - (-z) ^ 3 / 3)) := by rw [Real.tanh_neg]; ring
    rw [heq, abs_neg, ← abs_neg z]; exact h
  rw [abs_of_nonneg hz]
  have hlo := tanh_ge_sub_cubic_of_nonneg hz
  let h : ℝ → ℝ := fun x ↦ (2 / 15 : ℝ) * x ^ 5 - (Real.tanh x - (x - x ^ 3 / 3))
  have hh_cont : Continuous h :=
    (continuous_const.mul (continuous_pow 5)).sub
      (Real.continuous_tanh.sub (continuous_id.sub ((continuous_pow 3).div_const 3)))
  have hh_deriv : ∀ x : ℝ, HasDerivAt h ((2 / 3 : ℝ) * x ^ 4 - (x ^ 2 - Real.tanh x ^ 2)) x :=
      fun x ↦ by
    have hd5 : HasDerivAt (fun s : ℝ ↦ (2 / 15 : ℝ) * s ^ 5) ((2 / 3 : ℝ) * x ^ 4) x :=
      ((hasDerivAt_pow 5 x).const_mul (2 / 15 : ℝ)).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (x ^ 2) x :=
      ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
    have hdt := (Real.hasDerivAt_tanh x).sub ((hasDerivAt_id x).sub hd3)
    refine (hd5.sub hdt).congr_deriv ?_
    have hsq := Real.one_sub_tanh_sq x; linarith
  have hh_mono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hh_cont.continuousOn
      (fun x _ ↦ (hh_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hh_deriv x).deriv]
    have hx0 : 0 ≤ x := interior_subset hx
    have ht0 := Real.tanh_nonneg hx0
    have htx : Real.tanh x ≤ x := by
      have habs := abs_tanh_le_abs x
      rwa [abs_of_nonneg ht0, abs_of_nonneg hx0] at habs
    have hcub := tanh_ge_sub_cubic_of_nonneg hx0
    have hprod : (x - Real.tanh x) * (x + Real.tanh x) ≤ (x ^ 3 / 3) * (2 * x) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    nlinarith
  have hge : 0 ≤ h z := by
    simpa [h, Real.tanh_zero] using hh_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  rw [abs_of_nonneg (by linarith)]
  dsimp [h] at hge; linarith

private lemma abs_tanh_sub_tanh_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.tanh a), abs_sub_comm a]; exact this b a (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun z ↦ 1 / Real.cosh z ^ 2) hlt
      Real.continuous_tanh.continuousOn (fun z _ ↦ Real.hasDerivAt_tanh z)
    have hle : 1 / Real.cosh c ^ 2 ≤ 1 := by
      rw [one_div, inv_le_one₀ (by positivity)]; exact one_le_pow₀ (Real.one_le_cosh c)
    have hs : Real.tanh b - Real.tanh a = (1 / Real.cosh c ^ 2) * (b - a) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [abs_sub_comm (Real.tanh a), abs_sub_comm a, hs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (abs_nonneg _) hle

private lemma abs_tanh_sub_tanh_le_neg_three {a b : ℝ} (ha : a ≤ -3) (hb : b ≤ -3) :
    |Real.tanh a - Real.tanh b| ≤ (1 / 25 : ℝ) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.tanh a), abs_sub_comm a]; exact this hb ha (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh
      (fun z ↦ 1 / Real.cosh z ^ 2) hlt Real.continuous_tanh.continuousOn
      (fun z _ ↦ Real.hasDerivAt_tanh z)
    have hc_le : 3 ≤ -c := by linarith [hc_mem.2]
    have hexp1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp3 : (10 : ℝ) < Real.exp 3 := by
      have hp : (5 / 2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by simp [← Real.exp_nat_mul]
      linarith
    have hexp_c : Real.exp 3 ≤ Real.exp (-c) := Real.exp_le_exp.mpr hc_le
    have hcosh : (5 : ℝ) ≤ Real.cosh c := by
      rw [Real.cosh_eq]
      have hpos : 0 < Real.exp c := Real.exp_pos c
      linarith
    have hsech : 1 / Real.cosh c ^ 2 ≤ 1 / 25 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hs : Real.tanh b - Real.tanh a = (1 / Real.cosh c ^ 2) * (b - a) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [abs_sub_comm (Real.tanh a), abs_sub_comm a, hs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hsech (abs_nonneg _)

end TanhEstimates

/-! ### 2. Switch Tolerance, Continuous Linear Projections, and Field Estimates -/

section FieldEstimates

private noncomputable def sdDeltaS : ℝ :=
  min ((1 / 10 : ℝ) ^ 7) (min ((1 - sdBistableRoot) / 2) ((sdBistableRoot - 3 / 4) / 2))

private lemma sdDeltaS_spec :
    0 < sdDeltaS ∧ sdDeltaS ≤ (1 / 10 : ℝ) ^ 7 ∧
      3 / 4 < sdBistableRoot - sdDeltaS ∧ sdBistableRoot + sdDeltaS < 1 := by
  obtain ⟨hlo, hhi, -⟩ := sdBistableRoot_spec
  have h1 : sdDeltaS ≤ (1 / 10 : ℝ) ^ 7 := min_le_left _ _
  have h2 : sdDeltaS ≤ (1 - sdBistableRoot) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : sdDeltaS ≤ (sdBistableRoot - 3 / 4) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨lt_min (by norm_num) (lt_min (by linarith) (by linarith)), h1, by linarith, by linarith⟩

private noncomputable def sdXACLM : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ :=
  (1 / 3 : ℝ) • ((2 : ℝ) • EuclideanSpace.proj 0 - EuclideanSpace.proj 1 - EuclideanSpace.proj 2)

private noncomputable def sdYACLM : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ :=
  (1 / Real.sqrt 3) • (EuclideanSpace.proj 1 - EuclideanSpace.proj 2)

private noncomputable def sdXBCLM : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ :=
  (1 / 3 : ℝ) • ((2 : ℝ) • EuclideanSpace.proj 3 - EuclideanSpace.proj 4 - EuclideanSpace.proj 5)

private noncomputable def sdYBCLM : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ :=
  (1 / Real.sqrt 3) • (EuclideanSpace.proj 5 - EuclideanSpace.proj 4)

private lemma sdXACLM_apply (r : EuclideanSpace ℝ (Fin 7)) : sdXACLM r = sdXA r := by
  simp [sdXACLM, sdXA_def]; ring

private lemma sdYACLM_apply (r : EuclideanSpace ℝ (Fin 7)) : sdYACLM r = sdYA r := by
  simp [sdYACLM, sdYA_def]; ring

private lemma sdXBCLM_apply (r : EuclideanSpace ℝ (Fin 7)) : sdXBCLM r = sdXB r := by
  simp [sdXBCLM, sdXB_def]; ring

private lemma sdYBCLM_apply (r : EuclideanSpace ℝ (Fin 7)) : sdYBCLM r = sdYB r := by
  simp [sdYBCLM, sdYB_def]; ring

private lemma continuous_sdXA : Continuous sdXA := by
  rw [← funext sdXACLM_apply]; exact sdXACLM.continuous

private lemma continuous_sdYA : Continuous sdYA := by
  rw [← funext sdYACLM_apply]; exact sdYACLM.continuous

private lemma continuous_sdXB : Continuous sdXB := by
  rw [← funext sdXBCLM_apply]; exact sdXBCLM.continuous

private lemma continuous_sdYB : Continuous sdYB := by
  rw [← funext sdYBCLM_apply]; exact sdYBCLM.continuous

private noncomputable abbrev sdField : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7) :=
  closedLoopField rcDecayRate 32 sdM sdWin sdWout

private noncomputable abbrev sdFlow : Flow ℝ (EuclideanSpace ℝ (Fin 7)) :=
  closedLoopFlow rcDecayRate 32 sdM sdWin sdWout

private lemma sd_bessel_le (z₀ z₁ z₂ B : ℝ) (h0 : |z₀| ≤ B) (h1 : |z₁| ≤ B) (h2 : |z₂| ≤ B) :
    ((2 * z₀ - z₁ - z₂) / 3) ^ 2 + ((z₁ - z₂) / Real.sqrt 3) ^ 2 ≤ 2 * B ^ 2 := by
  have hb := sd_threePhase_bessel z₀ z₁ z₂
  have hs0 : z₀ ^ 2 ≤ B ^ 2 := by rw [← sq_abs z₀]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hs1 : z₁ ^ 2 ≤ B ^ 2 := by rw [← sq_abs z₁]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hs2 : z₂ ^ 2 ≤ B ^ 2 := by rw [← sq_abs z₂]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith [sq_nonneg (z₀ + z₁ + z₂)]

private lemma sd_cauchy_schwarz_2d (x y u v : ℝ) :
    (x * u + y * v) ^ 2 ≤ (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) ∧
      (x * v - y * u) ^ 2 ≤ (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) := by
  have hid : (x * u + y * v) ^ 2 + (x * v - y * u) ^ 2 = (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) := by
    ring
  exact ⟨by nlinarith [sq_nonneg (x * v - y * u)], by nlinarith [sq_nonneg (x * u + y * v)]⟩

private lemma sd_blockB_estimates {r : EuclideanSpace ℝ (Fin 7)}
    (hs : |r 6 - sdBistableRoot| ≤ sdDeltaS)
    (hRB : sdXB r ^ 2 + sdYB r ^ 2 ≤ (1 / 1000 : ℝ) ^ 2) :
    sdXB r * sdXB (sdField r) + sdYB r * sdYB (sdField r) ≤
        -(9 / 2 : ℝ) * (sdXB r ^ 2 + sdYB r ^ 2) ∧
      sdXB (sdField r) ^ 2 + sdYB (sdField r) ^ 2 ≤ (11 / 2000 : ℝ) ^ 2 := by
  obtain ⟨_, hds_le, hroot_sub, hroot_add⟩ := sdDeltaS_spec
  obtain ⟨hroot_lo, hroot_hi, -⟩ := sdBistableRoot_spec
  have hr6_lo : 3 / 4 < r 6 := by linarith [(abs_le.mp hs).1]
  have hr6_ge : (99 / 100 : ℝ) * sdBistableRoot ≤ r 6 := by
    have : sdDeltaS ≤ (1 / 100 : ℝ) * sdBistableRoot := by linarith
    linarith [(abs_le.mp hs).1]
  let bB : ℝ := 2 * (-r 6 / sdBistableRoot - r 6 ^ 2 / sdBistableRoot ^ 2)
  have hbB_le : bB ≤ -(35 / 10 : ℝ) := by
    have hq : (99 / 100 : ℝ) ≤ r 6 / sdBistableRoot :=
      (le_div_iff₀ (by linarith)).mpr hr6_ge
    have hq2 : (99 / 100 : ℝ) ^ 2 ≤ (r 6 / sdBistableRoot) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hq 2
    have hb_eq : bB = 2 * (-(r 6 / sdBistableRoot) - (r 6 / sdBistableRoot) ^ 2) := by
      dsimp [bB]; ring
    rw [hb_eq]; linarith
  let a : ℝ := 401 / 400
  let ω : ℝ := 1 / 20
  let UB : ℝ := a * sdXB r + ω * sdYB r
  let VB : ℝ := -ω * sdXB r + a * sdYB r
  let RB2 : ℝ := sdXB r ^ 2 + sdYB r ^ 2
  have hUV_sq : UB ^ 2 + VB ^ 2 = (161201 / 160000 : ℝ) * RB2 := by
    dsimp [UB, VB, RB2, a, ω]; ring
  have hv_sq : ∀ k : Fin 3, sdLiftCW UB VB k ^ 2 ≤ (11 / 10 : ℝ) ^ 2 * RB2 := fun k ↦ by
    rw [sdLiftCW_def]
    have h1 := sdLiftCCW_sq_le UB (-VB) k
    rw [neg_sq, hUV_sq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hv_le_small : ∀ k : Fin 3, sdLiftCW UB VB k + bB ≤ -3 := fun k ↦ by
    have hsq : sdLiftCW UB VB k ^ 2 ≤ (11 / 10000 : ℝ) ^ 2 :=
      (hv_sq k).trans (by nlinarith)
    have habs : |sdLiftCW UB VB k| ≤ 11 / 10000 :=
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs])
    linarith [(abs_le.mp habs).2]
  let z0 : ℝ := Real.tanh (sdLiftCW UB VB 0 + bB) - Real.tanh bB
  let z1 : ℝ := Real.tanh (sdLiftCW UB VB 1 + bB) - Real.tanh bB
  let z2 : ℝ := Real.tanh (sdLiftCW UB VB 2 + bB) - Real.tanh bB
  have hz_sq : ∀ k : Fin 3,
      (Real.tanh (sdLiftCW UB VB k + bB) - Real.tanh bB) ^ 2 ≤
        (11 / 250 : ℝ) ^ 2 * RB2 := fun k ↦ by
    have ht := abs_tanh_sub_tanh_le_neg_three (b := bB) (hv_le_small k) (by linarith)
    rw [show sdLiftCW UB VB k + bB - bB = sdLiftCW UB VB k by ring] at ht
    have hsq1 : |Real.tanh (sdLiftCW UB VB k + bB) - Real.tanh bB| ^ 2 ≤
        ((1 / 25 : ℝ) * |sdLiftCW UB VB k|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hsq1
    have hsq2 : ((1 / 25 : ℝ) * |sdLiftCW UB VB k|) ^ 2 =
        (1 / 625 : ℝ) * sdLiftCW UB VB k ^ 2 := by rw [mul_pow, sq_abs]; ring
    exact hsq1.trans (hsq2.trans_le ((mul_le_mul_of_nonneg_left (hv_sq k) (by norm_num)).trans_eq
      (by ring)))
  let qx : ℝ := (2 * z0 - z1 - z2) / 3
  let qy : ℝ := (z2 - z1) / Real.sqrt 3
  have hq_sq : qx ^ 2 + qy ^ 2 ≤ (1 / 10 : ℝ) ^ 2 * RB2 := by
    have hb := sd_threePhase_bessel z0 z2 z1
    have h0 := hz_sq 0; have h1 := hz_sq 1; have h2 := hz_sq 2
    change z0 ^ 2 ≤ _ at h0; change z1 ^ 2 ≤ _ at h1; change z2 ^ 2 ≤ _ at h2
    have hsum : qx ^ 2 + qy ^ 2 ≤ (2 / 3 : ℝ) * (z0 ^ 2 + z2 ^ 2 + z1 ^ 2) := by
      dsimp [qx, qy]; linarith [sq_nonneg (z0 + z2 + z1)]
    nlinarith [show (0 : ℝ) ≤ RB2 by positivity]
  have hf_XB : sdXB (sdField r) = 5 * (-sdXB r + qx) := by
    nth_rw 1 [sdXB_def]
    simp only [sdField, closedLoopField_sd_apply, sdPreTanh_def, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]
    dsimp [qx, z0, z1, z2, UB, VB, bB, a, ω]
    linear_combination (5 : ℝ) * sdXB_def r
  have hf_YB : sdYB (sdField r) = 5 * (-sdYB r + qy) := by
    nth_rw 1 [sdYB_def]
    simp only [sdField, closedLoopField_sd_apply, sdPreTanh_def, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]
    dsimp [qy, z1, z2, UB, VB, bB, a, ω]
    linear_combination (5 : ℝ) * sdYB_def r
  rw [hf_XB, hf_YB]
  have hcs := (sd_cauchy_schwarz_2d (sdXB r) (sdYB r) qx qy).1
  have hprod_sq : (sdXB r * qx + sdYB r * qy) ^ 2 ≤ ((1 / 10 : ℝ) * RB2) ^ 2 :=
    hcs.trans ((mul_le_mul_of_nonneg_left hq_sq (by positivity)).trans_eq (by ring))
  have hprod : |sdXB r * qx + sdYB r * qy| ≤ (1 / 10 : ℝ) * RB2 :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
  have hdot : sdXB r * (5 * (-sdXB r + qx)) + sdYB r * (5 * (-sdYB r + qy)) ≤
      -(9 / 2 : ℝ) * RB2 := by
    have h1 := (abs_le.mp hprod).2
    have h2 : sdXB r * (5 * (-sdXB r + qx)) + sdYB r * (5 * (-sdYB r + qy)) =
        -5 * RB2 + 5 * (sdXB r * qx + sdYB r * qy) := by dsimp [RB2]; ring
    linarith
  have hnorm : (5 * (-sdXB r + qx)) ^ 2 + (5 * (-sdYB r + qy)) ^ 2 ≤ (11 / 2000 : ℝ) ^ 2 := by
    have h1 := (abs_le.mp hprod).1
    have hid : (5 * (-sdXB r + qx)) ^ 2 + (5 * (-sdYB r + qy)) ^ 2 =
        25 * (RB2 - 2 * (sdXB r * qx + sdYB r * qy) + (qx ^ 2 + qy ^ 2)) := by
      dsimp [RB2]; ring
    rw [hid]; nlinarith
  exact ⟨hdot, hnorm⟩

private lemma sd_blockA_decomposition {r : EuclideanSpace ℝ (Fin 7)}
    (hs : |r 6 - sdBistableRoot| ≤ sdDeltaS)
    (hRA_hi : sdXA r ^ 2 + sdYA r ^ 2 ≤ (21 / 200 : ℝ) ^ 2) :
    let a : ℝ := 401 / 400
    let ω : ℝ := 1 / 20
    let c2 : ℝ := 161201 / 160000
    let R2 : ℝ := sdXA r ^ 2 + sdYA r ^ 2
    let k : ℝ := 1 - (1 / 4 : ℝ) * c2 * R2
    let U : ℝ := a * sdXA r - ω * sdYA r
    let V : ℝ := ω * sdXA r + a * sdYA r
    ∃ rx ry : ℝ,
      rx ^ 2 + ry ^ 2 ≤ (39 / 10000000 : ℝ) ^ 2 ∧
      sdXA (sdField r) = 5 * (-sdXA r + k * U + rx) ∧
      sdYA (sdField r) = 5 * (-sdYA r + k * V + ry) := by
  intro a ω c2 R2 k U V
  obtain ⟨_, hds_le, hroot_sub, hroot_add⟩ := sdDeltaS_spec
  obtain ⟨hroot_lo, _, -⟩ := sdBistableRoot_spec
  have hs_pos : 0 < sdBistableRoot := by linarith
  have hr6_pos : 0 < r 6 := by linarith [(abs_le.mp hs).1]
  have hr6_lt1 : r 6 < 1 := by linarith [(abs_le.mp hs).2]
  let bA : ℝ := 2 * (r 6 / sdBistableRoot - r 6 ^ 2 / sdBistableRoot ^ 2)
  have hbA_abs : |bA| ≤ 4 / 10000000 := by
    have hbA_eq : bA = 2 * ((sdBistableRoot - r 6) * r 6) / sdBistableRoot ^ 2 := by
      dsimp [bA]; field_simp [hs_pos.ne']
    rw [hbA_eq, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_sub_comm, abs_of_pos hr6_pos, abs_of_pos (pow_pos hs_pos 2),
      div_le_iff₀ (pow_pos hs_pos 2)]
    have hroot2 : (9 / 16 : ℝ) ≤ sdBistableRoot ^ 2 := by nlinarith
    have hprod : |r 6 - sdBistableRoot| * r 6 ≤ (1 / 10 : ℝ) ^ 7 * 1 :=
      mul_le_mul (hs.trans hds_le) hr6_lt1.le hr6_pos.le (by norm_num)
    linarith
  have hUV_sq : U ^ 2 + V ^ 2 = c2 * R2 := by dsimp [U, V, c2, R2, a, ω]; ring
  have hu_abs : ∀ j : Fin 3, |sdLiftCCW U V j| ≤ 11 / 100 := fun j ↦ by
    have hsq : sdLiftCCW U V j ^ 2 ≤ (11 / 100 : ℝ) ^ 2 := by
      have h1 := sdLiftCCW_sq_le U V j
      rw [hUV_sq] at h1
      exact h1.trans (by dsimp [c2]; nlinarith)
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs])
  let w : Fin 3 → ℝ := fun j ↦
    Real.tanh (sdLiftCCW U V j + bA) - (sdLiftCCW U V j - sdLiftCCW U V j ^ 3 / 3)
  have hw_abs : ∀ j : Fin 3, |w j| ≤ 13 / 5000000 := fun j ↦ by
    have hsplit : w j = (Real.tanh (sdLiftCCW U V j + bA) - Real.tanh (sdLiftCCW U V j)) +
        (Real.tanh (sdLiftCCW U V j) - (sdLiftCCW U V j - sdLiftCCW U V j ^ 3 / 3)) := by
      dsimp [w]; ring
    have h1 := abs_tanh_sub_tanh_le (sdLiftCCW U V j + bA) (sdLiftCCW U V j)
    rw [show sdLiftCCW U V j + bA - sdLiftCCW U V j = bA by ring] at h1
    have h2 := abs_tanh_sub_cubic_le (sdLiftCCW U V j)
    have hp5 : |sdLiftCCW U V j| ^ 5 ≤ (11 / 100 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (abs_nonneg _) (hu_abs j) 5
    have htri := abs_add_le (Real.tanh (sdLiftCCW U V j + bA) - Real.tanh (sdLiftCCW U V j))
      (Real.tanh (sdLiftCCW U V j) - (sdLiftCCW U V j - sdLiftCCW U V j ^ 3 / 3))
    rw [← hsplit] at htri
    linarith
  let rx : ℝ := (2 * w 0 - w 1 - w 2) / 3
  let ry : ℝ := (w 1 - w 2) / Real.sqrt 3
  have hr_sq : rx ^ 2 + ry ^ 2 ≤ (39 / 10000000 : ℝ) ^ 2 := by
    have hb := sd_bessel_le (w 0) (w 1) (w 2) (13 / 5000000) (hw_abs 0) (hw_abs 1) (hw_abs 2)
    exact hb.trans (by norm_num)
  obtain ⟨hlin_x, hlin_y⟩ := sd_threePhase_linear_reconstruct U V
  obtain ⟨hcub_x, hcub_y⟩ := sd_threePhase_cubic_isotropy U V
  rw [hUV_sq] at hcub_x hcub_y
  refine ⟨rx, ry, hr_sq, ?_, ?_⟩
  · nth_rw 1 [sdXA_def]
    simp only [sdField, closedLoopField_sd_apply, sdPreTanh_def, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]
    have ht : ∀ j : Fin 3, Real.tanh (sdLiftCCW U V j + bA) =
        sdLiftCCW U V j - sdLiftCCW U V j ^ 3 / 3 + w j := fun j ↦ by dsimp [w]; ring
    change (2 * (5 * (-r 0 + Real.tanh (sdLiftCCW U V 0 + bA))) -
        5 * (-r 1 + Real.tanh (sdLiftCCW U V 1 + bA)) -
        5 * (-r 2 + Real.tanh (sdLiftCCW U V 2 + bA))) / 3 = _
    rw [ht 0, ht 1, ht 2]
    dsimp [rx, k]
    linear_combination (5 : ℝ) * sdXA_def r + 5 * hlin_x - (5 / 3 : ℝ) * hcub_x
  · nth_rw 1 [sdYA_def]
    simp only [sdField, closedLoopField_sd_apply, sdPreTanh_def, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]
    have ht : ∀ j : Fin 3, Real.tanh (sdLiftCCW U V j + bA) =
        sdLiftCCW U V j - sdLiftCCW U V j ^ 3 / 3 + w j := fun j ↦ by dsimp [w]; ring
    change (5 * (-r 1 + Real.tanh (sdLiftCCW U V 1 + bA)) -
        5 * (-r 2 + Real.tanh (sdLiftCCW U V 2 + bA))) / Real.sqrt 3 = _
    rw [ht 1, ht 2]
    dsimp [ry, k]
    linear_combination (5 : ℝ) * sdYA_def r + 5 * hlin_y - (5 / 3 : ℝ) * hcub_y

private lemma sd_blockA_estimates {r : EuclideanSpace ℝ (Fin 7)}
    (hs : |r 6 - sdBistableRoot| ≤ sdDeltaS) :
    (sdXA r ^ 2 + sdYA r ^ 2 = (19 / 200 : ℝ) ^ 2 →
      0 < sdXA r * sdXA (sdField r) + sdYA r * sdYA (sdField r)) ∧
    (sdXA r ^ 2 + sdYA r ^ 2 = (21 / 200 : ℝ) ^ 2 →
      sdXA r * sdXA (sdField r) + sdYA r * sdYA (sdField r) < 0) ∧
    ((19 / 200 : ℝ) ^ 2 ≤ sdXA r ^ 2 + sdYA r ^ 2 →
      sdXA r ^ 2 + sdYA r ^ 2 ≤ (21 / 200 : ℝ) ^ 2 →
      1 / 500 ≤ sdXA r * sdYA (sdField r) - sdYA r * sdXA (sdField r) ∧
        sdXA (sdField r) ^ 2 + sdYA (sdField r) ^ 2 ≤ (7 / 200 : ℝ) ^ 2) := by
  let a : ℝ := 401 / 400
  let ω : ℝ := 1 / 20
  let c2 : ℝ := 161201 / 160000
  let R2 : ℝ := sdXA r ^ 2 + sdYA r ^ 2
  have hmain : R2 ≤ (21 / 200 : ℝ) ^ 2 →
      ∃ rx ry : ℝ, rx ^ 2 + ry ^ 2 ≤ (39 / 10000000 : ℝ) ^ 2 ∧
        sdXA r * sdXA (sdField r) + sdYA r * sdYA (sdField r) =
          5 * (((a - 1) - (1 / 4 : ℝ) * a * c2 * R2) * R2 +
            (sdXA r * rx + sdYA r * ry)) ∧
        sdXA r * sdYA (sdField r) - sdYA r * sdXA (sdField r) =
          5 * (ω * (1 - (1 / 4 : ℝ) * c2 * R2) * R2 +
            (sdXA r * ry - sdYA r * rx)) ∧
        sdXA (sdField r) ^ 2 + sdYA (sdField r) ^ 2 ≤ (7 / 200 : ℝ) ^ 2 := by
    intro hR2
    obtain ⟨rx, ry, hr_sq, hfx, hfy⟩ := sd_blockA_decomposition hs hR2
    refine ⟨rx, ry, hr_sq, ?_, ?_, ?_⟩
    · rw [hfx, hfy]; dsimp [R2, a, ω, c2]; ring
    · rw [hfx, hfy]; dsimp [R2, a, ω, c2]; ring
    · rw [hfx, hfy]
      let k : ℝ := 1 - (1 / 4 : ℝ) * c2 * R2
      let mx : ℝ := -sdXA r + k * (a * sdXA r - ω * sdYA r)
      let my : ℝ := -sdYA r + k * (ω * sdXA r + a * sdYA r)
      have hm_sq : mx ^ 2 + my ^ 2 = ((k * a - 1) ^ 2 + (k * ω) ^ 2) * R2 := by
        dsimp [mx, my, R2]; ring
      have hk_coeff : (k * a - 1) ^ 2 + (k * ω) ^ 2 ≤ (3 / 50 : ℝ) ^ 2 := by
        dsimp [k, a, ω, c2]; nlinarith [sq_nonneg R2]
      have hm_le : mx ^ 2 + my ^ 2 ≤ ((3 / 50 : ℝ) * (21 / 200)) ^ 2 :=
        hm_sq ▸ (mul_le_mul hk_coeff hR2 (by positivity) (by positivity)).trans_eq (by ring)
      have hcs := (sd_cauchy_schwarz_2d mx my rx ry).1
      have hmr_sq : (mx * rx + my * ry) ^ 2 ≤
          ((3 / 50 : ℝ) * (21 / 200) * (39 / 10000000)) ^ 2 :=
        hcs.trans ((mul_le_mul hm_le hr_sq (by positivity) (by positivity)).trans_eq (by ring))
      have hmr_abs : |mx * rx + my * ry| ≤ (3 / 50 : ℝ) * (21 / 200) * (39 / 10000000) :=
        (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs])
      have hmr := (abs_le.mp hmr_abs).2
      have hexp : (5 * (mx + rx)) ^ 2 + (5 * (my + ry)) ^ 2 =
          25 * (mx ^ 2 + my ^ 2 + 2 * (mx * rx + my * ry) + (rx ^ 2 + ry ^ 2)) := by ring
      change (5 * (mx + rx)) ^ 2 + (5 * (my + ry)) ^ 2 ≤ _
      rw [hexp]; linarith [hm_le, hmr, hr_sq]
  refine ⟨fun h19 ↦ ?_, fun h21 ↦ ?_, fun hlo hhi ↦ ?_⟩
  · obtain ⟨rx, ry, hr_sq, hdot, -, -⟩ := hmain (by dsimp [R2]; rw [h19]; norm_num)
    have hcs := (sd_cauchy_schwarz_2d (sdXA r) (sdYA r) rx ry).1
    have hmr_sq : (sdXA r * rx + sdYA r * ry) ^ 2 ≤ ((19 / 200 : ℝ) * (39 / 10000000)) ^ 2 := by
      rw [h19] at hcs
      exact hcs.trans ((mul_le_mul_of_nonneg_left hr_sq (by norm_num)).trans_eq (by ring))
    have hmr_abs : |sdXA r * rx + sdYA r * ry| ≤ (19 / 200 : ℝ) * (39 / 10000000) :=
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs])
    have hmr := (abs_le.mp hmr_abs).1
    rw [hdot]; change 0 < 5 * (((a - 1) - 1 / 4 * a * c2 * R2) * R2 + _)
    rw [show R2 = (19 / 200 : ℝ) ^ 2 from h19]; dsimp [a, c2]; linarith
  · obtain ⟨rx, ry, hr_sq, hdot, -, -⟩ := hmain (by dsimp [R2]; rw [h21])
    have hcs := (sd_cauchy_schwarz_2d (sdXA r) (sdYA r) rx ry).1
    have hmr_sq : (sdXA r * rx + sdYA r * ry) ^ 2 ≤ ((21 / 200 : ℝ) * (39 / 10000000)) ^ 2 := by
      rw [h21] at hcs
      exact hcs.trans ((mul_le_mul_of_nonneg_left hr_sq (by norm_num)).trans_eq (by ring))
    have hmr_abs : |sdXA r * rx + sdYA r * ry| ≤ (21 / 200 : ℝ) * (39 / 10000000) :=
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs])
    have hmr := (abs_le.mp hmr_abs).2
    rw [hdot]; change 5 * (((a - 1) - 1 / 4 * a * c2 * R2) * R2 + _) < 0
    rw [show R2 = (21 / 200 : ℝ) ^ 2 from h21]; dsimp [a, c2]; linarith
  · obtain ⟨rx, ry, hr_sq, -, hwedge, hnorm⟩ := hmain hhi
    have hcs := (sd_cauchy_schwarz_2d (sdXA r) (sdYA r) rx ry).2
    have hmr_sq : (sdXA r * ry - sdYA r * rx) ^ 2 ≤ ((21 / 200 : ℝ) * (39 / 10000000)) ^ 2 :=
      hcs.trans ((mul_le_mul hhi hr_sq (by positivity) (by positivity)).trans_eq (by ring))
    have hmr_abs : |sdXA r * ry - sdYA r * rx| ≤ (21 / 200 : ℝ) * (39 / 10000000) :=
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs])
    have hmr := (abs_le.mp hmr_abs).1
    refine ⟨?_, hnorm⟩
    rw [hwedge]; dsimp [ω, c2]
    have hR2_main : (11 / 25000 : ℝ) ≤ 1 / 20 * (1 - 1 / 4 * (161201 / 160000) * R2) * R2 := by
      have hfac : (99 / 100 : ℝ) ≤ 1 - 1 / 4 * (161201 / 160000) * R2 := by
        dsimp [R2]; linarith
      have hR2_nn : 0 ≤ R2 := by dsimp [R2]; positivity
      have hp : (1 / 20 : ℝ) * (99 / 100) * (19 / 200) ^ 2 ≤
          1 / 20 * (1 - 1 / 4 * (161201 / 160000) * R2) * R2 := by
        have h1 : (99 / 100 : ℝ) * (19 / 200) ^ 2 ≤
            (1 - 1 / 4 * (161201 / 160000) * R2) * R2 :=
          mul_le_mul hfac hlo (by norm_num) (by linarith)
        linarith
      linarith
    linarith [hR2_main, hmr]

end FieldEstimates

/-! ### 3. Compact Trapping Set `sdKA` and Forward Invariance -/

section CompactTrappingSet

/-- Compact annular trapping set in `unitCube 7` selecting the counterclockwise limit-cycle
attractor (`r 6 ≈ sdBistableRoot`, `sdXB² + sdYB² ≤ 10⁻⁶`, `(19/200)² ≤ sdXA² + sdYA² ≤
(21/200)²`). -/
noncomputable def sdKA : Set (EuclideanSpace ℝ (Fin 7)) :=
  {r | r ∈ unitCube 7 ∧ |r 6 - sdBistableRoot| ≤ sdDeltaS ∧
    sdXB r ^ 2 + sdYB r ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 ∧
    (19 / 200 : ℝ) ^ 2 ≤ sdXA r ^ 2 + sdYA r ^ 2 ∧
    sdXA r ^ 2 + sdYA r ^ 2 ≤ (21 / 200 : ℝ) ^ 2}

/-- Explicit initial state `sdInitA ∈ sdKA`. -/
noncomputable def sdInitA : EuclideanSpace ℝ (Fin 7) :=
  (EuclideanSpace.equiv (Fin 7) ℝ).symm fun i ↦
    match i.val with
    | 0 => 1 / 10
    | 1 => -(1 / 20)
    | 2 => -(1 / 20)
    | 6 => sdBistableRoot
    | _ => 0

private lemma isCompact_sdKA : IsCompact sdKA := by
  have hp6 : Continuous (fun r : EuclideanSpace ℝ (Fin 7) ↦ |r 6 - sdBistableRoot|) :=
    ((EuclideanSpace.proj (6 : Fin 7)).continuous.sub continuous_const).abs
  have hRB : Continuous (fun r ↦ sdXB r ^ 2 + sdYB r ^ 2) :=
    (continuous_sdXB.pow 2).add (continuous_sdYB.pow 2)
  have hRA : Continuous (fun r ↦ sdXA r ^ 2 + sdYA r ^ 2) :=
    (continuous_sdXA.pow 2).add (continuous_sdYA.pow 2)
  have hcl : IsClosed sdKA :=
    isClosed_unitCube.inter ((isClosed_le hp6 continuous_const).inter
      ((isClosed_le hRB continuous_const).inter
        ((isClosed_le continuous_const hRA).inter (isClosed_le hRA continuous_const))))
  exact isCompact_unitCube.of_isClosed_subset hcl fun r hr ↦ hr.1

private lemma sdInitA_mem_sdKA : sdInitA ∈ sdKA := by
  obtain ⟨hds_pos, _, _, _⟩ := sdDeltaS_spec
  obtain ⟨hroot_lo, hroot_hi, -⟩ := sdBistableRoot_spec
  have hcube : sdInitA ∈ unitCube 7 := mem_unitCube.mpr fun i ↦ by
    fin_cases i
    · simp [sdInitA]; norm_num
    · simp [sdInitA]; norm_num
    · simp [sdInitA]; norm_num
    · simp [sdInitA]
    · simp [sdInitA]
    · simp [sdInitA]
    · change |sdBistableRoot| ≤ 1
      exact abs_le.mpr ⟨by linarith, hroot_hi.le⟩
  have hXA : sdXA sdInitA = 1 / 10 := by simp [sdXA_def, sdInitA]; norm_num
  have hYA : sdYA sdInitA = 0 := by simp [sdYA_def, sdInitA]
  have hXB : sdXB sdInitA = 0 := by simp [sdXB_def, sdInitA]
  have hYB : sdYB sdInitA = 0 := by simp [sdYB_def, sdInitA]
  have hr6 : sdInitA 6 = sdBistableRoot := rfl
  refine ⟨hcube, ?_, ?_, ?_, ?_⟩
  · rw [hr6, sub_self, abs_zero]; exact hds_pos.le
  · rw [hXB, hYB]; norm_num
  · rw [hXA, hYA]; norm_num
  · rw [hXA, hYA]; norm_num

private lemma sdKA_trapping_and_interior {r₀ : EuclideanSpace ℝ (Fin 7)} (hr₀ : r₀ ∈ sdKA) :
    (∀ t ≥ 0, sdFlow t r₀ ∈ sdKA) ∧ sdFlow 1 r₀ ∈ interior sdKA := by
  obtain ⟨hr₀_cube, hr₀_s, hr₀_B, hr₀_Alo, hr₀_Ahi⟩ := hr₀
  obtain ⟨hds_pos, _, hroot_sub, hroot_add⟩ := sdDeltaS_spec
  obtain ⟨hroot_lo, hroot_hi, hroot_eq, hpos_f, hneg_f⟩ := sdBistableRoot_spec
  let r : ℝ → EuclideanSpace ℝ (Fin 7) := fun t ↦ sdFlow t r₀
  have hr0 : r 0 = r₀ := by simp [r]
  have hr_cont : Continuous r := sdFlow.continuous continuous_id continuous_const
  have hr_deriv : ∀ s ≥ 0, HasDerivAt r (sdField (r s)) s := fun s _ ↦
    hasDerivAt_closedLoopFlow rcDecayRate 32 sdM sdWin sdWout r₀ s
  have hcube_step : ∀ i : Fin 7, (∀ t ≥ 0, |r t i| ≤ 1) ∧ (∀ t > 0, |r t i| < 1) := fun i ↦ by
    let pi : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hpi_cont : Continuous fun t ↦ r t i := pi.continuous.comp hr_cont
    have hpi_deriv : ∀ s ≥ 0, HasDerivAt (fun t ↦ r t i) (sdField (r s) i) s := fun s hs ↦
      pi.hasFDerivAt.comp_hasDerivAt s (hr_deriv s hs)
    have hhi := le_and_lt_of_hasDerivAt_neg_on_eq (y := fun t ↦ r t i) (B := 1) hpi_cont hpi_deriv
      (by rw [hr0]; exact (abs_le.mp (mem_unitCube.mp hr₀_cube i)).2)
      (fun s _ heq ↦ by
        rw [sdField, closedLoopField_sd_apply, heq]
        linarith [Real.tanh_lt_one (sdPreTanh (r s) i)])
    have hlo := le_and_lt_of_hasDerivAt_neg_on_eq (y := fun t ↦ -(r t i)) (B := 1) hpi_cont.neg
      (fun s hs ↦ (hpi_deriv s hs).neg)
      (by rw [hr0]; linarith [(abs_le.mp (mem_unitCube.mp hr₀_cube i)).1])
      (fun s _ heq ↦ by
        rw [sdField, closedLoopField_sd_apply]
        linarith [Real.neg_one_lt_tanh (sdPreTanh (r s) i)])
    exact ⟨fun t ht ↦ abs_le.mpr ⟨by linarith [hlo.1 t ht], hhi.1 t ht⟩,
      fun t ht ↦ abs_lt.mpr ⟨by linarith [hlo.2 t ht], hhi.2 t ht⟩⟩
  let p6 : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ := EuclideanSpace.proj 6
  have hp6_cont : Continuous fun τ ↦ r τ 6 := p6.continuous.comp hr_cont
  have hr6_deriv : ∀ s ≥ 0, HasDerivAt (fun τ ↦ r τ 6) (5 * bistableScalar (r s 6)) s :=
      fun s hs ↦ by
    have hd := p6.hasFDerivAt.comp_hasDerivAt s (hr_deriv s hs)
    refine hd.congr_deriv ?_
    change sdField (r s) 6 = _
    rw [sdField, closedLoopField_sd_apply]
    simp [sdPreTanh_def, bistableScalar_def]
  have hs_hi := le_and_lt_of_hasDerivAt_neg_on_eq (y := fun τ ↦ r τ 6)
    (B := sdBistableRoot + sdDeltaS) hp6_cont hr6_deriv
    (by rw [hr0]; linarith [(abs_le.mp hr₀_s).2])
    (fun s _ heq ↦ by
      have hneg := hneg_f (sdBistableRoot + sdDeltaS) ⟨by linarith, hroot_add.le⟩
      rw [heq]; linarith)
  have hs_lo := le_and_lt_of_hasDerivAt_neg_on_eq (y := fun τ ↦ -(r τ 6))
    (B := -(sdBistableRoot - sdDeltaS)) hp6_cont.neg
    (fun s hs ↦ (hr6_deriv s hs).neg)
    (by rw [hr0]; linarith [(abs_le.mp hr₀_s).1])
    (fun s _ heq ↦ by
      have heq' : r s 6 = sdBistableRoot - sdDeltaS := by linarith
      have hpos := hpos_f (sdBistableRoot - sdDeltaS) ⟨by linarith, by linarith⟩
      rw [heq']; linarith)
  have hs_all : ∀ t ≥ 0, |r t 6 - sdBistableRoot| ≤ sdDeltaS := fun t ht ↦
    abs_le.mpr ⟨by linarith [hs_lo.1 t ht], by linarith [hs_hi.1 t ht]⟩
  have hs_strict : ∀ t > 0, |r t 6 - sdBistableRoot| < sdDeltaS := fun t ht ↦
    abs_lt.mpr ⟨by linarith [hs_lo.2 t ht], by linarith [hs_hi.2 t ht]⟩
  let gB : ℝ → ℝ := fun τ ↦ sdXB (r τ) ^ 2 + sdYB (r τ) ^ 2
  have hgB_cont : Continuous gB :=
    ((continuous_sdXB.comp hr_cont).pow 2).add ((continuous_sdYB.comp hr_cont).pow 2)
  have hgB_deriv : ∀ s ≥ 0, HasDerivAt gB
      (2 * (sdXB (r s) * sdXB (sdField (r s)) + sdYB (r s) * sdYB (sdField (r s)))) s :=
      fun s hs ↦ by
    have hd1 : HasDerivAt (fun τ ↦ sdXB (r τ)) (sdXB (sdField (r s))) s := by
      simpa [Function.comp_def, sdXBCLM_apply] using
        sdXBCLM.hasFDerivAt.comp_hasDerivAt s (hr_deriv s hs)
    have hd2 : HasDerivAt (fun τ ↦ sdYB (r τ)) (sdYB (sdField (r s))) s := by
      simpa [Function.comp_def, sdYBCLM_apply] using
        sdYBCLM.hasFDerivAt.comp_hasDerivAt s (hr_deriv s hs)
    exact ((hd1.pow 2).add (hd2.pow 2)).congr_deriv (by ring)
  have hB_step := le_and_lt_of_hasDerivAt_neg_on_eq (B := (1 / 1000 : ℝ) ^ 2) hgB_cont hgB_deriv
    (by dsimp [gB]; rw [hr0]; exact hr₀_B)
    (fun s hs heq ↦ by
      have h1 := (sd_blockB_estimates (hs_all s hs) (le_of_eq heq)).1
      have heq' : sdXB (r s) ^ 2 + sdYB (r s) ^ 2 = (1 / 1000 : ℝ) ^ 2 := heq
      linarith)
  let gA : ℝ → ℝ := fun τ ↦ sdXA (r τ) ^ 2 + sdYA (r τ) ^ 2
  have hgA_cont : Continuous gA :=
    ((continuous_sdXA.comp hr_cont).pow 2).add ((continuous_sdYA.comp hr_cont).pow 2)
  have hgA_deriv : ∀ s ≥ 0, HasDerivAt gA
      (2 * (sdXA (r s) * sdXA (sdField (r s)) + sdYA (r s) * sdYA (sdField (r s)))) s :=
      fun s hs ↦ by
    have hd1 : HasDerivAt (fun τ ↦ sdXA (r τ)) (sdXA (sdField (r s))) s := by
      simpa [Function.comp_def, sdXACLM_apply] using
        sdXACLM.hasFDerivAt.comp_hasDerivAt s (hr_deriv s hs)
    have hd2 : HasDerivAt (fun τ ↦ sdYA (r τ)) (sdYA (sdField (r s))) s := by
      simpa [Function.comp_def, sdYACLM_apply] using
        sdYACLM.hasFDerivAt.comp_hasDerivAt s (hr_deriv s hs)
    exact ((hd1.pow 2).add (hd2.pow 2)).congr_deriv (by ring)
  have hA_hi := le_and_lt_of_hasDerivAt_neg_on_eq (B := (21 / 200 : ℝ) ^ 2) hgA_cont hgA_deriv
    (by dsimp [gA]; rw [hr0]; exact hr₀_Ahi)
    (fun s hs heq ↦ by
      have hneg := (sd_blockA_estimates (hs_all s hs)).2.1 heq
      linarith)
  have hA_lo := le_and_lt_of_hasDerivAt_neg_on_eq (y := fun τ ↦ -gA τ)
    (B := -((19 / 200 : ℝ) ^ 2)) hgA_cont.neg
    (fun s hs ↦ (hgA_deriv s hs).neg)
    (by dsimp [gA]; rw [hr0]; linarith)
    (fun s hs heq ↦ by
      have heq' : sdXA (r s) ^ 2 + sdYA (r s) ^ 2 = (19 / 200 : ℝ) ^ 2 := by
        dsimp [gA] at heq; linarith
      have hpos := (sd_blockA_estimates (hs_all s hs)).1 heq'
      linarith)
  refine ⟨fun t ht ↦ ⟨mem_unitCube.mpr fun i ↦ (hcube_step i).1 t ht, hs_all t ht, hB_step.1 t ht,
      by have h := hA_lo.1 t ht; dsimp [gA] at h; linarith, hA_hi.1 t ht⟩, ?_⟩
  let Uopen : Set (EuclideanSpace ℝ (Fin 7)) :=
    openUnitCube 7 ∩ {x | |x 6 - sdBistableRoot| < sdDeltaS} ∩
      {x | sdXB x ^ 2 + sdYB x ^ 2 < (1 / 1000 : ℝ) ^ 2} ∩
      {x | (19 / 200 : ℝ) ^ 2 < sdXA x ^ 2 + sdYA x ^ 2} ∩
      {x | sdXA x ^ 2 + sdYA x ^ 2 < (21 / 200 : ℝ) ^ 2}
  have hU_open : IsOpen Uopen := by
    have hp6 : Continuous (fun x : EuclideanSpace ℝ (Fin 7) ↦ |x 6 - sdBistableRoot|) :=
      ((EuclideanSpace.proj (6 : Fin 7)).continuous.sub continuous_const).abs
    have hRB : Continuous (fun x ↦ sdXB x ^ 2 + sdYB x ^ 2) :=
      (continuous_sdXB.pow 2).add (continuous_sdYB.pow 2)
    have hRA : Continuous (fun x ↦ sdXA x ^ 2 + sdYA x ^ 2) :=
      (continuous_sdXA.pow 2).add (continuous_sdYA.pow 2)
    exact ((((isOpen_openUnitCube.inter (isOpen_lt hp6 continuous_const)).inter
      (isOpen_lt hRB continuous_const)).inter (isOpen_lt continuous_const hRA)).inter
      (isOpen_lt hRA continuous_const))
  have hU_sub : Uopen ⊆ sdKA := fun x ⟨⟨⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩, hx5⟩ ↦
    ⟨openUnitCube_subset_unitCube hx1, le_of_lt hx2, le_of_lt hx3, le_of_lt hx4, le_of_lt hx5⟩
  have hAlo1 : (19 / 200 : ℝ) ^ 2 < sdXA (r 1) ^ 2 + sdYA (r 1) ^ 2 := by
    have h := hA_lo.2 1 zero_lt_one; dsimp [gA] at h; linarith
  have hmem1 : r 1 ∈ Uopen := ⟨⟨⟨⟨mem_openUnitCube.mpr fun i ↦ (hcube_step i).2 1 zero_lt_one,
      hs_strict 1 zero_lt_one⟩, hB_step.2 1 zero_lt_one⟩, hAlo1⟩,
      hA_hi.2 1 zero_lt_one⟩
  exact mem_interior.mpr ⟨Uopen, hU_sub, hU_open, hmem1⟩

end CompactTrappingSet

/-! ### 4. Polar Angle Surjectivity, Angular Momentum, and Seeing-Double Witness -/

section SeeingDoubleCompletion

private lemma dist_psiHat_sdWout_vec2_le {r : EuclideanSpace ℝ (Fin 7)} (hr : r ∈ sdKA) :
    dist (psiHat sdWout r) (vec2 (50 * sdXA r) (50 * sdYA r)) ≤ 1 / 4 := by
  obtain ⟨_, hr_s, hr_B, -, -⟩ := hr
  obtain ⟨hroot_lo, _, -⟩ := sdBistableRoot_spec
  have hs_pos : 0 < sdBistableRoot := by linarith
  have hr6_pos : 0 ≤ r 6 := by linarith [(abs_le.mp hr_s).1, sdDeltaS_spec.2.2.1]
  have hXB_abs : |sdXB r| ≤ 1 / 1000 :=
    (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rw [sq_abs]; nlinarith [sq_nonneg (sdYB r)])
  have hYB_abs : |sdYB r| ≤ 1 / 1000 :=
    (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rw [sq_abs]; nlinarith [sq_nonneg (sdXB r)])
  have hq_nn : 0 ≤ r 6 ^ 2 / (8 * sdBistableRoot ^ 2) := by positivity
  rw [← sq_le_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
    psiHat_sdWout_eq]
  simp only [vec2_zero, vec2_one, Real.dist_eq, sq_abs]
  have hdy : |50 * (sdYA r + sdYB r) - 50 * sdYA r| ≤ 1 / 20 := by
    rw [show 50 * (sdYA r + sdYB r) - 50 * sdYA r = 50 * sdYB r by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 50)]
    linarith
  have hy2 : (50 * (sdYA r + sdYB r) - 50 * sdYA r) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
  have hratio : r 6 / sdBistableRoot ≤ 11 / 10 := by
    rw [div_le_iff₀ hs_pos]
    have : sdDeltaS ≤ (1 / 10 : ℝ) * sdBistableRoot := by linarith [sdDeltaS_spec.2.1]
    linarith [(abs_le.mp hr_s).2]
  have hq_tight : r 6 ^ 2 / (8 * sdBistableRoot ^ 2) ≤ 121 / 800 := by
    have hsq : (r 6 / sdBistableRoot) ^ 2 ≤ (11 / 10 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hr6_pos hs_pos.le) hratio 2
    have heq : r 6 ^ 2 / (8 * sdBistableRoot ^ 2) = (1 / 8 : ℝ) * (r 6 / sdBistableRoot) ^ 2 := by
      ring
    rw [heq]; linarith
  have hdx_tight : |50 * (sdXA r + sdXB r) - r 6 ^ 2 / (8 * sdBistableRoot ^ 2) - 50 * sdXA r| ≤
      161 / 800 := by
    have heq : 50 * (sdXA r + sdXB r) - r 6 ^ 2 / (8 * sdBistableRoot ^ 2) - 50 * sdXA r =
        50 * sdXB r - r 6 ^ 2 / (8 * sdBistableRoot ^ 2) := by ring
    rw [heq]; exact abs_le.mpr ⟨by linarith [(abs_le.mp hXB_abs).1],
      by linarith [(abs_le.mp hXB_abs).2]⟩
  have hx2_tight :
      (50 * (sdXA r + sdXB r) - r 6 ^ 2 / (8 * sdBistableRoot ^ 2) - 50 * sdXA r) ^ 2 ≤
        (161 / 800 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx_tight 2
  linarith

private lemma signedAngularMomentum2D_pos_of_mem_sdKA {r : EuclideanSpace ℝ (Fin 7)}
    (hr : r ∈ sdKA) :
    0 < signedAngularMomentum2D (centerVec 0 0) (psiHat sdWout r)
      (fderiv ℝ (psiHat sdWout) r (sdField r)) := by
  have ⟨hr_cube, hr_s, hr_B, hr_Alo, hr_Ahi⟩ := hr
  obtain ⟨_, hB_vel⟩ := sd_blockB_estimates hr_s hr_B
  obtain ⟨hwedge, hA_vel⟩ := (sd_blockA_estimates hr_s).2.2 hr_Alo hr_Ahi
  obtain ⟨_, hds_le, _, _⟩ := sdDeltaS_spec
  obtain ⟨hroot_lo, _, hroot_eq, -⟩ := sdBistableRoot_spec
  have hs_pos : 0 < sdBistableRoot := by linarith
  let p0 : EuclideanSpace ℝ (Fin 2) := vec2 (50 * sdXA r) (50 * sdYA r)
  let dp : EuclideanSpace ℝ (Fin 2) := psiHat sdWout r - p0
  let v0 : EuclideanSpace ℝ (Fin 2) := vec2 (50 * sdXA (sdField r)) (50 * sdYA (sdField r))
  let dv : EuclideanSpace ℝ (Fin 2) := fderiv ℝ (psiHat sdWout) r (sdField r) - v0
  have hp0_norm : ‖p0‖ ≤ 21 / 4 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_vec2]
    nlinarith
  have hdp_norm : ‖dp‖ ≤ 1 / 4 := by
    simpa [dp, dist_eq_norm] using dist_psiHat_sdWout_vec2_le hr
  have hv0_norm : ‖v0‖ ≤ 7 / 4 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_vec2]
    nlinarith
  have hdr6_abs : |sdField r 6| ≤ 1 / 1000 := by
    rw [sdField, closedLoopField_sd_apply]
    simp only [sdPreTanh_def, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hb : -r 6 + Real.tanh (2 * r 6) =
        bistableScalar (r 6) - bistableScalar sdBistableRoot := by
      rw [hroot_eq, sub_zero, bistableScalar_def]
    rw [hb, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have hlip := abs_bistableScalar_sub_le (r 6) sdBistableRoot
    linarith
  have hdv_norm : ‖dv‖ ≤ 3 / 10 := by
    have hdv_eq : dv = vec2 (50 * sdXB (sdField r) -
        r 6 * sdField r 6 / (4 * sdBistableRoot ^ 2)) (50 * sdYB (sdField r)) := by
      dsimp [dv, v0]; rw [fderiv_psiHat_sdWout_apply]
      ext d; fin_cases d <;> simp <;> ring
    rw [hdv_eq, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_vec2]
    have hXB_v : |sdXB (sdField r)| ≤ 11 / 2000 :=
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
        (by rw [sq_abs]; nlinarith [sq_nonneg (sdYB (sdField r))])
    have hr6_abs : |r 6| ≤ 1 := mem_unitCube.mp hr_cube 6
    have hden_pos : 0 < 4 * sdBistableRoot ^ 2 := by positivity
    have hq_v : |r 6 * sdField r 6 / (4 * sdBistableRoot ^ 2)| ≤ 1 / 1000 := by
      rw [abs_div, abs_mul, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      have hprod : |r 6| * |sdField r 6| ≤ 1 * (1 / 1000) :=
        mul_le_mul hr6_abs hdr6_abs (abs_nonneg _) zero_le_one
      have hs2 : (9 / 16 : ℝ) ≤ sdBistableRoot ^ 2 := by nlinarith
      linarith
    have hsum_B : (50 * sdXB (sdField r)) ^ 2 + (50 * sdYB (sdField r)) ^ 2 ≤
        (11 / 40 : ℝ) ^ 2 := by
      have hid : (50 * sdXB (sdField r)) ^ 2 + (50 * sdYB (sdField r)) ^ 2 =
          2500 * (sdXB (sdField r) ^ 2 + sdYB (sdField r) ^ 2) := by ring
      rw [hid]; linarith
    have hprod_B : |2 * (50 * sdXB (sdField r)) *
        (r 6 * sdField r 6 / (4 * sdBistableRoot ^ 2))| ≤
        2 * (11 / 40) * (1 / 1000) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 50)]
      have h1 : 50 * |sdXB (sdField r)| ≤ 11 / 40 := by linarith
      have h2 := mul_le_mul h1 hq_v (abs_nonneg _) (by norm_num)
      linarith
    have hexp : (50 * sdXB (sdField r) - r 6 * sdField r 6 / (4 * sdBistableRoot ^ 2)) ^ 2 +
        (50 * sdYB (sdField r)) ^ 2 =
        (50 * sdXB (sdField r)) ^ 2 + (50 * sdYB (sdField r)) ^ 2 -
          2 * (50 * sdXB (sdField r)) * (r 6 * sdField r 6 / (4 * sdBistableRoot ^ 2)) +
          (r 6 * sdField r 6 / (4 * sdBistableRoot ^ 2)) ^ 2 := by ring
    have hq_sq : (r 6 * sdField r 6 / (4 * sdBistableRoot ^ 2)) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq_v 2
    rw [hexp]; linarith [(abs_le.mp hprod_B).1]
  have hp_eq : psiHat sdWout r = p0 + dp := by simp [dp]
  have hv_eq : fderiv ℝ (psiHat sdWout) r (sdField r) = v0 + dv := by simp [dv]
  have h_wedge_bound : ∀ a b : EuclideanSpace ℝ (Fin 2),
      |a 0 * b 1 - a 1 * b 0| ≤ ‖a‖ * ‖b‖ := fun a b ↦ by
    have hcs := (sd_cauchy_schwarz_2d (a 0) (a 1) (b 0) (b 1)).2
    have ha : a 0 ^ 2 + a 1 ^ 2 = ‖a‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hb : b 0 ^ 2 + b 1 ^ 2 = ‖b‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [ha, hb, ← mul_pow] at hcs
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
  have hw1 := h_wedge_bound p0 dv
  have hw2 := h_wedge_bound dp v0
  have hw3 := h_wedge_bound dp dv
  have hp0v0 : 5 ≤ p0 0 * v0 1 - p0 1 * v0 0 := by
    simp only [p0, v0, vec2_zero, vec2_one]; linarith
  have h1 : |p0 0 * dv 1 - p0 1 * dv 0| ≤ (21 / 4) * (3 / 10) :=
    hw1.trans (mul_le_mul hp0_norm hdv_norm (norm_nonneg _) (by norm_num))
  have h2 : |dp 0 * v0 1 - dp 1 * v0 0| ≤ (1 / 4) * (7 / 4) :=
    hw2.trans (mul_le_mul hdp_norm hv0_norm (norm_nonneg _) (by norm_num))
  have h3 : |dp 0 * dv 1 - dp 1 * dv 0| ≤ (1 / 4) * (3 / 10) :=
    hw3.trans (mul_le_mul hdp_norm hdv_norm (norm_nonneg _) (by norm_num))
  rw [signedAngularMomentum2D_def, hp_eq, hv_eq]
  simp only [centerVec_zero, centerVec_one, sub_zero, PiLp.add_apply]
  have hid : (p0 0 + dp 0) * (v0 1 + dv 1) - (p0 1 + dp 1) * (v0 0 + dv 0) =
      (p0 0 * v0 1 - p0 1 * v0 0) + (p0 0 * dv 1 - p0 1 * dv 0) +
        (dp 0 * v0 1 - dp 1 * v0 0) + (dp 0 * dv 1 - dp 1 * dv 0) := by ring
  rw [hid]
  linarith [(abs_le.mp h1).1, (abs_le.mp h2).1, (abs_le.mp h3).1]

private lemma exists_angle_Icc_two_pi {zx zy : ℝ} (hunit : zx ^ 2 + zy ^ 2 = 1) :
    ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Real.cos φ = zx ∧ Real.sin φ = zy := by
  have hzx_sq : zx ^ 2 ≤ 1 := by nlinarith [sq_nonneg zy]
  have hzx_abs : |zx| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rwa [sq_abs, one_pow])
  have hzx_lo : -1 ≤ zx := (abs_le.mp hzx_abs).1
  have hzx_hi : zx ≤ 1 := (abs_le.mp hzx_abs).2
  have hsin_arc : Real.sin (Real.arccos zx) = |zy| := by
    rw [Real.sin_arccos, show 1 - zx ^ 2 = zy ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 zy with hzy | hzy
  · refine ⟨Real.arccos zx, ⟨Real.arccos_nonneg zx, (Real.arccos_le_pi zx).trans
      (by linarith [Real.pi_pos])⟩, Real.cos_arccos hzx_lo hzx_hi, ?_⟩
    rw [hsin_arc, abs_of_nonneg hzy]
  · refine ⟨2 * Real.pi - Real.arccos zx, ⟨by linarith [Real.arccos_le_pi zx, Real.pi_pos],
      by linarith [Real.arccos_nonneg zx]⟩, ?_, ?_⟩
    · rw [show 2 * Real.pi - Real.arccos zx = -Real.arccos zx + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg, Real.cos_arccos hzx_lo hzx_hi]
    · rw [show 2 * Real.pi - Real.arccos zx = -Real.arccos zx + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_neg, hsin_arc, abs_of_neg hzy, neg_neg]

private lemma exists_ray_along_sdKA_trajectory {r₀ : EuclideanSpace ℝ (Fin 7)}
    (hinv : ∀ t ≥ 0, sdFlow t r₀ ∈ sdKA) (α : ℝ) :
    ∃ t ≥ 0, ∃ R : ℝ, 19 / 200 ≤ R ∧ R ≤ 21 / 200 ∧
      sdXA (sdFlow t r₀) = R * Real.cos α ∧ sdYA (sdFlow t r₀) = R * Real.sin α := by
  let x : ℝ → ℝ := fun t ↦ sdXA (sdFlow t r₀)
  let y : ℝ → ℝ := fun t ↦ sdYA (sdFlow t r₀)
  have hflow_cont : Continuous fun t ↦ sdFlow t r₀ :=
    sdFlow.continuous continuous_id continuous_const
  have hx_cont : Continuous x := by
    simpa [x, Function.comp_def, sdXACLM_apply] using sdXACLM.continuous.comp hflow_cont
  have hy_cont : Continuous y := by
    simpa [y, Function.comp_def, sdYACLM_apply] using sdYACLM.continuous.comp hflow_cont
  have hx_deriv : ∀ s ≥ 0, HasDerivAt x (sdXA (sdField (sdFlow s r₀))) s := fun s _ ↦ by
    simpa [x, Function.comp_def, sdXACLM_apply] using sdXACLM.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_closedLoopFlow rcDecayRate 32 sdM sdWin sdWout r₀ s)
  have hy_deriv : ∀ s ≥ 0, HasDerivAt y (sdYA (sdField (sdFlow s r₀))) s := fun s _ ↦ by
    simpa [y, Function.comp_def, sdYACLM_apply] using sdYACLM.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_closedLoopFlow rcDecayRate 32 sdM sdWin sdWout r₀ s)
  let R0 : ℝ := Real.sqrt (x 0 ^ 2 + y 0 ^ 2)
  have h0_KA : sdFlow 0 r₀ ∈ sdKA := hinv 0 le_rfl
  have hR0_pos : 0 < R0 := Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) h0_KA.2.2.2.1)
  let c0 : ℝ := x 0 / R0
  let s0 : ℝ := y 0 / R0
  have hcs0_sq : c0 ^ 2 + s0 ^ 2 = 1 := by
    dsimp [c0, s0, R0]
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity),
      div_self (ne_of_gt (lt_of_lt_of_le (by norm_num) h0_KA.2.2.2.1))]
  let xt : ℝ → ℝ := fun t ↦ c0 * x t + s0 * y t
  let yt : ℝ → ℝ := fun t ↦ -s0 * x t + c0 * y t
  let gt : ℝ → ℝ := fun t ↦ xt t ^ 2 + yt t ^ 2
  have hgt_eq : ∀ t : ℝ, gt t = x t ^ 2 + y t ^ 2 := fun t ↦ by
    dsimp [gt, xt, yt]; linear_combination (x t ^ 2 + y t ^ 2) * hcs0_sq
  let ωf : ℝ → ℝ := fun s ↦
    (xt s * (-s0 * sdXA (sdField (sdFlow s r₀)) + c0 * sdYA (sdField (sdFlow s r₀))) -
      yt s * (c0 * sdXA (sdField (sdFlow s r₀)) + s0 * sdYA (sdField (sdFlow s r₀)))) /
    max (gt s) (1 / 200)
  have hω_cont : Continuous ωf := by
    have hfx : Continuous fun s ↦ sdXA (sdField (sdFlow s r₀)) := by
      have hf_c := (contDiff_closedLoopField rcDecayRate 32 sdM sdWin sdWout).continuous.comp
        hflow_cont
      simpa [Function.comp_def, sdXACLM_apply] using sdXACLM.continuous.comp hf_c
    have hfy : Continuous fun s ↦ sdYA (sdField (sdFlow s r₀)) := by
      have hf_c := (contDiff_closedLoopField rcDecayRate 32 sdM sdWin sdWout).continuous.comp
        hflow_cont
      simpa [Function.comp_def, sdYACLM_apply] using sdYACLM.continuous.comp hf_c
    have hxt_c : Continuous xt := (continuous_const.mul hx_cont).add (continuous_const.mul hy_cont)
    have hyt_c : Continuous yt := (continuous_const.mul hx_cont).add (continuous_const.mul hy_cont)
    have hnum : Continuous fun s ↦
        xt s * (-s0 * sdXA (sdField (sdFlow s r₀)) + c0 * sdYA (sdField (sdFlow s r₀))) -
          yt s * (c0 * sdXA (sdField (sdFlow s r₀)) + s0 * sdYA (sdField (sdFlow s r₀))) :=
      (hxt_c.mul ((continuous_const.mul hfx).add (continuous_const.mul hfy))).sub
        (hyt_c.mul ((continuous_const.mul hfx).add (continuous_const.mul hfy)))
    have hden : Continuous fun s ↦ max (gt s) (1 / 200) :=
      ((hxt_c.pow 2).add (hyt_c.pow 2)).max continuous_const
    exact hnum.div hden fun s ↦ ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  let θ : ℝ → ℝ := fun t ↦ ∫ s in 0..t, ωf s
  have hθ_deriv : ∀ t : ℝ, HasDerivAt θ (ωf t) t := fun t ↦
    (intervalIntegral.integral_hasStrictDerivAt_right (hω_cont.intervalIntegrable 0 t)
      (hω_cont.stronglyMeasurableAtFilter _ _) hω_cont.continuousAt).hasDerivAt
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun t ↦ (hθ_deriv t).continuousAt
  have hω_ge : ∀ s ≥ 0, 1 / 6 ≤ ωf s := fun s hs ↦ by
    have hs_KA := hinv s hs
    obtain ⟨hwedge, -⟩ := (sd_blockA_estimates hs_KA.2.1).2.2 hs_KA.2.2.2.1 hs_KA.2.2.2.2
    have hgs_lo : (19 / 200 : ℝ) ^ 2 ≤ gt s := by rw [hgt_eq]; exact hs_KA.2.2.2.1
    have hgs_hi : gt s ≤ (21 / 200 : ℝ) ^ 2 := by rw [hgt_eq]; exact hs_KA.2.2.2.2
    have hmax : max (gt s) (1 / 200) = gt s := max_eq_left (by linarith)
    have hnum_eq : xt s * (-s0 * sdXA (sdField (sdFlow s r₀)) +
          c0 * sdYA (sdField (sdFlow s r₀))) -
        yt s * (c0 * sdXA (sdField (sdFlow s r₀)) + s0 * sdYA (sdField (sdFlow s r₀))) =
        x s * sdYA (sdField (sdFlow s r₀)) - y s * sdXA (sdField (sdFlow s r₀)) := by
      dsimp [xt, yt]; linear_combination
        (x s * sdYA (sdField (sdFlow s r₀)) - y s * sdXA (sdField (sdFlow s r₀))) * hcs0_sq
    dsimp [ωf]; rw [hmax, hnum_eq, le_div_iff₀ (by linarith)]
    change (1 / 6 : ℝ) * gt s ≤ sdXA (sdFlow s r₀) * sdYA (sdField (sdFlow s r₀)) -
      sdYA (sdFlow s r₀) * sdXA (sdField (sdFlow s r₀))
    linarith
  have hpolar : ∀ t ≥ 0, xt t = Real.sqrt (gt t) * Real.cos (θ t) ∧
      yt t = Real.sqrt (gt t) * Real.sin (θ t) := fun t ht ↦ by
    let p : ℝ → ℝ := fun s ↦ xt s * Real.cos (θ s) + yt s * Real.sin (θ s)
    let q : ℝ → ℝ := fun s ↦ -xt s * Real.sin (θ s) + yt s * Real.cos (θ s)
    let V : ℝ → ℝ := fun s ↦ q s ^ 2 / gt s
    have hxt_d : ∀ s ≥ 0, HasDerivAt xt
        (c0 * sdXA (sdField (sdFlow s r₀)) + s0 * sdYA (sdField (sdFlow s r₀))) s := fun s hs ↦
      ((hx_deriv s hs).const_mul c0).add ((hy_deriv s hs).const_mul s0)
    have hyt_d : ∀ s ≥ 0, HasDerivAt yt
        (-s0 * sdXA (sdField (sdFlow s r₀)) + c0 * sdYA (sdField (sdFlow s r₀))) s := fun s hs ↦
      ((hx_deriv s hs).const_mul (-s0)).add ((hy_deriv s hs).const_mul c0)
    have hgt_pos : ∀ s ≥ 0, 0 < gt s := fun s hs ↦ by
      rw [hgt_eq]; exact lt_of_lt_of_le (by norm_num) (hinv s hs).2.2.2.1
    have hgt_d : ∀ s ≥ 0, HasDerivAt gt (2 * (xt s *
        (c0 * sdXA (sdField (sdFlow s r₀)) + s0 * sdYA (sdField (sdFlow s r₀))) +
        yt s * (-s0 * sdXA (sdField (sdFlow s r₀)) + c0 * sdYA (sdField (sdFlow s r₀))))) s :=
      fun s hs ↦ (((hxt_d s hs).pow 2).add ((hyt_d s hs).pow 2)).congr_deriv (by ring)
    have hV_d : ∀ s ≥ 0, HasDerivAt V 0 s := fun s hs ↦ by
      have hq_d := (((hxt_d s hs).neg.mul ((hθ_deriv s).sin)).add
        ((hyt_d s hs).mul ((hθ_deriv s).cos))).pow 2
      refine (hq_d.div (hgt_d s hs) (hgt_pos s hs).ne').congr_deriv ?_
      have hmax : max (gt s) (1 / 200) = gt s := max_eq_left <| by
        rw [hgt_eq]; linarith [(hinv s hs).2.2.2.1]
      have hω_eq : ωf s = (xt s * (-s0 * sdXA (sdField (sdFlow s r₀)) +
            c0 * sdYA (sdField (sdFlow s r₀))) -
          yt s * (c0 * sdXA (sdField (sdFlow s r₀)) + s0 * sdYA (sdField (sdFlow s r₀)))) /
          gt s := by dsimp [ωf]; rw [hmax]
      rw [hω_eq]
      have hg0 : gt s ≠ 0 := (hgt_pos s hs).ne'
      have hgsq : gt s = xt s ^ 2 + yt s ^ 2 := rfl
      dsimp [q]; field_simp [hg0]; rw [hgsq]; ring
    have hxt_c : Continuous xt := (continuous_const.mul hx_cont).add (continuous_const.mul hy_cont)
    have hyt_c : Continuous yt := (continuous_const.mul hx_cont).add (continuous_const.mul hy_cont)
    have hq_c : Continuous q :=
      (hxt_c.neg.mul (Real.continuous_sin.comp hθ_cont)).add
        (hyt_c.mul (Real.continuous_cos.comp hθ_cont))
    have hp_c : Continuous p :=
      (hxt_c.mul (Real.continuous_cos.comp hθ_cont)).add
        (hyt_c.mul (Real.continuous_sin.comp hθ_cont))
    have hV_c : ContinuousOn V (Set.Ici 0) :=
      (hq_c.continuousOn.pow 2).div ((hxt_c.pow 2).add (hyt_c.pow 2)).continuousOn
        fun s hs ↦ (hgt_pos s hs).ne'
    have hV_m := monotoneOn_of_deriv_nonneg (convex_Ici 0) hV_c
      (fun s hs ↦ (hV_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by rw [(hV_d s (interior_subset hs)).deriv]
    have hV_a := antitoneOn_of_deriv_nonpos (convex_Ici 0) hV_c
      (fun s hs ↦ (hV_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by rw [(hV_d s (interior_subset hs)).deriv]
    have hyt0 : yt 0 = 0 := by dsimp [yt, c0, s0]; ring
    have hθ0 : θ 0 = 0 := intervalIntegral.integral_same
    have hV0 : V 0 = 0 := by simp [V, q, hyt0, hθ0]
    have hq_zero : ∀ s ≥ 0, q s = 0 := fun s hs ↦ by
      have h1 := hV_m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
      have h2 := hV_a (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
      have hVs : V s = 0 := by linarith
      exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hVs).resolve_right (hgt_pos s hs).ne')
    have hp_sq : ∀ s ≥ 0, p s ^ 2 = gt s := fun s hs ↦ by
      have hid : p s ^ 2 + q s ^ 2 = (xt s ^ 2 + yt s ^ 2) *
          (Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2) := by dsimp [p, q]; ring
      rw [Real.cos_sq_add_sin_sq, mul_one, hq_zero s hs, zero_pow two_ne_zero, add_zero] at hid
      exact hid
    have hxt0 : xt 0 = R0 := by
      have : xt 0 = (c0 ^ 2 + s0 ^ 2) * R0 := by
        dsimp [xt, c0, s0]; field_simp [hR0_pos.ne']
      rw [this, hcs0_sq, one_mul]
    have hp0_pos : 0 < p 0 := by simp [p, hxt0, hyt0, hθ0, hR0_pos]
    have hp_pos : 0 < p t := by
      by_contra hle
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hp_c.continuousOn
        ⟨not_lt.mp hle, hp0_pos.le⟩
      have hps2 := hp_sq s hs.1
      rw [hs0, zero_pow two_ne_zero] at hps2
      linarith [hgt_pos s hs.1]
    have hp_eq : p t = Real.sqrt (gt t) := by
      rw [← Real.sqrt_sq hp_pos.le, hp_sq t ht]
    have hqt0 := hq_zero t ht
    have hcs_θ := Real.cos_sq_add_sin_sq (θ t)
    have h1 : xt t = p t * Real.cos (θ t) - q t * Real.sin (θ t) := by
      dsimp [p, q]; linear_combination -(xt t) * hcs_θ
    have h2 : yt t = p t * Real.sin (θ t) + q t * Real.cos (θ t) := by
      dsimp [p, q]; linear_combination -(yt t) * hcs_θ
    rw [hqt0, zero_mul, sub_zero, hp_eq] at h1
    rw [hqt0, zero_mul, add_zero, hp_eq] at h2
    exact ⟨h1, h2⟩
  let zx : ℝ := c0 * Real.cos α + s0 * Real.sin α
  let zy : ℝ := -s0 * Real.cos α + c0 * Real.sin α
  have hz_unit : zx ^ 2 + zy ^ 2 = 1 := by
    dsimp [zx, zy]
    linear_combination (Real.cos α ^ 2 + Real.sin α ^ 2) * hcs0_sq + Real.cos_sq_add_sin_sq α
  obtain ⟨φ₀, hφ_mem, hcos_φ, hsin_φ⟩ := exists_angle_Icc_two_pi hz_unit
  obtain ⟨c, hc_mem, hce⟩ := exists_hasDerivAt_eq_slope θ ωf (by norm_num : (0 : ℝ) < 50)
    hθ_cont.continuousOn (fun s _ ↦ hθ_deriv s)
  have hθ50 : 2 * Real.pi ≤ θ 50 := by
    have hθ0 : θ 0 = 0 := intervalIntegral.integral_same
    rw [hθ0, sub_zero] at hce
    have h50 : θ 50 = 50 * ωf c := by rw [hce]; ring
    have hωc := hω_ge c hc_mem.1.le
    linarith [Real.pi_lt_d2]
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 50)
    hθ_cont.continuousOn ⟨by rw [show θ 0 = 0 from intervalIntegral.integral_same]; exact hφ_mem.1,
      hφ_mem.2.trans hθ50⟩
  obtain ⟨hxt_t, hyt_t⟩ := hpolar t ht_mem.1
  rw [ht_eq, hcos_φ] at hxt_t
  rw [ht_eq, hsin_φ] at hyt_t
  let Rt : ℝ := Real.sqrt (gt t)
  have ht_KA := hinv t ht_mem.1
  have hRt_lo : 19 / 200 ≤ Rt := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 200)]
    exact Real.sqrt_le_sqrt (by rw [hgt_eq]; exact ht_KA.2.2.2.1)
  have hRt_hi : Rt ≤ 21 / 200 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 21 / 200)]
    exact Real.sqrt_le_sqrt (by rw [hgt_eq]; exact ht_KA.2.2.2.2)
  refine ⟨t, ht_mem.1, Rt, hRt_lo, hRt_hi, ?_, ?_⟩
  · have hid : c0 * xt t - s0 * yt t = (c0 ^ 2 + s0 ^ 2) * x t := by dsimp [xt, yt]; ring
    have hrhs : c0 * (Rt * zx) - s0 * (Rt * zy) = Rt * ((c0 ^ 2 + s0 ^ 2) * Real.cos α) := by
      dsimp [zx, zy]; ring
    change x t = Rt * Real.cos α
    change xt t = Rt * zx at hxt_t; change yt t = Rt * zy at hyt_t
    rw [hcs0_sq, one_mul] at hid hrhs
    rw [hxt_t, hyt_t] at hid
    linarith
  · have hid : s0 * xt t + c0 * yt t = (c0 ^ 2 + s0 ^ 2) * y t := by dsimp [xt, yt]; ring
    have hrhs : s0 * (Rt * zx) + c0 * (Rt * zy) = Rt * ((c0 ^ 2 + s0 ^ 2) * Real.sin α) := by
      dsimp [zx, zy]; ring
    change y t = Rt * Real.sin α
    change xt t = Rt * zx at hxt_t; change yt t = Rt * zy at hyt_t
    rw [hcs0_sq, one_mul] at hid hrhs
    rw [hxt_t, hyt_t] at hid
    linarith

private lemma isometry_sdReflectY : Isometry sdReflectY := by
  refine Isometry.of_dist_eq fun p q ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [sdReflectY_def, vec2_zero, vec2_one, Real.dist_eq, sq_abs]
  ring

private lemma sdReflectY_image_orbitCA_zero : sdReflectY '' orbitCA 0 = orbitCB 0 := by
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖sdReflectY v‖ = ‖v‖ := fun v ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sdReflectY_def, norm_sq_vec2,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ring
  rw [orbitCA_eq_sphere, orbitCB_eq_sphere, centerVec_zero_zero, neg_zero, centerVec_zero_zero]
  ext p; simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right]
  refine ⟨?_, fun hp ↦ ⟨sdReflectY p, ?_, by ext d; fin_cases d <;> simp [sdReflectY_def]⟩⟩
  · rintro ⟨q, hq, rfl⟩; rwa [hnorm]
  · rwa [hnorm]

/-- **Concrete Seeing-Double Witness at Full Overlap (`xcen = 0`)**: there exist reservoir
parameters `M : Matrix (Fin 7) (Fin 7) ℝ` (`M ≠ 0`, `0 < M.realSpectralRadius`),
`Win : Matrix (Fin 7) (Fin 2) ℝ`, an analytically constructed readout
`Wout : Matrix (Fin 2) (Fin 7 ⊕ Fin 7) ℝ` (`readoutSquare Wout ≠ 0`), disjoint coexisting
attracting sets `SA, SB ⊆ unitCube 7`, and initial states `rInitA, rInitB` such that every row of
`Win` has a unique nonzero entry strictly inside `(-1, 1)`, `IsSeeingDoubleSolution` holds at
`xcen = 0` (`γ = rcDecayRate = 5`, `σ = 32`) with Hausdorff tolerance `1 / 2`, `IsMultifunctionalRC`
holds for `![orbitCA 0, orbitCB 0]`, and `closedLoopFlow` violates `Flow.HasGlobalESP`. -/
theorem witness_seeingDoubleSolution :
    ∃ (M : Matrix (Fin 7) (Fin 7) ℝ) (Win : Matrix (Fin 7) (Fin 2) ℝ)
      (Wout : Matrix (Fin 2) (Fin 7 ⊕ Fin 7) ℝ)
      (SA SB : Set (EuclideanSpace ℝ (Fin 7)))
      (rInitA rInitB : EuclideanSpace ℝ (Fin 7)),
      M ≠ 0 ∧
      0 < M.realSpectralRadius ∧
      readoutSquare Wout ≠ 0 ∧
      (∀ i : Fin 7, ∃! j : Fin 2, Win i j ≠ 0 ∧ |Win i j| < 1) ∧
      IsSeeingDoubleSolution rcDecayRate 32 M Win Wout 0 SA SB rInitA rInitB (1 / 2) ∧
      IsMultifunctionalRC rcDecayRate 32 M Win Wout ![orbitCA 0, orbitCB 0] ![SA, SB]
        ![rInitA, rInitB] (1 / 2) ∧
      ¬ (closedLoopFlow rcDecayRate 32 M Win Wout).HasGlobalESP := by
  have htrap := isAttractingSet_iInter_nat_image_of_trapping sdFlow isCompact_sdKA
    ⟨sdInitA, sdInitA_mem_sdKA⟩
    (fun t ht x hx ↦ (sdKA_trapping_and_interior hx).1 t ht)
    (fun x hx ↦ (sdKA_trapping_and_interior hx).2)
  let SA : Set (EuclideanSpace ℝ (Fin 7)) := ⋂ n : ℕ, (fun x ↦ sdFlow (n : ℝ) x) '' sdKA
  obtain ⟨hSA_attr, hSA_sub_KA, hKA_basin⟩ := htrap
  have hSA_cube : SA ⊆ unitCube 7 := fun r hr ↦ (hSA_sub_KA hr).1
  have hdist_SA : Metric.hausdorffDist (psiHat sdWout '' SA) (orbitCA 0) ≤ 1 / 2 := by
    refine Metric.hausdorffDist_le_of_mem_dist (by norm_num) ?_ ?_
    · rintro _ ⟨r, hrSA, rfl⟩
      have hrKA := hSA_sub_KA hrSA
      have hR2_pos : 0 < sdXA r ^ 2 + sdYA r ^ 2 := lt_of_lt_of_le (by norm_num) hrKA.2.2.2.1
      let R : ℝ := Real.sqrt (sdXA r ^ 2 + sdYA r ^ 2)
      have hR_lo : 19 / 200 ≤ R := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 200)]
        exact Real.sqrt_le_sqrt hrKA.2.2.2.1
      have hR_hi : R ≤ 21 / 200 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 21 / 200)]
        exact Real.sqrt_le_sqrt hrKA.2.2.2.2
      have hR_pos : 0 < R := by linarith
      let q : EuclideanSpace ℝ (Fin 2) := vec2 (5 * (sdXA r / R)) (5 * (sdYA r / R))
      have hq_mem : q ∈ orbitCA 0 := by
        rw [orbitCA_eq_sphere, centerVec_zero_zero, Metric.mem_sphere, dist_zero_right,
          ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_vec2]
        dsimp [R]; rw [mul_pow, mul_pow, div_pow, div_pow, ← mul_add, ← add_div,
          Real.sq_sqrt hR2_pos.le, div_self hR2_pos.ne']; norm_num
      have hd1 := dist_psiHat_sdWout_vec2_le hrKA
      have hd2 : dist (vec2 (50 * sdXA r) (50 * sdYA r)) q ≤ 1 / 4 := by
        rw [← sq_le_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp only [q, vec2_zero, vec2_one, Real.dist_eq, sq_abs]
        have hid : (50 * sdXA r - 5 * (sdXA r / R)) ^ 2 +
            (50 * sdYA r - 5 * (sdYA r / R)) ^ 2 =
            (50 - 5 / R) ^ 2 * (sdXA r ^ 2 + sdYA r ^ 2) := by field_simp [hR_pos.ne']
        have hR2 : sdXA r ^ 2 + sdYA r ^ 2 = R ^ 2 := (Real.sq_sqrt hR2_pos.le).symm
        have hid2 : (50 - 5 / R) ^ 2 * R ^ 2 = (50 * R - 5) ^ 2 := by
          field_simp [hR_pos.ne']
        rw [hid, hR2, hid2]
        have habs : |50 * R - 5| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [← sq_abs (50 * R - 5)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact ⟨q, hq_mem,
        (dist_triangle (psiHat sdWout r) (vec2 (50 * sdXA r) (50 * sdYA r)) q).trans (by linarith)⟩
    · rw [orbitCA_def, orbitC_def]
      rintro _ ⟨α, rfl⟩
      obtain ⟨r₀, hr₀_SA⟩ := hSA_attr.nonempty
      have hinv : ∀ t ≥ 0, sdFlow t r₀ ∈ sdKA := fun t ht ↦
        hSA_sub_KA (hSA_attr.isInvariant t hr₀_SA)
      obtain ⟨t, -, R, hR_lo, hR_hi, hx_eq, hy_eq⟩ := exists_ray_along_sdKA_trajectory hinv α
      have hrt_SA : sdFlow t r₀ ∈ SA := hSA_attr.isInvariant t hr₀_SA
      have hd1 := dist_psiHat_sdWout_vec2_le (hSA_sub_KA hrt_SA)
      have hd2 : dist (vec2 (50 * sdXA (sdFlow t r₀)) (50 * sdYA (sdFlow t r₀)))
          (seeingDoubleInput 5 5 0 0 α) ≤ 1 / 4 := by
        rw [hx_eq, hy_eq, ← sq_le_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq,
          Fin.sum_univ_two]
        simp only [vec2_zero, vec2_one, seeingDoubleInput_zero, seeingDoubleInput_one, add_zero,
          Real.dist_eq, sq_abs]
        have hid : (50 * (R * Real.cos α) - 5 * Real.cos α) ^ 2 +
            (50 * (R * Real.sin α) - 5 * Real.sin α) ^ 2 =
            (50 * R - 5) ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
        rw [hid, Real.cos_sq_add_sin_sq, mul_one]
        have habs : |50 * R - 5| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [← sq_abs (50 * R - 5)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      refine ⟨psiHat sdWout (sdFlow t r₀), ⟨sdFlow t r₀, hrt_SA, rfl⟩, ?_⟩
      rw [dist_comm]
      exact (dist_triangle (psiHat sdWout (sdFlow t r₀))
        (vec2 (50 * sdXA (sdFlow t r₀)) (50 * sdYA (sdFlow t r₀)))
        (seeingDoubleInput 5 5 0 0 α)).trans (by linarith)
  have hrecA : IsAttractorReconstruction rcDecayRate 32 sdM sdWin sdWout (orbitCA 0) SA
      sdInitA (1 / 2) := by
    rw [isAttractorReconstruction_iff]
    exact ⟨hSA_attr, hSA_cube, hKA_basin sdInitA_mem_sdKA, orbitCA_nonempty 0,
      by rw [orbitCA_def]; exact isBounded_orbitC 5 5 0 0, hdist_SA⟩
  let SB : Set (EuclideanSpace ℝ (Fin 7)) := sdTau '' SA
  let rInitB : EuclideanSpace ℝ (Fin 7) := sdTau sdInitA
  have hSB_cube : SB ⊆ unitCube 7 := by
    rintro _ ⟨r, hr, rfl⟩; exact sdTau_mem_unitCube_iff.mpr (hSA_cube hr)
  have hdisj : Disjoint SA SB := by
    rw [Set.disjoint_left]; rintro r hrA ⟨x, hxA, hxeq⟩
    have hr6 : 0 < r 6 := by
      have hs := (hSA_sub_KA hrA).2.1
      linarith [(abs_le.mp hs).1, sdDeltaS_spec.2.2.1]
    have hx6 : 0 < x 6 := by
      have hs := (hSA_sub_KA hxA).2.1
      linarith [(abs_le.mp hs).1, sdDeltaS_spec.2.2.1]
    have heq6 : sdTau x 6 = r 6 := congrArg (fun v : EuclideanSpace ℝ (Fin 7) ↦ v 6) hxeq
    rw [sdTau_six] at heq6; linarith
  have hflow_SA_tau : ∀ r ∈ SA, ∀ t : ℝ, sdFlow t (sdTau r) = sdTau (sdFlow t r) :=
    fun r _ t ↦ closedLoopFlow_sd_sdTau r t
  have hSB_inv : IsInvariant sdFlow SB := by
    rintro t _ ⟨r, hr, rfl⟩
    rw [hflow_SA_tau r hr t]; exact ⟨sdFlow t r, hSA_attr.isInvariant t hr, rfl⟩
  have hKB_basin : sdTau '' sdKA ⊆
      Dynamics.Semigroup.basinOfAttraction (fun t x ↦ sdFlow t x) SB := by
    rintro _ ⟨x, hxKA, rfl⟩
    have hx_bas := (Dynamics.Semigroup.mem_basinOfAttraction_iff_tendsto_infDist
      hSA_attr.nonempty).mp (hKA_basin hxKA)
    rw [Dynamics.Semigroup.mem_basinOfAttraction_iff_tendsto_infDist (hSA_attr.nonempty.image _)]
    refine hx_bas.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    rw [closedLoopFlow_sd_sdTau, Metric.infDist_image isometry_sdTau]
  have hSA_sub_intKA : SA ⊆ interior sdKA := by
    intro y hy
    rcases Set.mem_iInter.mp hy 1 with ⟨x, hx, rfl⟩
    simpa using (sdKA_trapping_and_interior hx).2
  have hSB_sub_int : SB ⊆ interior
      (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ sdFlow t x) SB) := by
    have h1 : SB ⊆ sdTau '' interior sdKA := Set.image_mono hSA_sub_intKA
    have h2 : sdTau '' interior sdKA = interior (sdTau '' sdKA) := by
      have h := sdTauHomeomorph.image_interior sdKA
      rwa [coe_sdTauHomeomorph] at h
    exact (h1.trans_eq h2).trans (interior_mono hKB_basin)
  have hSB_closed : IsClosed SB := by
    have h := sdTauHomeomorph.isClosed_image.mpr hSA_attr.isClosed
    rwa [coe_sdTauHomeomorph] at h
  have hSB_attr : sdFlow.IsAttractingSet SB :=
    ⟨hSA_attr.nonempty.image _, hSB_closed, hSB_inv, hSB_sub_int⟩
  have himg_SB : psiHat sdWout '' SB = sdReflectY '' (psiHat sdWout '' SA) := by
    ext p; simp only [SB, Set.mem_image, exists_exists_and_eq_and, psiHat_sdWout_sdTau]
  have hdist_SB : Metric.hausdorffDist (psiHat sdWout '' SB) (orbitCB 0) ≤ 1 / 2 := by
    rw [himg_SB, ← sdReflectY_image_orbitCA_zero, Metric.hausdorffDist_image isometry_sdReflectY]
    exact hdist_SA
  have hrecB : IsAttractorReconstruction rcDecayRate 32 sdM sdWin sdWout (orbitCB 0) SB
      rInitB (1 / 2) := by
    rw [isAttractorReconstruction_iff]
    exact ⟨hSB_attr, hSB_cube, hKB_basin ⟨sdInitA, sdInitA_mem_sdKA, rfl⟩, orbitCB_nonempty 0,
      by rw [orbitCB_def]; exact isBounded_orbitC (-5) 5 (-0) 0, hdist_SB⟩
  have hround : maxRelRoundness 5 (centerVec 0 0) (psiHat sdWout '' SA)
      (centerVec (-0) 0) (psiHat sdWout '' SB) < roundnessThreshold :=
    maxRelRoundness_lt_roundnessThreshold_of_hausdorffDist_lt hSA_attr.nonempty hrecA.isBounded_proj
      hSB_attr.nonempty hrecB.isBounded_proj hdist_SA hdist_SB (by norm_num)
  have hangA : ∀ r ∈ SA, 0 < signedAngularMomentum2D (centerVec 0 0) (psiHat sdWout r)
      (fderiv ℝ (psiHat sdWout) r (sdField r)) := fun r hr ↦
    signedAngularMomentum2D_pos_of_mem_sdKA (hSA_sub_KA hr)
  have hangB : ∀ y ∈ SB, signedAngularMomentum2D (centerVec (-0) 0) (psiHat sdWout y)
      (fderiv ℝ (psiHat sdWout) y (sdField y)) < 0 := by
    rintro _ ⟨r, hr, rfl⟩
    have hpos := hangA r hr
    dsimp [sdField]
    rw [neg_zero, psiHat_sdWout_sdTau, closedLoopField_sd_sdTau, fderiv_psiHat_sdWout_sdTau]
    rw [signedAngularMomentum2D_def] at hpos ⊢
    simp only [sdReflectY_def, vec2_zero, vec2_one, sub_zero] at hpos ⊢
    linarith
  have hSD : IsSeeingDoubleSolution rcDecayRate 32 sdM sdWin sdWout 0 SA SB sdInitA rInitB
      (1 / 2) := by
    rw [isSeeingDoubleSolution_def]
    exact ⟨rcDecayRate_pos, hdisj, hrecA, hrecB, hround, hangA, hangB⟩
  exact ⟨sdM, sdWin, sdWout, SA, SB, sdInitA, rInitB, sdM_ne_zero, realSpectralRadius_sdM_pos,
    readoutSquare_sdWout_ne_zero, sdWin_row_spec, hSD, hSD.to_isMultifunctionalRC,
    hSD.not_hasGlobalESP⟩

end SeeingDoubleCompletion

end Papers.arxiv_2305_05799
