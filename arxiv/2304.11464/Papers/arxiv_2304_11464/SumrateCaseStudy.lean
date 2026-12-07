module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysios S. Kalogerias, "Model-Free Learning of Two-Stage Beamformers for Passive IRS-Aided
   Network Design", arXiv:2304.11464 (v2), https://arxiv.org/abs/2304.11464. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11464.Defs
public import PaperLib.Optimization.NonsmoothOptimization.WeaklyConvexRegularity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Section IV Case Study: MISO Downlink Sumrate Maximization `(2SSRM)`

Formalizes the Section IV case study of the two-stage passive IRS-aided MISO downlink weighted
sumrate maximization problem `(2SSRM)` and its Appendix B strict complementarity property:

1. **Smoothness `(A1)` (`contDiff_sumrateSINR`, `contDiff_infty_sumrateUtility`,
   `contDiff_sumrateUtility`)**: under strictly positive noise variances `0 < σ_sq k`, each
   user `SINR_k` and the weighted sumrate utility `sumrateUtility α σ_sq` are `C^∞` (hence `C²`)
   everywhere on `ℂ^{M*K} × ℂ^{M*K}`.
2. **Uniform bounds and `(A1)`-`(A2)`-`(A5)` compatibility (`sumrate_bounded_on_powerBall`,
   `continuous_secondStageVal_sumrate`, `sumrate_satisfies_A1_A2_A5`,
   `sumrate_assumptionA_of_A3_A4`)**: establishes explicit uniform bounds on `powerBall M K P`
   and channel ball `closedBall 0 B_H`, continuity of the second-stage optimal value as a
   function of the effective channel, and verification of `(A1)`, `(A2)`, and `(A5)` of
   `AssumptionA`.
3. **Strict complementarity slackness (`norm_sq_eq_of_isMaxOn_sumrateUtility`,
   `radial_deriv_sumrateUtility_pos`, `sumrate_strict_complementarity`,
   `sumrate_existsUnique_kkt_multiplier`, `exists_sumrate_strict_complementarity_witness`)**:
   under `0 < P`, `0 ≤ α k`, `0 < σ_sq k`, and nondegeneracy
   `∃ k₀, 0 < α k₀ ∧ userSlice Hvec k₀ ≠ 0`, every second-stage maximizer `WStar` saturates the
   power constraint `‖WStar‖ ^ 2 = P`, has strictly positive radial directional derivative, and
   admits a unique strictly positive KKT multiplier `lam > 0` for the repaired Lagrangian
   `ssrmLagrangian`.

All results use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_11464

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Smoothness of SINR and Weighted Sumrate Utility `(A1)` -/

section SumrateSmoothness

open scoped ContDiff

variable {M K : ℕ}

private lemma contDiff_userSlice_fst (j : Fin K) (m : Fin M) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℂ (Fin (M * K)) ×
        EuclideanSpace ℂ (Fin (M * K)) ↦ userSlice p.1 j m) := by
  let proj : (EuclideanSpace ℂ (Fin (M * K)) × EuclideanSpace ℂ (Fin (M * K))) →L[ℝ] ℂ :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin (M * K) ↦ ℂ)
      (finProdFinEquiv (m, j))).comp (ContinuousLinearMap.fst ℝ _ _)
  have hfn : (fun p : EuclideanSpace ℂ (Fin (M * K)) × EuclideanSpace ℂ (Fin (M * K)) ↦
      userSlice p.1 j m) = proj := by
    ext p; rw [userSlice_apply]; rfl
  rw [hfn]
  exact proj.contDiff

private lemma contDiff_star_userSlice_snd (k : Fin K) (m : Fin M) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℂ (Fin (M * K)) ×
        EuclideanSpace ℂ (Fin (M * K)) ↦ star (userSlice p.2 k m)) := by
  let proj : (EuclideanSpace ℂ (Fin (M * K)) × EuclideanSpace ℂ (Fin (M * K))) →L[ℝ] ℂ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin (M * K) ↦ ℂ)
        (finProdFinEquiv (m, k))).comp (ContinuousLinearMap.snd ℝ _ _))
  have hfn : (fun p : EuclideanSpace ℂ (Fin (M * K)) × EuclideanSpace ℂ (Fin (M * K)) ↦
      star (userSlice p.2 k m)) = proj := by
    ext p; rw [userSlice_apply]; rfl
  rw [hfn]
  exact proj.contDiff

private lemma contDiff_userInner_norm_sq (k j : Fin K) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℂ (Fin (M * K)) ×
        EuclideanSpace ℂ (Fin (M * K)) ↦
      ‖∑ m : Fin M, star (userSlice p.2 k m) * userSlice p.1 j m‖ ^ 2) := by
  have hip : ContDiff ℝ ∞ (fun p : EuclideanSpace ℂ (Fin (M * K)) ×
      EuclideanSpace ℂ (Fin (M * K)) ↦
      ∑ m : Fin M, star (userSlice p.2 k m) * userSlice p.1 j m) :=
    ContDiff.sum fun m _ ↦ (contDiff_star_userSlice_snd k m).mul (contDiff_userSlice_fst j m)
  have hfn : (fun p : EuclideanSpace ℂ (Fin (M * K)) × EuclideanSpace ℂ (Fin (M * K)) ↦
      ‖∑ m : Fin M, star (userSlice p.2 k m) * userSlice p.1 j m‖ ^ 2) =
      fun p ↦ (Complex.reCLM
          (∑ m : Fin M, star (userSlice p.2 k m) * userSlice p.1 j m)) ^ 2 +
        (Complex.imCLM
          (∑ m : Fin M, star (userSlice p.2 k m) * userSlice p.1 j m)) ^ 2 := by
    ext p
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [hfn]
  exact ((Complex.reCLM.contDiff.comp hip).pow 2).add ((Complex.imCLM.contDiff.comp hip).pow 2)

/-- For strictly positive noise variances `0 < σ_sq j`, `sumrateSINR k σ_sq` is jointly `C^∞`
on `ℂ^{M*K} × ℂ^{M*K}`. -/
theorem contDiff_sumrateSINR (k : Fin K) {σ_sq : Fin K → ℝ}
    (hσ : ∀ j : Fin K, 0 < σ_sq j) :
    ContDiff ℝ ∞ (Function.uncurry (sumrateSINR (M := M) k σ_sq)) := by
  have hfn : Function.uncurry (sumrateSINR (M := M) k σ_sq) =
      fun p : EuclideanSpace ℂ (Fin (M * K)) × EuclideanSpace ℂ (Fin (M * K)) ↦
        ‖∑ m : Fin M, star (userSlice p.2 k m) * userSlice p.1 k m‖ ^ 2 /
          ((∑ j ∈ Finset.univ.erase k,
            ‖∑ m : Fin M, star (userSlice p.2 k m) * userSlice p.1 j m‖ ^ 2) + σ_sq k) := by
    ext p; exact sumrateSINR_apply k σ_sq p.1 p.2
  rw [hfn]
  refine (contDiff_userInner_norm_sq k k).div
    ((ContDiff.sum fun j _ ↦ contDiff_userInner_norm_sq k j).add contDiff_const) fun p ↦ ?_
  have hpos : 0 < (∑ j ∈ Finset.univ.erase k,
      ‖∑ m : Fin M, star (userSlice p.2 k m) * userSlice p.1 j m‖ ^ 2) + σ_sq k :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hσ k)
  exact hpos.ne'

/-- For strictly positive noise variances `0 < σ_sq k`, `sumrateUtility α σ_sq` is jointly `C^∞`
on `ℂ^{M*K} × ℂ^{M*K}`. -/
theorem contDiff_infty_sumrateUtility (α : Fin K → ℝ) {σ_sq : Fin K → ℝ}
    (hσ : ∀ k : Fin K, 0 < σ_sq k) :
    ContDiff ℝ ∞ (Function.uncurry (sumrateUtility (M := M) α σ_sq)) := by
  have hfn : Function.uncurry (sumrateUtility (M := M) α σ_sq) =
      fun p : EuclideanSpace ℂ (Fin (M * K)) × EuclideanSpace ℂ (Fin (M * K)) ↦
        ∑ k : Fin K, α k * (Real.log (1 + sumrateSINR k σ_sq p.1 p.2) / Real.log 2) := by
    ext p; exact sumrateUtility_apply α σ_sq p.1 p.2
  rw [hfn]
  refine ContDiff.sum fun k _ ↦ contDiff_const.mul ?_
  refine (ContDiff.log (contDiff_const.add (contDiff_sumrateSINR k hσ)) fun p ↦ ?_).div_const
    (Real.log 2)
  exact (one_add_sumrateSINR_pos (hσ k).le p.1 p.2).ne'

/-- Condition `(A1)` for `(2SSRM)`: if `∀ k, 0 < σ_sq k`, then `sumrateUtility α σ_sq` is
jointly `C²` on `ℂ^{M*K} × ℂ^{M*K}`. -/
theorem contDiff_sumrateUtility (α : Fin K → ℝ) {σ_sq : Fin K → ℝ}
    (hσ : ∀ k : Fin K, 0 < σ_sq k) :
    ContDiff ℝ 2 (Function.uncurry (sumrateUtility (M := M) α σ_sq)) :=
  (contDiff_infty_sumrateUtility α hσ).of_le (by simp)

end SumrateSmoothness

/-! ### Uniform Bounds and `(A1)-(A2)-(A5)` Compatibility -/

section Compatibility

variable {M K : ℕ}

/-- Nonnegativity of `sumrateUtility` when weights and noise variances are nonnegative. -/
theorem sumrateUtility_nonneg {α σ_sq : Fin K → ℝ}
    (hα : ∀ k : Fin K, 0 ≤ α k) (hσ : ∀ k : Fin K, 0 ≤ σ_sq k)
    (W Hvec : EuclideanSpace ℂ (Fin (M * K))) :
    0 ≤ sumrateUtility α σ_sq W Hvec := by
  rw [sumrateUtility_apply]
  refine Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hα k) (div_nonneg ?_ (Real.log_nonneg (by norm_num)))
  exact Real.log_nonneg (by linarith [sumrateSINR_nonneg (hσ k) W Hvec])

private lemma sum_norm_userSlice_sq_le (v : EuclideanSpace ℂ (Fin (M * K))) (k : Fin K) :
    ∑ m : Fin M, ‖userSlice v k m‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  calc ∑ m : Fin M, ‖userSlice v k m‖ ^ 2
      ≤ ∑ j : Fin K, ∑ m : Fin M, ‖userSlice v j m‖ ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ ∑ m : Fin M, ‖userSlice v j m‖ ^ 2)
          (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    _ = ‖v‖ ^ 2 := sum_sum_norm_userSlice_sq v

private lemma norm_inner_userSlice_sq_le (z W : EuclideanSpace ℂ (Fin (M * K))) (k j : Fin K) :
    ‖∑ m : Fin M, star (userSlice z k m) * userSlice W j m‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖W‖ ^ 2 := by
  have h1 : ‖∑ m : Fin M, star (userSlice z k m) * userSlice W j m‖ ≤
      ∑ m : Fin M, ‖userSlice z k m‖ * ‖userSlice W j m‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [norm_mul, norm_star]
  have h2 : (∑ m : Fin M, ‖userSlice z k m‖ * ‖userSlice W j m‖) ^ 2 ≤
      (∑ m : Fin M, ‖userSlice z k m‖ ^ 2) * (∑ m : Fin M, ‖userSlice W j m‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  calc ‖∑ m : Fin M, star (userSlice z k m) * userSlice W j m‖ ^ 2
      ≤ (∑ m : Fin M, ‖userSlice z k m‖ * ‖userSlice W j m‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ m : Fin M, ‖userSlice z k m‖ ^ 2) * (∑ m : Fin M, ‖userSlice W j m‖ ^ 2) := h2
    _ ≤ ‖z‖ ^ 2 * ‖W‖ ^ 2 :=
        mul_le_mul (sum_norm_userSlice_sq_le z k) (sum_norm_userSlice_sq_le W j)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

/-- Upper bound on `sumrateSINR` over `powerBall M K P` and channel ball `closedBall 0 B_H`. -/
theorem sumrateSINR_le_of_mem_powerBall {k : Fin K} {σ_sq : Fin K → ℝ} {P B_H : ℝ}
    (hσ : 0 < σ_sq k) (hP : 0 ≤ P) (hBH : 0 ≤ B_H)
    {W z : EuclideanSpace ℂ (Fin (M * K))}
    (hW : W ∈ powerBall M K P)
    (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin (M * K))) B_H) :
    sumrateSINR k σ_sq W z ≤ B_H ^ 2 * P / σ_sq k := by
  rw [mem_powerBall_iff_norm_sq_le hP] at hW
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hz_sq : ‖z‖ ^ 2 ≤ B_H ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul hz hz (norm_nonneg _) hBH
  have hnum : ‖∑ m : Fin M, star (userSlice z k m) * userSlice W k m‖ ^ 2 ≤ B_H ^ 2 * P :=
    (norm_inner_userSlice_sq_le z W k k).trans
      (mul_le_mul hz_sq hW (sq_nonneg _) (sq_nonneg _))
  have hden : σ_sq k ≤ (∑ j ∈ Finset.univ.erase k,
      ‖∑ m : Fin M, star (userSlice z k m) * userSlice W j m‖ ^ 2) + σ_sq k :=
    le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [sumrateSINR_apply]
  exact div_le_div₀ (mul_nonneg (sq_nonneg _) hP) hnum hσ hden

/-- Uniform lower and upper bounds for `sumrateUtility` on `powerBall M K P ×ˢ closedBall 0 B_H`.
When `∀ k, 0 ≤ α k`, the lower bound is nonnegative. -/
theorem sumrate_bounded_on_powerBall (α σ_sq : Fin K → ℝ) {P B_H : ℝ}
    (hσ : ∀ k : Fin K, 0 < σ_sq k) (hP : 0 ≤ P) (hBH : 0 ≤ B_H) :
    ∃ c_low c_high : ℝ,
      ((∀ k : Fin K, 0 ≤ α k) → 0 ≤ c_low) ∧
      ∀ W ∈ powerBall M K P,
        ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin (M * K))) B_H,
          c_low ≤ sumrateUtility α σ_sq W z ∧ sumrateUtility α σ_sq W z ≤ c_high := by
  let U : Fin K → ℝ := fun k ↦ Real.log (1 + B_H ^ 2 * P / σ_sq k) / Real.log 2
  refine ⟨∑ k : Fin K, min (α k) 0 * U k, ∑ k : Fin K, max (α k) 0 * U k, ?_, ?_⟩
  · intro hα
    have hzero : ∀ k : Fin K, min (α k) 0 = 0 := fun k ↦ min_eq_right (hα k)
    simp [hzero]
  · intro W hW z hz
    have hterm : ∀ k : Fin K,
        min (α k) 0 * U k ≤ α k * (Real.log (1 + sumrateSINR k σ_sq W z) / Real.log 2) ∧
        α k * (Real.log (1 + sumrateSINR k σ_sq W z) / Real.log 2) ≤ max (α k) 0 * U k := by
      intro k
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hsinr_nonneg : 0 ≤ sumrateSINR k σ_sq W z := sumrateSINR_nonneg (hσ k).le W z
      have hsinr_le : sumrateSINR k σ_sq W z ≤ B_H ^ 2 * P / σ_sq k :=
        sumrateSINR_le_of_mem_powerBall (hσ k) hP hBH hW hz
      have hx_nonneg : 0 ≤ Real.log (1 + sumrateSINR k σ_sq W z) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
      have hx_le : Real.log (1 + sumrateSINR k σ_sq W z) / Real.log 2 ≤ U k := by
        refine div_le_div_of_nonneg_right ?_ hlog2.le
        exact Real.log_le_log (one_add_sumrateSINR_pos (hσ k).le W z) (by linarith)
      constructor
      · by_cases ha : 0 ≤ α k
        · rw [min_eq_right ha, zero_mul]
          exact mul_nonneg ha hx_nonneg
        · push Not at ha
          rw [min_eq_left ha.le]
          exact mul_le_mul_of_nonpos_left hx_le ha.le
      · by_cases ha : 0 ≤ α k
        · rw [max_eq_left ha]
          exact mul_le_mul_of_nonneg_left hx_le ha
        · push Not at ha
          rw [max_eq_right ha.le, zero_mul]
          exact mul_nonpos_of_nonpos_of_nonneg ha.le hx_nonneg
    rw [sumrateUtility_apply]
    exact ⟨Finset.sum_le_sum fun k _ ↦ (hterm k).1, Finset.sum_le_sum fun k _ ↦ (hterm k).2⟩

private lemma continuous_sSup_compact {E Z : Type*} [TopologicalSpace E] [TopologicalSpace Z]
    {Kset : Set E} (hKc : IsCompact Kset) (hKne : Kset.Nonempty)
    {f : E × Z → ℝ} (hf : Continuous f) :
    Continuous (fun z ↦ sSup ((fun w ↦ f (w, z)) '' Kset)) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let F : E × Z → ℝ := fun p ↦ |f p - f (p.1, z₀)|
  have hF : Continuous F :=
    continuous_abs.comp (hf.sub (hf.comp (continuous_fst.prodMk continuous_const)))
  let Wopen : Set (E × Z) := {p | F p < ε / 2}
  have hWopen : IsOpen Wopen := isOpen_lt hF continuous_const
  have hsub : Kset ×ˢ ({z₀} : Set Z) ⊆ Wopen := by
    rintro ⟨w, z⟩ ⟨_, hz⟩
    rw [mem_singleton_iff] at hz
    subst hz
    simp only [Wopen, mem_ofPred_eq, F, sub_self, abs_zero]
    linarith
  obtain ⟨U₀, V₀, _, hV₀, hKU₀, hz₀V₀, hprod⟩ :=
    generalized_tube_lemma hKc isCompact_singleton hWopen hsub
  refine Filter.eventually_of_mem (hV₀.mem_nhds (hz₀V₀ rfl)) fun z hz ↦ ?_
  have hbdd : ∀ z' : Z, BddAbove ((fun w ↦ f (w, z')) '' Kset) := fun z' ↦
    (hKc.image_of_continuousOn
      (hf.comp (continuous_id.prodMk continuous_const)).continuousOn).bddAbove
  have hle_diff : ∀ w ∈ Kset, |f (w, z) - f (w, z₀)| < ε / 2 := fun w hw ↦
    hprod ⟨hKU₀ hw, hz⟩
  have h1 : sSup ((fun w ↦ f (w, z)) '' Kset) ≤ sSup ((fun w ↦ f (w, z₀)) '' Kset) + ε / 2 := by
    refine csSup_le (hKne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hhw := (abs_sub_lt_iff.1 (hle_diff w hw)).1
    have hsup : f (w, z₀) ≤ sSup ((fun w' ↦ f (w', z₀)) '' Kset) :=
      le_csSup (hbdd z₀) ⟨w, hw, rfl⟩
    linarith
  have h2 : sSup ((fun w ↦ f (w, z₀)) '' Kset) ≤ sSup ((fun w ↦ f (w, z)) '' Kset) + ε / 2 := by
    refine csSup_le (hKne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hhw := (abs_sub_lt_iff.1 (hle_diff w hw)).2
    have hsup : f (w, z) ≤ sSup ((fun w' ↦ f (w', z)) '' Kset) :=
      le_csSup (hbdd z) ⟨w, hw, rfl⟩
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Continuity of the second-stage optimal sumrate value as a function of the effective channel
vector `z ∈ ℂ^{M*K}`. -/
theorem continuous_secondStageVal_sumrate (α : Fin K → ℝ) {σ_sq : Fin K → ℝ}
    (hσ : ∀ k : Fin K, 0 < σ_sq k) (P : ℝ) :
    Continuous (fun z : EuclideanSpace ℂ (Fin (M * K)) ↦
      sSup ((fun W ↦ sumrateUtility (M := M) α σ_sq W z) '' powerBall M K P)) :=
  continuous_sSup_compact (isCompact_powerBall M K P) (powerBall_nonempty M K P)
    (contDiff_sumrateUtility α hσ).continuous

/-- Compatibility of `(2SSRM)` with Conditions `(A1)`, `(A2)`, and `(A5)` of `AssumptionA`:
given `∀ k, 0 < σ_sq k`, `0 ≤ P`, compact convex nonempty `Θ`, probability measure `μ`, uniform
channel norm bound `B_H`, and `AEStronglyMeasurable` channels on `Θ`, conditions `(A1)`, `(A2)`,
and `(A5)` all hold for `sumrateUtility α σ_sq` and `powerBall M K P`. -/
theorem sumrate_satisfies_A1_A2_A5 {S : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {ω_map : Ξ → Ω}
    (α σ_sq : Fin K → ℝ) {P B_H : ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin (M * K))}
    (hσ : ∀ k : Fin K, 0 < σ_sq k) (hP : 0 ≤ P) (hBH : 0 ≤ B_H)
    (hΘc : IsCompact Θ) (hΘconv : Convex ℝ Θ) (hΘne : Θ.Nonempty)
    (hH_meas : ∀ θ ∈ Θ, AEStronglyMeasurable (fun ξ ↦ H θ (ω_map ξ)) μ)
    (hH_bd : ∀ᵐ ξ ∂μ, ∀ θ ∈ Θ, ‖H θ (ω_map ξ)‖ ≤ B_H) :
    ContDiff ℝ 2 (Function.uncurry (sumrateUtility (M := M) α σ_sq)) ∧
    (IsCompact Θ ∧ Convex ℝ Θ ∧ Θ.Nonempty ∧
      IsCompact (powerBall M K P) ∧ (powerBall M K P).Nonempty) ∧
    ((∀ θ ∈ Θ, MemLp (fun ξ ↦ secondStageVal (sumrateUtility (M := M) α σ_sq)
        (powerBall M K P) H θ (ω_map ξ)) 2 μ) ∧
      (∃ c_low : ℝ, ((∀ k : Fin K, 0 ≤ α k) → 0 ≤ c_low) ∧
        ∀ θ ∈ Θ, ∀ᵐ ξ ∂μ, c_low ≤ secondStageVal (sumrateUtility (M := M) α σ_sq)
          (powerBall M K P) H θ (ω_map ξ))) := by
  obtain ⟨c_low, c_high, hc_low, hbd⟩ := sumrate_bounded_on_powerBall (M := M) α σ_sq hσ hP hBH
  have hval_cont : Continuous (fun z : EuclideanSpace ℂ (Fin (M * K)) ↦
      sSup ((fun W ↦ sumrateUtility (M := M) α σ_sq W z) '' powerBall M K P)) :=
    continuous_secondStageVal_sumrate α hσ P
  have hF_cont : Continuous (Function.uncurry (sumrateUtility (M := M) α σ_sq)) :=
    (contDiff_sumrateUtility α hσ).continuous
  have hval_bd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin (M * K))) B_H,
      c_low ≤ sSup ((fun W ↦ sumrateUtility (M := M) α σ_sq W z) '' powerBall M K P) ∧
      sSup ((fun W ↦ sumrateUtility (M := M) α σ_sq W z) '' powerBall M K P) ≤ c_high := by
    intro z hz
    have hbdd : BddAbove ((fun W ↦ sumrateUtility (M := M) α σ_sq W z) '' powerBall M K P) :=
      ((isCompact_powerBall M K P).image_of_continuousOn
        (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn).bddAbove
    have h0mem : (0 : EuclideanSpace ℂ (Fin (M * K))) ∈ powerBall M K P := by
      simp [mem_powerBall_iff, Real.sqrt_nonneg]
    constructor
    · exact (hbd 0 h0mem z hz).1.trans (le_csSup hbdd ⟨0, h0mem, rfl⟩)
    · exact csSup_le ((powerBall_nonempty M K P).image _) fun _ ⟨W, hW, hWeq⟩ ↦
        hWeq ▸ (hbd W hW z hz).2
  refine ⟨contDiff_sumrateUtility α hσ,
    ⟨hΘc, hΘconv, hΘne, isCompact_powerBall M K P, powerBall_nonempty M K P⟩, ?_, ?_⟩
  · intro θ hθ
    have hmeas : AEStronglyMeasurable (fun ξ ↦ secondStageVal (sumrateUtility (M := M) α σ_sq)
        (powerBall M K P) H θ (ω_map ξ)) μ := by
      have hfn : (fun ξ ↦ secondStageVal (sumrateUtility (M := M) α σ_sq)
          (powerBall M K P) H θ (ω_map ξ)) =
          (fun z ↦ sSup ((fun W ↦ sumrateUtility (M := M) α σ_sq W z) ''
            powerBall M K P)) ∘ (fun ξ ↦ H θ (ω_map ξ)) := by
        ext ξ; exact secondStageVal_apply _ _ _ _ _
      rw [hfn]
      exact hval_cont.comp_aestronglyMeasurable (hH_meas θ hθ)
    refine MemLp.of_bound hmeas (max |c_low| |c_high|) ?_
    filter_upwards [hH_bd] with ξ hξ
    have hz : H θ (ω_map ξ) ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin (M * K))) B_H := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hξ θ hθ
    obtain ⟨hl, hu⟩ := hval_bd (H θ (ω_map ξ)) hz
    rw [secondStageVal_apply, Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le c_low).trans hl),
      hu.trans ((le_abs_self c_high).trans (le_max_right _ _))⟩
  · refine ⟨c_low, hc_low, fun θ hθ ↦ ?_⟩
    filter_upwards [hH_bd] with ξ hξ
    have hz : H θ (ω_map ξ) ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin (M * K))) B_H := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hξ θ hθ
    rw [secondStageVal_apply]
    exact (hval_bd (H θ (ω_map ξ)) hz).1

/-- Full `AssumptionA` assembly for `(2SSRM)` once `(A3)` and `(A4)` hold for `H` and
`rho_tilde`. -/
theorem sumrate_assumptionA_of_A3_A4 {S : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {ω_map : Ξ → Ω}
    (α σ_sq : Fin K → ℝ) {P B_H L_H0 L_H1 : ℝ}
    {Θ 𝒰 : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin (M * K))}
    {rho_tilde : Ξ → ℝ}
    (hσ : ∀ k : Fin K, 0 < σ_sq k) (hP : 0 ≤ P)
    (hΘc : IsCompact Θ) (hΘconv : Convex ℝ Θ) (hΘne : Θ.Nonempty)
    (h𝒰 : IsOpen 𝒰) (hΘ𝒰 : Θ ⊆ 𝒰) (hBH : 0 ≤ B_H) (hL0 : 0 ≤ L_H0) (hL1 : 0 ≤ L_H1)
    (hH_meas : ∀ θ ∈ 𝒰, AEStronglyMeasurable (fun ξ ↦ H θ (ω_map ξ)) μ)
    (hA3 : ∀ᵐ ξ ∂μ, ContDiffOn ℝ 2 (fun θ ↦ H θ (ω_map ξ)) 𝒰 ∧
      (∀ θ ∈ Θ, ‖H θ (ω_map ξ)‖ ≤ B_H) ∧
      (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖H θ₁ (ω_map ξ) - H θ₂ (ω_map ξ)‖ ≤ L_H0 * ‖θ₁ - θ₂‖) ∧
      (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
        ‖fderiv ℝ (fun θ' ↦ H θ' (ω_map ξ)) θ₁ - fderiv ℝ (fun θ' ↦ H θ' (ω_map ξ)) θ₂‖ ≤
          L_H1 * ‖θ₁ - θ₂‖))
    (hA4 : (∀ᵐ ξ ∂μ, 0 < rho_tilde ξ ∧
      NonsmoothOptimization.IsWeaklyConcaveOn (rho_tilde ξ) Θ
        (fun θ ↦ secondStageVal (sumrateUtility (M := M) α σ_sq)
          (powerBall M K P) H θ (ω_map ξ))) ∧ Integrable rho_tilde μ) :
    AssumptionA μ ω_map (sumrateUtility (M := M) α σ_sq) (powerBall M K P)
      Θ H 𝒰 B_H L_H0 L_H1 rho_tilde := by
  have hH_bd : ∀ᵐ ξ ∂μ, ∀ θ ∈ Θ, ‖H θ (ω_map ξ)‖ ≤ B_H := hA3.mono fun ξ hξ ↦ hξ.2.1
  obtain ⟨hA1, hA2, hA5_mem, c_low, _, hA5_low⟩ :=
    sumrate_satisfies_A1_A2_A5 α σ_sq hσ hP hBH hΘc hΘconv hΘne
      (fun θ hθ ↦ hH_meas θ (hΘ𝒰 hθ)) hH_bd
  rw [assumptionA_iff]
  exact ⟨hA1, hA2, ⟨h𝒰, hΘ𝒰, hBH, hL0, hL1, hH_meas, hA3⟩, hA4, ⟨hA5_mem, c_low, hA5_low⟩⟩

end Compatibility

/-! ### Strict Complementarity Slackness and Active Power Constraint -/

section StrictComplementarity

variable {M K : ℕ}

private def singleUserBeamformer (Hvec : EuclideanSpace ℂ (Fin (M * K))) (k₀ : Fin K)
    (P : ℝ) : EuclideanSpace ℂ (Fin (M * K)) :=
  let hnormSq : ℝ := ∑ m : Fin M, ‖userSlice Hvec k₀ m‖ ^ 2
  let c : ℝ := Real.sqrt (P / hnormSq)
  WithLp.toLp 2 fun idx ↦
    let p := finProdFinEquiv.symm idx
    if p.2 = k₀ then (c : ℂ) * userSlice Hvec k₀ p.1 else 0

private lemma userSlice_singleUserBeamformer_eq (Hvec : EuclideanSpace ℂ (Fin (M * K)))
    (k₀ : Fin K) (P : ℝ) (m : Fin M) :
    userSlice (singleUserBeamformer Hvec k₀ P) k₀ m =
      (Real.sqrt (P / ∑ i : Fin M, ‖userSlice Hvec k₀ i‖ ^ 2) : ℂ) * userSlice Hvec k₀ m := by
  rw [userSlice_apply, singleUserBeamformer]
  simp

private lemma userSlice_singleUserBeamformer_ne (Hvec : EuclideanSpace ℂ (Fin (M * K)))
    (k₀ : Fin K) (P : ℝ) {j : Fin K} (hj : j ≠ k₀) (m : Fin M) :
    userSlice (singleUserBeamformer Hvec k₀ P) j m = 0 := by
  rw [userSlice_apply, singleUserBeamformer]
  simp [hj]

private lemma sum_norm_userSlice_sq_pos (Hvec : EuclideanSpace ℂ (Fin (M * K))) {k₀ : Fin K}
    (hk₀ : userSlice Hvec k₀ ≠ 0) :
    0 < ∑ m : Fin M, ‖userSlice Hvec k₀ m‖ ^ 2 := by
  by_contra hle
  push Not at hle
  have hzero : ∑ m : Fin M, ‖userSlice Hvec k₀ m‖ ^ 2 = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hall :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sq_nonneg (‖userSlice Hvec k₀ m‖))).1 hzero
  exact hk₀ (funext fun m ↦ norm_eq_zero.1 (sq_eq_zero_iff.1 (hall m (Finset.mem_univ m))))

private lemma norm_sq_singleUserBeamformer (Hvec : EuclideanSpace ℂ (Fin (M * K)))
    {k₀ : Fin K} (hk₀ : userSlice Hvec k₀ ≠ 0) {P : ℝ} (hP : 0 ≤ P) :
    ‖singleUserBeamformer Hvec k₀ P‖ ^ 2 = P := by
  have hsum_pos : 0 < ∑ m : Fin M, ‖userSlice Hvec k₀ m‖ ^ 2 :=
    sum_norm_userSlice_sq_pos Hvec hk₀
  let c : ℝ := Real.sqrt (P / ∑ m : Fin M, ‖userSlice Hvec k₀ m‖ ^ 2)
  have hc_sq : c ^ 2 = P / ∑ m : Fin M, ‖userSlice Hvec k₀ m‖ ^ 2 :=
    Real.sq_sqrt (div_nonneg hP hsum_pos.le)
  rw [← sum_sum_norm_userSlice_sq (singleUserBeamformer Hvec k₀ P)]
  have hsplit : ∑ k : Fin K, ∑ m : Fin M, ‖userSlice (singleUserBeamformer Hvec k₀ P) k m‖ ^ 2 =
      ∑ m : Fin M, ‖userSlice (singleUserBeamformer Hvec k₀ P) k₀ m‖ ^ 2 := by
    refine Finset.sum_eq_single k₀ (fun j _ hj ↦ ?_) (by simp)
    exact Finset.sum_eq_zero fun m _ ↦ by
      rw [userSlice_singleUserBeamformer_ne Hvec k₀ P hj m, norm_zero, zero_pow two_ne_zero]
  rw [hsplit]
  calc ∑ m : Fin M, ‖userSlice (singleUserBeamformer Hvec k₀ P) k₀ m‖ ^ 2
      = ∑ m : Fin M, c ^ 2 * ‖userSlice Hvec k₀ m‖ ^ 2 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [userSlice_singleUserBeamformer_eq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    _ = c ^ 2 * ∑ m : Fin M, ‖userSlice Hvec k₀ m‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = P := by rw [hc_sq, div_mul_cancel₀ _ hsum_pos.ne']

private lemma sumrateUtility_singleUserBeamformer_pos {α σ_sq : Fin K → ℝ} {P : ℝ}
    {Hvec : EuclideanSpace ℂ (Fin (M * K))}
    (hP : 0 < P) (hα : ∀ k : Fin K, 0 ≤ α k) (hσ : ∀ k : Fin K, 0 < σ_sq k)
    {k₀ : Fin K} (hk₀α : 0 < α k₀) (hk₀H : userSlice Hvec k₀ ≠ 0) :
    singleUserBeamformer Hvec k₀ P ∈ powerBall M K P ∧
      0 < sumrateUtility α σ_sq (singleUserBeamformer Hvec k₀ P) Hvec := by
  let W₁ := singleUserBeamformer Hvec k₀ P
  have hmem : W₁ ∈ powerBall M K P := by
    rw [mem_powerBall_iff_norm_sq_le hP.le]
    exact (norm_sq_singleUserBeamformer Hvec hk₀H hP.le).le
  have hsum_pos : 0 < ∑ m : Fin M, ‖userSlice Hvec k₀ m‖ ^ 2 :=
    sum_norm_userSlice_sq_pos Hvec hk₀H
  let c : ℝ := Real.sqrt (P / ∑ m : Fin M, ‖userSlice Hvec k₀ m‖ ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.2 (div_pos hP hsum_pos)
  have hinterf : ∑ j ∈ Finset.univ.erase k₀,
      ‖∑ m : Fin M, star (userSlice Hvec k₀ m) * userSlice W₁ j m‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjne : j ≠ k₀ := (Finset.mem_erase.1 hj).1
    have hterm : ∀ m : Fin M, W₁ (finProdFinEquiv (m, j)) = 0 := fun m ↦ by
      rw [← userSlice_apply]
      exact userSlice_singleUserBeamformer_ne Hvec k₀ P hjne m
    simp [hterm]
  have hsig : ∑ m : Fin M, star (userSlice Hvec k₀ m) * userSlice W₁ k₀ m =
      ((c * ∑ m : Fin M, ‖userSlice Hvec k₀ m‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : ∀ m : Fin M, star (userSlice Hvec k₀ m) * userSlice W₁ k₀ m =
        (c : ℂ) * (star (userSlice Hvec k₀ m) * userSlice Hvec k₀ m) := fun m ↦ by
      rw [userSlice_singleUserBeamformer_eq]; ring
    simp_rw [hmul, ← Finset.mul_sum]
    have hnorm : ∀ m : Fin M,
        star (userSlice Hvec k₀ m) * userSlice Hvec k₀ m =
          ((‖userSlice Hvec k₀ m‖ ^ 2 : ℝ) : ℂ) := fun m ↦ by
      change starRingEnd ℂ (userSlice Hvec k₀ m) * userSlice Hvec k₀ m = _
      rw [Complex.conj_mul']
      norm_cast
    simp_rw [hnorm]
    push_cast
    rfl
  have hsinr_pos : 0 < sumrateSINR k₀ σ_sq W₁ Hvec := by
    rw [sumrateSINR_apply, hinterf, zero_add, hsig, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg hc_pos.le hsum_pos.le)]
    exact div_pos (sq_pos_of_pos (mul_pos hc_pos hsum_pos)) (hσ k₀)
  have hlog_pos : 0 < Real.log (1 + sumrateSINR k₀ σ_sq W₁ Hvec) / Real.log 2 :=
    div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
  have hterm_pos : 0 < α k₀ * (Real.log (1 + sumrateSINR k₀ σ_sq W₁ Hvec) / Real.log 2) :=
    mul_pos hk₀α hlog_pos
  have hutil_pos : 0 < sumrateUtility α σ_sq W₁ Hvec := by
    rw [sumrateUtility_apply]
    refine lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun k ↦
          α k * (Real.log (1 + sumrateSINR k σ_sq W₁ Hvec) / Real.log 2))
        (fun k _ ↦ ?_) (Finset.mem_univ k₀))
    exact mul_nonneg (hα k) (div_nonneg
      (Real.log_nonneg (by linarith [sumrateSINR_nonneg (hσ k).le W₁ Hvec]))
      (Real.log_nonneg (by norm_num)))
  exact ⟨hmem, hutil_pos⟩

private lemma exists_pos_signal_of_isMaxOn {α σ_sq : Fin K → ℝ} {P : ℝ}
    {Hvec WStar : EuclideanSpace ℂ (Fin (M * K))}
    (hP : 0 < P) (hα : ∀ k : Fin K, 0 ≤ α k) (hσ : ∀ k : Fin K, 0 < σ_sq k)
    (hnd : ∃ k₀ : Fin K, 0 < α k₀ ∧ userSlice Hvec k₀ ≠ 0)
    (hmax : IsMaxOn (fun W' ↦ sumrateUtility α σ_sq W' Hvec) (powerBall M K P) WStar) :
    0 < sumrateUtility α σ_sq WStar Hvec ∧
      ∃ k₁ : Fin K, 0 < α k₁ ∧
        0 < ‖∑ m : Fin M, star (userSlice Hvec k₁ m) * userSlice WStar k₁ m‖ ^ 2 := by
  obtain ⟨k₀, hk₀α, hk₀H⟩ := hnd
  obtain ⟨hW₁_mem, hW₁_pos⟩ := sumrateUtility_singleUserBeamformer_pos hP hα hσ hk₀α hk₀H
  have hpos : 0 < sumrateUtility α σ_sq WStar Hvec := lt_of_lt_of_le hW₁_pos (hmax hW₁_mem)
  refine ⟨hpos, ?_⟩
  by_contra hnone
  push Not at hnone
  have hzero : sumrateUtility α σ_sq WStar Hvec = 0 := by
    rw [sumrateUtility_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkα : α k = 0
    · simp [hkα]
    · have hk_pos : 0 < α k := lt_of_le_of_ne (hα k) (Ne.symm hkα)
      have hsq_zero : ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice WStar k m‖ ^ 2 = 0 :=
        le_antisymm (hnone k hk_pos) (sq_nonneg _)
      rw [sumrateSINR_apply, hsq_zero, zero_div, add_zero, Real.log_one, zero_div, mul_zero]
  linarith

/-- Any maximizer `WStar` of `sumrateUtility` on `powerBall M K P` achieves strictly positive
utility under `0 < P`, `0 ≤ α`, `0 < σ_sq`, and nondegeneracy. -/
theorem sumrateUtility_pos_of_isMaxOn {α σ_sq : Fin K → ℝ} {P : ℝ}
    {Hvec WStar : EuclideanSpace ℂ (Fin (M * K))}
    (hP : 0 < P) (hα : ∀ k : Fin K, 0 ≤ α k) (hσ : ∀ k : Fin K, 0 < σ_sq k)
    (hnd : ∃ k₀ : Fin K, 0 < α k₀ ∧ userSlice Hvec k₀ ≠ 0)
    (hmax : IsMaxOn (fun W' ↦ sumrateUtility α σ_sq W' Hvec) (powerBall M K P) WStar) :
    0 < sumrateUtility α σ_sq WStar Hvec :=
  (exists_pos_signal_of_isMaxOn hP hα hσ hnd hmax).1

private lemma sumrateSINR_smul_real (k : Fin K) (σ_sq : Fin K → ℝ) (t : ℝ)
    (W Hvec : EuclideanSpace ℂ (Fin (M * K))) :
    sumrateSINR k σ_sq (t • W) Hvec =
      (t ^ 2 * ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice W k m‖ ^ 2) /
        (t ^ 2 * (∑ j ∈ Finset.univ.erase k,
          ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice W j m‖ ^ 2) + σ_sq k) := by
  have hinner : ∀ j : Fin K,
      ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice (t • W) j m‖ ^ 2 =
        t ^ 2 * ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice W j m‖ ^ 2 := by
    intro j
    have hmul : ∑ m : Fin M, star (userSlice Hvec k m) * userSlice (t • W) j m =
        (t : ℂ) * ∑ m : Fin M, star (userSlice Hvec k m) * userSlice W j m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [userSlice_apply, PiLp.smul_apply, Complex.real_smul]
      ring
    rw [hmul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [sumrateSINR_apply, hinner k]
  congr 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hinner j

/-- **Active power constraint at every `(2SSRM)` maximizer**: under `0 < P`, `0 ≤ α`, `0 < σ_sq`,
and nondegeneracy `∃ k₀, 0 < α k₀ ∧ userSlice Hvec k₀ ≠ 0`, any maximizer `WStar` on
`powerBall M K P` saturates the power budget: `‖WStar‖ ^ 2 = P`. -/
theorem norm_sq_eq_of_isMaxOn_sumrateUtility {α σ_sq : Fin K → ℝ} {P : ℝ}
    {Hvec WStar : EuclideanSpace ℂ (Fin (M * K))}
    (hP : 0 < P) (hα : ∀ k : Fin K, 0 ≤ α k) (hσ : ∀ k : Fin K, 0 < σ_sq k)
    (hnd : ∃ k₀ : Fin K, 0 < α k₀ ∧ userSlice Hvec k₀ ≠ 0)
    (hW : WStar ∈ powerBall M K P)
    (hmax : IsMaxOn (fun W' ↦ sumrateUtility α σ_sq W' Hvec) (powerBall M K P) WStar) :
    ‖WStar‖ ^ 2 = P := by
  have hle : ‖WStar‖ ^ 2 ≤ P := (mem_powerBall_iff_norm_sq_le hP.le).1 hW
  obtain ⟨hpos, k₁, hk₁α, hk₁s⟩ := exists_pos_signal_of_isMaxOn hP hα hσ hnd hmax
  have hW_ne : WStar ≠ 0 := by
    intro h0
    subst h0
    have h0_util : sumrateUtility α σ_sq 0 Hvec = 0 := by
      simp [sumrateUtility_apply, sumrateSINR_apply]
    linarith
  by_contra hne
  have hlt : ‖WStar‖ ^ 2 < P := lt_of_le_of_ne hle hne
  have hnorm_pos : 0 < ‖WStar‖ := norm_pos_iff.2 hW_ne
  have hsqrt_lt : ‖WStar‖ < Real.sqrt P := (Real.lt_sqrt (norm_nonneg _)).2 hlt
  let t : ℝ := Real.sqrt P / ‖WStar‖
  have ht_gt : 1 < t := (one_lt_div hnorm_pos).2 hsqrt_lt
  have ht_sq_gt : 1 < t ^ 2 := by nlinarith
  have htW_mem : t • WStar ∈ powerBall M K P := by
    rw [mem_powerBall_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hcalc : t * ‖WStar‖ = Real.sqrt P := div_mul_cancel₀ _ hnorm_pos.ne'
    exact hcalc.le
  have hsinr_le :
      ∀ k : Fin K, sumrateSINR k σ_sq WStar Hvec ≤ sumrateSINR k σ_sq (t • WStar) Hvec := by
    intro k
    rw [sumrateSINR_smul_real, sumrateSINR_apply]
    set s := ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice WStar k m‖ ^ 2
    set I := ∑ j ∈ Finset.univ.erase k,
      ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice WStar j m‖ ^ 2
    have hs : 0 ≤ s := sq_nonneg _
    have hI : 0 ≤ I := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hden1 : 0 < I + σ_sq k := add_pos_of_nonneg_of_pos hI (hσ k)
    have hden2 : 0 < t ^ 2 * I + σ_sq k := add_pos_of_nonneg_of_pos (by positivity) (hσ k)
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith [mul_nonneg hs (hσ k).le]
  have hsinr_lt : sumrateSINR k₁ σ_sq WStar Hvec < sumrateSINR k₁ σ_sq (t • WStar) Hvec := by
    rw [sumrateSINR_smul_real, sumrateSINR_apply]
    set s := ‖∑ m : Fin M, star (userSlice Hvec k₁ m) * userSlice WStar k₁ m‖ ^ 2
    set I := ∑ j ∈ Finset.univ.erase k₁,
      ‖∑ m : Fin M, star (userSlice Hvec k₁ m) * userSlice WStar j m‖ ^ 2
    have hI : 0 ≤ I := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hden1 : 0 < I + σ_sq k₁ := add_pos_of_nonneg_of_pos hI (hσ k₁)
    have hden2 : 0 < t ^ 2 * I + σ_sq k₁ := add_pos_of_nonneg_of_pos (by positivity) (hσ k₁)
    rw [div_lt_div_iff₀ hden1 hden2]
    nlinarith [mul_pos hk₁s (hσ k₁)]
  have hlog_le : ∀ k : Fin K,
      α k * (Real.log (1 + sumrateSINR k σ_sq WStar Hvec) / Real.log 2) ≤
      α k * (Real.log (1 + sumrateSINR k σ_sq (t • WStar) Hvec) / Real.log 2) := by
    intro k
    refine mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (Real.log_le_log (one_add_sumrateSINR_pos (hσ k).le WStar Hvec)
          (by linarith [hsinr_le k]))
        (Real.log_nonneg (by norm_num)))
      (hα k)
  have hlog_lt :
      α k₁ * (Real.log (1 + sumrateSINR k₁ σ_sq WStar Hvec) / Real.log 2) <
      α k₁ * (Real.log (1 + sumrateSINR k₁ σ_sq (t • WStar) Hvec) / Real.log 2) := by
    refine mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right
        (Real.log_lt_log (one_add_sumrateSINR_pos (hσ k₁).le WStar Hvec) (by linarith))
        (Real.log_pos (by norm_num)))
      hk₁α
  have hutil_lt : sumrateUtility α σ_sq WStar Hvec < sumrateUtility α σ_sq (t • WStar) Hvec := by
    rw [sumrateUtility_apply, sumrateUtility_apply]
    exact Finset.sum_lt_sum (fun k _ ↦ hlog_le k) ⟨k₁, Finset.mem_univ k₁, hlog_lt⟩
  exact absurd (hmax htW_mem) (not_le_of_gt hutil_lt)

/-- **Strict positivity of the radial derivative at any `(2SSRM)` maximizer**:
`0 < fderiv ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar WStar`. -/
theorem radial_deriv_sumrateUtility_pos {α σ_sq : Fin K → ℝ} {P : ℝ}
    {Hvec WStar : EuclideanSpace ℂ (Fin (M * K))}
    (hP : 0 < P) (hα : ∀ k : Fin K, 0 ≤ α k) (hσ : ∀ k : Fin K, 0 < σ_sq k)
    (hnd : ∃ k₀ : Fin K, 0 < α k₀ ∧ userSlice Hvec k₀ ≠ 0)
    (hmax : IsMaxOn (fun W' ↦ sumrateUtility α σ_sq W' Hvec) (powerBall M K P) WStar) :
    0 < fderiv ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar WStar := by
  obtain ⟨_, k₁, hk₁α, hk₁s⟩ := exists_pos_signal_of_isMaxOn hP hα hσ hnd hmax
  let s : Fin K → ℝ := fun k ↦
    ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice WStar k m‖ ^ 2
  let I : Fin K → ℝ := fun k ↦
    ∑ j ∈ Finset.univ.erase k,
      ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice WStar j m‖ ^ 2
  let d : Fin K → ℝ := fun k ↦
    α k * ((2 * s k * σ_sq k / (I k + σ_sq k) ^ 2 / (1 + sumrateSINR k σ_sq WStar Hvec)) /
      Real.log 2)
  have hd_sinr : ∀ k : Fin K,
      HasDerivAt (fun t : ℝ ↦ sumrateSINR k σ_sq (t • WStar) Hvec)
        (2 * s k * σ_sq k / (I k + σ_sq k) ^ 2) 1 := by
    intro k
    have hden_pos : 0 < I k + σ_sq k := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hσ k)
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * 1 ^ 1) 1 := hasDerivAt_pow 2 1
    have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2 * s k) ((2 * 1 ^ 1) * s k) 1 := hpow.mul_const (s k)
    have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 * I k + σ_sq k) ((2 * 1 ^ 1) * I k) 1 :=
      (hpow.mul_const (I k)).add_const (σ_sq k)
    have hdiv := hnum.div hden (by simpa using hden_pos.ne')
    have hval : ((2 * 1 ^ 1) * s k * (1 ^ 2 * I k + σ_sq k) -
        (1 ^ 2 * s k) * ((2 * 1 ^ 1) * I k)) / (1 ^ 2 * I k + σ_sq k) ^ 2 =
        2 * s k * σ_sq k / (I k + σ_sq k) ^ 2 := by ring
    rw [hval] at hdiv
    refine hdiv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    dsimp only [s, I, Pi.div_apply]
    exact sumrateSINR_smul_real k σ_sq t WStar Hvec
  have hd_term : ∀ k : Fin K,
      HasDerivAt (fun t : ℝ ↦
        α k * (Real.log (1 + sumrateSINR k σ_sq (t • WStar) Hvec) / Real.log 2)) (d k) 1 := by
    intro k
    have h1_pos : 0 < 1 + sumrateSINR k σ_sq ((1 : ℝ) • WStar) Hvec := by
      simpa using one_add_sumrateSINR_pos (hσ k).le WStar Hvec
    have hlog := ((hd_sinr k).const_add 1).log h1_pos.ne'
    have hdiv := hlog.div_const (Real.log 2)
    have hmul := hdiv.const_mul (α k)
    simpa [d] using hmul
  have hd_sum : HasDerivAt (fun t : ℝ ↦ sumrateUtility α σ_sq (t • WStar) Hvec)
      (∑ k : Fin K, d k) 1 := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hd_term k
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    exact sumrateUtility_apply α σ_sq (t • WStar) Hvec
  have hF_diff : DifferentiableAt ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar := by
    have hcont : ContDiff ℝ 2 (Function.uncurry (sumrateUtility (M := M) α σ_sq)) :=
      contDiff_sumrateUtility α hσ
    have hslice : ContDiff ℝ 2 (fun W ↦ sumrateUtility α σ_sq W Hvec) :=
      hcont.comp (contDiff_id.prodMk contDiff_const)
    exact hslice.differentiable (by simp) WStar
  have hγ : HasDerivAt (fun t : ℝ ↦ t • WStar) WStar 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const WStar
  have hF1 : HasFDerivAt (fun W ↦ sumrateUtility α σ_sq W Hvec)
      (fderiv ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar) ((1 : ℝ) • WStar) := by
    rw [one_smul]; exact hF_diff.hasFDerivAt
  have hchain : HasDerivAt ((fun W ↦ sumrateUtility α σ_sq W Hvec) ∘ fun t : ℝ ↦ t • WStar)
      (fderiv ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar WStar) 1 :=
    HasFDerivAt.comp_hasDerivAt 1 hF1 hγ
  rw [hchain.unique hd_sum]
  have hd_nonneg : ∀ k : Fin K, 0 ≤ d k := fun k ↦ by
    have hden_pos : 0 < I k + σ_sq k := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hσ k)
    have h1_pos : 0 < 1 + sumrateSINR k σ_sq WStar Hvec :=
      one_add_sumrateSINR_pos (hσ k).le WStar Hvec
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact mul_nonneg (hα k) (div_nonneg (div_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hσ k).le)
        (sq_nonneg _)) h1_pos.le) hlog2.le)
  have hd_k1_pos : 0 < d k₁ := by
    have hden_pos : 0 < I k₁ + σ_sq k₁ := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hσ k₁)
    have h1_pos : 0 < 1 + sumrateSINR k₁ σ_sq WStar Hvec :=
      one_add_sumrateSINR_pos (hσ k₁).le WStar Hvec
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact mul_pos hk₁α (div_pos (div_pos
      (div_pos (mul_pos (mul_pos (by norm_num) hk₁s) (hσ k₁)) (sq_pos_of_pos hden_pos))
      h1_pos) hlog2)
  exact lt_of_lt_of_le hd_k1_pos
    (Finset.single_le_sum (fun k _ ↦ hd_nonneg k) (Finset.mem_univ k₁))

private lemma re_inner_self {N : ℕ} (x : EuclideanSpace ℂ (Fin N)) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma hasFDerivAt_norm_sq_complex_eucl {N : ℕ} (x : EuclideanSpace ℂ (Fin N)) :
    HasFDerivAt (fun z : EuclideanSpace ℂ (Fin N) ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : EuclideanSpace ℂ (Fin N) ↦ ‖x + h‖ ^ 2 - ‖x‖ ^ 2 -
      ((2 : ℝ) • Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)) h) =
      fun h ↦ ‖h‖ ^ 2 := by
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, Complex.reCLM_apply,
      smul_eq_mul]
    have hinner : inner ℂ (x + h) (x + h) =
        inner ℂ x x + inner ℂ x h + inner ℂ h x + inner ℂ h h := by
      rw [inner_add_left, inner_add_right, inner_add_right]
      ring
    have hre_conj : (inner ℂ h x).re = (inner ℂ x h).re := by
      rw [← Complex.conj_re, inner_conj_symm]
    have hre : ‖x + h‖ ^ 2 = ‖x‖ ^ 2 + 2 * (inner ℂ x h).re + ‖h‖ ^ 2 := by
      rw [← re_inner_self (x + h), ← re_inner_self x, ← re_inner_self h, hinner]
      simp only [Complex.add_re, hre_conj]
      ring
    linarith
  rw [heq]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℂ (Fin N)) hc] with h hh
  rw [mem_ball_zero_iff] at hh
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)

private lemma hasFDerivAt_ssrmLagrangian_const {α σ_sq : Fin K → ℝ} (P : ℝ)
    {Hvec WStar : EuclideanSpace ℂ (Fin (M * K))} (lam : ℝ)
    (hF_diff : DifferentiableAt ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar) :
    HasFDerivAt (fun W ↦ ssrmLagrangian (sumrateUtility (M := M) α σ_sq)
      (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : Unit) ↦ Hvec) P
      (0 : EuclideanSpace ℝ (Fin 1)) () W lam)
      (fderiv ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar -
        lam • ((2 : ℝ) • Complex.reCLM.comp ((innerSL ℂ WStar).restrictScalars ℝ))) WStar := by
  have hG_fd : HasFDerivAt (fun W : EuclideanSpace ℂ (Fin (M * K)) ↦ lam * (‖W‖ ^ 2 - P))
      (lam • ((2 : ℝ) • Complex.reCLM.comp ((innerSL ℂ WStar).restrictScalars ℝ))) WStar :=
    ((hasFDerivAt_norm_sq_complex_eucl WStar).sub_const P).const_mul lam
  refine (hF_diff.hasFDerivAt.sub hG_fd).congr_of_eventuallyEq (Eventually.of_forall fun W ↦ ?_)
  dsimp only [Pi.sub_apply]
  exact ssrmLagrangian_apply _ _ _ _ _ _ _

private lemma two_mul_lam_mul_P_eq_radial_deriv {α σ_sq : Fin K → ℝ} {P : ℝ}
    {Hvec WStar : EuclideanSpace ℂ (Fin (M * K))} {lam : ℝ}
    (hF_diff : DifferentiableAt ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar)
    (hnorm_eq : ‖WStar‖ ^ 2 = P)
    (hstat : fderiv ℝ (fun W ↦ ssrmLagrangian (sumrateUtility (M := M) α σ_sq)
      (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : Unit) ↦ Hvec) P
      (0 : EuclideanSpace ℝ (Fin 1)) () W lam) WStar = 0) :
    2 * lam * P = fderiv ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar WStar := by
  have hL_fd := hasFDerivAt_ssrmLagrangian_const P lam hF_diff
  have hfd_zero : fderiv ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar -
      lam • ((2 : ℝ) • Complex.reCLM.comp ((innerSL ℂ WStar).restrictScalars ℝ)) = 0 := by
    rw [← hL_fd.fderiv, hstat]
  have heval := DFunLike.congr_fun hfd_zero WStar
  simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, Complex.reCLM_apply,
    smul_eq_mul] at heval
  rw [re_inner_self, hnorm_eq] at heval
  linarith

/-- **Strict complementarity slackness for `(2SSRM)`**: under `0 < P`, `0 ≤ α`, `0 < σ_sq`,
and nondegeneracy `∃ k₀, 0 < α k₀ ∧ userSlice Hvec k₀ ≠ 0`, any maximizer `WStar` on
`powerBall M K P` and any KKT multiplier `lam` satisfying stationarity of the repaired Lagrangian
`ssrmLagrangian` satisfies `‖WStar‖ ^ 2 = P ∧ 0 < lam`. -/
theorem sumrate_strict_complementarity {α σ_sq : Fin K → ℝ} {P : ℝ}
    {Hvec WStar : EuclideanSpace ℂ (Fin (M * K))} {lam : ℝ}
    (hP : 0 < P) (hα : ∀ k : Fin K, 0 ≤ α k) (hσ : ∀ k : Fin K, 0 < σ_sq k)
    (hnd : ∃ k₀ : Fin K, 0 < α k₀ ∧ userSlice Hvec k₀ ≠ 0)
    (hW : WStar ∈ powerBall M K P)
    (hmax : IsMaxOn (fun W' ↦ sumrateUtility α σ_sq W' Hvec) (powerBall M K P) WStar)
    (hstat : fderiv ℝ (fun W ↦ ssrmLagrangian (sumrateUtility (M := M) α σ_sq)
      (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : Unit) ↦ Hvec) P
      (0 : EuclideanSpace ℝ (Fin 1)) () W lam) WStar = 0) :
    ‖WStar‖ ^ 2 = P ∧ 0 < lam := by
  have hnorm_eq : ‖WStar‖ ^ 2 = P :=
    norm_sq_eq_of_isMaxOn_sumrateUtility hP hα hσ hnd hW hmax
  have hrad_pos : 0 < fderiv ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar WStar :=
    radial_deriv_sumrateUtility_pos hP hα hσ hnd hmax
  have hF_diff : DifferentiableAt ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar :=
    ((contDiff_sumrateUtility α hσ).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) WStar
  have hlam_eq := two_mul_lam_mul_P_eq_radial_deriv hF_diff hnorm_eq hstat
  exact ⟨hnorm_eq, by nlinarith⟩

/-- Existence and uniqueness of the strictly positive KKT multiplier at any `(2SSRM)`
maximizer. -/
theorem sumrate_existsUnique_kkt_multiplier {α σ_sq : Fin K → ℝ} {P : ℝ}
    {Hvec WStar : EuclideanSpace ℂ (Fin (M * K))}
    (hP : 0 < P) (hα : ∀ k : Fin K, 0 ≤ α k) (hσ : ∀ k : Fin K, 0 < σ_sq k)
    (hnd : ∃ k₀ : Fin K, 0 < α k₀ ∧ userSlice Hvec k₀ ≠ 0)
    (hW : WStar ∈ powerBall M K P)
    (hmax : IsMaxOn (fun W' ↦ sumrateUtility α σ_sq W' Hvec) (powerBall M K P) WStar) :
    ∃! lam : ℝ, 0 < lam ∧
      fderiv ℝ (fun W ↦ ssrmLagrangian (sumrateUtility (M := M) α σ_sq)
        (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : Unit) ↦ Hvec) P
        (0 : EuclideanSpace ℝ (Fin 1)) () W lam) WStar = 0 := by
  have hnorm_eq : ‖WStar‖ ^ 2 = P :=
    norm_sq_eq_of_isMaxOn_sumrateUtility hP hα hσ hnd hW hmax
  have hrad_pos : 0 < fderiv ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar WStar :=
    radial_deriv_sumrateUtility_pos hP hα hσ hnd hmax
  have hF_diff : DifferentiableAt ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar :=
    ((contDiff_sumrateUtility α hσ).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) WStar
  have hker : ∀ V : EuclideanSpace ℂ (Fin (M * K)),
      (inner ℂ WStar V).re = 0 →
      fderiv ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar V = 0 := by
    intro V hV
    have hnorm_line : ∀ s : ℝ, ‖WStar + s • V‖ ^ 2 = P + s ^ 2 * ‖V‖ ^ 2 := by
      intro s
      have hsV : s • V = (s : ℂ) • V := (Complex.coe_smul s V).symm
      have hinner : inner ℂ (WStar + s • V) (WStar + s • V) =
          inner ℂ WStar WStar + (s : ℂ) * inner ℂ WStar V +
            (s : ℂ) * inner ℂ V WStar + ((s ^ 2 : ℝ) : ℂ) * inner ℂ V V := by
        rw [hsV]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal]
        push_cast
        ring
      have h4 : (inner ℂ V WStar).re = 0 := by
        rw [← Complex.conj_re, inner_conj_symm, hV]
      rw [← re_inner_self (WStar + s • V), hinner]
      simp only [Complex.add_re, Complex.re_ofReal_mul, re_inner_self, hnorm_eq, hV, h4,
        mul_zero, add_zero]
    let r : ℝ → ℝ := fun s ↦ Real.sqrt P / Real.sqrt (P + s ^ 2 * ‖V‖ ^ 2)
    let γ : ℝ → EuclideanSpace ℂ (Fin (M * K)) := fun s ↦ r s • (WStar + s • V)
    have hq_pos : ∀ s : ℝ, 0 < P + s ^ 2 * ‖V‖ ^ 2 := fun s ↦
      add_pos_of_pos_of_nonneg hP (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hγ_mem : ∀ s : ℝ, γ s ∈ powerBall M K P := by
      intro s
      rw [mem_powerBall_iff_norm_sq_le hP.le]
      have hcalc : ‖γ s‖ ^ 2 = P := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
          mul_pow, div_pow, Real.sq_sqrt hP.le, Real.sq_sqrt (hq_pos s).le, hnorm_line s,
          div_mul_cancel₀ _ (hq_pos s).ne']
      exact hcalc.le
    have hγ0 : γ 0 = WStar := by
      simp [γ, r, div_self (Real.sqrt_pos.2 hP).ne']
    have hloc : IsLocalMax (fun s ↦ sumrateUtility α σ_sq (γ s) Hvec) 0 := by
      refine Filter.Eventually.of_forall fun s ↦ ?_
      dsimp only
      rw [hγ0]
      exact hmax (hγ_mem s)
    have hq_deriv : HasDerivAt (fun s : ℝ ↦ P + s ^ 2 * ‖V‖ ^ 2) 0 0 := by
      have h1 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖V‖ ^ 2)).const_add P
      simpa using h1
    have hsqrt_deriv : HasDerivAt (fun s : ℝ ↦ Real.sqrt (P + s ^ 2 * ‖V‖ ^ 2)) 0 0 := by
      have h1 := hq_deriv.sqrt (by simpa using hP.ne')
      simpa using h1
    have hr_deriv : HasDerivAt r 0 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (Real.sqrt P)).fun_div hsqrt_deriv
        (by simpa using (Real.sqrt_pos.2 hP).ne')
      simpa [r] using h1
    have hline_deriv : HasDerivAt (fun s : ℝ ↦ WStar + s • V) V 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add WStar
    have hγ_deriv : HasDerivAt γ V 0 := by
      have h1 := hr_deriv.smul hline_deriv
      have hr0 : r 0 = 1 := by simp [r, div_self (Real.sqrt_pos.2 hP).ne']
      have hγ_fun : γ = r • fun s ↦ WStar + s • V := rfl
      rw [hγ_fun]
      simpa [hr0] using h1
    have hcomp : HasDerivAt (fun s : ℝ ↦ sumrateUtility α σ_sq (γ s) Hvec)
        (fderiv ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar V) 0 := by
      have hF0 : HasFDerivAt (fun W ↦ sumrateUtility α σ_sq W Hvec)
          (fderiv ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar) (γ 0) := by
        simpa only [hγ0] using hF_diff.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt 0 hF0 hγ_deriv
    rw [← hcomp.deriv]
    exact hloc.deriv_eq_zero
  let lam₀ : ℝ := fderiv ℝ (fun W ↦ sumrateUtility α σ_sq W Hvec) WStar WStar / (2 * P)
  have hlam₀_pos : 0 < lam₀ := div_pos hrad_pos (by linarith)
  have hstat₀ : fderiv ℝ (fun W ↦ ssrmLagrangian (sumrateUtility (M := M) α σ_sq)
      (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : Unit) ↦ Hvec) P
      (0 : EuclideanSpace ℝ (Fin 1)) () W lam₀) WStar = 0 := by
    rw [(hasFDerivAt_ssrmLagrangian_const P lam₀ hF_diff).fderiv]
    ext U
    simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, Complex.reCLM_apply,
      smul_eq_mul]
    let c : ℝ := (inner ℂ WStar U).re / P
    have hUker : (inner ℂ WStar (U - c • WStar)).re = 0 := by
      have hcW : c • WStar = (c : ℂ) • WStar := (Complex.coe_smul c WStar).symm
      rw [hcW, inner_sub_right, inner_smul_right, Complex.sub_re,
        Complex.re_ofReal_mul, re_inner_self, hnorm_eq]
      simp [c, div_mul_cancel₀ _ hP.ne']
    have hFU := hker (U - c • WStar) hUker
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hFU
    rw [hFU]
    simp only [lam₀, c]
    field_simp [hP.ne']
    ring
  refine ⟨lam₀, ⟨hlam₀_pos, hstat₀⟩, fun lam ⟨_, hstat⟩ ↦ ?_⟩
  have heq := two_mul_lam_mul_P_eq_radial_deriv hF_diff hnorm_eq hstat
  calc lam = (2 * lam * P) / (2 * P) := by field_simp [hP.ne']
    _ = lam₀ := by rw [heq]

/-- **Non-vacuity witness for `(2SSRM)` strict complementarity**: for `M = 1`, `K = 1`, `P = 1`,
`α = 1`, `σ_sq = 1`, and `Hvec = 1`, `sumrateUtility` achieves its unique maximum (up to phase)
on `‖W‖ ^ 2 = 1` with strictly positive KKT multiplier `lam = (2 * Real.log 2)⁻¹ > 0`. -/
theorem exists_sumrate_strict_complementarity_witness :
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let σ_sq : Fin 1 → ℝ := fun _ ↦ 1
    let Hvec : EuclideanSpace ℂ (Fin (1 * 1)) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    let WStar : EuclideanSpace ℂ (Fin (1 * 1)) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    let lam : ℝ := (2 * Real.log 2)⁻¹
    WStar ∈ powerBall 1 1 1 ∧
    IsMaxOn (fun W ↦ sumrateUtility (M := 1) α σ_sq W Hvec) (powerBall 1 1 1) WStar ∧
    (∀ W ∈ powerBall 1 1 1,
      sumrateUtility (M := 1) α σ_sq W Hvec =
        sumrateUtility (M := 1) α σ_sq WStar Hvec ↔ ‖W‖ ^ 2 = 1) ∧
    ‖WStar‖ ^ 2 = 1 ∧
    0 < lam ∧
    fderiv ℝ (fun W ↦ ssrmLagrangian (sumrateUtility (M := 1) α σ_sq)
      (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : Unit) ↦ Hvec) 1
      (0 : EuclideanSpace ℝ (Fin 1)) () W lam) WStar = 0 := by
  intro α σ_sq Hvec WStar lam
  have hnorm_WStar : ‖WStar‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [WStar]
  have hWStar_mem : WStar ∈ powerBall 1 1 1 := by
    rw [mem_powerBall_iff_norm_sq_le zero_le_one, hnorm_WStar]
  have hutil_eq : ∀ W : EuclideanSpace ℂ (Fin (1 * 1)),
      sumrateUtility (M := 1) α σ_sq W Hvec = Real.log (1 + ‖W‖ ^ 2) / Real.log 2 := by
    intro W
    have h0 : finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) = (0 : Fin (1 * 1)) := by decide
    have hnormW : ‖W (finProdFinEquiv (0, 0))‖ ^ 2 = ‖W‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, h0]
      simp
    simp [sumrateUtility_apply, sumrateSINR_apply, userSlice_apply, α, σ_sq, Hvec, hnormW]
  have hmax :
      IsMaxOn (fun W ↦ sumrateUtility (M := 1) α σ_sq W Hvec) (powerBall 1 1 1) WStar := by
    intro W hW
    rw [mem_powerBall_iff_norm_sq_le zero_le_one] at hW
    change sumrateUtility (M := 1) α σ_sq W Hvec ≤ sumrateUtility (M := 1) α σ_sq WStar Hvec
    rw [hutil_eq W, hutil_eq WStar, hnorm_WStar]
    refine div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by linarith)) (Real.log_nonneg (by norm_num))
  have huniq : ∀ W ∈ powerBall 1 1 1,
      sumrateUtility (M := 1) α σ_sq W Hvec =
        sumrateUtility (M := 1) α σ_sq WStar Hvec ↔ ‖W‖ ^ 2 = 1 := by
    intro W _
    rw [hutil_eq W, hutil_eq WStar, hnorm_WStar]
    have hlog2 : (Real.log 2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    constructor
    · intro h
      have hlog : Real.log (1 + ‖W‖ ^ 2) = Real.log 2 := by
        exact (div_left_inj₀ hlog2).1 (by simpa [one_add_one_eq_two] using h)
      have harg := Real.log_injOn_pos
        (Set.mem_Ioi.2 (by linarith [sq_nonneg (‖W‖)])) (Set.mem_Ioi.2 (by norm_num)) hlog
      linarith
    · intro h
      rw [h]
  have hlam_pos : 0 < lam := inv_pos.2 (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  have hstat : fderiv ℝ (fun W ↦ ssrmLagrangian (sumrateUtility (M := 1) α σ_sq)
      (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : Unit) ↦ Hvec) 1
      (0 : EuclideanSpace ℝ (Fin 1)) () W lam) WStar = 0 := by
    have hL_eq : (fun W : EuclideanSpace ℂ (Fin (1 * 1)) ↦
        ssrmLagrangian (sumrateUtility (M := 1) α σ_sq)
          (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : Unit) ↦ Hvec) 1
          (0 : EuclideanSpace ℝ (Fin 1)) () W lam) =
        ((fun W : EuclideanSpace ℂ (Fin (1 * 1)) ↦ Real.log (1 + ‖W‖ ^ 2) * (Real.log 2)⁻¹) -
          fun W ↦ lam * (‖W‖ ^ 2 - 1)) := by
      ext W; rw [ssrmLagrangian_apply, hutil_eq W, div_eq_mul_inv]; rfl
    rw [hL_eq]
    have hnorm_fd := hasFDerivAt_norm_sq_complex_eucl WStar
    have h1norm_fd := hnorm_fd.const_add 1
    have hlog_fd := (h1norm_fd.log (by linarith [sq_nonneg (‖WStar‖)])).mul_const (Real.log 2)⁻¹
    have hpen_fd := (hnorm_fd.sub_const 1).const_mul lam
    have hdiff_fd := hlog_fd.sub hpen_fd
    rw [hdiff_fd.fderiv]
    ext V
    simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, Complex.reCLM_apply,
      smul_eq_mul, hnorm_WStar, one_add_one_eq_two, lam]
    ring
  exact ⟨hWStar_mem, hmax, huniq, hnorm_WStar, hlam_pos, hstat⟩

end StrictComplementarity

end Papers.arxiv_2304_11464
