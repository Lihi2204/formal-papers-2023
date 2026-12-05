module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxiong Chen, Lingwei Ma, "Gibbons'
   conjecture for entire solutions of master equations", arXiv:2304.07888,
   https://arxiv.org/abs/2304.07888, DOI: https://doi.org/10.1142/s0219199724500305. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FractionalHeatOperator
public import Papers.arxiv_2304_07888.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Smooth Cutoff Bounds, Erratum Counterexample, and Parabolic Rescaling

This module formalizes the fractional heat master operator estimates for smooth space-time
cutoffs from Section 2 (`\label{mlem1}`, `\label{coro1}`) of `arXiv:2304.07888`, together with
the genuine-carrier disproof showing that the bound in Lemma 2.1 cannot depend solely on `(n, s)`
independently of the cutoff `η`, and its quantitative `C^{2, 1}` and fixed-cutoff repairs, all
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.07888».abs_masterOperator_cutoff_le_of_deriv_bounds`: quantitative
  `C^{2, 1}` bound `|((∂_t - Δ)^s η)(p)| ≤ cutoffBoundFactor n s * (M₀ + M_t + M_xx)` repairing
  Lemma 2.1.
* `Papers.«arxiv-2304.07888».exists_masterOperator_bound_of_smooth_cutoff`: fixed-cutoff
  boundedness of `(∂_t - Δ)^s η` for any smooth `η` supported in `B_1(0) × (-1, 1)` with values
  in `[0, 1]`.
* `Papers.«arxiv-2304.07888».canonicalCutoff`, `Papers.«arxiv-2304.07888».canonicalCutoffBound`,
  `Papers.«arxiv-2304.07888».abs_masterOperator_canonicalCutoff_le`: canonical unit-cylinder bump
  function `η` (`η(0, 0) = 1`, `tsupport η ⊆ B_1(0) × (-1, 1)`) and its global `(∂_t - Δ)^s`
  bound `canonicalCutoffBound n s > 0`.
* `Papers.«arxiv-2304.07888».masterOperator_canonicalCutoff_pos_zero`,
  `Papers.«arxiv-2304.07888».not_exists_uniform_cutoff_bound`,
  `Papers.«arxiv-2304.07888».not_exists_uniform_compact_cutoff_bound`: compiling counterexample
  refuting the `η`-independent `C_0(n, s)` claim in Lemma 2.1 via parabolic dilation `η_k` of
  `canonicalCutoff n`.
* `Papers.«arxiv-2304.07888».abs_masterOperator_rescaleCutoff_le`,
  `Papers.«arxiv-2304.07888».abs_masterOperator_canonicalRescaleCutoff_le`: Corollary 2.2
  (`r^{-2s}` scaling bound on `B_r(x₀) × (t₀ - r², t₀ + r²)` and globally).

## Source correspondence

* Lemma 2.1 (`\label{mlem1}`, `\eqref{lem}`–`\eqref{lem5}`): `main.tex:706-784`.
* Corollary 2.2 (`\label{coro1}`): `main.tex:786-791`.

## Formalization notes

* Lemma 2.1 (`main.tex:706-711`, `780-784`) asserts a constant `C_0 = C_0(n, s)` uniform over all
  `η ∈ C_0^∞(B_1(0) × (-1, 1))` taking values in `[0, 1]`. This is false as stated: shrinking the
  support inside `B_1(0) × (-1, 1)` via `η_k(x, t) = η(k x, k² t)` preserves smoothness, support
  in `B_1(0) × (-1, 1)`, and values in `[0, 1]`, while scaling `(∂_t - Δ)^s η_k(0, 0) = k^{2s}
  (∂_t - Δ)^s η(0, 0) → +∞` (`not_exists_uniform_cutoff_bound`). See
  `abs_masterOperator_cutoff_le_of_deriv_bounds` and
  `exists_masterOperator_bound_of_smooth_cutoff` for the repaired statements.
-/

public section

namespace Papers.arxiv_2304_07888

open Filter MeasureTheory Metric Set
open scoped Topology

noncomputable section

/-! ### 1. Quantitative `C^{2, 1}` Repair and Fixed-Cutoff Boundedness (Lemma 2.1) -/

/-- **Quantitative `C^{2, 1}` repair of Lemma 2.1**: if `0 < s < 1` and `η : ℝ^n × ℝ → ℝ` is
smooth with `support η ⊆ B_1(0) × (-1, 1)` and global bounds `|η| ≤ M₀`, `|∂_t η| ≤ M_t`, and
`‖D_x^2 η‖ ≤ M_xx`, then `|(∂_t - Δ)^s η(p)| ≤ cutoffBoundFactor n s * (M₀ + M_t + M_xx)`
at every point `p ∈ ℝ^n × ℝ`. -/
theorem abs_masterOperator_cutoff_le_of_deriv_bounds {n : ℕ} {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {η : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_supp :
      Function.support η ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Set.Ioo (-1) 1)
    {M₀ Mt Mxx : ℝ} (hM₀ : 0 ≤ M₀) (hMt : 0 ≤ Mt) (hMxx : 0 ≤ Mxx)
    (hb₀ : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, |η q| ≤ M₀)
    (hbt : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, |deriv (fun τ ↦ η (q.1, τ)) q.2| ≤ Mt)
    (hbxx : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
      ‖iteratedFDeriv ℝ 2 (fun y ↦ η (y, q.2)) q.1‖ ≤ Mxx)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    |FractionalHeat.masterOperator s η p| ≤
      FractionalHeat.cutoffBoundFactor n s * (M₀ + Mt + Mxx) := by
  simpa [finrank_euclideanSpace_fin] using
    FractionalHeat.abs_masterOperator_cutoff_le hs₀ hs₁ hη_smooth hη_supp hM₀ hMt hMxx
      hb₀ hbt hbxx p

/-- **Fixed-cutoff boundedness (repaired Lemma 2.1)**: for `0 < s < 1` and any fixed smooth
cutoff `η : ℝ^n × ℝ → ℝ` with `support η ⊆ B_1(0) × (-1, 1)` and values in `[0, 1]`, there
exists `C₀ > 0` (depending on `n`, `s`, and `η`) such that `|(∂_t - Δ)^s η(p)| ≤ C₀` for all
`p ∈ ℝ^n × ℝ` (and in particular on `B_1(0) × (-1, 1)`). -/
theorem exists_masterOperator_bound_of_smooth_cutoff {n : ℕ} {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {η : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_supp :
      Function.support η ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Set.Ioo (-1) 1)
    (hη_Icc : ∀ p, η p ∈ Set.Icc 0 1) :
    ∃ C₀ > 0, ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |FractionalHeat.masterOperator s η p| ≤ C₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  let K : Set (E × ℝ) := Metric.closedBall (0 : E) 1 ×ˢ Set.Icc (-1) 1
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : E) 1).prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0),
    Metric.ball_subset_closedBall (Metric.mem_ball_self zero_lt_one), ⟨by norm_num, by norm_num⟩⟩
  have hη_ev_zero : ∀ p ∉ K, η =ᶠ[𝓝 p] 0 := fun p hp ↦ by
    filter_upwards [(isClosed_closedBall.prod isClosed_Icc).isOpen_compl.mem_nhds hp] with q hq
    by_contra hne
    exact hq ((Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self)
      (hη_supp (Function.mem_support.mpr hne)))
  have hcont1 : ContinuousOn (fun q : E × ℝ ↦ ‖iteratedFDeriv ℝ 1 η q‖) K :=
    ((hη_smooth.iteratedFDeriv_right (m := (0 : ℕ∞)) (i := 1)
      (by simp)).continuous.norm).continuousOn
  have hcont2 : ContinuousOn (fun q : E × ℝ ↦ ‖iteratedFDeriv ℝ 2 η q‖) K :=
    ((hη_smooth.iteratedFDeriv_right (m := (0 : ℕ∞)) (i := 2)
      (by simp)).continuous.norm).continuousOn
  obtain ⟨q₁, _, hq₁⟩ := hK_comp.exists_isMaxOn hK_ne hcont1
  obtain ⟨q₂, _, hq₂⟩ := hK_comp.exists_isMaxOn hK_ne hcont2
  let Mt : ℝ := ‖iteratedFDeriv ℝ 1 η q₁‖
  let Mxx : ℝ := ‖iteratedFDeriv ℝ 2 η q₂‖
  have hMt_nn : 0 ≤ Mt := norm_nonneg _
  have hMxx_nn : 0 ≤ Mxx := norm_nonneg _
  have hb₀ : ∀ q : E × ℝ, |η q| ≤ 1 := fun q ↦
    abs_le.mpr ⟨by linarith [(hη_Icc q).1], (hη_Icc q).2⟩
  have hbt : ∀ q : E × ℝ, |deriv (fun τ ↦ η (q.1, τ)) q.2| ≤ Mt := fun q ↦ by
    have hhd : HasDerivAt (fun τ : ℝ ↦ η (q.1, τ)) (fderiv ℝ η q ((0 : E), 1)) q.2 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (q.1, τ)) ((0 : E), 1) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      exact (hη_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt
        q.2 h1
    rw [hhd.deriv]
    have hle_fd : |fderiv ℝ η q ((0 : E), 1)| ≤ ‖iteratedFDeriv ℝ 1 η q‖ := by
      have hnorm1 : ‖((0 : E), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      have h1 : |fderiv ℝ η q ((0 : E), 1)| ≤ ‖fderiv ℝ η q‖ * ‖((0 : E), (1 : ℝ))‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ η q) ((0 : E), 1)
      have h2 : ‖fderiv ℝ η q‖ = ‖iteratedFDeriv ℝ 1 η q‖ := by
        have hc : continuousMultilinearCurryFin1 ℝ (E × ℝ) ℝ (iteratedFDeriv ℝ 1 η q) =
            fderiv ℝ η q := by
          apply ContinuousLinearMap.ext
          intro v
          simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
        rw [← hc, LinearIsometryEquiv.norm_map]
      rw [hnorm1, mul_one, h2] at h1
      exact h1
    by_cases hqK : q ∈ K
    · exact hle_fd.trans (hq₁ hqK)
    · have hz : iteratedFDeriv ℝ 1 η q = 0 := by
        rw [(hη_ev_zero q hqK).iteratedFDeriv ℝ 1 |>.eq_of_nhds, iteratedFDeriv_zero]
        rfl
      rw [hz, norm_zero] at hle_fd
      exact hle_fd.trans hMt_nn
  have hbxx : ∀ q : E × ℝ, ‖iteratedFDeriv ℝ 2 (fun y ↦ η (y, q.2)) q.1‖ ≤ Mxx := fun q ↦ by
    let inl := ContinuousLinearMap.inl ℝ E ℝ
    let ft : E × ℝ → ℝ := fun z ↦ η (z + ((0 : E), q.2))
    have hft : ContDiff ℝ (⊤ : ℕ∞) ft := hη_smooth.comp (contDiff_id.add contDiff_const)
    have hcomp : iteratedFDeriv ℝ 2 (fun y : E ↦ η (y, q.2)) q.1 =
        (iteratedFDeriv ℝ 2 η q).compContinuousLinearMap (fun _ ↦ inl) := by
      have hc := inl.iteratedFDeriv_comp_right hft q.1 (i := 2) (by simp)
      have hfun : ft ∘ inl = fun y : E ↦ η (y, q.2) := by funext y; simp [ft, inl]
      have hsh := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := η) 2 ((0 : E), q.2) (inl q.1)
      have hp_eq : inl q.1 + ((0 : E), q.2) = q := by ext <;> simp [inl]
      rw [hfun] at hc
      rw [hc, show iteratedFDeriv ℝ 2 ft (inl q.1) = iteratedFDeriv ℝ 2 η q by
        simpa [ft, hp_eq] using hsh]
    have hinl_le : ‖inl‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [inl, Prod.norm_def]
    have hle2 : ‖iteratedFDeriv ℝ 2 (fun y ↦ η (y, q.2)) q.1‖ ≤ ‖iteratedFDeriv ℝ 2 η q‖ := by
      rw [hcomp]
      calc
        ‖(iteratedFDeriv ℝ 2 η q).compContinuousLinearMap (fun _ ↦ inl)‖
          ≤ ‖iteratedFDeriv ℝ 2 η q‖ * ∏ _ : Fin 2, ‖inl‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ ‖iteratedFDeriv ℝ 2 η q‖ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [Fin.prod_univ_two]
            simpa only [mul_one] using mul_le_mul hinl_le hinl_le (norm_nonneg _) zero_le_one
        _ = ‖iteratedFDeriv ℝ 2 η q‖ := mul_one _
    by_cases hqK : q ∈ K
    · exact hle2.trans (hq₂ hqK)
    · have hz : iteratedFDeriv ℝ 2 η q = 0 := by
        rw [(hη_ev_zero q hqK).iteratedFDeriv ℝ 2 |>.eq_of_nhds, iteratedFDeriv_zero]
        rfl
      rw [hz, norm_zero] at hle2
      exact hle2.trans hMxx_nn
  refine ⟨FractionalHeat.cutoffBoundFactor n s * (1 + Mt + Mxx),
    mul_pos (FractionalHeat.cutoffBoundFactor_pos n hs₀ hs₁) (by linarith), fun p ↦ ?_⟩
  exact abs_masterOperator_cutoff_le_of_deriv_bounds hs₀ hs₁ hη_smooth hη_supp zero_le_one hMt_nn
    hMxx_nn hb₀ hbt hbxx p

/-! ### 2. Canonical Reference Smooth Space-Time Cutoff -/

/-- Canonical smooth compactly supported space-time cutoff `η : ℝ^n × ℝ → ℝ` supported in
`B_1(0) × (-1, 1)` with values in `[0, 1]` and equal to `1` on `B_{1/2}(0) × (-1/2, 1/2)`. -/
def canonicalCutoff (n : ℕ) : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
  Classical.choose
    (FractionalHeat.exists_smooth_spacetime_cutoff (E := EuclideanSpace ℝ (Fin n)))

theorem canonicalCutoff_def (n : ℕ) :
    canonicalCutoff n =
      Classical.choose
        (FractionalHeat.exists_smooth_spacetime_cutoff (E := EuclideanSpace ℝ (Fin n))) := by
  rfl

/-- `canonicalCutoff n` is globally smooth (`C^∞`). -/
theorem contDiff_canonicalCutoff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (canonicalCutoff n) :=
  (Classical.choose_spec
    (FractionalHeat.exists_smooth_spacetime_cutoff (E := EuclideanSpace ℝ (Fin n)))).1

/-- `canonicalCutoff n` has compact support. -/
theorem hasCompactSupport_canonicalCutoff (n : ℕ) : HasCompactSupport (canonicalCutoff n) :=
  (Classical.choose_spec
    (FractionalHeat.exists_smooth_spacetime_cutoff (E := EuclideanSpace ℝ (Fin n)))).2.1

/-- The topological support of `canonicalCutoff n` is contained in `B_1(0) × (-1, 1)`. -/
theorem tsupport_canonicalCutoff_subset (n : ℕ) :
    tsupport (canonicalCutoff n) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Set.Ioo (-1) 1 :=
  (Classical.choose_spec
    (FractionalHeat.exists_smooth_spacetime_cutoff (E := EuclideanSpace ℝ (Fin n)))).2.2.1

/-- The support of `canonicalCutoff n` is contained in `B_1(0) × (-1, 1)`. -/
theorem support_canonicalCutoff_subset (n : ℕ) :
    Function.support (canonicalCutoff n) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Set.Ioo (-1) 1 :=
  (subset_tsupport _).trans (tsupport_canonicalCutoff_subset n)

/-- `canonicalCutoff n` takes values in `[0, 1]` everywhere. -/
theorem canonicalCutoff_mem_Icc (n : ℕ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    canonicalCutoff n p ∈ Set.Icc 0 1 :=
  (Classical.choose_spec
    (FractionalHeat.exists_smooth_spacetime_cutoff (E := EuclideanSpace ℝ (Fin n)))).2.2.2.1 p

/-- `canonicalCutoff n` equals `1` on the inner cylinder `B_{1/2}(0) × (-1/2, 1/2)`. -/
theorem canonicalCutoff_eq_one_on_half (n : ℕ) {p : EuclideanSpace ℝ (Fin n) × ℝ}
    (hp : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Set.Ioo (-1 / 2) (1 / 2)) :
    canonicalCutoff n p = 1 :=
  (Classical.choose_spec
    (FractionalHeat.exists_smooth_spacetime_cutoff (E := EuclideanSpace ℝ (Fin n)))).2.2.2.2 p hp

/-- `canonicalCutoff n` attains its global maximum value `1` at the origin `(0, 0)`. -/
@[simp]
theorem canonicalCutoff_zero_zero (n : ℕ) : canonicalCutoff n (0, 0) = 1 := by
  refine canonicalCutoff_eq_one_on_half n ⟨Metric.mem_ball_self (by norm_num), ?_⟩
  norm_num

/-- `canonicalCutoff n` vanishes outside `B_1(0) × (-1, 1)`. -/
theorem canonicalCutoff_eq_zero_of_notMem (n : ℕ) {p : EuclideanSpace ℝ (Fin n) × ℝ}
    (hp : p ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Set.Ioo (-1) 1) :
    canonicalCutoff n p = 0 := by
  by_contra hne
  exact hp (support_canonicalCutoff_subset n (Function.mem_support.mpr hne))

/-- Global boundedness of `(∂_t - Δ)^s (canonicalCutoff n)` for `0 < s < 1`. -/
theorem exists_canonicalCutoff_masterOperator_bound (n : ℕ) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C₀ > 0, ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      |FractionalHeat.masterOperator s (canonicalCutoff n) p| ≤ C₀ :=
  exists_masterOperator_bound_of_smooth_cutoff hs₀ hs₁ (contDiff_canonicalCutoff n)
    (support_canonicalCutoff_subset n) (canonicalCutoff_mem_Icc n)

/-- Chosen positive global bound `C_0(n, s) > 0` for `|(∂_t - Δ)^s (canonicalCutoff n)|`. -/
def canonicalCutoffBound (n : ℕ) (s : ℝ) : ℝ :=
  if h : 0 < s ∧ s < 1 then
    Classical.choose (exists_canonicalCutoff_masterOperator_bound n h.1 h.2)
  else 1

theorem canonicalCutoffBound_def (n : ℕ) (s : ℝ) :
    canonicalCutoffBound n s =
      if h : 0 < s ∧ s < 1 then
        Classical.choose (exists_canonicalCutoff_masterOperator_bound n h.1 h.2)
      else 1 := by
  rfl

/-- Strict positivity of `canonicalCutoffBound n s` for every `n` and `s`. -/
theorem canonicalCutoffBound_pos (n : ℕ) (s : ℝ) : 0 < canonicalCutoffBound n s := by
  rw [canonicalCutoffBound_def]
  split_ifs with h
  · exact (Classical.choose_spec (exists_canonicalCutoff_masterOperator_bound n h.1 h.2)).1
  · exact zero_lt_one

/-- Global bound `|(∂_t - Δ)^s (canonicalCutoff n)(p)| ≤ canonicalCutoffBound n s` for
`0 < s < 1`. -/
theorem abs_masterOperator_canonicalCutoff_le (n : ℕ) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    |FractionalHeat.masterOperator s (canonicalCutoff n) p| ≤ canonicalCutoffBound n s := by
  have h : 0 < s ∧ s < 1 := ⟨hs₀, hs₁⟩
  rw [canonicalCutoffBound_def]
  split_ifs
  exact (Classical.choose_spec (exists_canonicalCutoff_masterOperator_bound n h.1 h.2)).2 p

/-! ### 3. Disproof of the `η`-Independent Constant `C_0(n, s)` in Lemma 2.1 -/

/-- Strict positivity of `(∂_t - Δ)^s (canonicalCutoff n) (0, 0)` for `0 < s < 1`, proved via
the strong past maximum principle (`eq_on_past_of_masterOperator_eq_zero`) since `(0, 0)` is a
global maximum with value `1` while `canonicalCutoff n = 0` on `ℝ^n × (-∞, -1)`. -/
theorem masterOperator_canonicalCutoff_pos_zero (n : ℕ) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < FractionalHeat.masterOperator s (canonicalCutoff n) (0, 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  let η : E × ℝ → ℝ := canonicalCutoff n
  have hη_loc : ParabolicHolder.IsLocalParabolicHolder 1 Set.univ η :=
    ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one (contDiff_canonicalCutoff n)
  have hη_slow : FractionalHeat.MemSlowlyIncreasing s η :=
    FractionalHeat.MemSlowlyIncreasing.of_hasCompactSupport
      (contDiff_canonicalCutoff n).continuous (hasCompactSupport_canonicalCutoff n)
  have hmax : ∀ y : E, ∀ τ < (0 : ℝ), η (y, τ) ≤ η (0, 0) := fun y τ _ ↦ by
    have hle1 : η (y, τ) ≤ 1 := (canonicalCutoff_mem_Icc n (y, τ)).2
    have h1 : η (0, 0) = 1 := canonicalCutoff_zero_zero n
    linarith
  have hnn : 0 ≤ FractionalHeat.masterOperator s η (0, 0) :=
    FractionalHeat.masterOperator_nonneg_of_past_max s hmax
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  have hzero' : FractionalHeat.masterOperator s η (0, 0) = 0 := hzero.symm
  let V : Set (E × ℝ) := Set.univ ×ˢ Set.Iio (-1 : ℝ)
  have hV_sub : V ⊆ Set.univ ×ˢ Set.Iio (0 : ℝ) :=
    Set.prod_mono Subset.rfl (Iio_subset_Iio (by norm_num))
  have hV_open : IsOpen V := isOpen_univ.prod isOpen_Iio
  have heq : ∀ q ∈ V, η q = η (0, 0) :=
    FractionalHeat.eq_on_past_of_masterOperator_eq_zero hs₀ hs₁ hs₁ hη_loc hη_slow
      (mem_univ (0, 0)) hmax hzero' hV_sub hV_open
      (contDiff_canonicalCutoff n).continuous.continuousOn
  have hval := heq ((0 : E), (-2 : ℝ)) ⟨trivial, by norm_num⟩
  have h0 : η ((0 : E), (-2 : ℝ)) = 0 :=
    canonicalCutoff_eq_zero_of_notMem n fun hmem ↦ by linarith [hmem.2.1]
  have h1 : η (0, 0) = 1 := canonicalCutoff_zero_zero n
  linarith

/-- **Genuine-carrier disproof of Lemma 2.1 (`Function.support` version)**: for any `n : ℕ` and
`0 < s < 1`, no constant `C₀ > 0` independent of the cutoff `η` bounds
`|(∂_t - Δ)^s η|` uniformly over all `η ∈ C_0^∞(B_1(0) × (-1, 1))` with values in `[0, 1]`. -/
theorem not_exists_uniform_cutoff_bound {n : ℕ} {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ¬ ∃ C₀ > 0, ∀ η : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η →
      Function.support η ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Set.Ioo (-1) 1 →
      (∀ p, η p ∈ Set.Icc 0 1) →
      ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Set.Ioo (-1) 1,
        |FractionalHeat.masterOperator s η p| ≤ C₀ := by
  rintro ⟨C₀, hC₀_pos, hbound⟩
  let E := EuclideanSpace ℝ (Fin n)
  let c₀ : ℝ := FractionalHeat.masterOperator s (canonicalCutoff n) (0, 0)
  have hc₀_pos : 0 < c₀ := masterOperator_canonicalCutoff_pos_zero n hs₀ hs₁
  have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (2 * s) * c₀) atTop atTop := by
    have hpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (2 * s)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < 2 * s)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    exact hpow.atTop_mul_const hc₀_pos
  obtain ⟨k, hk⟩ := eventually_atTop.mp (htend.eventually_gt_atTop C₀)
  have hk₀ : C₀ < ((k : ℝ) + 1) ^ (2 * s) * c₀ := hk k le_rfl
  let r : ℝ := (k : ℝ) + 1
  have hr_ge_one : 1 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hr_pos : 0 < r := by linarith
  let ηk : E × ℝ → ℝ := fun q ↦ canonicalCutoff n (r • q.1, r ^ 2 * q.2)
  have hηk_smooth : ContDiff ℝ (⊤ : ℕ∞) ηk :=
    (contDiff_canonicalCutoff n).comp
      ((contDiff_fst.const_smul r).prodMk (contDiff_const.mul contDiff_snd))
  have hηk_supp : Function.support ηk ⊆ Metric.ball (0 : E) 1 ×ˢ Set.Ioo (-1) 1 := by
    intro q hq
    have hmem := support_canonicalCutoff_subset n (Function.mem_support.mpr hq)
    rw [mem_prod, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le,
      mem_Ioo] at hmem
    have hx : ‖q.1‖ < 1 := by nlinarith [norm_nonneg q.1]
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    have ht1 : -1 < q.2 := by nlinarith
    have ht2 : q.2 < 1 := by nlinarith
    exact ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hx), ⟨ht1, ht2⟩⟩
  have hηk_Icc : ∀ p, ηk p ∈ Set.Icc 0 1 := fun p ↦ canonicalCutoff_mem_Icc n _
  have hp0 : ((0 : E), (0 : ℝ)) ∈ Metric.ball (0 : E) 1 ×ˢ Set.Ioo (-1) 1 := by
    refine ⟨Metric.mem_ball_self zero_lt_one, ?_⟩
    norm_num
  have hval := hbound ηk hηk_smooth hηk_supp hηk_Icc (0, 0) hp0
  have hscale : FractionalHeat.masterOperator s ηk (0, 0) = r ^ (2 * s) * c₀ := by
    simpa [ηk, c₀, smul_zero, mul_zero] using
      FractionalHeat.masterOperator_parabolicScale s hr_pos (canonicalCutoff n) ((0 : E), 0)
  rw [hscale, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hr_pos _) hc₀_pos)] at hval
  linarith

/-- **Genuine-carrier disproof of Lemma 2.1 (`HasCompactSupport` and `tsupport` version)**: no
`η`-independent constant `C₀ > 0` bounds `|(∂_t - Δ)^s η|` over all smooth cutoffs `η` with
compact support inside `B_1(0) × (-1, 1)` and values in `[0, 1]`. -/
theorem not_exists_uniform_compact_cutoff_bound {n : ℕ} {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    ¬ ∃ C₀ > 0, ∀ η : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η →
      HasCompactSupport η →
      tsupport η ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Set.Ioo (-1) 1 →
      (∀ p, η p ∈ Set.Icc 0 1) →
      ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Set.Ioo (-1) 1,
        |FractionalHeat.masterOperator s η p| ≤ C₀ := by
  rintro ⟨C₀, hC₀_pos, hbound⟩
  let E := EuclideanSpace ℝ (Fin n)
  let c₀ : ℝ := FractionalHeat.masterOperator s (canonicalCutoff n) (0, 0)
  have hc₀_pos : 0 < c₀ := masterOperator_canonicalCutoff_pos_zero n hs₀ hs₁
  have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (2 * s) * c₀) atTop atTop := by
    have hpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (2 * s)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < 2 * s)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    exact hpow.atTop_mul_const hc₀_pos
  obtain ⟨k, hk⟩ := eventually_atTop.mp (htend.eventually_gt_atTop C₀)
  have hk_gt : C₀ < ((k : ℝ) + 1) ^ (2 * s) * c₀ := hk k le_rfl
  let r : ℝ := (k : ℝ) + 1
  have hr_ge_one : 1 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hr_pos : 0 < r := by linarith
  let ηk : E × ℝ → ℝ := fun q ↦ canonicalCutoff n (r • q.1, r ^ 2 * q.2)
  have hηk_smooth : ContDiff ℝ (⊤ : ℕ∞) ηk :=
    (contDiff_canonicalCutoff n).comp
      ((contDiff_fst.const_smul r).prodMk (contDiff_const.mul contDiff_snd))
  let Φ : E × ℝ ≃ₜ E × ℝ :=
    (Homeomorph.smulOfNeZero r hr_pos.ne').prodCongr
      (Homeomorph.mulLeft₀ (r ^ 2) (sq_pos_of_pos hr_pos).ne')
  have hΦ_apply : ∀ q : E × ℝ, Φ q = (r • q.1, r ^ 2 * q.2) := fun _ ↦ rfl
  have hηk_tsupp : tsupport ηk ⊆ Metric.ball (0 : E) 1 ×ˢ Set.Ioo (-1) 1 := by
    have hpre : tsupport ηk ⊆ Φ ⁻¹' tsupport (canonicalCutoff n) := by
      have hsupp_eq : Function.support ηk = Φ ⁻¹' Function.support (canonicalCutoff n) := by
        ext q
        simp [ηk, hΦ_apply]
      rw [tsupport, hsupp_eq]
      exact Φ.continuous.closure_preimage_subset _
    intro q hq
    have hmem : (r • q.1, r ^ 2 * q.2) ∈ Metric.ball (0 : E) 1 ×ˢ Set.Ioo (-1) 1 :=
      tsupport_canonicalCutoff_subset n (hpre hq)
    rw [mem_prod, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hr_pos.le, mem_Ioo] at hmem
    have hx : ‖q.1‖ < 1 := by nlinarith [norm_nonneg q.1]
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    have ht1 : -1 < q.2 := by nlinarith
    have ht2 : q.2 < 1 := by nlinarith
    exact ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hx), ⟨ht1, ht2⟩⟩
  have hηk_comp : HasCompactSupport ηk :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : E) 1).prod isCompact_Icc)
      ((subset_tsupport _).trans (hηk_tsupp.trans
        (Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self)))
  have hηk_Icc : ∀ p, ηk p ∈ Set.Icc 0 1 := fun p ↦ canonicalCutoff_mem_Icc n _
  have hp0 : ((0 : E), (0 : ℝ)) ∈ Metric.ball (0 : E) 1 ×ˢ Set.Ioo (-1) 1 := by
    refine ⟨Metric.mem_ball_self zero_lt_one, ?_⟩
    norm_num
  have hval := hbound ηk hηk_smooth hηk_comp hηk_tsupp hηk_Icc (0, 0) hp0
  have hscale : FractionalHeat.masterOperator s ηk (0, 0) = r ^ (2 * s) * c₀ := by
    simpa [ηk, c₀, smul_zero, mul_zero] using
      FractionalHeat.masterOperator_parabolicScale s hr_pos (canonicalCutoff n) ((0 : E), 0)
  rw [hscale, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hr_pos _) hc₀_pos)] at hval
  linarith

/-! ### 4. Parabolic Rescaling Bound (Corollary 2.2) -/

/-- **Corollary 2.2 (general cutoff)**: if `|(∂_t - Δ)^s η(q)| ≤ C₀` globally on `ℝ^n × ℝ` and
`r > 0`, then the parabolically rescaled and translated cutoff `rescaleCutoff η x₀ t₀ r` satisfies
`|(∂_t - Δ)^s (rescaleCutoff η x₀ t₀ r)(p)| ≤ C₀ / r^{2s}` at every point `p ∈ ℝ^n × ℝ` (and in
particular on `parabolicCyl x₀ t₀ r`). -/
theorem abs_masterOperator_rescaleCutoff_le {n : ℕ} {s : ℝ}
    {η : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {C₀ : ℝ}
    (hbound : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, |FractionalHeat.masterOperator s η q| ≤ C₀)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    |FractionalHeat.masterOperator s (rescaleCutoff η x₀ t₀ r) p| ≤ C₀ / r ^ (2 * s) := by
  rw [masterOperator_rescaleCutoff s η x₀ t₀ hr p, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hr (-2 * s))]
  have hinv : r ^ (-2 * s) = (r ^ (2 * s))⁻¹ := by
    rw [show (-2 * s : ℝ) = -(2 * s) by ring, Real.rpow_neg hr.le]
  rw [hinv, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hbound _) (Real.rpow_pos_of_pos hr (2 * s)).le

/-- **Corollary 2.2 specialized to `canonicalCutoff n`**: for `0 < s < 1` and `r > 0`,
`|(∂_t - Δ)^s (rescaleCutoff (canonicalCutoff n) x₀ t₀ r)(p)| ≤ canonicalCutoffBound n s / r^{2s}`
for every `p ∈ ℝ^n × ℝ`. -/
theorem abs_masterOperator_canonicalRescaleCutoff_le (n : ℕ) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    |FractionalHeat.masterOperator s (rescaleCutoff (canonicalCutoff n) x₀ t₀ r) p| ≤
      canonicalCutoffBound n s / r ^ (2 * s) :=
  abs_masterOperator_rescaleCutoff_le (abs_masterOperator_canonicalCutoff_le n hs₀ hs₁)
    x₀ t₀ hr p

end

end Papers.arxiv_2304_07888
