module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengda Zeng, Stanislaw Migorski, Domingo
   A. Tarzia, Lang Zou, Van Thien Nguyen, "A class of elliptic mixed boundary value problems
   with $(p,q)$-Laplacian: existence, comparison and optimal control", arXiv:2309.08458,
   https://arxiv.org/abs/2309.08458, DOI: https://doi.org/10.1007/s00033-022-01789-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08458.BoundaryCounterexamples
public import Papers.arxiv_2309_08458.Operators

import PaperLib.Analysis.NormedSpace.KadecKlee
import PaperLib.Analysis.Sobolev.Duality.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Distributed Optimal Control, Penalty Asymptotics, and Planar Unit-Disk Verification

Distributed optimal control governed by the mixed Dirichlet–Neumann `(p, q)`-Laplace problem
(Problem 1) and its Robin-penalized approximation (Problem 2), asymptotic convergence of optimal
pairs and minimal values as `α → +∞`, gradient-tracking extensions, and a joint planar unit-disk
verification for `arXiv:2309.08458v1` (Section 4, `\label{problemss3}`–`\label{theorem3}`).

## Main declarations

* **Control-to-state maps and weak-to-strong continuity** (`main.tex:1129–1187, 1259–1293`):
  `LpVol`, `LpSurf`, `stateProblem1`, `isWeakSolutionProblem1_stateProblem1`,
  `mem_dirichletSetK_stateProblem1`, `eq_stateProblem1_of_isWeakSolutionProblem1`, `stateProblem2`,
  `isWeakSolutionProblem2_stateProblem2`, `eq_stateProblem2_of_isWeakSolutionProblem2`,
  `tendsto_stateProblem2_of_tendsto_toWeakSpace`, `tendsto_stateProblem1_of_tendsto_toWeakSpace`,
  `tendsto_stateProblem2_atTop_of_tendsto_toWeakSpace`.
* **State-tracking & gradient-tracking optimal control** (`\label{problemss3}`–`\label{theorem3}`,
  `Remark 13`, `main.tex:1056–1366`): `costProblem3`, `costProblem4`, `IsOptimalPairProblem3`,
  `IsOptimalPairProblem4`, `exists_isOptimalPairProblem3`, `exists_isOptimalPairProblem4`,
  `theorem11_optimal_control_existence`, `theorem12_optimal_control_asymptotics`,
  `theorem12_optimal_control_asymptotics_unique`, `gradCostProblem3`, `gradCostProblem4`,
  `IsOptimalPairGradProblem3`, `IsOptimalPairGradProblem4`,
  `remark13_grad_optimal_control_existence`, `remark13_grad_optimal_control_asymptotics`.
* **Planar unit-disk joint non-vacuity verification**: `sepArcΓ₁`, `sepArcΓ₂`, `sepArcΓ₃`,
  `euclideanSurfaceMeasure_sepArcΓ₁_pos`, `euclideanSurfaceMeasure_sepArcΓ₂_pos`,
  `euclideanSurfaceMeasure_sepArcΓ₃_pos`, `isMixedBoundaryPartition_sepArcs_unitBall2D`,
  `disjoint_closure_sepArcΓ₁_sepArcΓ₃`, `exists_unitBall2D_joint_model_verification`.

-/

public section

noncomputable section

namespace Papers.arxiv_2309_08458

open Bornology Filter Function MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
  Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Control-to-State Solution Maps and Weak-to-Strong Continuity -/

section ControlToState

/-- Scalar `L^r(Ω)` space with volume measure restricted to `Ω`. -/
abbrev LpVol (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N))) (r : ℝ) :=
  Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))

/-- Scalar `L^r(Γ)` space with `(N - 1)`-dimensional Euclidean surface measure restricted to `Γ`. -/
abbrev LpSurf (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (Γ : Set (EuclideanSpace ℝ (Fin N))) (r : ℝ) :=
  Lp ℝ (ENNReal.ofReal r)
    ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ)

private lemma norm_le_of_rpow_coercive_linear {p c₀ C₀ Mf : ℝ} (hp : 1 < p) (hc₀ : 0 < c₀)
    (hC₀ : 0 ≤ C₀) {t : ℝ} (ht : 0 ≤ t) (hbound : c₀ * t ^ p - C₀ ≤ Mf * t) :
    t ≤ max 1 (((Mf + C₀) / c₀) ^ (1 / (p - 1))) := by
  by_contra! hlt
  have h1lt : 1 < t := (le_max_left 1 _).trans_lt hlt; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hmul : (c₀ * t ^ (p - 1)) * t ≤ (Mf + C₀) * t := by
    calc (c₀ * t ^ (p - 1)) * t = c₀ * t ^ p := by
          rw [mul_assoc, ← Real.rpow_add_one (zero_lt_one.trans h1lt).ne' (p - 1), sub_add_cancel]
      _ ≤ Mf * t + C₀ := by linarith
      _ ≤ (Mf + C₀) * t := by linarith [le_mul_of_one_le_right hC₀ h1lt.le]
  have hdiv : t ^ (p - 1) ≤ (Mf + C₀) / c₀ :=
    (le_div_iff₀ hc₀).mpr (by linarith [le_of_mul_le_mul_right hmul (zero_lt_one.trans h1lt)])
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg ht _) hdiv (one_div_nonneg.mpr hp1.le)
  rw [← Real.rpow_mul ht, mul_one_div_cancel hp1.ne', Real.rpow_one] at hrpow
  exact hlt.not_ge (hrpow.trans (le_max_right 1 _))

private lemma tendsto_eval_sub_rev_of_weak {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v : ℕ → Y} {u : Y} (w : Y) (hweak : Tendsto (fun k ↦ toWeakSpace ℝ Y (v k)) atTop
      (𝓝 (toWeakSpace ℝ Y u))) (φ : StrongDual ℝ Y) :
    Tendsto (fun k ↦ φ (w - v k)) atTop (𝓝 (φ (w - u))) :=
  ((tendsto_apply_sub_of_tendsto_toWeakSpace w hweak φ).neg.congr fun k ↦ by
    rw [← map_neg, neg_sub]).trans (congrArg nhds (by rw [← map_neg, neg_sub])).le

private lemma tendsto_lpPairingPullback_sub_of_weak {Y α : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [MeasurableSpace α] {ν : Measure α} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))]
    {T : Y →L[ℝ] Lp ℝ (ENNReal.ofReal p) ν} (hT : IsCompactOperator T)
    {g_seq : ℕ → Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) ν}
    {g₀ : Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) ν}
    (hweak_g : Tendsto (fun n ↦ toWeakSpace ℝ _ (g_seq n)) atTop (𝓝 (toWeakSpace ℝ _ g₀)))
    {u_seq : ℕ → Y} {u₀ : Y} (hweak_u : Tendsto (fun n ↦ toWeakSpace ℝ Y (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ Y u₀))) (w : Y) :
    Tendsto (fun n ↦ lpPairingPullbackL hp T (g_seq n) (u_seq n - w)) atTop
      (𝓝 (lpPairingPullbackL hp T g₀ (u₀ - w))) := by
  obtain ⟨Cg, hCg⟩ := isBounded_iff_forall_norm_le.mp hweak_g.isBounded_range_of_toWeakSpace
  have hTdiff : Tendsto (fun n ↦ ‖T (u_seq n - u₀)‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_of_isCompactOperator_of_tendsto_toWeakSpace hT
      hweak_u)).congr fun n ↦ congrArg norm (T.map_sub (u_seq n) u₀).symm
  let P := lpPairingPullbackL hp T
  have hrem : Tendsto (fun n ↦ P (g_seq n) (u_seq n - w) - P (g_seq n) (u₀ - w)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ max Cg 0 * ‖T (u_seq n - u₀)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hTdiff.const_mul (max Cg 0)
    refine squeeze_zero_norm (fun n ↦ ?_) hmul
    have hgn : ‖g_seq n‖ ≤ max Cg 0 := (hCg (g_seq n) (mem_range_self n)).trans (le_max_left Cg 0)
    have h1 : P (g_seq n) (u_seq n - w) - P (g_seq n) (u₀ - w) = P (g_seq n) (u_seq n - u₀) := by
      rw [← (P (g_seq n)).map_sub, sub_sub_sub_cancel_right]
    rw [h1, lpPairingPullbackL_apply, Real.norm_eq_abs]
    have := (Real.HolderConjugate.conjExponent hp).ennrealOfReal.symm
    have henorm := TauCeti.enorm_integral_mul_le (𝕜 := ℝ) (μ := ν)
      (p := ENNReal.ofReal (Real.conjExponent p)) (q := ENNReal.ofReal p)
      (u := g_seq n) (v := T (u_seq n - u₀))
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top (g_seq n)).ne
      (Lp.eLpNorm_lt_top (T (u_seq n - u₀))).ne) henorm
    rw [ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
    exact hreal.trans (mul_le_mul_of_nonneg_right hgn (norm_nonneg _))
  exact ((hrem.add (tendsto_apply_of_tendsto_toWeakSpace hweak_g
    ((ContinuousLinearMap.apply ℝ ℝ (u₀ - w)).comp P))).congr fun n ↦ sub_add_cancel _ _).trans
    (congrArg nhds (zero_add _)).le

section SourceFunctionalWeak

variable {N : ℕ} (hd : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p : ℝ} (hp : 1 < p)
  [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))]
  (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin N))) (r : LpSurf N Ω Γ₂ (Real.conjExponent p))

private lemma exists_norm_sourceFunctional_le_of_weak {g_seq : ℕ → LpVol N Ω (Real.conjExponent p)}
    {g₀ : LpVol N Ω (Real.conjExponent p)}
    (hweak_g : Tendsto (fun n ↦ toWeakSpace ℝ _ (g_seq n)) atTop (𝓝 (toWeakSpace ℝ _ g₀))) :
    ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ n : ℕ, ‖sourceFunctional hd hΩ hp Γ₁ Γ₂ (g_seq n) r‖ ≤ Mf := by
  obtain ⟨Cg, hCg⟩ := isBounded_iff_forall_norm_le.mp hweak_g.isBounded_range_of_toWeakSpace
  refine ⟨max Cg 0 * ‖valueOnVL hd hΩ p Γ₁‖ + ‖r‖ * ‖traceOnVL hd hΩ p Γ₁ Γ₂‖, by positivity,
    fun n ↦ (norm_sourceFunctional_le hd hΩ hp Γ₁ Γ₂ (g_seq n) r).trans <| add_le_add
      (mul_le_mul_of_nonneg_right ((hCg (g_seq n) (mem_range_self n)).trans (le_max_left Cg 0))
        (norm_nonneg _)) le_rfl⟩

private lemma tendsto_sourceFunctional_apply_of_weak {g_seq : ℕ → LpVol N Ω (Real.conjExponent p)}
    {g₀ : LpVol N Ω (Real.conjExponent p)}
    (hweak_g : Tendsto (fun n ↦ toWeakSpace ℝ _ (g_seq n)) atTop (𝓝 (toWeakSpace ℝ _ g₀)))
    (v : mixedSpaceV hd hΩ p Γ₁) : Tendsto (fun n ↦ sourceFunctional hd hΩ hp Γ₁ Γ₂ (g_seq n) r v)
      atTop (𝓝 (sourceFunctional hd hΩ hp Γ₁ Γ₂ g₀ r v)) := by
  let P := lpPairingPullbackL hp (valueOnVL hd hΩ p Γ₁)
  refine ((tendsto_apply_of_tendsto_toWeakSpace hweak_g
    ((ContinuousLinearMap.apply ℝ ℝ v).comp P)).sub_const
    (lpPairingPullbackL hp (traceOnVL hd hΩ p Γ₁ Γ₂) r v)).congr (fun n ↦ by
    simp [P, sourceFunctional_def]) |>.trans (congrArg nhds (by simp [P, sourceFunctional_def])).le

private lemma tendsto_sourceFunctional_sub_of_weak {g_seq : ℕ → LpVol N Ω (Real.conjExponent p)}
    {g₀ : LpVol N Ω (Real.conjExponent p)}
    (hweak_g : Tendsto (fun n ↦ toWeakSpace ℝ _ (g_seq n)) atTop (𝓝 (toWeakSpace ℝ _ g₀)))
    {u_seq : ℕ → mixedSpaceV hd hΩ p Γ₁} {u₀ : mixedSpaceV hd hΩ p Γ₁}
    (hweak_u : Tendsto (fun n ↦ toWeakSpace ℝ _ (u_seq n)) atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    (w : mixedSpaceV hd hΩ p Γ₁) : Tendsto (fun n ↦ sourceFunctional hd hΩ hp Γ₁ Γ₂ (g_seq n) r
      (u_seq n - w)) atTop (𝓝 (sourceFunctional hd hΩ hp Γ₁ Γ₂ g₀ r (u₀ - w))) :=
  (((tendsto_lpPairingPullback_sub_of_weak hp (isCompactOperator_valueOnVL hd hΩ p Γ₁) hweak_g
    hweak_u w).sub (tendsto_apply_sub_of_tendsto_toWeakSpace w hweak_u
      (lpPairingPullbackL hp (traceOnVL hd hΩ p Γ₁ Γ₂) r))).congr fun n ↦ by
    simp only [sourceFunctional_def, sub_apply]).trans
    (congrArg nhds (by simp only [sourceFunctional_def, sub_apply])).le

end SourceFunctionalWeak

private lemma exists_bdd_of_shifted_coercive {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p c₀ C₀ Mf : ℝ} (hp : 1 < p) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hMf0 : 0 ≤ Mf)
    {f_seq : ℕ → StrongDual ℝ Y} (hf : ∀ n : ℕ, ‖f_seq n‖ ≤ Mf) {u_seq : ℕ → Y} (u₀ : Y)
    (hle : ∀ n : ℕ, c₀ * ‖u_seq n‖ ^ p - C₀ ≤ f_seq n (u_seq n - u₀)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ, ‖u_seq n‖ ≤ R := by
  let C₀' : ℝ := C₀ + Mf * ‖u₀‖
  refine ⟨max 1 (((Mf + C₀') / c₀) ^ (1 / (p - 1))), zero_le_one.trans (le_max_left 1 _),
    fun n ↦ norm_le_of_rpow_coercive_linear hp hc₀ (by positivity) (norm_nonneg _) ?_⟩
  have hf_le : f_seq n (u_seq n - u₀) ≤ Mf * ‖u_seq n‖ + Mf * ‖u₀‖ :=
    ((le_abs_self _).trans ((f_seq n).le_opNorm _)).trans <|
      (mul_le_mul (hf n) (norm_sub_le _ _) (norm_nonneg _) hMf0).trans_eq (by ring)
  have h1 := hle n; have hC₀' : C₀' = C₀ + Mf * ‖u₀‖ := rfl; linarith

private lemma tendsto_strong_of_weak_monotone_splus {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (K₀ : Submodule ℝ Y) {A B : Y → StrongDual ℝ Y} (hAc : Continuous A)
    (hAsplus : IsTypeSPlusOp A) (hBc : Continuous B) (hBm : IsMonotoneDualOp B)
    {f_seq : ℕ → StrongDual ℝ Y} {f₀ : StrongDual ℝ Y} {v_seq : ℕ → Y} {u : Y}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ Y (v_seq k)) atTop (𝓝 (toWeakSpace ℝ Y u)))
    (hdiff : ∀ k : ℕ, v_seq k - u ∈ K₀) (hu_eq : ∀ k : ℕ, ∀ w ∈ K₀, A (v_seq k) w + B (v_seq k) w
      = f_seq k w) (hf_sub : Tendsto (fun k ↦ f_seq k (v_seq k - u)) atTop (𝓝 0))
    (hf_pt : ∀ w ∈ K₀, Tendsto (fun k ↦ f_seq k w) atTop (𝓝 (f₀ w))) :
    (∀ w ∈ K₀, A u w + B u w = f₀ w) ∧ Tendsto v_seq atTop (𝓝 u) := by
  have hlimsup : Filter.limsup (fun k ↦ ((A (v_seq k) (v_seq k - u) : ℝ) : EReal)) atTop ≤ 0 := by
    rw [← EReal.coe_zero, limsup_coe_le_coe_iff]; simp only [zero_add]; intro ε hε
    have hB_lim : Tendsto (fun k ↦ B u (v_seq k - u)) atTop (𝓝 0) := by
      simpa only [sub_self, map_zero] using tendsto_apply_sub_of_tendsto_toWeakSpace u hweak (B u)
    filter_upwards [(Metric.tendsto_nhds.mp hf_sub) (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp hB_lim) (ε / 2) (half_pos hε)] with k hk₁ hk₂
    rw [Real.dist_eq, sub_zero, abs_lt] at hk₁ hk₂
    have hmB := isMonotoneDualOp_iff.mp hBm (v_seq k) u
    have heq_k := hu_eq k (v_seq k - u) (hdiff k); simp only [sub_apply] at hmB; linarith
  have hv_strong : Tendsto v_seq atTop (𝓝 u) := isTypeSPlusOp_iff.mp hAsplus v_seq u hweak hlimsup
  exact ⟨fun w hw ↦ tendsto_nhds_unique (((((ContinuousLinearMap.apply ℝ ℝ w).continuous).comp
    hAc).tendsto u).comp hv_strong |>.add ((((ContinuousLinearMap.apply ℝ ℝ w).continuous).comp
    hBc).tendsto u |>.comp hv_strong)) ((hf_pt w hw).congr fun k ↦ (hu_eq k w hw).symm), hv_strong⟩

private lemma tendsto_penalty_weak_to_strong {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set Y} {K₀ : Submodule ℝ Y} (hadd : ∀ u ∈ K, ∀ z ∈ K₀, z + u ∈ K)
    {A B L : Y → StrongDual ℝ Y} (hAc : Continuous A) (hAm : IsMonotoneDualOp A)
    (hAsplus : IsTypeSPlusOp A) (hBc : Continuous B) (hBm : IsMonotoneDualOp B)
    (hL_nn : ∀ (u w : Y), w ∈ K → 0 ≤ L u (u - w)) {f_seq : ℕ → StrongDual ℝ Y}
    {f₀ : StrongDual ℝ Y} (hf_sub : ∀ w : Y, {v_seq : ℕ → Y} → {v₀ : Y} →
      Tendsto (fun k ↦ toWeakSpace ℝ Y (v_seq k)) atTop (𝓝 (toWeakSpace ℝ Y v₀)) →
      Tendsto (fun k ↦ f_seq k (v_seq k - w)) atTop (𝓝 (f₀ (v₀ - w))))
    {α_seq : ℕ → ℝ} (hα_pos : ∀ k : ℕ, 0 < α_seq k) {v_seq : ℕ → Y} {u : Y} (hu_K : u ∈ K)
    (hweak_v : Tendsto (fun k ↦ toWeakSpace ℝ Y (v_seq k)) atTop (𝓝 (toWeakSpace ℝ Y u)))
    (hu_eq : ∀ (k : ℕ) (w : Y), A (v_seq k) w + B (v_seq k) w + α_seq k * L (v_seq k) w =
      f_seq k w) : (∀ v ∈ K₀, A u v + B u v = f₀ v) ∧ Tendsto v_seq atTop (𝓝 u) := by
  have hminty (w : Y) (hw : w ∈ K) : f₀ (w - u) ≤ (A w + B w) (w - u) := by
    have hstep (k : ℕ) : f_seq k (w - v_seq k) ≤ (A w + B w) (w - v_seq k) := by
      have hL_k := mul_nonneg (hα_pos k).le (hL_nn (v_seq k) w hw)
      have heq_k := hu_eq k (v_seq k - w); have hmonoA := isMonotoneDualOp_iff.mp hAm w (v_seq k)
      have hmonoB := isMonotoneDualOp_iff.mp hBm w (v_seq k)
      have hneg (φ : StrongDual ℝ Y) : φ (v_seq k - w) = -φ (w - v_seq k) := by
        rw [← map_neg, neg_sub]
      rw [hneg (A (v_seq k)), hneg (B (v_seq k)), hneg (f_seq k)] at heq_k
      simp only [sub_apply, add_apply] at hmonoA hmonoB ⊢; linarith
    have hlim_l : Tendsto (fun k ↦ f_seq k (w - v_seq k)) atTop (𝓝 (f₀ (w - u))) :=
      ((hf_sub w hweak_v).neg.congr fun k ↦ by rw [← map_neg, neg_sub]).trans
        (congrArg nhds (by rw [← map_neg, neg_sub])).le
    exact le_of_tendsto_of_tendsto hlim_l (tendsto_eval_sub_rev_of_weak w hweak_v (A w + B w))
      (Eventually.of_forall hstep)
  have hu_var (v : Y) (hv : v ∈ K₀) : A u v + B u v = f₀ v := by
    have hge (z : Y) (hz : z ∈ K₀) : f₀ z ≤ A u z + B u z := by
      let tSeq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
      have hge_m (m : ℕ) : f₀ z ≤ (A (tSeq m • z + u) + B (tSeq m • z + u)) z := by
        have h := hminty (tSeq m • z + u) (hadd u hu_K (tSeq m • z) (K₀.smul_mem (tSeq m) hz))
        rw [add_sub_cancel_right, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
        exact le_of_mul_le_mul_left h (by dsimp only [tSeq]; positivity)
      have hx_lim : Tendsto (fun m ↦ tSeq m • z + u) atTop (𝓝 u) := by
        simpa only [tSeq, one_div, zero_smul, zero_add] using
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const z).add
            (tendsto_const_nhds (x := u))
      exact ge_of_tendsto (((((ContinuousLinearMap.apply ℝ ℝ z).continuous).comp (hAc.add
        hBc)).tendsto u).comp hx_lim) (Eventually.of_forall hge_m)
    have h2 := hge (-v) (K₀.neg_mem hv); simp only [map_neg] at h2; linarith [hge v hv]
  have hlimsup : Filter.limsup (fun k ↦ ((A (v_seq k) (v_seq k - u) : ℝ) : EReal)) atTop ≤ 0 := by
    rw [← EReal.coe_zero, limsup_coe_le_coe_iff]; simp only [zero_add]; intro ε hε
    have hf_lim : Tendsto (fun k ↦ f_seq k (v_seq k - u)) atTop (𝓝 0) := by
      simpa only [sub_self, map_zero] using hf_sub u hweak_v
    have hB_lim : Tendsto (fun k ↦ B u (v_seq k - u)) atTop (𝓝 0) := by
      simpa only [sub_self, map_zero] using tendsto_apply_sub_of_tendsto_toWeakSpace u hweak_v (B u)
    filter_upwards [(Metric.tendsto_nhds.mp hf_lim) (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp hB_lim) (ε / 2) (half_pos hε)] with k hk₁ hk₂
    rw [Real.dist_eq, sub_zero, abs_lt] at hk₁ hk₂
    have hL_k := mul_nonneg (hα_pos k).le (hL_nn (v_seq k) u hu_K)
    have hmB := isMonotoneDualOp_iff.mp hBm (v_seq k) u
    have heq_k := hu_eq k (v_seq k - u); simp only [sub_apply] at hmB; linarith
  exact ⟨hu_var, isTypeSPlusOp_iff.mp hAsplus v_seq u hweak_v hlimsup⟩

private lemma exists_subseq_tendsto_weak_of_bounded {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {R : ℝ} {u_seq : ℕ → Y} (hu_bdd : ∀ n : ℕ, ‖u_seq n‖ ≤ R) (ns : ℕ → ℕ) :
    ∃ u : Y, ∃ ms : ℕ → ℕ, StrictMono ms ∧ Tendsto (fun k ↦ toWeakSpace ℝ Y (u_seq (ns (ms k))))
      atTop (𝓝 (toWeakSpace ℝ Y u)) := by
  have hBw_seq : IsSeqCompact (toWeakSpace ℝ Y '' closedBall 0 R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact (TauCeti.isCompact_toWeakSpace_closedBall hY 0 R)
  obtain ⟨_, ⟨u, -, rfl⟩, ms, hms, hweak_sub⟩ := hBw_seq fun k ↦
    mem_image_of_mem _ (by rw [mem_closedBall, dist_zero_right]; exact hu_bdd (ns k))
  exact ⟨u, ms, hms, hweak_sub⟩

private lemma tendsto_robinBoundaryOp_sub_le_zero_of_penalty {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {A B L : Y → StrongDual ℝ Y} (hAb : IsBoundedDualOp A)
    (hBb : IsBoundedDualOp B) {f_seq : ℕ → StrongDual ℝ Y} {R Mf : ℝ} (hR0 : 0 ≤ R)
    (hMf0 : 0 ≤ Mf) (hMf : ∀ k : ℕ, ‖f_seq k‖ ≤ Mf) {a_seq : ℕ → ℝ}
    (ha_pos : ∀ k : ℕ, 0 < a_seq k) (ha_top : Tendsto a_seq atTop atTop) {v_seq : ℕ → Y}
    {u u_inf : Y} (hv_bdd : ∀ k : ℕ, ‖v_seq k‖ ≤ R)
    (hweak_v : Tendsto (fun k ↦ toWeakSpace ℝ Y (v_seq k)) atTop (𝓝 (toWeakSpace ℝ Y u)))
    (hL_norm : Tendsto (fun k ↦ L (v_seq k)) atTop (𝓝 (L u)))
    (hu_eq : ∀ k : ℕ, A (v_seq k) (v_seq k - u_inf) + B (v_seq k) (v_seq k - u_inf) +
      a_seq k * L (v_seq k) (v_seq k - u_inf) = f_seq k (v_seq k - u_inf)) :
    L u (u - u_inf) ≤ 0 := by
  obtain ⟨MA, hMA0, hMA⟩ := isBoundedDualOp_iff_forall_norm_le.mp hAb R hR0
  obtain ⟨MB, hMB0, hMB⟩ := isBoundedDualOp_iff_forall_norm_le.mp hBb R hR0
  let C_pen : ℝ := (Mf + MA + MB) * (R + ‖u_inf‖)
  have hL_le (k : ℕ) : L (v_seq k) (v_seq k - u_inf) ≤ C_pen / a_seq k := by
    rw [le_div_iff₀ (ha_pos k), mul_comm]; have hnd : ‖v_seq k - u_inf‖ ≤ R + ‖u_inf‖ :=
      (norm_sub_le _ _).trans (add_le_add (hv_bdd k) le_rfl)
    have h1 : f_seq k (v_seq k - u_inf) ≤ Mf * (R + ‖u_inf‖) := ((le_abs_self _).trans
      ((f_seq k).le_opNorm _)).trans (mul_le_mul (hMf k) hnd (norm_nonneg _) hMf0)
    have h2 : -A (v_seq k) (v_seq k - u_inf) ≤ MA * (R + ‖u_inf‖) := ((neg_le_abs _).trans
      ((A (v_seq k)).le_opNorm _)).trans (mul_le_mul (hMA _ (hv_bdd k)) hnd (norm_nonneg _) hMA0)
    have h3 : -B (v_seq k) (v_seq k - u_inf) ≤ MB * (R + ‖u_inf‖) := ((neg_le_abs _).trans
      ((B (v_seq k)).le_opNorm _)).trans (mul_le_mul (hMB _ (hv_bdd k)) hnd (norm_nonneg _) hMB0)
    have hstep := hu_eq k; have hC : C_pen = (Mf + MA + MB) * (R + ‖u_inf‖) := rfl; linarith
  have hL_lim : Tendsto (fun k ↦ L (v_seq k) (v_seq k - u_inf)) atTop (𝓝 (L u (u - u_inf))) := by
    have hmul : Tendsto (fun k ↦ ‖L (v_seq k) - L u‖ * (R + ‖u_inf‖)) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hL_norm).mul_const (R + ‖u_inf‖)
    have h1 : Tendsto (fun k ↦ (L (v_seq k) - L u) (v_seq k - u_inf)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k ↦ ((L (v_seq k) - L u).le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hv_bdd k) le_rfl))
          (norm_nonneg _)) hmul
    exact ((h1.add (tendsto_apply_sub_of_tendsto_toWeakSpace u_inf hweak_v (L u))).congr fun k ↦
      sub_add_cancel (L (v_seq k) (v_seq k - u_inf)) (L u (v_seq k - u_inf))).trans
      (congrArg nhds (zero_add _)).le
  exact le_of_tendsto_of_tendsto hL_lim (tendsto_const_nhds.div_atTop ha_top)
    (Eventually.of_forall hL_le)

section StateMaps

variable {N : ℕ} (hd : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
  (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
  (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] {Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N))}
  (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁)

section Problem1State

variable (hsep : Disjoint (closure Γ₁) (closure Γ₃)) {θ : ℝ} (hθ1 : 1 < θ)
  [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
  {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) (b : ℝ) (r : LpSurf N Ω Γ₂ (Real.conjExponent p))
  (g : LpVol N Ω (Real.conjExponent p))

/-- Control-to-state map `g ↦ u_g ∈ mixedSpaceV` sending `g ∈ L^{p'}(Ω)` to the unique weak
solution of Problem 1 (under disjoint boundary closures `closure Γ₁`, `closure Γ₃`). -/
def stateProblem1 : mixedSpaceV hd hΩ p Γ₁ :=
  (existsUnique_weakSolutionProblem1_V (b := b) hd hΩ hconn hp hq hqp Γ₂ hΓ₁ hsep hθ1 hθ_sub
    hμ hβ g r).choose

/-- `stateProblem1 ... g` is a weak solution of Problem 1. -/
theorem isWeakSolutionProblem1_stateProblem1 :
    IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r (stateProblem1 hd hΩ hconn hp hq
      hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r g : W1p volume Ω (ENNReal.ofReal p)) :=
  (existsUnique_weakSolutionProblem1_V (b := b) hd hΩ hconn hp hq hqp Γ₂ hΓ₁ hsep hθ1 hθ_sub
    hμ hβ g r).choose_spec.1

/-- `stateProblem1 ... g` belongs to the inhomogeneous Dirichlet constraint set `dirichletSetK`. -/
theorem mem_dirichletSetK_stateProblem1 : stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ
    hβ b r g ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  exact ((isWeakSolutionProblem1_iff_variational_eq hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃ hθ1 hθ_sub μ_param β
    b g r _).mp (isWeakSolutionProblem1_stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ
      hβ b r g)).1

/-- Any weak solution `u ∈ mixedSpaceV` of Problem 1 coincides with `stateProblem1 ... g`. -/
theorem eq_stateProblem1_of_isWeakSolutionProblem1 {u : mixedSpaceV hd hΩ p Γ₁}
    (hu : IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r (u : W1p volume Ω
      (ENNReal.ofReal p))) :
    u = stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r g :=
  (existsUnique_weakSolutionProblem1_V (b := b) hd hΩ hconn hp hq hqp Γ₂ hΓ₁ hsep hθ1 hθ_sub
    hμ hβ g r).choose_spec.2 u hu

end Problem1State

section Problem2State

variable {b θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
  (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) {μ_param β α : ℝ} (hμ : 0 ≤ μ_param)
  (hβ : 0 ≤ β) (hα : 0 ≤ α) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hl : IsRobinBoundaryKernel
    ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
  (r : LpSurf N Ω Γ₂ (Real.conjExponent p)) (g : LpVol N Ω (Real.conjExponent p))

/-- Control-to-state map `g ↦ u_{α, g} ∈ mixedSpaceV` sending `g ∈ L^{p'}(Ω)` to the unique weak
solution of Problem 2 for Robin parameter `0 ≤ α`. -/
def stateProblem2 : mixedSpaceV hd hΩ p Γ₁ :=
  (existsUnique_weakSolutionProblem2_V (b := b) hd hΩ hconn hp hq hqp Γ₁ Γ₂ Γ₃ hΓ₁ hθ1 hθ_sub
    hμ hβ hα hl g r).choose

/-- `stateProblem2 ... g` is a weak solution of Problem 2. -/
theorem isWeakSolutionProblem2_stateProblem2 :
    IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α l g r (stateProblem2 hd hΩ hconn hp hq
      hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r g : W1p volume Ω (ENNReal.ofReal p)) :=
  (existsUnique_weakSolutionProblem2_V (b := b) hd hΩ hconn hp hq hqp Γ₁ Γ₂ Γ₃ hΓ₁ hθ1 hθ_sub
    hμ hβ hα hl g r).choose_spec.1

/-- Any weak solution `u ∈ mixedSpaceV` of Problem 2 coincides with `stateProblem2 ... g`. -/
theorem eq_stateProblem2_of_isWeakSolutionProblem2 {u : mixedSpaceV hd hΩ p Γ₁}
    (hu : IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α l g r (u : W1p volume Ω
      (ENNReal.ofReal p))) :
    u = stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r g :=
  (existsUnique_weakSolutionProblem2_V (b := b) hd hΩ hconn hp hq hqp Γ₁ Γ₂ Γ₃ hΓ₁ hθ1 hθ_sub
    hμ hβ hα hl g r).choose_spec.2 u hu

end Problem2State

private lemma tendsto_stateProblem2_aux {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {F_seq : ℕ → StrongDual ℝ Y} {F₀ : StrongDual ℝ Y}
    (hF_bdd : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ n : ℕ, ‖F_seq n‖ ≤ Mf)
    (hF_sub : ∀ (ns : ℕ → ℕ), Tendsto ns atTop atTop → ∀ {v_seq : ℕ → Y} {u : Y},
      Tendsto (fun k ↦ toWeakSpace ℝ Y (v_seq k)) atTop (𝓝 (toWeakSpace ℝ Y u)) →
      Tendsto (fun k ↦ F_seq (ns k) (v_seq k - u)) atTop (𝓝 0))
    (hF_pt : ∀ (ns : ℕ → ℕ), Tendsto ns atTop atTop → ∀ w : Y,
      Tendsto (fun k ↦ F_seq (ns k) w) atTop (𝓝 (F₀ w)))
    {A B L : Y → StrongDual ℝ Y} (hAc : Continuous A) (hAsplus : IsTypeSPlusOp A)
    (hBc : Continuous B) (hBm : IsMonotoneDualOp B) (hLc : Continuous L) (hLm : IsMonotoneDualOp L)
    {p α : ℝ} (hp : 1 < p) (hα : 0 ≤ α) {u_seq : ℕ → Y} {u₀ : Y}
    (hcoerc : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧ ∀ u : Y, c₀ * ‖u‖ ^ p - C₀ ≤ A u u + B u u + α * L u u)
    (hu_eq : ∀ (n : ℕ) (w : Y), A (u_seq n) w + B (u_seq n) w + α * L (u_seq n) w = F_seq n w)
    (hu_lim : ∀ u : Y, (∀ w : Y, A u w + B u w + α * L u w = F₀ w) → u = u₀) :
    Tendsto u_seq atTop (𝓝 u₀) := by
  obtain ⟨Mf, hMf_nn, hMf⟩ := hF_bdd; obtain ⟨c₀, C₀, hc₀, hC₀, hc⟩ := hcoerc
  obtain ⟨R, -, hu_bdd⟩ := exists_bdd_of_shifted_coercive hp hc₀ hC₀ hMf_nn hMf (u_seq := u_seq) 0
    fun n ↦ by
      have h1 := hc (u_seq n); have h2 := hu_eq n (u_seq n); rw [sub_zero]; exact h1.trans_eq h2
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨u, ms, hms, hweak_v⟩ := exists_subseq_tendsto_weak_of_bounded hY hu_bdd ns
  have hns' : Tendsto (ns ∘ ms) atTop atTop := hns.comp hms.tendsto_atTop
  have hB'm : IsMonotoneDualOp fun x ↦ B x + α • L x := isMonotoneDualOp_iff.mpr fun x y ↦ by
    have h1 := isMonotoneDualOp_iff.mp hBm x y
    have h2 := mul_nonneg hα (isMonotoneDualOp_iff.mp hLm x y)
    have h3 : ((B x + α • L x) - (B y + α • L y)) (x - y) = (B x - B y) (x - y) + α * (L x - L y)
        (x - y) := by simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
    linarith
  obtain ⟨hu_var, hv_str⟩ := tendsto_strong_of_weak_monotone_splus (⊤ : Submodule ℝ Y) hAc
    hAsplus (hBc.add (hLc.const_smul α)) hB'm (v_seq := fun k ↦ u_seq (ns (ms k))) hweak_v
    (fun _ ↦ trivial) (fun k w _ ↦ (add_assoc _ _ _).symm.trans (hu_eq (ns (ms k)) w))
    (hF_sub (ns ∘ ms) hns' hweak_v) (fun w _ ↦ hF_pt (ns ∘ ms) hns' w)
  exact ⟨ms, hu_lim u (fun w ↦ (add_assoc _ _ _).trans (hu_var w trivial)) ▸ hv_str⟩

/-- Weak-to-strong continuity of `stateProblem2`: weak convergence `g_seq ⇀ g₀` in `L^{p'}(Ω)`
implies norm convergence `stateProblem2 ... (g_seq n) → stateProblem2 ... g₀` in `mixedSpaceV`. -/
theorem tendsto_stateProblem2_of_tendsto_toWeakSpace
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))] {b θ : ℝ} (hθ1 : 1 < θ)
    [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β α : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) (hα : 0 ≤ α)
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (r : LpSurf N Ω Γ₂ (Real.conjExponent p)) {g_seq : ℕ → LpVol N Ω (Real.conjExponent p)}
    {g₀ : LpVol N Ω (Real.conjExponent p)}
    (hweak_g : Tendsto (fun n ↦ toWeakSpace ℝ _ (g_seq n)) atTop (𝓝 (toWeakSpace ℝ _ g₀))) :
    Tendsto (fun n ↦ stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r (g_seq n))
      atTop (𝓝 (stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r g₀)) :=
  tendsto_stateProblem2_aux (surjective_inclusionInDoubleDual_mixedSpaceV hd hΩ hp Γ₁)
    (exists_norm_sourceFunctional_le_of_weak hd hΩ hp Γ₁ Γ₂ r hweak_g)
    (fun _ hns {_ u} hweak_v ↦ by simpa only [sub_self, map_zero] using
      tendsto_sourceFunctional_sub_of_weak hd hΩ hp Γ₁ Γ₂ r (hweak_g.comp hns) hweak_v u)
    (fun _ hns w ↦ tendsto_sourceFunctional_apply_of_weak hd hΩ hp Γ₁ Γ₂ r (hweak_g.comp hns) w)
    (continuous_pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param)
    (isTypeSPlusOp_pqLaplaceOp hd hΩ hconn hp hq hqp Γ₁ hΓ₁ hμ)
    (continuous_reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β)
    (isMonotoneDualOp_reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub hβ)
    (continuous_robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl)
    (isMonotoneDualOp_robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl) hp hα
    (exists_robin_coercive_lower_bound (b := b) hd hΩ hconn hp hq hqp Γ₁ Γ₃ hΓ₁ hθ1 hθ_sub hμ hβ
      hα hl) (fun n w ↦ (isWeakSolutionProblem2_iff_forall_pairing (b := b) hd hΩ hp hq hqp Γ₁ Γ₂
      Γ₃ hθ1 hθ_sub μ_param β α hl (g_seq n) r _).mp (isWeakSolutionProblem2_stateProblem2 hd hΩ
      hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r (g_seq n)) w)
    (fun u hu ↦ eq_stateProblem2_of_isWeakSolutionProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub
      hμ hβ hα hl r g₀ ((isWeakSolutionProblem2_iff_forall_pairing (b := b) hd hΩ hp hq hqp Γ₁ Γ₂
      Γ₃ hθ1 hθ_sub μ_param β α hl g₀ r u).mpr hu))

/-- Weak-to-strong continuity of `stateProblem1`: weak convergence `g_seq ⇀ g₀` in `L^{p'}(Ω)`
implies norm convergence `stateProblem1 ... (g_seq n) → stateProblem1 ... g₀` in `mixedSpaceV`. -/
theorem tendsto_stateProblem1_of_tendsto_toWeakSpace
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))]
    (hsep : Disjoint (closure Γ₁) (closure Γ₃)) {θ : ℝ} (hθ1 : 1 < θ)
    [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) (b : ℝ)
    (r : LpSurf N Ω Γ₂ (Real.conjExponent p)) {g_seq : ℕ → LpVol N Ω (Real.conjExponent p)}
    {g₀ : LpVol N Ω (Real.conjExponent p)}
    (hweak_g : Tendsto (fun n ↦ toWeakSpace ℝ _ (g_seq n)) atTop (𝓝 (toWeakSpace ℝ _ g₀))) :
    Tendsto (fun n ↦ stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r (g_seq n))
      atTop (𝓝 (stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r g₀)) := by
  have := isFiniteMeasure_surfaceRestrict hΩ Γ₃
  let u_seq := fun n ↦ stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r (g_seq n)
  let u₀ := stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r g₀
  have hu₀_K := mem_dirichletSetK_stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r
    g₀
  have hu_var (n : ℕ) : u_seq n ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b ∧ ∀ v ∈ dirichletSubmoduleK0 hd hΩ
      p Γ₁ Γ₃, pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param (u_seq n) v + reactionOp hd hΩ hp Γ₁ hθ1
      hθ_sub β (u_seq n) v = sourceFunctional hd hΩ hp Γ₁ Γ₂ (g_seq n) r v :=
    (isWeakSolutionProblem1_iff_variational_eq hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃ hθ1 hθ_sub μ_param β b
      (g_seq n) r (u_seq n)).mp (isWeakSolutionProblem1_stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep
      hθ1 hθ_sub hμ hβ b r (g_seq n))
  obtain ⟨Mf, hMf_nn, hMf⟩ := exists_norm_sourceFunctional_le_of_weak hd hΩ hp Γ₁ Γ₂ r hweak_g
  obtain ⟨c₀, C₀, hc₀, hC₀, hshift⟩ := exists_pqLaplace_add_reaction_shifted_lower_bound hd hΩ
    hconn hp hq hqp Γ₁ hΓ₁ hθ1 hθ_sub hμ hβ u₀
  obtain ⟨R, -, hu_bdd⟩ := exists_bdd_of_shifted_coercive hp hc₀ hC₀ hMf_nn hMf u₀ fun n ↦ by
    have h1 := hshift (u_seq n); have h2 := (hu_var n).2 (u_seq n - u₀)
      (sub_mem_dirichletSubmoduleK0_of_mem_dirichletSetK hd (hu_var n).1 hu₀_K); linarith
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨u, ms, hms, hweak_v⟩ := exists_subseq_tendsto_weak_of_bounded
    (surjective_inclusionInDoubleDual_mixedSpaceV hd hΩ hp Γ₁) hu_bdd ns
  have hweak_gsub : Tendsto (fun k ↦ toWeakSpace ℝ (LpVol N Ω (Real.conjExponent p))
      (g_seq (ns (ms k)))) atTop (𝓝 (toWeakSpace ℝ _ g₀)) :=
    hweak_g.comp (hns.comp hms.tendsto_atTop)
  have hu_K : u ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b := by
    let bLp : LpSurf N Ω Γ₃ p := (memLp_const b).toLp (fun _ ↦ b)
    have htr_u : traceOnVL hd hΩ p Γ₁ Γ₃ u = bLp := tendsto_nhds_unique
      (tendsto_of_isCompactOperator_of_tendsto_toWeakSpace (isCompactOperator_traceOnVL hd hΩ hp
        Γ₁ Γ₃) hweak_v) (tendsto_const_nhds.congr fun k ↦ (Lp.ext (((mem_dirichletSetK_iff hd hΩ p
        Γ₁ Γ₃ b (u_seq (ns (ms k)))).mp (hu_var (ns (ms k))).1).trans
        (memLp_const b).coeFn_toLp.symm)).symm)
    rw [mem_dirichletSetK_iff, htr_u]; exact (memLp_const b).coeFn_toLp
  obtain ⟨hu_v, hv_str⟩ := tendsto_strong_of_weak_monotone_splus (dirichletSubmoduleK0 hd hΩ p Γ₁
    Γ₃) (continuous_pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param) (isTypeSPlusOp_pqLaplaceOp hd hΩ hconn
    hp hq hqp Γ₁ hΓ₁ hμ) (continuous_reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β)
    (isMonotoneDualOp_reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub hβ) hweak_v (fun k ↦
    sub_mem_dirichletSubmoduleK0_of_mem_dirichletSetK hd (hu_var (ns (ms k))).1 hu_K) (fun k w hw ↦
    (hu_var (ns (ms k))).2 w hw) (by simpa only [sub_self, map_zero] using
    tendsto_sourceFunctional_sub_of_weak hd hΩ hp Γ₁ Γ₂ r hweak_gsub hweak_v u)
    (fun w _ ↦ tendsto_sourceFunctional_apply_of_weak hd hΩ hp Γ₁ Γ₂ r hweak_gsub w)
  exact ⟨ms, (eq_stateProblem1_of_isWeakSolutionProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub
    hμ hβ b r g₀ ((isWeakSolutionProblem1_iff_variational_eq hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃ hθ1 hθ_sub
    μ_param β b g₀ r u).mpr ⟨hu_K, hu_v⟩)) ▸ hv_str⟩

private lemma tendsto_stateProblem2_atTop_subseq_step {b : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))] (hsep : Disjoint (closure Γ₁) (closure Γ₃))
    {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ <
      sobolevCriticalExp N p) {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β)
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (r : LpSurf N Ω Γ₂ (Real.conjExponent p)) {α_seq : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α_seq n)
    (hα_top : Tendsto α_seq atTop atTop) {g_seq : ℕ → LpVol N Ω (Real.conjExponent p)}
    {g₀ : LpVol N Ω (Real.conjExponent p)}
    (hweak_g : Tendsto (fun n ↦ toWeakSpace ℝ _ (g_seq n)) atTop (𝓝 (toWeakSpace ℝ _ g₀)))
    {Mf R : ℝ} (hR0 : 0 ≤ R) (hMf0 : 0 ≤ Mf)
    (hMf : ∀ n : ℕ, ‖sourceFunctional hd hΩ hp Γ₁ Γ₂ (g_seq n) r‖ ≤ Mf)
    (hu_bdd : ∀ n : ℕ, ‖stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ
      (hα_pos n).le hl r (g_seq n)‖ ≤ R) {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) :
    ∃ ms : ℕ → ℕ, Tendsto (fun k ↦ stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ
      (hα_pos (ns (ms k))).le hl r (g_seq (ns (ms k)))) atTop (𝓝 (stateProblem1 hd hΩ hconn hp hq
      hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r g₀)) := by
  let A := pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param
  let B := reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β; let L := robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl
  let u_seq := fun n ↦
    stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ (hα_pos n).le hl r (g_seq n)
  let u_inf := stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r g₀
  have hu_inf_K := mem_dirichletSetK_stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b
    r g₀
  have hu_eq (n : ℕ) (w : mixedSpaceV hd hΩ p Γ₁) : A (u_seq n) w + B (u_seq n) w +
      α_seq n * L (u_seq n) w = sourceFunctional hd hΩ hp Γ₁ Γ₂ (g_seq n) r w :=
    (isWeakSolutionProblem2_iff_forall_pairing (b := b) hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃ hθ1 hθ_sub
      μ_param β (α_seq n) hl (g_seq n) r (u_seq n)).mp (isWeakSolutionProblem2_stateProblem2 hd hΩ
      hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ (hα_pos n).le hl r (g_seq n)) w
  obtain ⟨u, ms, hms, hweak_v⟩ := exists_subseq_tendsto_weak_of_bounded
    (surjective_inclusionInDoubleDual_mixedSpaceV hd hΩ hp Γ₁) hu_bdd ns
  have hweak_gsub := hweak_g.comp (hns.comp hms.tendsto_atTop)
  have hu_K := mem_dirichletSetK_of_robinBoundaryOp_sub_le_zero hd hΩ hp Γ₁ Γ₃ hl hu_inf_K <|
    tendsto_robinBoundaryOp_sub_le_zero_of_penalty (A := A) (B := B) (L := L)
      (isBoundedDualOp_pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param) (isBoundedDualOp_reactionOp hd hΩ hp
      Γ₁ hθ1 hθ_sub β) hR0 hMf0 (fun k ↦ hMf (ns (ms k))) (fun k ↦ hα_pos (ns (ms k)))
      (hα_top.comp (hns.comp hms.tendsto_atTop)) (fun k ↦ hu_bdd (ns (ms k))) hweak_v
      (tendsto_robinBoundaryOp_of_tendsto_toWeakSpace hd hΩ hp Γ₁ Γ₃ hl hweak_v)
      (fun k ↦ hu_eq (ns (ms k)) (u_seq (ns (ms k)) - u_inf))
  have hAB := tendsto_penalty_weak_to_strong (Y := mixedSpaceV hd hΩ p Γ₁)
    (K := dirichletSetK hd hΩ p Γ₁ Γ₃ b) (K₀ := dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃)
    (fun _ hu' _ hz ↦ (add_mem_dirichletSetK_iff hd hu').mpr hz) (A := A) (B := B) (L := L)
    (continuous_pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param) (isMonotoneDualOp_pqLaplaceOp hd hΩ hp hq
    hqp Γ₁ hμ) (isTypeSPlusOp_pqLaplaceOp hd hΩ hconn hp hq hqp Γ₁ hΓ₁ hμ) (continuous_reactionOp hd
    hΩ hp Γ₁ hθ1 hθ_sub β) (isMonotoneDualOp_reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub hβ) (fun u' w hw ↦
    robinBoundaryOp_sub_nonneg_of_mem_dirichletSetK hd hΩ hp Γ₁ Γ₃ hl u' hw) (f_seq := fun k ↦
    sourceFunctional hd hΩ hp Γ₁ Γ₂ (g_seq (ns (ms k))) r) (f₀ := sourceFunctional hd hΩ hp Γ₁ Γ₂ g₀
    r) (fun w {_ _} hw ↦ tendsto_sourceFunctional_sub_of_weak hd hΩ hp Γ₁ Γ₂ r hweak_gsub hw w)
    (fun k ↦ hα_pos (ns (ms k))) hu_K hweak_v (fun k w ↦ hu_eq (ns (ms k)) w)
  exact ⟨ms, (eq_stateProblem1_of_isWeakSolutionProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub
    hμ hβ b r g₀ ((isWeakSolutionProblem1_iff_variational_eq hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃ hθ1 hθ_sub
    μ_param β b g₀ r u).mpr ⟨hu_K, hAB.1⟩)) ▸ hAB.2⟩

/-- Joint penalty-and-control continuity: if `α_seq n > 0` tends to `+∞` and `g_seq ⇀ g₀` weakly
in `L^{p'}(Ω)`, then `stateProblem2 ... (hα_pos n).le hl r (g_seq n)` converges strongly in
`mixedSpaceV` to `stateProblem1 ... g₀`. -/
theorem tendsto_stateProblem2_atTop_of_tendsto_toWeakSpace
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))] {b : ℝ}
    (hsep : Disjoint (closure Γ₁) (closure Γ₃)) {θ : ℝ} (hθ1 : 1 < θ)
    [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (r : LpSurf N Ω Γ₂ (Real.conjExponent p)) {α_seq : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α_seq n)
    (hα_top : Tendsto α_seq atTop atTop) {g_seq : ℕ → LpVol N Ω (Real.conjExponent p)}
    {g₀ : LpVol N Ω (Real.conjExponent p)}
    (hweak_g : Tendsto (fun n ↦ toWeakSpace ℝ _ (g_seq n)) atTop (𝓝 (toWeakSpace ℝ _ g₀))) :
    Tendsto (fun n ↦ stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ (hα_pos n).le hl r
      (g_seq n)) atTop (𝓝 (stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r
      g₀)) := by
  let u_seq := fun n ↦ stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ (hα_pos n).le hl
    r (g_seq n)
  let u_inf := stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r g₀
  have hu_inf_K := mem_dirichletSetK_stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b
    r g₀
  obtain ⟨Mf, hMf_nn, hMf⟩ := exists_norm_sourceFunctional_le_of_weak hd hΩ hp Γ₁ Γ₂ r hweak_g
  obtain ⟨c₀, C₀, hc₀, hC₀, hshift⟩ := exists_pqLaplace_add_reaction_shifted_lower_bound hd hΩ
    hconn hp hq hqp Γ₁ hΓ₁ hθ1 hθ_sub hμ hβ u_inf
  obtain ⟨R, hR0, hu_bdd⟩ := exists_bdd_of_shifted_coercive hp hc₀ hC₀ hMf_nn hMf u_inf fun n ↦ by
    have hL_nn := mul_nonneg (hα_pos n).le (robinBoundaryOp_sub_nonneg_of_mem_dirichletSetK hd hΩ hp
      Γ₁ Γ₃ hl (u_seq n) hu_inf_K)
    have he_n := (isWeakSolutionProblem2_iff_forall_pairing (b := b) hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃ hθ1
      hθ_sub μ_param β (α_seq n) hl (g_seq n) r (u_seq n)).mp (isWeakSolutionProblem2_stateProblem2
      hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ (hα_pos n).le hl r (g_seq n)) (u_seq n - u_inf)
    linarith [hshift (u_seq n)]
  exact Filter.tendsto_of_subseq_tendsto fun _ hns ↦ tendsto_stateProblem2_atTop_subseq_step hd hΩ
    hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ hl r hα_pos hα_top hweak_g hR0 hMf_nn hMf hu_bdd hns

end StateMaps

end ControlToState

/-! ### 2. State-Tracking and Gradient-Tracking Optimal Control (`Problems 9–10, Theorems 11–12`) -/

section OptimalControlProblems

section AbstractTracking

private lemma norm_le_of_cost_le {H V : Type*} [NormedAddCommGroup H] {S : H → V} {Φ : V → ℝ}
    (hΦ_nn : ∀ u : V, 0 ≤ Φ u) {ρ r C : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hC : 0 ≤ C) {g : H}
    (hle : Φ (S g) + (ρ / r) * ‖g‖ ^ r ≤ C) : ‖g‖ ≤ ((r / ρ) * C) ^ r⁻¹ := by
  have h1 : (ρ / r) * ‖g‖ ^ r ≤ C := by linarith [hΦ_nn (S g)]
  have h2 : ‖g‖ ^ r ≤ (r / ρ) * C :=
    ((le_div_iff₀' (div_pos hρ hr)).mpr h1).trans_eq (by field_simp [hρ.ne', hr.ne'])
  exact (Real.le_rpow_inv_iff_of_pos (norm_nonneg g) (by positivity) hr).mpr h2

private lemma rpow_norm_le_of_cost_tendsto_weak {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {g_sub : ℕ → H} {g₀ : H}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ H (g_sub k)) atTop (𝓝 (toWeakSpace ℝ H g₀)))
    {φ_sub : ℕ → ℝ} {φ₀ L ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hφ : Tendsto φ_sub atTop (𝓝 φ₀))
    (hlim : Tendsto (fun k ↦ φ_sub k + (ρ / r) * ‖g_sub k‖ ^ r) atTop (𝓝 L)) :
    (ρ / r) * ‖g₀‖ ^ r ≤ L - φ₀ := by
  have hrpow_lim : Tendsto (fun k ↦ ‖g_sub k‖ ^ r) atTop (𝓝 ((r / ρ) * (L - φ₀))) :=
    ((hlim.sub hφ).const_mul (r / ρ)).congr fun k ↦ by field_simp [hρ.ne', hr.ne']; ring
  have hnn : 0 ≤ (r / ρ) * (L - φ₀) :=
    ge_of_tendsto hrpow_lim (Eventually.of_forall fun k ↦ Real.rpow_nonneg (norm_nonneg _) r)
  have hnorm_lim : Tendsto (fun k ↦ ‖g_sub k‖) atTop (𝓝 (((r / ρ) * (L - φ₀)) ^ r⁻¹)) :=
    ((Real.continuousAt_rpow_const ((r / ρ) * (L - φ₀)) r⁻¹
      (Or.inr (inv_nonneg.mpr hr.le))).tendsto.comp hrpow_lim).congr fun k ↦
      Real.rpow_rpow_inv (norm_nonneg _) hr.ne'
  have hle_root : ‖g₀‖ ≤ ((r / ρ) * (L - φ₀)) ^ r⁻¹ := by
    have hwl := NormedSpace.norm_le_liminf_of_tendsto_weak hweak; rwa [hnorm_lim.liminf_eq] at hwl
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hle_root hr.le
  rw [Real.rpow_inv_rpow hnn hr.ne'] at hpow
  exact (mul_le_mul_of_nonneg_left hpow (div_nonneg hρ.le hr.le)).trans_eq
    (by field_simp [hρ.ne', hr.ne'])

private lemma exists_minimizer_of_weak_to_strong {H V : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [TopologicalSpace V]
    (hH_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H))
    {S : H → V} (hS : ∀ {g_seq : ℕ → H} {g₀ : H},
      Tendsto (fun n ↦ toWeakSpace ℝ H (g_seq n)) atTop (𝓝 (toWeakSpace ℝ H g₀)) →
      Tendsto (fun n ↦ S (g_seq n)) atTop (𝓝 (S g₀)))
    {Φ : V → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ u : V, 0 ≤ Φ u) {ρ r : ℝ} (hρ : 0 < ρ)
    (hr : 1 < r) : ∃ g_star : H,
      ∀ g : H, Φ (S g_star) + (ρ / r) * ‖g_star‖ ^ r ≤ Φ (S g) + (ρ / r) * ‖g‖ ^ r := by
  let cost : H → ℝ := fun g ↦ Φ (S g) + (ρ / r) * ‖g‖ ^ r; have hr0 : 0 < r := zero_lt_one.trans hr
  have hcost_nn (g : H) : 0 ≤ cost g := add_nonneg (hΦ_nn (S g))
    (mul_nonneg (div_nonneg hρ.le hr0.le) (Real.rpow_nonneg (norm_nonneg g) r))
  have hne : (Set.range cost).Nonempty := ⟨cost 0, 0, rfl⟩
  have hbdd : BddBelow (Set.range cost) := ⟨0, by rintro _ ⟨g, rfl⟩; exact hcost_nn g⟩
  obtain ⟨u_seq, -, hu_lim, hu_mem⟩ := exists_seq_tendsto_sInf hne hbdd
  choose g_seq hg_seq using fun n ↦ hu_mem n
  have hm_lim : Tendsto (fun n ↦ cost (g_seq n)) atTop (𝓝 (sInf (Set.range cost))) := by
    simpa only [hg_seq] using hu_lim
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hm_lim 1 one_pos
  have hm_nn : 0 ≤ sInf (Set.range cost) := le_csInf hne (by rintro _ ⟨g, rfl⟩; exact hcost_nn g)
  have hgs_bdd (n : ℕ) : ‖g_seq (n + M)‖ ≤ ((r / ρ) * (sInf (Set.range cost) + 1)) ^ r⁻¹ := by
    refine norm_le_of_cost_le (S := S) hΦ_nn hρ hr0 (by positivity) ?_
    have hd := hM (n + M) (Nat.le_add_left M n); rw [Real.dist_eq, abs_lt] at hd; linarith
  obtain ⟨g_star, ms, hms, hweak_sub⟩ := exists_subseq_tendsto_weak_of_bounded hH_refl hgs_bdd id
  have hreg := rpow_norm_le_of_cost_tendsto_weak hweak_sub hρ hr0
    ((hΦ_cont.tendsto (S g_star)).comp (hS hweak_sub))
    ((hm_lim.comp (tendsto_add_atTop_nat M)).comp hms.tendsto_atTop)
  have hcost_star : cost g_star ≤ sInf (Set.range cost) := by dsimp only [cost]; linarith
  exact ⟨g_star, fun g ↦ hcost_star.trans (csInf_le hbdd ⟨g, rfl⟩)⟩

private lemma eventually_mul_rpow_gt_sub {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g_sub : ℕ → H} {g_star : H} {ρ r δ : ℝ} (hρ : 0 < ρ) (hr0 : 0 < r) (hδ : 0 < δ)
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ H (g_sub k)) atTop (𝓝 (toWeakSpace ℝ H g_star))) :
    ∀ᶠ k in atTop, (ρ / r) * ‖g_star‖ ^ r - δ < (ρ / r) * ‖g_sub k‖ ^ r := by
  by_cases h0 : ‖g_star‖ = 0
  · refine Eventually.of_forall fun k ↦ ?_; rw [h0, Real.zero_rpow hr0.ne', mul_zero, zero_sub]
    linarith [mul_nonneg (div_nonneg hρ.le hr0.le) (Real.rpow_nonneg (norm_nonneg (g_sub k)) r)]
  · have hpos := Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) r
    let t : ℝ := max (‖g_star‖ ^ r - (r / ρ) * δ) 0; have ht_nn : 0 ≤ t := le_max_right _ _
    have hs_lt : t ^ r⁻¹ < ‖g_star‖ := by
      refine (Real.rpow_lt_rpow_iff (Real.rpow_nonneg ht_nn _) (norm_nonneg _) hr0).mp ?_
      rw [Real.rpow_inv_rpow ht_nn hr0.ne']
      exact max_lt (by linarith [mul_pos (div_pos hr0 hρ) hδ]) hpos
    refine (eventually_lt_of_lt_liminf (hs_lt.trans_le (NormedSpace.norm_le_liminf_of_tendsto_weak
      hweak)) (isBoundedUnder_of ⟨0, fun k ↦ norm_nonneg _⟩)).mono fun k hk ↦ ?_
    have hp := Real.rpow_lt_rpow (Real.rpow_nonneg ht_nn _) hk hr0
    rw [Real.rpow_inv_rpow ht_nn hr0.ne'] at hp
    exact ((mul_lt_mul_of_pos_left ((le_max_left _ _).trans_lt hp) (div_pos hρ hr0)).trans_eq'
      (by rw [mul_sub]; congr 1; field_simp [hρ.ne', hr0.ne']))

private lemma asymptotics_of_weak_to_strong {H V : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedSpace.HasKadecKlee ℝ H] [TopologicalSpace V]
    (hH_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H))
    {S_seq : ℕ → H → V} {S_inf : H → V}
    (hS_joint : ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop → ∀ {g_sub : ℕ → H} {g₀ : H},
      Tendsto (fun k ↦ toWeakSpace ℝ H (g_sub k)) atTop (𝓝 (toWeakSpace ℝ H g₀)) →
      Tendsto (fun k ↦ S_seq (ns k) (g_sub k)) atTop (𝓝 (S_inf g₀)))
    {Φ : V → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ u : V, 0 ≤ Φ u) {ρ r : ℝ} (hρ : 0 < ρ)
    (hr : 1 < r) {g_seq : ℕ → H} (hg_opt : ∀ (n : ℕ) (g : H),
      Φ (S_seq n (g_seq n)) + (ρ / r) * ‖g_seq n‖ ^ r ≤ Φ (S_seq n g) + (ρ / r) * ‖g‖ ^ r) :
    (∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ (ms : ℕ → ℕ) (g_star : H), StrictMono ms ∧
        (∀ g : H, Φ (S_inf g_star) + (ρ / r) * ‖g_star‖ ^ r ≤ Φ (S_inf g) + (ρ / r) * ‖g‖ ^ r) ∧
        Tendsto (fun k ↦ g_seq (ns (ms k))) atTop (𝓝 g_star) ∧
        Tendsto (fun k ↦ S_seq (ns (ms k)) (g_seq (ns (ms k)))) atTop (𝓝 (S_inf g_star))) ∧
      Tendsto (fun n ↦ Φ (S_seq n (g_seq n)) + (ρ / r) * ‖g_seq n‖ ^ r) atTop
        (𝓝 (sInf (Set.range fun g : H ↦ Φ (S_inf g) + (ρ / r) * ‖g‖ ^ r))) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  let cost_n : ℕ → H → ℝ := fun n g ↦ Φ (S_seq n g) + (ρ / r) * ‖g‖ ^ r
  let cost_inf : H → ℝ := fun g ↦ Φ (S_inf g) + (ρ / r) * ‖g‖ ^ r
  have hcost_nn (n : ℕ) (g : H) : 0 ≤ cost_n n g :=
    add_nonneg (hΦ_nn _) (mul_nonneg (div_nonneg hρ.le hr0.le) (Real.rpow_nonneg (norm_nonneg g) r))
  have hzero_lim : Tendsto (fun n ↦ cost_n n 0) atTop (𝓝 (cost_inf 0)) := by
    have hΦ0 : Tendsto (fun n ↦ Φ (S_seq n 0)) atTop (𝓝 (Φ (S_inf 0))) :=
      (hΦ_cont.tendsto _).comp (hS_joint tendsto_id (g_sub := fun _ ↦ (0 : H)) tendsto_const_nhds)
    simpa only [cost_n, cost_inf, norm_zero, Real.zero_rpow hr0.ne', mul_zero, add_zero] using hΦ0
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hzero_lim 1 one_pos
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ n : ℕ, ‖g_seq n‖ ≤ R := by
    let C₀ : ℝ := max (cost_inf 0 + 1) ((Finset.range (M₀ + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M₀)⟩ (fun n ↦ cost_n n 0))
    have hC₀ : 0 ≤ C₀ := (hcost_nn 0 0).trans <| (Finset.le_sup' (fun k ↦ cost_n k 0)
      (Finset.mem_range.mpr (Nat.zero_lt_succ M₀))).trans (le_max_right _ _)
    refine ⟨((r / ρ) * C₀) ^ r⁻¹, fun n ↦
      norm_le_of_cost_le (S := S_seq n) hΦ_nn hρ hr0 hC₀ ((hg_opt n 0).trans ?_)⟩
    rcases le_or_gt M₀ n with hn | hn
    · have hd := hM₀ n hn; rw [Real.dist_eq, abs_lt] at hd
      exact (by linarith : cost_n n 0 ≤ cost_inf 0 + 1).trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun k ↦ cost_n k 0)
        (Finset.mem_range.mpr (hn.trans (Nat.lt_succ_self M₀)))).trans (le_max_right _ _)
  have hsub_main : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ (ms : ℕ → ℕ) (g_star : H), StrictMono ms ∧ (∀ g : H, cost_inf g_star ≤ cost_inf g) ∧
        Tendsto (fun k ↦ g_seq (ns (ms k))) atTop (𝓝 g_star) ∧
        Tendsto (fun k ↦ S_seq (ns (ms k)) (g_seq (ns (ms k)))) atTop (𝓝 (S_inf g_star)) := by
    intro ns hns
    obtain ⟨g_star, ms, hms, hweak_g⟩ := exists_subseq_tendsto_weak_of_bounded hH_refl hR ns
    have hns' := hns.comp hms.tendsto_atTop; have hS_sub := hS_joint hns' hweak_g
    have hΦ_sub := (hΦ_cont.tendsto _).comp hS_sub
    have hcost_h_lim (h : H) : Tendsto (fun k ↦ cost_n (ns (ms k)) h) atTop (𝓝 (cost_inf h)) :=
      ((hΦ_cont.tendsto _).comp (hS_joint hns' tendsto_const_nhds)).add tendsto_const_nhds
    have hbound (h : H) {η : ℝ} (hη : 0 < η) : ∀ᶠ k in atTop,
        cost_inf g_star - η < cost_n (ns (ms k)) (g_seq (ns (ms k))) ∧
          cost_n (ns (ms k)) (g_seq (ns (ms k))) < cost_inf h + η := by
      filter_upwards [(Metric.tendsto_nhds.mp (hcost_h_lim h)) η hη,
        (Metric.tendsto_nhds.mp hΦ_sub) (η / 2) (half_pos hη),
        eventually_mul_rpow_gt_sub hρ hr0 (half_pos hη) hweak_g] with k hk₁ hk₂ hk₃
      rw [Real.dist_eq, abs_lt] at hk₁ hk₂; have hk_opt := hg_opt (ns (ms k)) h
      change -(η / 2) < Φ (S_seq (ns (ms k)) (g_seq (ns (ms k)))) - Φ (S_inf g_star) ∧
        Φ (S_seq (ns (ms k)) (g_seq (ns (ms k)))) - Φ (S_inf g_star) < η / 2 at hk₂
      dsimp only [cost_n, cost_inf] at hk₁ hk₂ hk₃ hk_opt ⊢; constructor <;> linarith
    have hopt_inf (h : H) : cost_inf g_star ≤ cost_inf h := by
      by_contra! hlt
      obtain ⟨k, hk₁, hk₂⟩ := (hbound h (half_pos (sub_pos.mpr hlt))).exists; linarith
    have hcost_star_lim : Tendsto (fun k ↦ cost_n (ns (ms k)) (g_seq (ns (ms k)))) atTop
        (𝓝 (cost_inf g_star)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hbound g_star hε)
      exact ⟨K, fun k hk ↦ Real.dist_eq _ _ ▸ abs_lt.mpr ⟨by linarith [(hK k hk).1],
        by linarith [(hK k hk).2]⟩⟩
    have hnorm_lim : Tendsto (fun k ↦ ‖g_seq (ns (ms k))‖) atTop (𝓝 ‖g_star‖) := by
      have hrpow_lim : Tendsto (fun k ↦ ‖g_seq (ns (ms k))‖ ^ r) atTop (𝓝 (‖g_star‖ ^ r)) := by
        refine (((hcost_star_lim.sub hΦ_sub).const_mul (r / ρ)).congr fun k ↦ ?_).trans
          (congrArg nhds ?_).le
        · dsimp only [cost_n, Function.comp_apply]; field_simp [hρ.ne', hr0.ne']; ring
        · dsimp only [cost_inf]; field_simp [hρ.ne', hr0.ne']; ring
      exact (((Real.continuousAt_rpow_const (‖g_star‖ ^ r) r⁻¹
        (Or.inr (inv_nonneg.mpr hr0.le))).tendsto.comp hrpow_lim).congr fun k ↦
        Real.rpow_rpow_inv (norm_nonneg _) hr0.ne').trans
        (congrArg nhds (Real.rpow_rpow_inv (norm_nonneg _) hr0.ne')).le
    exact ⟨ms, g_star, hms, hopt_inf,
      NormedSpace.tendsto_iff_tendsto_weak_and_tendsto_norm.mpr ⟨hweak_g, hnorm_lim⟩, hS_sub⟩
  refine ⟨hsub_main, Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
  have hbdd : BddBelow (Set.range cost_inf) := ⟨0, by
    rintro _ ⟨g, rfl⟩; exact add_nonneg (hΦ_nn _) (by positivity)⟩
  obtain ⟨ms, g_star, -, hopt_inf, hg_str, hS_str⟩ := hsub_main ns hns
  have hval_eq : cost_inf g_star = sInf (Set.range cost_inf) := le_antisymm
    (le_csInf ⟨cost_inf 0, 0, rfl⟩ (by rintro _ ⟨g, rfl⟩; exact hopt_inf g))
    (csInf_le hbdd ⟨g_star, rfl⟩)
  exact ⟨ms, hval_eq ▸ ((hΦ_cont.tendsto _).comp hS_str).add (((Real.continuousAt_rpow_const
    ‖g_star‖ r (Or.inr hr0.le)).tendsto.comp hg_str.norm).const_mul (ρ / r))⟩

private lemma unique_full_tendsto_of_subseq {H V : Type*} [TopologicalSpace H] [TopologicalSpace V]
    {g_seq : ℕ → H} {u_seq : ℕ → V} {g_inf : H} {u_inf : V}
    (hsub : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ ms : ℕ → ℕ,
      Tendsto (fun k ↦ g_seq (ns (ms k))) atTop (𝓝 g_inf) ∧
      Tendsto (fun k ↦ u_seq (ns (ms k))) atTop (𝓝 u_inf)) :
    Tendsto g_seq atTop (𝓝 g_inf) ∧ Tendsto u_seq atTop (𝓝 u_inf) :=
  ⟨Filter.tendsto_of_subseq_tendsto fun ns hns ↦ let ⟨ms, hg, _⟩ := hsub ns hns; ⟨ms, hg⟩,
    Filter.tendsto_of_subseq_tendsto fun ns hns ↦ let ⟨ms, _, hu⟩ := hsub ns hns; ⟨ms, hu⟩⟩

end AbstractTracking

variable {N : ℕ} (hd : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
  (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
  (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] {Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N))}
  (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁)

private lemma trackingCost_nonneg {H : Type*} [NormedAddCommGroup H] {p : ℝ} (hp : 1 < p)
    {lam_reg ρ_reg : ℝ} (hlam : 0 ≤ lam_reg) (hρ : 0 ≤ ρ_reg) {d : ℝ} (hd0 : 0 ≤ d) (g : H) :
    0 ≤ (lam_reg / p) * d ^ p + (ρ_reg / Real.conjExponent p) * ‖g‖ ^ Real.conjExponent p :=
  add_nonneg (mul_nonneg (div_nonneg hlam (zero_lt_one.trans hp).le) (Real.rpow_nonneg hd0 p))
    (mul_nonneg (div_nonneg hρ (Real.HolderConjugate.conjExponent hp).symm.pos.le)
      (Real.rpow_nonneg (norm_nonneg g) _))

private lemma continuous_trackingObj {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {p : ℝ} (hp : 1 < p) (T : V →L[ℝ] Z) (z_d : Z)
    (lam_reg : ℝ) : Continuous (fun u : V ↦ (lam_reg / p) * ‖T u - z_d‖ ^ p) :=
  (((T.continuous.sub continuous_const).norm).rpow_const
    (fun _ ↦ Or.inr (zero_lt_one.trans hp).le)).const_mul (lam_reg / p)

private lemma surjective_inclusionInDoubleDual_lpVol {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (LpVol N Ω (Real.conjExponent p))) :=
  MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := ℝ)
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (ENNReal.one_lt_ofReal.mpr (Real.HolderConjugate.conjExponent hp).symm.lt)
    ENNReal.ofReal_ne_top

private lemma exists_optimal_problem1_of_tracking {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (hsep : Disjoint (closure Γ₁) (closure Γ₃)) {θ : ℝ} (hθ1 : 1 < θ)
    [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) (b : ℝ)
    (r : LpSurf N Ω Γ₂ (Real.conjExponent p)) (T : mixedSpaceV hd hΩ p Γ₁ →L[ℝ] Z) (z_d : Z)
    {lam_reg ρ_reg : ℝ} (hlam : 0 ≤ lam_reg) (hρ : 0 < ρ_reg) :
    ∃ (g_star : LpVol N Ω (Real.conjExponent p)) (u_star : mixedSpaceV hd hΩ p Γ₁),
      u_star ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b ∧ IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β
        θ b g_star r (u_star : W1p volume Ω (ENNReal.ofReal p)) ∧ ∀ g,
          (lam_reg / p) * ‖T (stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r
            g_star) - z_d‖ ^ p + (ρ_reg / Real.conjExponent p) *
            ‖g_star‖ ^ Real.conjExponent p ≤ (lam_reg / p) * ‖T (stateProblem1 hd hΩ hconn hp hq
            hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r g) - z_d‖ ^ p +
            (ρ_reg / Real.conjExponent p) * ‖g‖ ^ Real.conjExponent p := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  obtain ⟨g_star, hg_opt⟩ := exists_minimizer_of_weak_to_strong
    (surjective_inclusionInDoubleDual_lpVol Ω hp) (tendsto_stateProblem1_of_tendsto_toWeakSpace hd
      hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r) (continuous_trackingObj hp T z_d lam_reg)
    (fun _ ↦ by positivity) hρ (Real.HolderConjugate.conjExponent hp).symm.lt
  exact ⟨g_star, stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r g_star,
    mem_dirichletSetK_stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r g_star,
    isWeakSolutionProblem1_stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r
      g_star, hg_opt⟩

private lemma exists_optimal_problem2_of_tracking {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {b θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) {μ_param β α : ℝ} (hμ : 0 ≤ μ_param)
    (hβ : 0 ≤ β) (hα : 0 ≤ α) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (r : LpSurf N Ω Γ₂ (Real.conjExponent p)) (T : mixedSpaceV hd hΩ p Γ₁ →L[ℝ] Z) (z_d : Z)
    {lam_reg ρ_reg : ℝ} (hlam : 0 ≤ lam_reg) (hρ : 0 < ρ_reg) :
    ∃ (g_star : LpVol N Ω (Real.conjExponent p)) (u_star : mixedSpaceV hd hΩ p Γ₁),
      IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α l g_star r (u_star : W1p volume Ω
        (ENNReal.ofReal p)) ∧ ∀ g,
          (lam_reg / p) * ‖T (stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r
            g_star) - z_d‖ ^ p + (ρ_reg / Real.conjExponent p) *
            ‖g_star‖ ^ Real.conjExponent p ≤ (lam_reg / p) * ‖T (stateProblem2 hd hΩ hconn hp hq
            hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r g) - z_d‖ ^ p +
            (ρ_reg / Real.conjExponent p) * ‖g‖ ^ Real.conjExponent p := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  obtain ⟨g_star, hg_opt⟩ := exists_minimizer_of_weak_to_strong
    (surjective_inclusionInDoubleDual_lpVol Ω hp) (tendsto_stateProblem2_of_tendsto_toWeakSpace hd
      hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r) (continuous_trackingObj hp T z_d lam_reg)
    (fun _ ↦ by positivity) hρ (Real.HolderConjugate.conjExponent hp).symm.lt
  exact ⟨g_star, stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r g_star,
    isWeakSolutionProblem2_stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r
      g_star, hg_opt⟩

private lemma asymptotics_of_tracking [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hsep : Disjoint (closure Γ₁) (closure Γ₃)) {b θ : ℝ} (hθ1 : 1 < θ)
    [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel ((euclideanSurfaceMeasure (Ω : Set
      (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l) (r : LpSurf N Ω Γ₂ (Real.conjExponent p))
    (T : mixedSpaceV hd hΩ p Γ₁ →L[ℝ] Z) (z_d : Z) {lam_reg ρ_reg : ℝ} (hlam : 0 ≤ lam_reg)
    (hρ : 0 < ρ_reg) {α_seq : ℕ → ℝ} (hα_pos : ∀ n, 0 < α_seq n)
    (hα_top : Tendsto α_seq atTop atTop) {g_seq : ℕ → LpVol N Ω (Real.conjExponent p)}
    {u_seq : ℕ → mixedSpaceV hd hΩ p Γ₁} (hsol : ∀ n, IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q
      μ_param β θ (α_seq n) l (g_seq n) r (u_seq n : W1p volume Ω (ENNReal.ofReal p)))
    (hopt : ∀ n g, (lam_reg / p) * ‖T (stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ
        (hα_pos n).le hl r (g_seq n)) - z_d‖ ^ p + (ρ_reg / Real.conjExponent p) * ‖g_seq n‖ ^
        Real.conjExponent p ≤ (lam_reg / p) * ‖T (stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1
          hθ_sub hμ hβ (hα_pos n).le hl r g) - z_d‖ ^ p + (ρ_reg / Real.conjExponent p) * ‖g‖ ^
          Real.conjExponent p) :
    (∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ (ms : ℕ → ℕ)
      (g_inf : LpVol N Ω (Real.conjExponent p)) (u_inf : mixedSpaceV hd hΩ p Γ₁), StrictMono ms ∧
      u_inf ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b ∧ IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ
        b g_inf r (u_inf : W1p volume Ω (ENNReal.ofReal p)) ∧
        (∀ g, (lam_reg / p) * ‖T (stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r
            g_inf) - z_d‖ ^ p + (ρ_reg / Real.conjExponent p) *
            ‖g_inf‖ ^ Real.conjExponent p ≤ (lam_reg / p) * ‖T (stateProblem1 hd hΩ hconn hp hq
            hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r g) - z_d‖ ^ p +
            (ρ_reg / Real.conjExponent p) * ‖g‖ ^ Real.conjExponent p) ∧
        Tendsto (fun k ↦ g_seq (ns (ms k))) atTop (𝓝 g_inf) ∧ Tendsto (fun k ↦ u_seq (ns (ms k)))
          atTop (𝓝 u_inf)) ∧
      ∀ g_inf : LpVol N Ω (Real.conjExponent p),
        (∀ g, (lam_reg / p) * ‖T (stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r
            g_inf) - z_d‖ ^ p + (ρ_reg / Real.conjExponent p) *
            ‖g_inf‖ ^ Real.conjExponent p ≤ (lam_reg / p) * ‖T (stateProblem1 hd hΩ hconn hp hq
            hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r g) - z_d‖ ^ p +
            (ρ_reg / Real.conjExponent p) * ‖g‖ ^ Real.conjExponent p) →
        Tendsto (fun n ↦ (lam_reg / p) * ‖T (stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ
            hβ (hα_pos n).le hl r (g_seq n)) - z_d‖ ^ p + (ρ_reg / Real.conjExponent p) *
            ‖g_seq n‖ ^ Real.conjExponent p) atTop
          (𝓝 ((lam_reg / p) * ‖T (stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b
            r g_inf) - z_d‖ ^ p + (ρ_reg / Real.conjExponent p) *
            ‖g_inf‖ ^ Real.conjExponent p)) := by
  have hp' := (Real.HolderConjugate.conjExponent hp).symm.lt
  have := MeasureTheory.Lp.uniformConvexSpace (E := ℝ) (μ := volume.restrict
    (Ω : Set (EuclideanSpace ℝ (Fin N)))) (ENNReal.one_lt_ofReal.mpr hp') ENNReal.ofReal_ne_top
  have := NormedSpace.IsLocallyUniformlyConvex.hasKadecKlee (𝕜 := ℝ) (E := LpVol N Ω
    (Real.conjExponent p))
  have hu_eq (n : ℕ) := eq_stateProblem2_of_isWeakSolutionProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1
    hθ_sub hμ hβ (hα_pos n).le hl r (g_seq n) (hsol n)
  let S_inf := stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r
  have hasym := asymptotics_of_weak_to_strong (surjective_inclusionInDoubleDual_lpVol Ω hp)
    (S_seq := fun n g ↦ stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ (hα_pos n).le
      hl r g) (S_inf := S_inf) (fun {_} hns {_ _} hweak ↦
      tendsto_stateProblem2_atTop_of_tendsto_toWeakSpace hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub
      hμ hβ hl r (fun _ ↦ hα_pos _) (hα_top.comp hns) hweak) (continuous_trackingObj hp T z_d
      lam_reg) (fun _ ↦ by positivity) hρ hp' (g_seq := g_seq) hopt
  refine ⟨fun ns hns ↦ ?_, fun g_inf hg_opt ↦ ?_⟩
  · obtain ⟨ms, g_inf, hms, hopt_inf, hg_str, hS_str⟩ := hasym.1 ns hns
    exact ⟨ms, g_inf, S_inf g_inf, hms, mem_dirichletSetK_stateProblem1 hd hΩ hconn hp hq hqp hΓ₁
      hsep hθ1 hθ_sub hμ hβ b r g_inf, isWeakSolutionProblem1_stateProblem1 hd hΩ hconn hp hq hqp
      hΓ₁ hsep hθ1 hθ_sub hμ hβ b r g_inf, hopt_inf, hg_str,
      hS_str.congr fun k ↦ (hu_eq (ns (ms k))).symm⟩
  · have hbdd : BddBelow (Set.range fun g ↦ (lam_reg / p) * ‖T (S_inf g) - z_d‖ ^ p +
        (ρ_reg / Real.conjExponent p) * ‖g‖ ^ Real.conjExponent p) :=
      ⟨0, by rintro _ ⟨g, rfl⟩; exact trackingCost_nonneg hp hlam hρ.le (norm_nonneg _) g⟩
    have hval_eq : sInf (Set.range fun g ↦ (lam_reg / p) * ‖T (S_inf g) - z_d‖ ^ p +
          (ρ_reg / Real.conjExponent p) * ‖g‖ ^ Real.conjExponent p) =
        (lam_reg / p) * ‖T (S_inf g_inf) - z_d‖ ^ p +
          (ρ_reg / Real.conjExponent p) * ‖g_inf‖ ^ Real.conjExponent p :=
      le_antisymm (csInf_le hbdd ⟨g_inf, rfl⟩)
        (le_csInf ⟨_, 0, rfl⟩ (by rintro _ ⟨g, rfl⟩; exact hg_opt g))
    exact hval_eq ▸ hasym.2

section StateTrackingProblems

section
variable (hsep : Disjoint (closure Γ₁) (closure Γ₃)) {θ : ℝ} (hθ1 : 1 < θ)
  [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
  {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) (b : ℝ)
  (r : LpSurf N Ω Γ₂ (Real.conjExponent p)) (lam_reg ρ_reg : ℝ) (z_d : LpVol N Ω p)

/-- State-tracking cost functional `J(g)` for Problem 9 (`\label{eqn4.2}`). -/
def costProblem3 (g : LpVol N Ω (Real.conjExponent p)) : ℝ :=
  (lam_reg / p) * ‖valueOnVL hd hΩ p Γ₁ (stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub
    hμ hβ b r g) - z_d‖ ^ p + (ρ_reg / Real.conjExponent p) * ‖g‖ ^ Real.conjExponent p

/-- Definitional formula for `costProblem3`. -/
theorem costProblem3_def (g : LpVol N Ω (Real.conjExponent p)) :
    costProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg z_d g =
      (lam_reg / p) * ‖valueOnVL hd hΩ p Γ₁ (stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1
        hθ_sub hμ hβ b r g) - z_d‖ ^ p +
        (ρ_reg / Real.conjExponent p) * ‖g‖ ^ Real.conjExponent p := by rfl

/-- Nonnegativity of `costProblem3` when `0 ≤ lam_reg` and `0 ≤ ρ_reg`. -/
theorem costProblem3_nonneg {lam_reg ρ_reg : ℝ} (hlam : 0 ≤ lam_reg) (hρ : 0 ≤ ρ_reg)
    (g : LpVol N Ω (Real.conjExponent p)) : 0 ≤ costProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1
      hθ_sub hμ hβ b r lam_reg ρ_reg z_d g := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  exact trackingCost_nonneg hp hlam hρ (norm_nonneg _) g

/-- Optimal control-state pair predicate for Problem 9 (`\label{problemss3}`). -/
def IsOptimalPairProblem3 (g_star : LpVol N Ω (Real.conjExponent p))
    (u_star : mixedSpaceV hd hΩ p Γ₁) : Prop :=
  IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g_star r
    (u_star : W1p volume Ω (ENNReal.ofReal p)) ∧ ∀ g, costProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep
    hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg z_d g_star ≤ costProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep
    hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg z_d g

/-- Definitional expansion of `IsOptimalPairProblem3`. -/
theorem isOptimalPairProblem3_def (g_star : LpVol N Ω (Real.conjExponent p))
    (u_star : mixedSpaceV hd hΩ p Γ₁) : IsOptimalPairProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1
      hθ_sub hμ hβ b r lam_reg ρ_reg z_d g_star u_star = (IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p
      q μ_param β θ b g_star r (u_star : W1p volume Ω (ENNReal.ofReal p)) ∧ ∀ g, costProblem3 hd hΩ
      hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg z_d g_star ≤ costProblem3 hd hΩ
      hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg z_d g) := by rfl

/-- Characterization of `IsOptimalPairProblem3`. -/
theorem isOptimalPairProblem3_iff {g_star : LpVol N Ω (Real.conjExponent p)}
    {u_star : mixedSpaceV hd hΩ p Γ₁} : IsOptimalPairProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1
      hθ_sub hμ hβ b r lam_reg ρ_reg z_d g_star u_star ↔ IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p
      q μ_param β θ b g_star r (u_star : W1p volume Ω (ENNReal.ofReal p)) ∧ ∀ g, costProblem3 hd hΩ
      hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg z_d g_star ≤ costProblem3 hd hΩ
      hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg z_d g := by rfl

/-- Existence of an optimal control-state pair `(g_star, u_star)` in `L^{p'}(Ω) × K` for Problem 9
(`\label{theorem2}` (i)). -/
theorem exists_isOptimalPairProblem3 {lam_reg ρ_reg : ℝ} (hlam : 0 ≤ lam_reg) (hρ : 0 < ρ_reg)
    (z_d : LpVol N Ω p) :
    ∃ (g_star : LpVol N Ω (Real.conjExponent p)) (u_star : mixedSpaceV hd hΩ p Γ₁),
      u_star ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b ∧ IsOptimalPairProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep
        hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg z_d g_star u_star :=
  exists_optimal_problem1_of_tracking hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r
    (valueOnVL hd hΩ p Γ₁) z_d hlam hρ
end

section
variable {b θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
  (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) {μ_param β α : ℝ} (hμ : 0 ≤ μ_param)
  (hβ : 0 ≤ β) (hα : 0 ≤ α) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hl : IsRobinBoundaryKernel
    ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
  (r : LpSurf N Ω Γ₂ (Real.conjExponent p)) (lam_reg ρ_reg : ℝ) (z_d : LpVol N Ω p)

/-- State-tracking cost functional `J_α(g)` for Problem 10 (`\label{eqn4.4}`). -/
def costProblem4 (g : LpVol N Ω (Real.conjExponent p)) : ℝ :=
  (lam_reg / p) * ‖valueOnVL hd hΩ p Γ₁ (stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ
    hα hl r g) - z_d‖ ^ p + (ρ_reg / Real.conjExponent p) * ‖g‖ ^ Real.conjExponent p

/-- Definitional formula for `costProblem4`. -/
theorem costProblem4_def (g : LpVol N Ω (Real.conjExponent p)) :
    costProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r lam_reg ρ_reg z_d g =
      (lam_reg / p) * ‖valueOnVL hd hΩ p Γ₁ (stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub
        hμ hβ hα hl r g) - z_d‖ ^ p +
        (ρ_reg / Real.conjExponent p) * ‖g‖ ^ Real.conjExponent p := by rfl

/-- Nonnegativity of `costProblem4` when `0 ≤ lam_reg` and `0 ≤ ρ_reg`. -/
theorem costProblem4_nonneg {lam_reg ρ_reg : ℝ} (hlam : 0 ≤ lam_reg) (hρ : 0 ≤ ρ_reg)
    (g : LpVol N Ω (Real.conjExponent p)) : 0 ≤ costProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub
      hμ hβ hα hl r lam_reg ρ_reg z_d g := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  exact trackingCost_nonneg hp hlam hρ (norm_nonneg _) g

/-- Optimal control-state pair predicate for Problem 10 (`\label{problemss4}`). -/
def IsOptimalPairProblem4 (g_star : LpVol N Ω (Real.conjExponent p))
    (u_star : mixedSpaceV hd hΩ p Γ₁) : Prop :=
  IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α l g_star r
    (u_star : W1p volume Ω (ENNReal.ofReal p)) ∧ ∀ g, costProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1
    hθ_sub hμ hβ hα hl r lam_reg ρ_reg z_d g_star ≤ costProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1
    hθ_sub hμ hβ hα hl r lam_reg ρ_reg z_d g

/-- Definitional expansion of `IsOptimalPairProblem4`. -/
theorem isOptimalPairProblem4_def (g_star : LpVol N Ω (Real.conjExponent p))
    (u_star : mixedSpaceV hd hΩ p Γ₁) : IsOptimalPairProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1
      hθ_sub hμ hβ hα hl r lam_reg ρ_reg z_d g_star u_star = (IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂
      Γ₃ p q μ_param β θ α l g_star r (u_star : W1p volume Ω (ENNReal.ofReal p)) ∧ ∀ g, costProblem4
      hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r lam_reg ρ_reg z_d g_star ≤ costProblem4 hd
      hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r lam_reg ρ_reg z_d g) := by rfl

/-- Characterization of `IsOptimalPairProblem4`. -/
theorem isOptimalPairProblem4_iff {g_star : LpVol N Ω (Real.conjExponent p)}
    {u_star : mixedSpaceV hd hΩ p Γ₁} : IsOptimalPairProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1
      hθ_sub hμ hβ hα hl r lam_reg ρ_reg z_d g_star u_star ↔ IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂
      Γ₃ p q μ_param β θ α l g_star r (u_star : W1p volume Ω (ENNReal.ofReal p)) ∧ ∀ g, costProblem4
      hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r lam_reg ρ_reg z_d g_star ≤ costProblem4 hd
      hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r lam_reg ρ_reg z_d g := by rfl

/-- Existence of an optimal control-state pair `(g_star, u_star)` in `L^{p'}(Ω) × V` for Problem 10
(`\label{theorem2}` (ii)). -/
theorem exists_isOptimalPairProblem4 {lam_reg ρ_reg : ℝ} (hlam : 0 ≤ lam_reg) (hρ : 0 < ρ_reg)
    (z_d : LpVol N Ω p) :
    ∃ (g_star : LpVol N Ω (Real.conjExponent p)) (u_star : mixedSpaceV hd hΩ p Γ₁),
      IsOptimalPairProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r lam_reg ρ_reg z_d
        g_star u_star :=
  exists_optimal_problem2_of_tracking hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r
    (valueOnVL hd hΩ p Γ₁) z_d hlam hρ
end

section StateTrackingMain

variable (hsep : Disjoint (closure Γ₁) (closure Γ₃)) {b θ : ℝ} (hθ1 : 1 < θ)
  [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
  {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
  (hl : IsRobinBoundaryKernel
    ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
  (r : LpSurf N Ω Γ₂ (Real.conjExponent p)) {lam_reg ρ_reg : ℝ}

/-- **Theorem 11 (`\label{theorem2}`, `main.tex:1099–1110`)**: simultaneous existence of optimal
control-state pairs for Problem 9 and for Problem 10 at every penalty level `α > 0`. -/
theorem theorem11_optimal_control_existence (hlam : 0 < lam_reg) (hρ : 0 < ρ_reg)
    (z_d : LpVol N Ω p) :
    (∃ (g_star : LpVol N Ω (Real.conjExponent p)) (u_star : mixedSpaceV hd hΩ p Γ₁),
        u_star ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b ∧ IsOptimalPairProblem3 hd hΩ hconn hp hq hqp hΓ₁
          hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg z_d g_star u_star) ∧
      ∀ (α : ℝ) (hα : 0 < α),
        ∃ (g_α : LpVol N Ω (Real.conjExponent p)) (u_α : mixedSpaceV hd hΩ p Γ₁),
          IsOptimalPairProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα.le hl r lam_reg
            ρ_reg z_d g_α u_α :=
  ⟨exists_isOptimalPairProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r hlam.le hρ z_d,
    fun _ hα ↦ exists_isOptimalPairProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα.le hl r
      hlam.le hρ z_d⟩

variable [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))]

/-- **Theorem 12 (`\label{theorem3}`, `main.tex:1216–1238`)**: as `α_seq n → +∞`, any sequence
`(g_seq n, u_seq n)` of optimal pairs for Problem 10 admits a subsequence converging strongly in
`L^{p'}(Ω) × V` to an optimal pair `(g_inf, u_inf)` of Problem 9, and the entire sequence of
optimal values converges to the minimal value of Problem 9. -/
theorem theorem12_optimal_control_asymptotics (hlam : 0 ≤ lam_reg) (hρ : 0 < ρ_reg)
    (z_d : LpVol N Ω p) {α_seq : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α_seq n)
    (hα_top : Tendsto α_seq atTop atTop) {g_seq : ℕ → LpVol N Ω (Real.conjExponent p)}
    {u_seq : ℕ → mixedSpaceV hd hΩ p Γ₁} (hopt : ∀ n : ℕ, IsOptimalPairProblem4 hd hΩ hconn hp hq
      hqp hΓ₁ hθ1 hθ_sub hμ hβ (hα_pos n).le hl r lam_reg ρ_reg z_d (g_seq n) (u_seq n)) :
    ∃ (φ : ℕ → ℕ) (g_inf : LpVol N Ω (Real.conjExponent p)) (u_inf : mixedSpaceV hd hΩ p Γ₁),
      StrictMono φ ∧ u_inf ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b ∧ IsOptimalPairProblem3 hd hΩ hconn hp
        hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg z_d g_inf u_inf ∧
        Tendsto (fun k ↦ g_seq (φ k)) atTop (𝓝 g_inf) ∧
        Tendsto (fun k ↦ u_seq (φ k)) atTop (𝓝 u_inf) ∧ Tendsto (fun n ↦ costProblem4 hd hΩ hconn
          hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ (hα_pos n).le hl r lam_reg ρ_reg z_d (g_seq n)) atTop
          (𝓝 (costProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg z_d
            g_inf)) := by
  have hasym := asymptotics_of_tracking hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ hl r
    (valueOnVL hd hΩ p Γ₁) z_d hlam hρ hα_pos hα_top (fun n ↦ (hopt n).1) (fun n g ↦ (hopt n).2 g)
  obtain ⟨φ, g_inf, u_inf, hφ, huK, hsol, hg_opt, hg_str, hu_str⟩ := hasym.1 id tendsto_id
  exact ⟨φ, g_inf, u_inf, hφ, huK, ⟨hsol, hg_opt⟩, hg_str, hu_str, hasym.2 g_inf hg_opt⟩

/-- **Theorem 12 uniqueness clause (`main.tex:1233–1238`)**: when Problem 9 admits a unique optimal
solution `(g_inf, u_inf)`, the entire sequence `(g_seq n, u_seq n)` of Problem 10 optimal pairs
converges strongly in `L^{p'}(Ω) × V` to `(g_inf, u_inf)`. -/
theorem theorem12_optimal_control_asymptotics_unique (hlam : 0 ≤ lam_reg) (hρ : 0 < ρ_reg)
    (z_d : LpVol N Ω p) {g_inf : LpVol N Ω (Real.conjExponent p)} {u_inf : mixedSpaceV hd hΩ p Γ₁}
    (huniq : ∀ g u, IsOptimalPairProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r
      lam_reg ρ_reg z_d g u → g = g_inf ∧ u = u_inf) {α_seq : ℕ → ℝ}
    (hα_pos : ∀ n : ℕ, 0 < α_seq n) (hα_top : Tendsto α_seq atTop atTop)
    {g_seq : ℕ → LpVol N Ω (Real.conjExponent p)} {u_seq : ℕ → mixedSpaceV hd hΩ p Γ₁}
    (hopt : ∀ n : ℕ, IsOptimalPairProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ
      (hα_pos n).le hl r lam_reg ρ_reg z_d (g_seq n) (u_seq n)) :
    Tendsto g_seq atTop (𝓝 g_inf) ∧ Tendsto u_seq atTop (𝓝 u_inf) := by
  have hasym := asymptotics_of_tracking hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ hl r
    (valueOnVL hd hΩ p Γ₁) z_d hlam hρ hα_pos hα_top (fun n ↦ (hopt n).1) (fun n g ↦ (hopt n).2 g)
  refine unique_full_tendsto_of_subseq fun ns hns ↦ ?_
  obtain ⟨ms, g_s, u_s, -, -, hsol_s, hg_opt_s, hg_s, hu_s⟩ := hasym.1 ns hns
  obtain ⟨rfl, rfl⟩ := huniq g_s u_s ⟨hsol_s, hg_opt_s⟩; exact ⟨ms, hg_s, hu_s⟩

end StateTrackingMain
end StateTrackingProblems

section GradientTrackingProblems

section
variable (hsep : Disjoint (closure Γ₁) (closure Γ₃)) {θ : ℝ} (hθ1 : 1 < θ)
  [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
  {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) (b : ℝ)
  (r : LpSurf N Ω Γ₂ (Real.conjExponent p)) (lam_reg ρ_reg : ℝ)
  (y_d : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))

/-- Gradient-tracking cost functional (`Remark 13`, `main.tex:1350–1366`) for Problem 1. -/
def gradCostProblem3 (g : LpVol N Ω (Real.conjExponent p)) : ℝ :=
  (lam_reg / p) * ‖gradientOnVL hd hΩ p Γ₁ (stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1
    hθ_sub hμ hβ b r g) - y_d‖ ^ p + (ρ_reg / Real.conjExponent p) * ‖g‖ ^ Real.conjExponent p

/-- Definitional formula for `gradCostProblem3`. -/
theorem gradCostProblem3_def (g : LpVol N Ω (Real.conjExponent p)) :
    gradCostProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg y_d g =
      (lam_reg / p) * ‖gradientOnVL hd hΩ p Γ₁ (stateProblem1 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1
        hθ_sub hμ hβ b r g) - y_d‖ ^ p +
        (ρ_reg / Real.conjExponent p) * ‖g‖ ^ Real.conjExponent p := by rfl

/-- Nonnegativity of `gradCostProblem3` when `0 ≤ lam_reg` and `0 ≤ ρ_reg`. -/
theorem gradCostProblem3_nonneg {lam_reg ρ_reg : ℝ} (hlam : 0 ≤ lam_reg) (hρ : 0 ≤ ρ_reg)
    (g : LpVol N Ω (Real.conjExponent p)) : 0 ≤ gradCostProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep
      hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg y_d g := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  exact trackingCost_nonneg hp hlam hρ (norm_nonneg _) g

/-- Optimal control-state pair predicate for gradient-tracking Problem 1 (`Remark 13`). -/
def IsOptimalPairGradProblem3 (g_star : LpVol N Ω (Real.conjExponent p))
    (u_star : mixedSpaceV hd hΩ p Γ₁) : Prop :=
  IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g_star r
    (u_star : W1p volume Ω (ENNReal.ofReal p)) ∧ ∀ g, gradCostProblem3 hd hΩ hconn hp hq hqp hΓ₁
    hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg y_d g_star ≤ gradCostProblem3 hd hΩ hconn hp hq hqp hΓ₁
    hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg y_d g

/-- Definitional expansion of `IsOptimalPairGradProblem3`. -/
theorem isOptimalPairGradProblem3_def (g_star : LpVol N Ω (Real.conjExponent p))
    (u_star : mixedSpaceV hd hΩ p Γ₁) : IsOptimalPairGradProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep
      hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg y_d g_star u_star = (IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂
      Γ₃ p q μ_param β θ b g_star r (u_star : W1p volume Ω (ENNReal.ofReal p)) ∧ ∀ g,
      gradCostProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg y_d g_star
        ≤ gradCostProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg y_d
        g) := by rfl

/-- Characterization of `IsOptimalPairGradProblem3`. -/
theorem isOptimalPairGradProblem3_iff {g_star : LpVol N Ω (Real.conjExponent p)}
    {u_star : mixedSpaceV hd hΩ p Γ₁} : IsOptimalPairGradProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep
      hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg y_d g_star u_star ↔ IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂
      Γ₃ p q μ_param β θ b g_star r (u_star : W1p volume Ω (ENNReal.ofReal p)) ∧ ∀ g,
      gradCostProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg y_d g_star
        ≤ gradCostProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg y_d
        g := by rfl
end

section
variable {b θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
  (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) {μ_param β α : ℝ} (hμ : 0 ≤ μ_param)
  (hβ : 0 ≤ β) (hα : 0 ≤ α) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hl : IsRobinBoundaryKernel
    ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
  (r : LpSurf N Ω Γ₂ (Real.conjExponent p)) (lam_reg ρ_reg : ℝ)
  (y_d : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))

/-- Gradient-tracking cost functional (`Remark 13`, `main.tex:1350–1366`) for Problem 2. -/
def gradCostProblem4 (g : LpVol N Ω (Real.conjExponent p)) : ℝ :=
  (lam_reg / p) * ‖gradientOnVL hd hΩ p Γ₁ (stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ
    hβ hα hl r g) - y_d‖ ^ p + (ρ_reg / Real.conjExponent p) * ‖g‖ ^ Real.conjExponent p

/-- Definitional formula for `gradCostProblem4`. -/
theorem gradCostProblem4_def (g : LpVol N Ω (Real.conjExponent p)) :
    gradCostProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r lam_reg ρ_reg y_d g =
      (lam_reg / p) * ‖gradientOnVL hd hΩ p Γ₁ (stateProblem2 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub
        hμ hβ hα hl r g) - y_d‖ ^ p +
        (ρ_reg / Real.conjExponent p) * ‖g‖ ^ Real.conjExponent p := by rfl

/-- Nonnegativity of `gradCostProblem4` when `0 ≤ lam_reg` and `0 ≤ ρ_reg`. -/
theorem gradCostProblem4_nonneg {lam_reg ρ_reg : ℝ} (hlam : 0 ≤ lam_reg) (hρ : 0 ≤ ρ_reg)
    (g : LpVol N Ω (Real.conjExponent p)) : 0 ≤ gradCostProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1
      hθ_sub hμ hβ hα hl r lam_reg ρ_reg y_d g := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  exact trackingCost_nonneg hp hlam hρ (norm_nonneg _) g

/-- Optimal control-state pair predicate for gradient-tracking Problem 2 (`Remark 13`). -/
def IsOptimalPairGradProblem4 (g_star : LpVol N Ω (Real.conjExponent p))
    (u_star : mixedSpaceV hd hΩ p Γ₁) : Prop :=
  IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α l g_star r
    (u_star : W1p volume Ω (ENNReal.ofReal p)) ∧ ∀ g, gradCostProblem4 hd hΩ hconn hp hq hqp hΓ₁
    hθ1 hθ_sub hμ hβ hα hl r lam_reg ρ_reg y_d g_star ≤ gradCostProblem4 hd hΩ hconn hp hq hqp hΓ₁
    hθ1 hθ_sub hμ hβ hα hl r lam_reg ρ_reg y_d g

/-- Definitional expansion of `IsOptimalPairGradProblem4`. -/
theorem isOptimalPairGradProblem4_def (g_star : LpVol N Ω (Real.conjExponent p))
    (u_star : mixedSpaceV hd hΩ p Γ₁) : IsOptimalPairGradProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1
      hθ_sub hμ hβ hα hl r lam_reg ρ_reg y_d g_star u_star = (IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂
      Γ₃ p q μ_param β θ α l g_star r (u_star : W1p volume Ω (ENNReal.ofReal p)) ∧ ∀ g,
      gradCostProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r lam_reg ρ_reg y_d g_star
        ≤ gradCostProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r lam_reg ρ_reg y_d
        g) := by rfl

/-- Characterization of `IsOptimalPairGradProblem4`. -/
theorem isOptimalPairGradProblem4_iff {g_star : LpVol N Ω (Real.conjExponent p)}
    {u_star : mixedSpaceV hd hΩ p Γ₁} : IsOptimalPairGradProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1
      hθ_sub hμ hβ hα hl r lam_reg ρ_reg y_d g_star u_star ↔ IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂
      Γ₃ p q μ_param β θ α l g_star r (u_star : W1p volume Ω (ENNReal.ofReal p)) ∧ ∀ g,
      gradCostProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r lam_reg ρ_reg y_d g_star
        ≤ gradCostProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ hα hl r lam_reg ρ_reg y_d
        g := by rfl
end

section GradientTrackingMain

variable (hsep : Disjoint (closure Γ₁) (closure Γ₃)) {b θ : ℝ} (hθ1 : 1 < θ)
  [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
  {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
  (hl : IsRobinBoundaryKernel
    ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
  (r : LpSurf N Ω Γ₂ (Real.conjExponent p)) {lam_reg ρ_reg : ℝ}
  (y_d : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p) (volume.restrict
    (Ω : Set (EuclideanSpace ℝ (Fin N)))))

/-- **Remark 13 existence (`main.tex:1350–1366`)**: Theorem 11 extends verbatim to gradient-tracking
optimal control for Problem 1 and Problem 2. -/
theorem remark13_grad_optimal_control_existence (hlam : 0 < lam_reg) (hρ : 0 < ρ_reg) :
    (∃ (g_star : LpVol N Ω (Real.conjExponent p)) (u_star : mixedSpaceV hd hΩ p Γ₁),
        u_star ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b ∧ IsOptimalPairGradProblem3 hd hΩ hconn hp hq hqp hΓ₁
          hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg y_d g_star u_star) ∧
      ∀ (α : ℝ) (hα : 0 < α), ∃ (g_α : LpVol N Ω (Real.conjExponent p))
        (u_α : mixedSpaceV hd hΩ p Γ₁), IsOptimalPairGradProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1
          hθ_sub hμ hβ hα.le hl r lam_reg ρ_reg y_d g_α u_α :=
  ⟨exists_optimal_problem1_of_tracking hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r
      (gradientOnVL hd hΩ p Γ₁) y_d hlam.le hρ,
    fun _ hα ↦ exists_optimal_problem2_of_tracking hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ
      hα.le hl r (gradientOnVL hd hΩ p Γ₁) y_d hlam.le hρ⟩

/-- **Remark 13 asymptotics (`main.tex:1350–1366`)**: Theorem 12 extends verbatim to
gradient-tracking optimal control, including full-sequence convergence under uniqueness. -/
theorem remark13_grad_optimal_control_asymptotics
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))] (hlam : 0 < lam_reg) (hρ : 0 < ρ_reg)
    {α_seq : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α_seq n) (hα_top : Tendsto α_seq atTop atTop)
    {g_seq : ℕ → LpVol N Ω (Real.conjExponent p)} {u_seq : ℕ → mixedSpaceV hd hΩ p Γ₁}
    (hopt : ∀ n : ℕ, IsOptimalPairGradProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ
      (hα_pos n).le hl r lam_reg ρ_reg y_d (g_seq n) (u_seq n)) :
    (∃ (φ : ℕ → ℕ) (g_inf : LpVol N Ω (Real.conjExponent p)) (u_inf : mixedSpaceV hd hΩ p Γ₁),
        StrictMono φ ∧ u_inf ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b ∧ IsOptimalPairGradProblem3 hd hΩ
          hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg y_d g_inf u_inf ∧
          Tendsto (fun k ↦ g_seq (φ k)) atTop (𝓝 g_inf) ∧ Tendsto (fun k ↦ u_seq (φ k)) atTop
          (𝓝 u_inf) ∧ Tendsto (fun n ↦ gradCostProblem4 hd hΩ hconn hp hq hqp hΓ₁ hθ1 hθ_sub hμ hβ
            (hα_pos n).le hl r lam_reg ρ_reg y_d (g_seq n)) atTop (𝓝 (gradCostProblem3 hd hΩ hconn
              hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r lam_reg ρ_reg y_d g_inf))) ∧
      ∀ (g_uniq : LpVol N Ω (Real.conjExponent p)) (u_uniq : mixedSpaceV hd hΩ p Γ₁),
        (∀ g u, IsOptimalPairGradProblem3 hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ b r
            lam_reg ρ_reg y_d g u → g = g_uniq ∧ u = u_uniq) →
          Tendsto g_seq atTop (𝓝 g_uniq) ∧ Tendsto u_seq atTop (𝓝 u_uniq) := by
  have hasym := asymptotics_of_tracking hd hΩ hconn hp hq hqp hΓ₁ hsep hθ1 hθ_sub hμ hβ hl r
    (gradientOnVL hd hΩ p Γ₁) y_d hlam.le hρ hα_pos hα_top (fun n ↦ (hopt n).1)
    (fun n g ↦ (hopt n).2 g)
  refine ⟨?_, fun g_uniq u_uniq huniq ↦ unique_full_tendsto_of_subseq fun ns hns ↦ ?_⟩
  · obtain ⟨φ, g_inf, u_inf, hφ, huK, hsol, hg_opt, hg_str, hu_str⟩ := hasym.1 id tendsto_id
    exact ⟨φ, g_inf, u_inf, hφ, huK, ⟨hsol, hg_opt⟩, hg_str, hu_str, hasym.2 g_inf hg_opt⟩
  · obtain ⟨ms, g_s, u_s, -, -, hsol_s, hg_opt_s, hg_s, hu_s⟩ := hasym.1 ns hns
    obtain ⟨rfl, rfl⟩ := huniq g_s u_s ⟨hsol_s, hg_opt_s⟩; exact ⟨ms, hg_s, hu_s⟩

end GradientTrackingMain
end GradientTrackingProblems
end OptimalControlProblems

/-! ### 3. Planar Unit-Disk Separated-Arcs Joint Non-Vacuity Verification -/

section PlanarUnitDiskVerification

local instance instFactOneLeOfRealThreeSep : Fact (1 ≤ ENNReal.ofReal 3) :=
  fact_one_le_ofReal (by norm_num)
local instance instFactOneLeOfRealConjThreeSep :
    Fact (1 ≤ ENNReal.ofReal (Real.conjExponent 3)) :=
  fact_one_le_ofReal (Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 3)).symm.lt.le
local instance instFactOneLeOfRealFiveHalfSep : Fact (1 ≤ ENNReal.ofReal (5 / 2 : ℝ)) :=
  fact_one_le_ofReal (by norm_num)

/-- Separated Dirichlet arc `Γ₁ = {x ∈ ∂B(0, 1) | x 0 ≤ -1 / 2}` on `unitBall2D`. -/
def sepArcΓ₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) | x 0 ≤ -1 / 2}

/-- Separated Neumann arc `Γ₂ = {x ∈ ∂B(0, 1) | -1 / 2 < x 0 ∧ x 0 < 1 / 2}` on `unitBall2D`. -/
def sepArcΓ₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) | -1 / 2 < x 0 ∧ x 0 < 1 / 2}

/-- Separated Robin / inhomogeneous-Dirichlet arc `Γ₃ = {x ∈ ∂B(0, 1) | 1 / 2 ≤ x 0}`. -/
def sepArcΓ₃ : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) | 1 / 2 ≤ x 0}

private lemma sepArc_pos_of_open {Γ U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hsub : frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∩ U ⊆ Γ) (a b : ℝ)
    (hnorm : a ^ 2 + b ^ 2 = 1) (haU : WithLp.toLp 2 ![a, b] ∈ U) :
    0 < euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) Γ := by
  have hfr : WithLp.toLp 2 ![a, b] ∈ frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [unitBall2D_coe, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
      mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simpa [Real.norm_eq_abs] using hnorm
  exact (euclideanSurfaceMeasure_inter_pos_of_isOpen (by decide : 0 < 2)
    isBoundedLipschitzDomain_unitBall2D hU ⟨_, hfr, haU⟩).trans_le (measure_mono hsub)

/-- `sepArcΓ₁` has strictly positive 1D surface measure on `∂B(0, 1)`. -/
theorem euclideanSurfaceMeasure_sepArcΓ₁_pos :
    0 < euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) sepArcΓ₁ :=
  sepArc_pos_of_open (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)
    (fun _ hx ↦ ⟨hx.1, hx.2.le⟩) (-1) 0 (by norm_num) (by simp; norm_num)

/-- `sepArcΓ₂` has strictly positive 1D surface measure on `∂B(0, 1)`. -/
theorem euclideanSurfaceMeasure_sepArcΓ₂_pos :
    0 < euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) sepArcΓ₂ :=
  sepArc_pos_of_open ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)) (fun _ hx ↦ hx) 0 1 (by norm_num)
    (by simp; norm_num)

/-- `sepArcΓ₃` has strictly positive 1D surface measure on `∂B(0, 1)`. -/
theorem euclideanSurfaceMeasure_sepArcΓ₃_pos :
    0 < euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) sepArcΓ₃ :=
  sepArc_pos_of_open (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
    (fun _ hx ↦ ⟨hx.1, hx.2.le⟩) 1 0 (by norm_num) (by simp; norm_num)

/-- `(sepArcΓ₁, sepArcΓ₂, sepArcΓ₃)` is a valid `IsMixedBoundaryPartition` of `unitBall2D`. -/
theorem isMixedBoundaryPartition_sepArcs_unitBall2D : IsMixedBoundaryPartition (unitBall2D : Set
    (EuclideanSpace ℝ (Fin 2))) sepArcΓ₁ sepArcΓ₂ sepArcΓ₃ := by
  rw [isMixedBoundaryPartition_iff]
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  refine ⟨fun _ h ↦ h.1, fun _ h ↦ h.1, fun _ h ↦ h.1,
    isClosed_frontier.measurableSet.inter (isClosed_le hc0 continuous_const).measurableSet,
    isClosed_frontier.measurableSet.inter ((isOpen_lt continuous_const hc0).measurableSet.inter
      (isOpen_lt hc0 continuous_const).measurableSet),
    isClosed_frontier.measurableSet.inter (isClosed_le continuous_const hc0).measurableSet,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.2.1,
    Set.disjoint_left.mpr fun _ h1 h3 ↦ by linarith [h1.2, h3.2],
    Set.disjoint_left.mpr fun _ h2 h3 ↦ not_lt_of_ge h3.2 h2.2.2,
    Set.ext fun x ↦ ⟨by rintro ((h | h) | h) <;> exact h.1, fun hx ↦ by
      rcases le_or_gt (x 0) (-1 / 2) with hx1 | hx1
      · exact Or.inl (Or.inl ⟨hx, hx1⟩)
      · rcases lt_or_ge (x 0) (1 / 2) with hx2 | hx2
        · exact Or.inl (Or.inr ⟨hx, hx1, hx2⟩)
        · exact Or.inr ⟨hx, hx2⟩⟩, euclideanSurfaceMeasure_sepArcΓ₁_pos⟩

/-- The closures of `sepArcΓ₁` and `sepArcΓ₃` are disjoint on `∂B(0, 1)`. -/
theorem disjoint_closure_sepArcΓ₁_sepArcΓ₃ : Disjoint (closure sepArcΓ₁) (closure sepArcΓ₃) := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have h1 : sepArcΓ₁ = frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∩
      {x | x 0 ≤ -1 / 2} := rfl
  have h3 : sepArcΓ₃ = frontier (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) ∩
      {x | 1 / 2 ≤ x 0} := rfl
  rw [h1, h3, (isClosed_frontier.inter (isClosed_le hc0 continuous_const)).closure_eq,
    (isClosed_frontier.inter (isClosed_le continuous_const hc0)).closure_eq]
  exact Set.disjoint_left.mpr fun _ hx1 hx3 ↦ by
    have ha : _ ≤ (-1 / 2 : ℝ) := hx1.2; have hb : (1 / 2 : ℝ) ≤ _ := hx3.2; linarith

private lemma lp_const_ne_zero {μ : Measure (EuclideanSpace ℝ (Fin 2))} (hμ : 0 < μ Set.univ)
    {c : ℝ} (hc : c ≠ 0) {r : ℝ} {f : Lp ℝ (ENNReal.ofReal r) μ}
    (hfae : (f : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] fun _ ↦ c) : f ≠ 0 := fun h0 ↦ by
  have : NeZero μ := ⟨fun h ↦ hμ.ne' (by simp [h])⟩
  exact hc (hfae.symm.trans (by
    filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal r) μ] with y hy
    rw [h0, hy, Pi.zero_apply])).exists.choose_spec

/-- Joint model verification and non-vacuity on `unitBall2D` (`N = 2`, `p = 3`, `q = 2`,
`θ = 5 / 2`, `μ_param = 1`, `β = 1`, `b = 1`, `λ_reg = 1`, `ρ_reg = 1`) with separated arcs
`sepArcΓ₁, sepArcΓ₂, sepArcΓ₃`, nonzero data `g₀ = -1`, `r₀ = 1` satisfying `H(0)`, power-law
Robin kernel `powerRobinKernel (fun _ ↦ 1) 1 3`, nonzero weak solution `u_∞` of Problem 1,
strongly convergent Problem 2 penalty approximations `u_n → u_∞` (`α_n = n + 1`), and optimal
control-state pairs for Problems 9 and 10. -/
theorem exists_unitBall2D_joint_model_verification :
    let hd2 : 0 < 2 := by decide
    let hΩ := isBoundedLipschitzDomain_unitBall2D
    let hconn := isConnected_unitBall2D.isPreconnected
    let hp3 : (1 : ℝ) < 3 := by norm_num
    let hq2 : (1 : ℝ) < 2 := by norm_num
    let hqp : (2 : ℝ) ≤ 3 := by norm_num
    let hθ1 : (1 : ℝ) < 5 / 2 := by norm_num
    let hθ_sub : ENNReal.ofReal (5 / 2 : ℝ) < sobolevCriticalExp 2 3 := by
      rw [sobolevCriticalExp_of_ge (by norm_num : (2 : ℝ) ≤ 3)]; exact ENNReal.ofReal_lt_top
    let l : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := powerRobinKernel (fun _ ↦ 1) 1 3
    IsMixedBoundaryPartition (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) sepArcΓ₁ sepArcΓ₂
        sepArcΓ₃ ∧ Disjoint (closure sepArcΓ₁) (closure sepArcΓ₃) ∧
      0 < euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) sepArcΓ₁ ∧
      0 < euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) sepArcΓ₂ ∧
      0 < euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) sepArcΓ₃ ∧
      IsRobinBoundaryKernel ((euclideanSurfaceMeasure (unitBall2D : Set
        (EuclideanSpace ℝ (Fin 2)))).restrict sepArcΓ₃) 3 1 l ∧
      ∃ (g₀ : LpVol 2 unitBall2D (Real.conjExponent 3))
        (r₀ : LpSurf 2 unitBall2D sepArcΓ₂ (Real.conjExponent 3)) (z₀ : LpVol 2 unitBall2D 3)
        (u_inf : mixedSpaceV hd2 hΩ 3 sepArcΓ₁) (u_seq : ℕ → mixedSpaceV hd2 hΩ 3 sepArcΓ₁),
        ∃ hl : IsRobinBoundaryKernel ((euclideanSurfaceMeasure (unitBall2D : Set
            (EuclideanSpace ℝ (Fin 2)))).restrict sepArcΓ₃) 3 1 l, g₀ ≠ 0 ∧ r₀ ≠ 0 ∧
          IsComparisonSignCondition (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) sepArcΓ₂ g₀ r₀ 1 ∧
          u_inf ≠ 0 ∧ IsWeakSolutionProblem1 hd2 hΩ sepArcΓ₁ sepArcΓ₂ sepArcΓ₃ 3 2 1 1 (5 / 2) 1 g₀
            r₀ (u_inf : W1p volume unitBall2D (ENNReal.ofReal 3)) ∧
          (∀ n : ℕ, IsWeakSolutionProblem2 hd2 hΩ sepArcΓ₁ sepArcΓ₂ sepArcΓ₃ 3 2 1 1 (5 / 2)
            ((n : ℝ) + 1) l g₀ r₀ (u_seq n : W1p volume unitBall2D (ENNReal.ofReal 3))) ∧
          Tendsto u_seq atTop (𝓝 u_inf) ∧
          (∃ g_star u_star, u_star ∈ dirichletSetK hd2 hΩ 3 sepArcΓ₁ sepArcΓ₃ 1 ∧
            IsOptimalPairProblem3 hd2 hΩ hconn hp3 hq2 hqp euclideanSurfaceMeasure_sepArcΓ₁_pos
              disjoint_closure_sepArcΓ₁_sepArcΓ₃ hθ1 hθ_sub zero_le_one zero_le_one 1 r₀ 1 1 z₀
              g_star u_star) ∧
          ∃ g_1 u_1, IsOptimalPairProblem4 hd2 hΩ hconn hp3 hq2 hqp
            euclideanSurfaceMeasure_sepArcΓ₁_pos hθ1 hθ_sub zero_le_one zero_le_one zero_le_one hl
            r₀ 1 1 z₀ g_1 u_1 := by
  intro hd2 hΩ hconn hp3 hq2 hqp hθ1 hθ_sub l
  have := isFiniteMeasure_volumeRestrict hΩ; have := isFiniteMeasure_surfaceRestrict hΩ sepArcΓ₂
  have := isFiniteMeasure_surfaceRestrict hΩ sepArcΓ₃
  let σ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    euclideanSurfaceMeasure (unitBall2D : Set (EuclideanSpace ℝ (Fin 2)))
  let g₀ : LpVol 2 unitBall2D (Real.conjExponent 3) := (memLp_const (-1 : ℝ)).toLp (fun _ ↦ -1)
  let r₀ : LpSurf 2 unitBall2D sepArcΓ₂ (Real.conjExponent 3) :=
    (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let z₀ : LpVol 2 unitBall2D 3 := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hl := isRobinBoundaryKernel_powerRobinKernel hp3 (ν := σ.restrict sepArcΓ₃)
    (memLp_const (1 : ℝ)) (Eventually.of_forall fun _ ↦ one_pos) 1
  have hg₀_ae := (memLp_const (-1 : ℝ)).coeFn_toLp (μ := volume.restrict (unitBall2D : Set
    (EuclideanSpace ℝ (Fin 2)))) (p := ENNReal.ofReal (Real.conjExponent 3))
  have hr₀_ae := (memLp_const (1 : ℝ)).coeFn_toLp (μ := σ.restrict sepArcΓ₂)
    (p := ENNReal.ofReal (Real.conjExponent 3))
  have hg₀_ne := lp_const_ne_zero
    (by rw [Measure.restrict_apply_univ, unitBall2D_coe]; exact measure_ball_pos volume 0 one_pos)
    (by norm_num) hg₀_ae
  have hr₀_ne := lp_const_ne_zero
    (by rw [Measure.restrict_apply_univ]; exact euclideanSurfaceMeasure_sepArcΓ₂_pos)
    one_ne_zero hr₀_ae
  have hH0 : IsComparisonSignCondition (unitBall2D : Set (EuclideanSpace ℝ (Fin 2))) sepArcΓ₂
      g₀ r₀ 1 := isComparisonSignCondition_iff.mpr ⟨hg₀_ae.mono fun _ hx ↦ by rw [hx]; norm_num,
    hr₀_ae.mono fun _ hx ↦ by rw [hx]; norm_num, one_pos⟩
  let u_inf := stateProblem1 hd2 hΩ hconn hp3 hq2 hqp euclideanSurfaceMeasure_sepArcΓ₁_pos
    disjoint_closure_sepArcΓ₁_sepArcΓ₃ hθ1 hθ_sub zero_le_one zero_le_one 1 r₀ g₀
  let u_seq : ℕ → mixedSpaceV hd2 hΩ 3 sepArcΓ₁ := fun n ↦ stateProblem2 hd2 hΩ hconn hp3 hq2 hqp
    euclideanSurfaceMeasure_sepArcΓ₁_pos hθ1 hθ_sub zero_le_one zero_le_one
    (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) hl r₀ g₀
  have hu_inf_sol := isWeakSolutionProblem1_stateProblem1 hd2 hΩ hconn hp3 hq2 hqp
    euclideanSurfaceMeasure_sepArcΓ₁_pos disjoint_closure_sepArcΓ₁_sepArcΓ₃ hθ1 hθ_sub zero_le_one
    zero_le_one 1 r₀ g₀
  have hu_inf_ne : u_inf ≠ 0 := fun h0 ↦ lp_const_ne_zero (by
    rw [Measure.restrict_apply_univ]; exact euclideanSurfaceMeasure_sepArcΓ₃_pos) one_ne_zero
    (f := MeasureTheory.partialBoundaryTraceLp hd2 hΩ ENNReal.ofReal_ne_top sepArcΓ₃
      (u_inf : W1p volume unitBall2D (ENNReal.ofReal 3))) (isWeakSolutionProblem1_iff.mp
      hu_inf_sol).2.1 (by rw [h0, Submodule.coe_zero, map_zero])
  have hu_seq_sol (n : ℕ) := isWeakSolutionProblem2_stateProblem2 hd2 hΩ hconn hp3 hq2 hqp
    euclideanSurfaceMeasure_sepArcΓ₁_pos hθ1 hθ_sub zero_le_one zero_le_one
    (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) hl r₀ g₀
  have hconv := tendsto_weakSolutionProblem2_atTop (b := 1) hd2 hΩ hconn hp3 hq2 hqp sepArcΓ₁
    sepArcΓ₂ sepArcΓ₃ euclideanSurfaceMeasure_sepArcΓ₁_pos hθ1 hθ_sub zero_le_one zero_le_one hl
    g₀ r₀ hu_inf_sol (fun _ ↦ by positivity) (Filter.tendsto_atTop_add_const_right _ 1
    tendsto_natCast_atTop_atTop) hu_seq_sol
  have hopt := theorem11_optimal_control_existence hd2 hΩ hconn hp3 hq2 hqp
    euclideanSurfaceMeasure_sepArcΓ₁_pos disjoint_closure_sepArcΓ₁_sepArcΓ₃ hθ1 hθ_sub
    zero_le_one zero_le_one hl r₀ one_pos one_pos z₀
  exact ⟨isMixedBoundaryPartition_sepArcs_unitBall2D, disjoint_closure_sepArcΓ₁_sepArcΓ₃,
    euclideanSurfaceMeasure_sepArcΓ₁_pos, euclideanSurfaceMeasure_sepArcΓ₂_pos,
    euclideanSurfaceMeasure_sepArcΓ₃_pos, hl, g₀, r₀, z₀, u_inf, u_seq, hl, hg₀_ne, hr₀_ne, hH0,
    hu_inf_ne, hu_inf_sol, hu_seq_sol, hconv, hopt.1, hopt.2 1 one_pos⟩

end PlanarUnitDiskVerification
end Papers.arxiv_2309_08458
end
