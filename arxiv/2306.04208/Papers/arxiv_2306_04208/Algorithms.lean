module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman alternating structure-adapted proximal gradient descent algorithm for
   nonconvex and nonsmooth problems", arXiv:2306.04208 (v1), https://arxiv.org/abs/2306.04208.
   Original paper copyright (c) 2023 Chenzheng Guo, Jing Zhao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04208.Traces

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Subproblem Well-Posedness, Reductions, FISTA Extrapolation, and BB Backtracking

This module formalizes Section 3.1 of Chenzheng Guo and Jing Zhao (`arXiv:2306.04208v1`):
subproblem global minimizer attainment, constructive trajectory existence for Algorithms 1–2,
Remark 3.1 reductions to `(3.0)`, `aASAP`, and `ASAP`,
Remark 3.2 monotonicity, dynamic FISTA weights, and Barzilai–Borwein backtracking (Remarks 3.4–3.5).

## Main declarations

- Subproblems & trajectories: `exists_isMinOn_scaledXSubproblemObj`,
  `exists_isMinOn_xSubproblemObj`, `exists_isMinOn_scaledYSubproblemObj`,
  `exists_isMinOn_ySubproblemObj`, `exists_tiBASAPTrace`, `exists_adaptiveTiBASAPTrace`.
- Reductions & monotonicity: `IsEuclideanTiASAPTrace`, `IsAASAPTrace`, `IsASAPTrace`,
  `isTiBASAPTrace_euclidean_iff`, `isEuclideanTiASAPTrace_zero_beta_iff`,
  `isEuclideanTiASAPTrace_zero_iff_isASAPTrace`,
  `IsTiBASAPTrace.antitone_objectiveL_of_isBregmanSplitting`.
- FISTA & BB backtracking: `fistaT`, `fistaPrevT`, `fistaExtrap`, `strictMono_fistaT`,
  `tendsto_fistaExtrap_add_self`, `bbStepsize`, `backtracking_x_sufficient_decrease`,
  `exists_backtracking_power_x`, `backtracking_y_sufficient_decrease`,
  `exists_backtracking_power_y`.

## Source correspondence

- `ABPLM.tex`: eqs. `(1.5)` (`\label{ASAP}`, lines 108–115),
  `(1.8)` (`\label{aASAP}`, lines 143–152), Algorithm 1 (`\label{alg1}`, lines 384–417),
  Remarks 3.1–3.2 (`\label{(3.0)}`, lines 451–476), FISTA (`\label{fista}`, lines 480–488),
  Algorithm 2 (`\label{alg2}`, lines 490–531), BB backtracking (`\label{(3.12)}`, lines 573–606).

## Formalization notes

In Eq. (3.12) (line 601), `f(\hat{y}_k)` is written where `f : ℝⁿ → ℝ` and `\hat{y}_k ∈ ℝᵐ`;
evaluating `f` at `\hat{x}_k ∈ ℝⁿ` gives the sharp decrease bound in
`backtracking_x_sufficient_decrease` and `exists_backtracking_power_x` (see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2306_04208

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

/-! ### Subproblem Well-Posedness and Constructive Trajectory Existence -/

section SubproblemsAndExistence

private lemma exists_isMinOn_blockProxObj {d : ℕ} {R : EuclideanSpace ℝ (Fin d) → EReal}
    {h ϕ : EuclideanSpace ℝ (Fin d) → ℝ} {Lh θ t B₀ : ℝ} {wHat : EuclideanSpace ℝ (Fin d)}
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R) (hdom : R wHat ≠ ⊤)
    (hB₀ : ∀ w, (B₀ : EReal) ≤ (h w : EReal) + R w) (hh_diff : Differentiable ℝ h)
    (hh_lip : ∀ w₁ w₂, ‖gradient h w₁ - gradient h w₂‖ ≤ Lh * ‖w₁ - w₂‖) (hLh : 0 ≤ Lh)
    (hϕ_diff : Differentiable ℝ ϕ) (hϕ_sc : StrongConvexOn Set.univ θ ϕ) (hθ : 0 < θ)
    (ht : Lh < t * θ) :
    ∃ wNext : EuclideanSpace ℝ (Fin d),
      IsMinOn (fun w ↦ R w + ((⟪gradient h wHat, w⟫_ℝ + t * bregmanDivergence ϕ w wHat : ℝ) :
        EReal)) Set.univ wNext ∧ R wNext ≠ ⊤ := by
  let Φ : EuclideanSpace ℝ (Fin d) → EReal :=
    fun w ↦ R w + ((⟪gradient h wHat, w⟫_ℝ + t * bregmanDivergence ϕ w wHat : ℝ) : EReal)
  have hbreg_cont : Continuous (fun w ↦ bregmanDivergence ϕ w wHat) := by
    rw [funext fun w ↦ bregmanDivergence_def ϕ w wHat]
    exact (hϕ_diff.continuous.sub continuous_const).sub
      ((fderiv ℝ ϕ wHat).continuous.comp (continuous_id.sub continuous_const))
  have hlsc : LowerSemicontinuous Φ :=
    hR_lsc.add' (continuous_coe_real_ereal.comp (((innerSL ℝ (gradient h wHat)).continuous).add
      (continuous_const.mul hbreg_cont))).lowerSemicontinuous
      fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have ht_pos : 0 < t := pos_of_mul_pos_left (hLh.trans_lt ht) hθ.le
  let μ : ℝ := (t * θ - Lh) / 2
  have hμ : 0 < μ := by dsimp only [μ]; linarith
  let C₀ : ℝ := B₀ - h wHat + ⟪gradient h wHat, wHat⟫_ℝ
  have hlow : ∀ w, ((C₀ + μ * ‖w - wHat‖ ^ 2 : ℝ) : EReal) ≤ Φ w := fun w ↦ by
    dsimp only [Φ]
    cases hRw : R w with
    | bot => exact absurd hRw (hR_bot w)
    | top => rw [EReal.top_add_coe]; exact le_top
    | coe r =>
      have hB := hB₀ w; rw [hRw, ← EReal.coe_add, EReal.coe_le_coe_iff] at hB
      have hdesc := descent_lemma hh_diff hh_lip w wHat
      rw [inner_sub_left, real_inner_comm (gradient h wHat) w,
        real_inner_comm (gradient h wHat) wHat] at hdesc
      have hbreg := mul_le_mul_of_nonneg_left (bregmanDivergence_ge_half_theta_norm_sq hϕ_sc
        (Set.mem_univ w) (Set.mem_univ wHat) (hϕ_diff wHat)) ht_pos.le
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]; dsimp only [C₀, μ]; nlinarith
  have hcoer : VariationalAnalysis.IsCoercive Φ := by
    rw [VariationalAnalysis.isCoercive_iff_forall_exists]; intro M
    refine ⟨‖wHat‖ + max ((M - C₀) / μ) 1, fun w hw ↦ ?_⟩
    have hnorm_add : ‖w‖ ≤ ‖w - wHat‖ + ‖wHat‖ := by
      simpa [sub_add_cancel] using norm_add_le (w - wHat) wHat
    have hK_le : max ((M - C₀) / μ) 1 ≤ ‖w - wHat‖ := by linarith
    have hone_le : 1 ≤ ‖w - wHat‖ := (le_max_right _ _).trans hK_le
    have hdiv_le : (M - C₀) / μ ≤ ‖w - wHat‖ := (le_max_left _ _).trans hK_le
    have h1 := mul_le_mul_of_nonneg_left
      (hdiv_le.trans (by nlinarith : ‖w - wHat‖ ≤ ‖w - wHat‖ ^ 2)) hμ.le
    rw [mul_div_cancel₀ _ hμ.ne'] at h1
    exact (EReal.coe_le_coe_iff.2 (by linarith)).trans (hlow w)
  have hbot : Φ wHat ≠ ⊥ := by
    dsimp only [Φ]; rw [← EReal.coe_toReal hdom (hR_bot wHat), ← EReal.coe_add]
    exact EReal.coe_ne_bot _
  have htop : Φ wHat ≠ ⊤ := EReal.add_ne_top hdom (EReal.coe_ne_top _)
  let M₀ : ℝ := (Φ wHat).toReal
  let S : Set (EuclideanSpace ℝ (Fin d)) := {w | Φ w ≤ (M₀ : EReal)}
  have hwHat_mem : wHat ∈ S := by change Φ wHat ≤ (M₀ : EReal); rw [EReal.coe_toReal htop hbot]
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded
    ((lowerSemicontinuous_iff_isClosed_preimage.1 hlsc) (M₀ : EReal))
    (isBounded_sublevel_of_isCoercive hcoer M₀)
  obtain ⟨wNext, hwNext_S, hmin_S⟩ :=
    (hlsc.lowerSemicontinuousOn S).exists_isMinOn ⟨wHat, hwHat_mem⟩ hS_comp
  have hne_top : Φ wNext ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M₀) hwNext_S
  refine ⟨wNext, fun w _ ↦ ?_, fun hRtop ↦ hne_top ?_⟩
  · by_cases hw : w ∈ S
    · exact hmin_S hw
    · have hgt : (M₀ : EReal) < Φ w := not_le.1 hw
      exact hwNext_S.trans hgt.le
  · dsimp only [Φ]; rw [hRtop, EReal.top_add_coe]

private lemma slice_ereal_le {R : EReal} {a b B : ℝ} (hne : R ≠ ⊥)
    (hB : (B : EReal) ≤ (a : EReal) + R + (b : EReal)) :
    ((B - b : ℝ) : EReal) ≤ (a : EReal) + R ∧ ((B - a : ℝ) : EReal) ≤ (b : EReal) + R := by
  cases R with
  | bot => exact absurd rfl hne
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hB
    exact ⟨by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith,
      by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith⟩

variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
  {g : EuclideanSpace ℝ (Fin m) → ℝ}
  {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
  {Lf Lg θ₁ θ₂ η₁ η₂ α₀ β₀ αMax βMax t : ℝ} {α β : ℕ → ℝ}
  {x₀ xHat xNext : EuclideanSpace ℝ (Fin n)} {y₀ yHat : EuclideanSpace ℝ (Fin m)}

/-- Global minimizer existence for the scaled `x`-subproblem (`Lf < t * θ₁`). -/
theorem exists_isMinOn_scaledXSubproblemObj
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (ht : Lf < t * θ₁)
    (hdom : jointPair xHat yHat ∈ effDom Q) :
    ∃ u : EuclideanSpace ℝ (Fin n),
      IsMinOn (scaledXSubproblemObj f Q ϕ₁ t xHat yHat) Set.univ u ∧
        jointPair u yHat ∈ effDom Q := by
  obtain ⟨hQ_bot, _⟩ := isProper_iff_nonempty_effDom.1 hA1.proper_Q
  obtain ⟨B, hB⟩ := hA1.exists_lower_bound
  have hB₀ : ∀ x, ((B - g yHat : ℝ) : EReal) ≤ (f x : EReal) + Q (jointPair x yHat) := fun x ↦
    (slice_ereal_le (hQ_bot _) (by simpa only [objectiveL_jointPair] using hB (jointPair x yHat))).1
  rw [funext fun x ↦ scaledXSubproblemObj_def f Q ϕ₁ t xHat yHat x]
  simpa only [mem_effDom_iff] using exists_isMinOn_blockProxObj (fun x ↦ hQ_bot (jointPair x yHat))
    (hA1.lsc_Q.comp (continuous_jointPair_uncurry.comp (continuous_id.prodMk continuous_const)))
    (mem_effDom_iff.1 hdom) hB₀ (hA1.contDiff_f.differentiable one_ne_zero) hA1.lip_grad_f
    hA1.nonneg_Lf hA1.diff_ϕ₁ hA1.strongConvex_ϕ₁ hA1.θ₁_pos ht

/-- Global minimizer existence for the unscaled `x`-subproblem (eqs. `(3.1)` and `(3.5)`). -/
theorem exists_isMinOn_xSubproblemObj (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (hdom : jointPair xHat yHat ∈ effDom Q) :
    ∃ u : EuclideanSpace ℝ (Fin n),
      IsMinOn (xSubproblemObj f Q ϕ₁ xHat yHat) Set.univ u ∧ jointPair u yHat ∈ effDom Q := by
  have h1 : Lf < (1 : ℝ) * θ₁ := by simpa only [one_mul] using hA1.lt_θ₁
  simpa only [scaledXSubproblemObj_one] using exists_isMinOn_scaledXSubproblemObj hA1 h1 hdom

/-- Global minimizer existence for the scaled `y`-subproblem (`Lg < t * θ₂`, Remark 3.5). -/
theorem exists_isMinOn_scaledYSubproblemObj
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (ht : Lg < t * θ₂)
    (hdom : jointPair xNext yHat ∈ effDom Q) :
    ∃ v : EuclideanSpace ℝ (Fin m),
      IsMinOn (scaledYSubproblemObj Q g ϕ₂ t xNext yHat) Set.univ v ∧
        jointPair xNext v ∈ effDom Q := by
  obtain ⟨hQ_bot, _⟩ := isProper_iff_nonempty_effDom.1 hA1.proper_Q
  obtain ⟨B, hB⟩ := hA1.exists_lower_bound
  have hB₀ : ∀ y, ((B - f xNext : ℝ) : EReal) ≤ (g y : EReal) + Q (jointPair xNext y) := fun y ↦
    (slice_ereal_le (hQ_bot _)
      (by simpa only [objectiveL_jointPair] using hB (jointPair xNext y))).2
  rw [funext fun y ↦ scaledYSubproblemObj_def Q g ϕ₂ t xNext yHat y]
  simpa only [mem_effDom_iff] using exists_isMinOn_blockProxObj (fun y ↦ hQ_bot (jointPair xNext y))
    (hA1.lsc_Q.comp (continuous_jointPair_uncurry.comp (continuous_const.prodMk continuous_id)))
    (mem_effDom_iff.1 hdom) hB₀ (hA1.contDiff_g.differentiable one_ne_zero) hA1.lip_grad_g
    hA1.nonneg_Lg hA1.diff_ϕ₂ hA1.strongConvex_ϕ₂ hA1.θ₂_pos ht

/-- Global minimizer existence for the unscaled `y`-subproblem (eqs. `(3.1)` and `(3.5)`). -/
theorem exists_isMinOn_ySubproblemObj (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (hdom : jointPair xNext yHat ∈ effDom Q) :
    ∃ v : EuclideanSpace ℝ (Fin m),
      IsMinOn (ySubproblemObj Q g ϕ₂ xNext yHat) Set.univ v ∧ jointPair xNext v ∈ effDom Q := by
  have h1 : Lg < (1 : ℝ) * θ₂ := by simpa only [one_mul] using hA1.lt_θ₂
  simpa only [scaledYSubproblemObj_one] using exists_isMinOn_scaledYSubproblemObj hA1 h1 hdom

private structure TiState
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal) where
  (α β : ℝ)
  (x xHat xPrev : EuclideanSpace ℝ (Fin n))
  (y yHat yPrev : EuclideanSpace ℝ (Fin m))
  dom : jointPair xHat yHat ∈ effDom Q

private noncomputable def tiBuildSeq (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (init : TiState Q) (upd : ℕ → ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ)) : ℕ → TiState Q
  | 0 => init
  | k + 1 =>
    let st := tiBuildSeq hA1 init upd k
    let hx := exists_isMinOn_xSubproblemObj hA1 st.dom
    let hy := exists_isMinOn_ySubproblemObj hA1 hx.choose_spec.2
    let u := twoStepExtrapolate st.α st.β hx.choose st.x st.xPrev
    let v := twoStepExtrapolate st.α st.β hy.choose st.y st.yPrev
    let ok := objectiveL f Q g (jointPair u v) ≤ objectiveL f Q g (jointPair hx.choose hy.choose)
    let p := upd k st.α st.β
    { α := @ite _ ok (Classical.propDecidable _) p.1.1 p.2.1
      β := @ite _ ok (Classical.propDecidable _) p.1.2 p.2.2
      x := hx.choose, xHat := @ite _ ok (Classical.propDecidable _) u hx.choose, xPrev := st.x
      y := hy.choose, yHat := @ite _ ok (Classical.propDecidable _) v hy.choose, yPrev := st.y
      dom := by
        classical
        obtain ⟨hQ_bot, _⟩ := isProper_iff_nonempty_effDom.1 hA1.proper_Q
        split_ifs with hle
        · have hLn : jointPair hx.choose hy.choose ∈ effDom (objectiveL f Q g) := by
            rw [effDom_objectiveL_eq (f := f) (g := g) hQ_bot]; exact hy.choose_spec.2
          have hLuv := mem_effDom_iff.2 (ne_top_of_le_ne_top (mem_effDom_iff.1 hLn) hle)
          rwa [effDom_objectiveL_eq (f := f) (g := g) hQ_bot] at hLuv
        · exact hy.choose_spec.2 }

private lemma tiBuildSeq_spec (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (init : TiState Q) (upd : ℕ → ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (k : ℕ) :
    let seq := tiBuildSeq hA1 init upd
    (seq k).xPrev = prevIterate init.xPrev (fun j ↦ (seq j).x) k ∧
    (seq k).yPrev = prevIterate init.yPrev (fun j ↦ (seq j).y) k ∧
    IsMinOn (xSubproblemObj f Q ϕ₁ (seq k).xHat (seq k).yHat) Set.univ (seq (k + 1)).x ∧
    IsMinOn (ySubproblemObj Q g ϕ₂ (seq (k + 1)).x (seq k).yHat) Set.univ (seq (k + 1)).y := by
  let hx := exists_isMinOn_xSubproblemObj hA1 (tiBuildSeq hA1 init upd k).dom
  refine ⟨?_, ?_, hx.choose_spec.1,
    (exists_isMinOn_ySubproblemObj hA1 hx.choose_spec.2).choose_spec.1⟩
  · cases k with | zero => rw [prevIterate_zero]; rfl | succ k => rw [prevIterate_succ]; rfl
  · cases k with | zero => rw [prevIterate_zero]; rfl | succ k => rw [prevIterate_succ]; rfl

/-- Global trajectory existence for **Algorithm 1 (TiBASAP)**. -/
theorem exists_tiBASAPTrace (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (hdom₀ : jointPair x₀ y₀ ∈ effDom Q) (xPrev : EuclideanSpace ℝ (Fin n))
    (yPrev : EuclideanSpace ℝ (Fin m)) (hα : ∀ k, α k ∈ Set.Icc 0 αMax)
    (hβ : ∀ k, β k ∈ Set.Icc 0 βMax) (hsum : αMax + βMax < 1) :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m))
      (xHat : ℕ → EuclideanSpace ℝ (Fin n)) (yHat : ℕ → EuclideanSpace ℝ (Fin m)),
      x 0 = x₀ ∧ y 0 = y₀ ∧
        IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat := by
  classical
  let init : TiState Q := ⟨α 0, β 0, x₀, x₀, xPrev, y₀, y₀, yPrev, hdom₀⟩
  let upd : ℕ → ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun k _ _ ↦ ((α (k + 1), β (k + 1)), (α (k + 1), β (k + 1)))
  let seq := tiBuildSeq hA1 init upd
  have hα_eq : ∀ k, (seq k).α = α k := fun k ↦ by cases k <;> simp [seq, tiBuildSeq, init, upd]
  have hβ_eq : ∀ k, (seq k).β = β k := fun k ↦ by cases k <;> simp [seq, tiBuildSeq, init, upd]
  refine ⟨fun k ↦ (seq k).x, fun k ↦ (seq k).y, fun k ↦ (seq k).xHat, fun k ↦ (seq k).yHat,
    rfl, rfl, IsTiBASAPTrace.mk hdom₀ rfl rfl hα hβ hsum
      (fun k ↦ (tiBuildSeq_spec hA1 init upd k).2.2.1)
      (fun k ↦ (tiBuildSeq_spec hA1 init upd k).2.2.2) fun k ↦ ?_⟩
  obtain ⟨hpx, hpy, _, _⟩ := tiBuildSeq_spec hA1 init upd k
  dsimp only; simp only [seq, tiBuildSeq, hα_eq k, hβ_eq k, hpx, hpy]
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- Global trajectory existence for **Algorithm 2 (Adaptive TiBASAP)**. -/
theorem exists_adaptiveTiBASAPTrace (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (hdom₀ : jointPair x₀ y₀ ∈ effDom Q) (xPrev : EuclideanSpace ℝ (Fin n))
    (yPrev : EuclideanSpace ℝ (Fin m)) (hα₀ : α₀ ∈ Set.Icc 0 αMax)
    (hβ₀ : β₀ ∈ Set.Icc 0 βMax) (hsum : αMax + βMax < 1) (ht : 1 < t) :
    ∃ (α β : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m))
      (xHat : ℕ → EuclideanSpace ℝ (Fin n)) (yHat : ℕ → EuclideanSpace ℝ (Fin m)),
      x 0 = x₀ ∧ y 0 = y₀ ∧ α 0 = α₀ ∧ β 0 = β₀ ∧
        IsAdaptiveTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev t αMax βMax α β x y xHat yHat := by
  classical
  let init : TiState Q := ⟨α₀, β₀, x₀, x₀, xPrev, y₀, y₀, yPrev, hdom₀⟩
  let upd : ℕ → ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun _ αk βk ↦ ((min (t * αk) αMax, min (t * βk) βMax), (αk / t, βk / t))
  let seq := tiBuildSeq hA1 init upd
  refine ⟨fun k ↦ (seq k).α, fun k ↦ (seq k).β, fun k ↦ (seq k).x, fun k ↦ (seq k).y,
    fun k ↦ (seq k).xHat, fun k ↦ (seq k).yHat, rfl, rfl, rfl, rfl,
    IsAdaptiveTiBASAPTrace.mk hdom₀ rfl rfl hα₀ hβ₀ hsum ht
      (fun k ↦ (tiBuildSeq_spec hA1 init upd k).2.2.1)
      (fun k ↦ (tiBuildSeq_spec hA1 init upd k).2.2.2) fun k ↦ ?_⟩
  obtain ⟨hpx, hpy, _, _⟩ := tiBuildSeq_spec hA1 init upd k
  dsimp only; simp only [seq, tiBuildSeq, upd, hpx, hpy]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

end SubproblemsAndExistence

/-! ### Remark 3.1 Reductions to Euclidean TiASAP, aASAP, and ASAP -/

section Remark31Reductions

/-- Bregman distance of `w ↦ (1 / (2 * σ)) * ‖w‖ ^ 2` (`σ > 0`, Remark 3.1(i)). -/
theorem bregmanDivergence_div_two_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {σ : ℝ} (hσ : 0 < σ) (u v : H) :
    bregmanDivergence (fun w : H ↦ (1 / (2 * σ)) * ‖w‖ ^ 2) u v =
      (1 / (2 * σ)) * ‖u - v‖ ^ 2 := by
  have heq : (fun w : H ↦ (1 / (2 * σ)) * ‖w‖ ^ 2) =
      fun w : H ↦ σ⁻¹ * ((1 / 2 : ℝ) * ‖w‖ ^ 2) := by ext w; field_simp [hσ.ne']
  rw [heq, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq]; field_simp [hσ.ne']

/-- Euclidean proximal `x`-subproblem objective (eqs. `(1.5)`, `(1.8)`, `(3.0)`). -/
noncomputable def euclideanXSubproblemObj {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal) (σ : ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  Q (jointPair x yHat) + ((⟪gradient f xHat, x⟫_ℝ + (1 / (2 * σ)) * ‖x - xHat‖ ^ 2 : ℝ) : EReal)

theorem euclideanXSubproblemObj_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal) (σ : ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanXSubproblemObj f Q σ xHat yHat x = Q (jointPair x yHat) +
      ((⟪gradient f xHat, x⟫_ℝ + (1 / (2 * σ)) * ‖x - xHat‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Euclidean proximal `y`-subproblem objective (eqs. `(1.5)`, `(1.8)`, `(3.0)`). -/
noncomputable def euclideanYSubproblemObj {n m : ℕ}
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (τ : ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) (yHat y : EuclideanSpace ℝ (Fin m)) : EReal :=
  Q (jointPair xNext y) + ((⟪gradient g yHat, y⟫_ℝ + (1 / (2 * τ)) * ‖y - yHat‖ ^ 2 : ℝ) : EReal)

theorem euclideanYSubproblemObj_def {n m : ℕ}
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (τ : ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) (yHat y : EuclideanSpace ℝ (Fin m)) :
    euclideanYSubproblemObj Q g τ xNext yHat y = Q (jointPair xNext y) +
      ((⟪gradient g yHat, y⟫_ℝ + (1 / (2 * τ)) * ‖y - yHat‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Iterative trajectory predicate for the Euclidean two-step inertial method `(3.0)`
(`\label{(3.0)}`, Remark 3.1(i)). -/
structure IsEuclideanTiASAPTrace {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (σ τ : ℝ) (xPrev : EuclideanSpace ℝ (Fin n))
    (yPrev : EuclideanSpace ℝ (Fin m)) (α β : ℕ → ℝ) (αMax βMax : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m))
    (xHat : ℕ → EuclideanSpace ℝ (Fin n)) (yHat : ℕ → EuclideanSpace ℝ (Fin m)) : Prop where
  sigma_pos : 0 < σ
  tau_pos : 0 < τ
  init_mem_effDom : jointPair (x 0) (y 0) ∈ effDom Q
  init_xHat : xHat 0 = x 0
  init_yHat : yHat 0 = y 0
  mem_Icc_α : ∀ k, α k ∈ Set.Icc 0 αMax
  mem_Icc_β : ∀ k, β k ∈ Set.Icc 0 βMax
  sum_max_lt_one : αMax + βMax < 1
  isMin_x : ∀ k, IsMinOn (euclideanXSubproblemObj f Q σ (xHat k) (yHat k)) Set.univ (x (k + 1))
  isMin_y : ∀ k, IsMinOn (euclideanYSubproblemObj Q g τ (x (k + 1)) (yHat k)) Set.univ (y (k + 1))
  step_hat : ∀ k,
    let u := twoStepExtrapolate (α k) (β k) (x (k + 1)) (x k) (prevIterate xPrev x k)
    let v := twoStepExtrapolate (α k) (β k) (y (k + 1)) (y k) (prevIterate yPrev y k)
    if objectiveL f Q g (jointPair u v) ≤ objectiveL f Q g (jointPair (x (k + 1)) (y (k + 1))) then
      xHat (k + 1) = u ∧ yHat (k + 1) = v
    else xHat (k + 1) = x (k + 1) ∧ yHat (k + 1) = y (k + 1)

/-- Iterative trajectory predicate for the one-step inertial **aASAP** algorithm (`\label{aASAP}`,
eq. `(1.8)`). -/
structure IsAASAPTrace {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (σ τ : ℝ) (α : ℕ → ℝ) (αMax : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m))
    (xHat : ℕ → EuclideanSpace ℝ (Fin n)) (yHat : ℕ → EuclideanSpace ℝ (Fin m)) : Prop where
  sigma_pos : 0 < σ
  tau_pos : 0 < τ
  init_mem_effDom : jointPair (x 0) (y 0) ∈ effDom Q
  init_xHat : xHat 0 = x 0
  init_yHat : yHat 0 = y 0
  mem_Icc_α : ∀ k, α k ∈ Set.Icc 0 αMax
  max_lt_one : αMax < 1
  isMin_x : ∀ k, IsMinOn (euclideanXSubproblemObj f Q σ (xHat k) (yHat k)) Set.univ (x (k + 1))
  isMin_y : ∀ k, IsMinOn (euclideanYSubproblemObj Q g τ (x (k + 1)) (yHat k)) Set.univ (y (k + 1))
  step_hat : ∀ k,
    let u := x (k + 1) + α k • (x (k + 1) - x k)
    let v := y (k + 1) + α k • (y (k + 1) - y k)
    if objectiveL f Q g (jointPair u v) ≤ objectiveL f Q g (jointPair (x (k + 1)) (y (k + 1))) then
      xHat (k + 1) = u ∧ yHat (k + 1) = v
    else xHat (k + 1) = x (k + 1) ∧ yHat (k + 1) = y (k + 1)

/-- Iterative trajectory predicate for the non-inertial **ASAP** algorithm (`\label{ASAP}`,
eq. `(1.5)`). -/
structure IsASAPTrace {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (σ τ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m)) : Prop where
  sigma_pos : 0 < σ
  tau_pos : 0 < τ
  init_mem_effDom : jointPair (x 0) (y 0) ∈ effDom Q
  isMin_x : ∀ k, IsMinOn (euclideanXSubproblemObj f Q σ (x k) (y k)) Set.univ (x (k + 1))
  isMin_y : ∀ k, IsMinOn (euclideanYSubproblemObj Q g τ (x (k + 1)) (y k)) Set.univ (y (k + 1))

section ReductionTheorems

variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
  {g : EuclideanSpace ℝ (Fin m) → ℝ} {σ τ αMax βMax : ℝ}
  {xPrev : EuclideanSpace ℝ (Fin n)} {yPrev : EuclideanSpace ℝ (Fin m)} {α β : ℕ → ℝ}
  {x xHat : ℕ → EuclideanSpace ℝ (Fin n)} {y yHat : ℕ → EuclideanSpace ℝ (Fin m)}

/-- **Remark 3.1(i)**: for `ϕ₁(x) = (1 / (2 * σ)) * ‖x‖ ^ 2` and
`ϕ₂(y) = (1 / (2 * τ)) * ‖y‖ ^ 2` (`σ, τ > 0`), Algorithm 1 coincides with `(3.0)`. -/
theorem isTiBASAPTrace_euclidean_iff (hσ : 0 < σ) (hτ : 0 < τ) :
    IsTiBASAPTrace f Q g (fun u ↦ (1 / (2 * σ)) * ‖u‖ ^ 2)
        (fun v ↦ (1 / (2 * τ)) * ‖v‖ ^ 2) xPrev yPrev α β αMax βMax x y xHat yHat ↔
      IsEuclideanTiASAPTrace f Q g σ τ xPrev yPrev α β αMax βMax x y xHat yHat := by
  have hx_eq : ∀ xh yh, xSubproblemObj f Q (fun u ↦ (1 / (2 * σ)) * ‖u‖ ^ 2) xh yh =
      euclideanXSubproblemObj f Q σ xh yh := fun xh yh ↦ funext fun u ↦ by
    rw [xSubproblemObj_def, euclideanXSubproblemObj_def, bregmanDivergence_div_two_mul_norm_sq hσ]
  have hy_eq : ∀ xn yh, ySubproblemObj Q g (fun v ↦ (1 / (2 * τ)) * ‖v‖ ^ 2) xn yh =
      euclideanYSubproblemObj Q g τ xn yh := fun xn yh ↦ funext fun v ↦ by
    rw [ySubproblemObj_def, euclideanYSubproblemObj_def, bregmanDivergence_div_two_mul_norm_sq hτ]
  exact ⟨fun h ↦ IsEuclideanTiASAPTrace.mk hσ hτ h.init_mem_effDom h.init_xHat h.init_yHat
      h.mem_Icc_α h.mem_Icc_β h.sum_max_lt_one (fun k ↦ by simpa only [← hx_eq] using h.isMin_x k)
      (fun k ↦ by simpa only [← hy_eq] using h.isMin_y k) h.step_hat,
    fun h ↦ IsTiBASAPTrace.mk h.init_mem_effDom h.init_xHat h.init_yHat h.mem_Icc_α h.mem_Icc_β
      h.sum_max_lt_one (fun k ↦ by simpa only [hx_eq] using h.isMin_x k)
      (fun k ↦ by simpa only [hy_eq] using h.isMin_y k) h.step_hat⟩

/-- **Remark 3.1(ii)**: when `β_k = 0` (`βMax = 0`), `(3.0)` reduces to
**aASAP** `(1.8)`. -/
theorem isEuclideanTiASAPTrace_zero_beta_iff (hβ : ∀ k, β k = 0) :
    IsEuclideanTiASAPTrace f Q g σ τ xPrev yPrev α β αMax 0 x y xHat yHat ↔
      IsAASAPTrace f Q g σ τ α αMax x y xHat yHat :=
  ⟨fun h ↦ IsAASAPTrace.mk h.sigma_pos h.tau_pos h.init_mem_effDom h.init_xHat h.init_yHat
      h.mem_Icc_α (by simpa only [add_zero] using h.sum_max_lt_one) h.isMin_x h.isMin_y fun k ↦ by
        simpa only [twoStepExtrapolate_def, hβ k, zero_smul, add_zero] using h.step_hat k,
    fun h ↦ IsEuclideanTiASAPTrace.mk h.sigma_pos h.tau_pos h.init_mem_effDom h.init_xHat
      h.init_yHat h.mem_Icc_α (fun k ↦ by rw [hβ k]; exact ⟨le_rfl, le_rfl⟩)
      (by simpa only [add_zero] using h.max_lt_one) h.isMin_x h.isMin_y fun k ↦ by
        simpa only [twoStepExtrapolate_def, hβ k, zero_smul, add_zero] using h.step_hat k⟩

/-- **Remark 3.1(iii)**: when `α_k = 0` and `β_k = 0`, every `(3.0)` trajectory
satisfies `xHat k = x k ∧ yHat k = y k` and reduces to **ASAP** `(1.5)`. -/
theorem IsEuclideanTiASAPTrace.eq_and_isASAPTrace_of_zero
    (htr : IsEuclideanTiASAPTrace f Q g σ τ xPrev yPrev α β αMax βMax x y xHat yHat)
    (hα : ∀ k, α k = 0) (hβ : ∀ k, β k = 0) :
    (∀ k, xHat k = x k ∧ yHat k = y k) ∧ IsASAPTrace f Q g σ τ x y := by
  have hhat : ∀ k, xHat k = x k ∧ yHat k = y k := fun k ↦ by
    cases k with
    | zero => exact ⟨htr.init_xHat, htr.init_yHat⟩
    | succ k =>
      have hst := htr.step_hat k
      simp only [twoStepExtrapolate_def, hα k, hβ k, zero_smul, add_zero] at hst
      split_ifs at hst <;> exact hst
  exact ⟨hhat, IsASAPTrace.mk htr.sigma_pos htr.tau_pos htr.init_mem_effDom
    (fun k ↦ by simpa only [(hhat k).1, (hhat k).2] using htr.isMin_x k)
    (fun k ↦ by simpa only [(hhat k).2] using htr.isMin_y k)⟩

/-- Equivalence form of **Remark 3.1(iii)** when `α_k = 0` and `β_k = 0`. -/
theorem isEuclideanTiASAPTrace_zero_iff_isASAPTrace (hα : ∀ k, α k = 0) (hβ : ∀ k, β k = 0)
    (hαMax : 0 ≤ αMax) (hβMax : 0 ≤ βMax) (hsum : αMax + βMax < 1) :
    IsEuclideanTiASAPTrace f Q g σ τ xPrev yPrev α β αMax βMax x y xHat yHat ↔
      xHat = x ∧ yHat = y ∧ IsASAPTrace f Q g σ τ x y := by
  refine ⟨fun htr ↦ ?_, ?_⟩
  · obtain ⟨hhat, hasap⟩ := htr.eq_and_isASAPTrace_of_zero hα hβ
    exact ⟨funext fun k ↦ (hhat k).1, funext fun k ↦ (hhat k).2, hasap⟩
  · rintro ⟨rfl, rfl, hasap⟩
    exact IsEuclideanTiASAPTrace.mk hasap.sigma_pos hasap.tau_pos hasap.init_mem_effDom rfl rfl
      (fun k ↦ by rw [hα k]; exact ⟨le_rfl, hαMax⟩)
      (fun k ↦ by rw [hβ k]; exact ⟨le_rfl, hβMax⟩) hsum hasap.isMin_x hasap.isMin_y
      fun k ↦ by simp [twoStepExtrapolate_def, hα k, hβ k]

end ReductionTheorems

end Remark31Reductions

/-! ### Dynamic FISTA Extrapolation Schedule -/

section FistaSchedule

/-- Nesterov–FISTA sequence `t_k` (`\label{fista}`, line 485) with `t_0 = 1`. -/
noncomputable def fistaT : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + Real.sqrt (1 + 4 * fistaT k ^ 2)) / 2

@[simp] theorem fistaT_zero : fistaT 0 = 1 := by rfl
@[simp] theorem fistaT_succ (k : ℕ) :
    fistaT (k + 1) = (1 + Real.sqrt (1 + 4 * fistaT k ^ 2)) / 2 := by rfl

/-- Lagged FISTA sequence `t_{k-1}` (`\label{fista}`, line 488) matching `t_{-1} = t_0 = 1`. -/
noncomputable def fistaPrevT : ℕ → ℝ
  | 0 => 1
  | k + 1 => fistaT k

@[simp] theorem fistaPrevT_zero : fistaPrevT 0 = 1 := by rfl
@[simp] theorem fistaPrevT_succ (k : ℕ) : fistaPrevT (k + 1) = fistaT k := by rfl

/-- Dynamic FISTA two-step extrapolation weight `(t_{k-1} - 1) / (2 * t_k)`. -/
noncomputable def fistaExtrap (k : ℕ) : ℝ := (fistaPrevT k - 1) / (2 * fistaT k)

theorem fistaExtrap_def (k : ℕ) : fistaExtrap k = (fistaPrevT k - 1) / (2 * fistaT k) := by rfl
@[simp] theorem fistaExtrap_zero : fistaExtrap 0 = 0 := by simp [fistaExtrap_def]

/-- Lower bound `1 ≤ fistaT k` for all `k ∈ ℕ`. -/
theorem one_le_fistaT (k : ℕ) : 1 ≤ fistaT k := by
  induction k with
  | zero => exact le_rfl
  | succ k _ =>
    rw [fistaT_succ]
    linarith [Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (fistaT k)] : 1 ≤ 1 + 4 * fistaT k ^ 2)]

/-- Strict positivity `0 < fistaT k` for all `k ∈ ℕ`. -/
theorem fistaT_pos (k : ℕ) : 0 < fistaT k := zero_lt_one.trans_le (one_le_fistaT k)

private lemma one_le_fistaPrevT (k : ℕ) : 1 ≤ fistaPrevT k := by
  cases k with | zero => exact le_rfl | succ k => exact one_le_fistaT k

private lemma fistaT_add_half_lt_succ (k : ℕ) : fistaT k + 1 / 2 < fistaT (k + 1) := by
  rw [fistaT_succ]
  have hlt : 2 * fistaT k < Real.sqrt (1 + 4 * fistaT k ^ 2) := by
    rw [← Real.sqrt_sq (by linarith [one_le_fistaT k] : 0 ≤ 2 * fistaT k)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith

private lemma fistaT_succ_le_add_one (k : ℕ) : fistaT (k + 1) ≤ fistaT k + 1 := by
  rw [fistaT_succ]
  linarith [Real.sqrt_le_iff.2 ⟨by linarith [one_le_fistaT k],
    (by nlinarith [one_le_fistaT k] : 1 + 4 * fistaT k ^ 2 ≤ (2 * fistaT k + 1) ^ 2)⟩]

/-- Strict monotonicity of `fistaT`. -/
theorem strictMono_fistaT : StrictMono fistaT :=
  strictMono_nat_of_lt_succ fun k ↦ by linarith [fistaT_add_half_lt_succ k]

/-- Linear growth bound `k / 2 + 1 ≤ fistaT k` for all `k ∈ ℕ`. -/
theorem half_add_one_le_fistaT (k : ℕ) : (k : ℝ) / 2 + 1 ≤ fistaT k := by
  induction k with
  | zero => simp
  | succ k ih => push_cast; linarith [fistaT_add_half_lt_succ k]

/-- Nonnegativity `0 ≤ fistaExtrap k` for all `k ∈ ℕ`. -/
theorem fistaExtrap_nonneg (k : ℕ) : 0 ≤ fistaExtrap k := by
  rw [fistaExtrap_def]
  exact div_nonneg (by linarith [one_le_fistaPrevT k]) (by linarith [fistaT_pos k])

/-- Pointwise stability `fistaExtrap k + fistaExtrap k < 1` for every `k ∈ ℕ`. -/
theorem fistaExtrap_add_self_lt_one (k : ℕ) : fistaExtrap k + fistaExtrap k < 1 := by
  have ht_pos : 0 < fistaT k := fistaT_pos k
  have hprev_le : fistaPrevT k ≤ fistaT k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact (strictMono_fistaT (Nat.lt_succ_self k)).le
  have hsum : fistaExtrap k + fistaExtrap k = (fistaPrevT k - 1) / fistaT k := by
    rw [fistaExtrap_def]; field_simp [ht_pos.ne']; ring
  rw [hsum, div_lt_one ht_pos]; linarith

/-- Asymptotic limit `fistaExtrap k + fistaExtrap k → 1` as `k → ∞`. -/
theorem tendsto_fistaExtrap_add_self :
    Tendsto (fun k ↦ fistaExtrap k + fistaExtrap k) atTop (𝓝 1) := by
  have hlow : ∀ k, 1 - 2 / fistaT k ≤ fistaExtrap k + fistaExtrap k := fun k ↦ by
    have ht_pos : 0 < fistaT k := fistaT_pos k
    have hsum : fistaExtrap k + fistaExtrap k = (fistaPrevT k - 1) / fistaT k := by
      rw [fistaExtrap_def]; field_simp [ht_pos.ne']; ring
    have hsub : 1 - 2 / fistaT k = (fistaT k - 2) / fistaT k := by field_simp [ht_pos.ne']
    have hnum : fistaT k - 2 ≤ fistaPrevT k - 1 := by
      cases k with
      | zero => simp
      | succ k => rw [fistaPrevT_succ]; linarith [fistaT_succ_le_add_one k]
    rw [hsum, hsub]; exact div_le_div_of_nonneg_right hnum ht_pos.le
  have ht_atTop : Tendsto fistaT atTop atTop :=
    tendsto_atTop_mono half_add_one_le_fistaT
      ((tendsto_natCast_atTop_atTop.atTop_div_const two_pos).atTop_add tendsto_const_nhds)
  have hdiv0 : Tendsto (fun k ↦ 2 / fistaT k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp ht_atTop)
  have hlim_low : Tendsto (fun k ↦ 1 - 2 / fistaT k) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low tendsto_const_nhds hlow
    fun k ↦ (fistaExtrap_add_self_lt_one k).le

end FistaSchedule

/-! ### Barzilai–Borwein Stepsize, Backtracking Line Search, and Remark 3.2 Monotonicity -/

section BacktrackingAndMonotonicity

/-- Barzilai–Borwein initial stepsize with lower safeguard `tMin` (`\label{(3.12)}`, lines
580–588): `max(|⟨s, l⟩| / ⟨s, s⟩, tMin)` when `s = w - wHatPrev ≠ 0`, and `tMin` when `s = 0`. -/
noncomputable def bbStepsize {d : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tMin : ℝ) (w wHatPrev : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let s := w - wHatPrev; let l := gradF w - gradF wHatPrev
  if s = 0 then tMin else max (|⟪s, l⟫_ℝ| / ⟪s, s⟫_ℝ) tMin

section BBProperties

variable {d : ℕ} (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (tMin : ℝ) (w wHatPrev : EuclideanSpace ℝ (Fin d))

theorem bbStepsize_def : bbStepsize gradF tMin w wHatPrev =
    let s := w - wHatPrev; let l := gradF w - gradF wHatPrev
    if s = 0 then tMin else max (|⟪s, l⟫_ℝ| / ⟪s, s⟫_ℝ) tMin := by rfl

@[simp] theorem bbStepsize_self : bbStepsize gradF tMin w w = tMin := by simp [bbStepsize_def]

/-- Lower safeguard bound `tMin ≤ bbStepsize gradF tMin w wHatPrev`. -/
theorem le_bbStepsize : tMin ≤ bbStepsize gradF tMin w wHatPrev := by
  rw [bbStepsize_def]; dsimp only; split_ifs
  · exact le_rfl
  · exact le_max_right _ _

/-- Strict positivity `0 < bbStepsize gradF tMin w wHatPrev` whenever `0 < tMin`. -/
theorem bbStepsize_pos {tMin : ℝ} (htMin : 0 < tMin) (w wHatPrev : EuclideanSpace ℝ (Fin d)) :
    0 < bbStepsize gradF tMin w wHatPrev := htMin.trans_le (le_bbStepsize gradF tMin w wHatPrev)

/-- Explicit Rayleigh-quotient formula for `bbStepsize` when `w ≠ wHatPrev`. -/
theorem bbStepsize_of_ne (tMin : ℝ) {w wHatPrev : EuclideanSpace ℝ (Fin d)} (hne : w ≠ wHatPrev) :
    bbStepsize gradF tMin w wHatPrev =
      max (|⟪w - wHatPrev, gradF w - gradF wHatPrev⟫_ℝ| / ‖w - wHatPrev‖ ^ 2) tMin := by
  simp only [bbStepsize_def, sub_ne_zero.2 hne, ↓reduceIte, real_inner_self_eq_norm_sq]

/-- Lipschitz upper bound `bbStepsize gradF tMin w wHatPrev ≤ max Lf tMin`. -/
theorem bbStepsize_le_max {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {Lf : ℝ}
    (hlip : ∀ u v, ‖gradF u - gradF v‖ ≤ Lf * ‖u - v‖) (tMin : ℝ)
    (w wHatPrev : EuclideanSpace ℝ (Fin d)) : bbStepsize gradF tMin w wHatPrev ≤ max Lf tMin := by
  by_cases hne : w = wHatPrev
  · subst hne; rw [bbStepsize_self]; exact le_max_right Lf tMin
  · rw [bbStepsize_of_ne gradF tMin hne]; refine max_le_max_right tMin ?_
    have hn_pos : 0 < ‖w - wHatPrev‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
    calc |⟪w - wHatPrev, gradF w - gradF wHatPrev⟫_ℝ|
        ≤ ‖w - wHatPrev‖ * ‖gradF w - gradF wHatPrev‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w - wHatPrev‖ * (Lf * ‖w - wHatPrev‖) :=
          mul_le_mul_of_nonneg_left (hlip w wHatPrev) hn_pos.le
      _ = Lf * ‖w - wHatPrev‖ ^ 2 := by ring

end BBProperties

private lemma backtracking_block_decrease {d : ℕ} {R : EuclideanSpace ℝ (Fin d) → EReal}
    {h ϕ : EuclideanSpace ℝ (Fin d) → ℝ} {Lh θ δ t : ℝ} {wHat wNext : EuclideanSpace ℝ (Fin d)}
    (hh_diff : Differentiable ℝ h)
    (hh_lip : ∀ w₁ w₂, ‖gradient h w₁ - gradient h w₂‖ ≤ Lh * ‖w₁ - w₂‖)
    (hϕ_diff : Differentiable ℝ ϕ) (hϕ_sc : StrongConvexOn Set.univ θ ϕ) (hθ : 0 < θ)
    (hR_bot : ∀ w, R w ≠ ⊥) (hdom : R wHat ≠ ⊤) (hδ : 0 < δ) (ht : Lh + δ ≤ t * θ)
    (hle_hat : R wNext + ((⟪gradient h wHat, wNext⟫_ℝ + t * bregmanDivergence ϕ wNext wHat : ℝ) :
        EReal) ≤
      R wHat + ((⟪gradient h wHat, wHat⟫_ℝ + t * bregmanDivergence ϕ wHat wHat : ℝ) : EReal)) :
    R wNext ≠ ⊤ ∧
      (R wNext).toReal + h wNext ≤ (R wHat).toReal + h wHat - (δ / 2) * ‖wNext - wHat‖ ^ 2 ∧
      R wNext + (h wNext : EReal) ≤
        R wHat + (h wHat : EReal) - (((δ / 2) * ‖wNext - wHat‖ ^ 2 : ℝ) : EReal) := by
  have hnext_top := ne_top_of_le_ne_top (EReal.add_ne_top hdom (EReal.coe_ne_top _)) hle_hat
  have hdom_next : R wNext ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.top_add_coe] at hnext_top; exact hnext_top rfl
  have hreal : (R wNext).toReal + h wNext ≤
      (R wHat).toReal + h wHat - (δ / 2) * ‖wNext - wHat‖ ^ 2 := by
    by_cases hne : wNext = wHat
    · subst hne; simp
    · have hn_pos : 0 < ‖wNext - wHat‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have hLh_nn : 0 ≤ Lh :=
        nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hh_lip wNext wHat)) hn_pos
      have ht_pos : 0 < t := pos_of_mul_pos_left (by linarith) hθ.le
      rw [bregmanDivergence_self, mul_zero, add_zero, ← EReal.coe_toReal hdom_next (hR_bot wNext),
        ← EReal.coe_toReal hdom (hR_bot wHat), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hle_hat
      have htbreg := mul_le_mul_of_nonneg_left (bregmanDivergence_ge_half_theta_norm_sq hϕ_sc
        (Set.mem_univ wNext) (Set.mem_univ wHat) (hϕ_diff wHat)) ht_pos.le
      have hdesc := descent_lemma hh_diff hh_lip wNext wHat
      rw [inner_sub_left, real_inner_comm (gradient h wHat) wNext,
        real_inner_comm (gradient h wHat) wHat] at hdesc
      nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖wNext - wHat‖)]
  refine ⟨hdom_next, hreal, ?_⟩
  conv_lhs => rw [← EReal.coe_toReal hdom_next (hR_bot wNext), ← EReal.coe_add]
  conv_rhs => rw [← EReal.coe_toReal hdom (hR_bot wHat), ← EReal.coe_add, ← EReal.coe_sub]
  exact EReal.coe_le_coe_iff.2 hreal

private lemma exists_pow_mul_gt {ρ c : ℝ} (hρ : 1 < ρ) (hc : 0 < c) (M : ℝ) :
    ∃ j : ℕ, M < ρ ^ j * c := by
  have hd : 0 < ρ - 1 := sub_pos.2 hρ
  have hbern : ∀ j : ℕ, 1 + (j : ℝ) * (ρ - 1) ≤ ρ ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]; push_cast
      nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ ρ),
        mul_nonneg (Nat.cast_nonneg j) (sq_nonneg (ρ - 1))]
  obtain ⟨j, hj⟩ := exists_nat_gt ((M / c - 1) / (ρ - 1))
  exact ⟨j, (div_lt_iff₀ hc).1 (by linarith [(div_lt_iff₀ hd).1 hj, hbern j])⟩

section SplittingBacktracking

variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
  {g : EuclideanSpace ℝ (Fin m) → ℝ}
  {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
  {Lf Lg θ₁ θ₂ η₁ η₂ t₀ ρ δ t αMax βMax : ℝ} {α β : ℕ → ℝ}
  {xPrev xHat xNext : EuclideanSpace ℝ (Fin n)} {yPrev yHat yNext : EuclideanSpace ℝ (Fin m)}

/-- Sufficient decrease of the `x`-backtracking subproblem (`Lf + δ ≤ t * θ₁`). -/
theorem backtracking_x_sufficient_decrease (hf_diff : Differentiable ℝ f)
    (hf_lip : ∀ x₁ x₂, ‖gradient f x₁ - gradient f x₂‖ ≤ Lf * ‖x₁ - x₂‖)
    (hϕ₁_diff : Differentiable ℝ ϕ₁) (hϕ₁_sc : StrongConvexOn Set.univ θ₁ ϕ₁) (hθ₁ : 0 < θ₁)
    (hQ_bot : ∀ z, Q z ≠ ⊥) (hdom : jointPair xHat yHat ∈ effDom Q) (hδ : 0 < δ)
    (ht : Lf + δ ≤ t * θ₁)
    (hmin : IsMinOn (scaledXSubproblemObj f Q ϕ₁ t xHat yHat) Set.univ xNext) :
    jointPair xNext yHat ∈ effDom Q ∧
      (Q (jointPair xNext yHat)).toReal + f xNext ≤
        (Q (jointPair xHat yHat)).toReal + f xHat - (δ / 2) * ‖xNext - xHat‖ ^ 2 ∧
      Q (jointPair xNext yHat) + (f xNext : EReal) ≤ Q (jointPair xHat yHat) + (f xHat : EReal) -
        (((δ / 2) * ‖xNext - xHat‖ ^ 2 : ℝ) : EReal) := by
  have hle : scaledXSubproblemObj f Q ϕ₁ t xHat yHat xNext ≤
      scaledXSubproblemObj f Q ϕ₁ t xHat yHat xHat := hmin (mem_univ xHat)
  rw [scaledXSubproblemObj_def, scaledXSubproblemObj_def] at hle
  simpa only [mem_effDom_iff] using backtracking_block_decrease hf_diff hf_lip hϕ₁_diff hϕ₁_sc hθ₁
    (fun x ↦ hQ_bot (jointPair x yHat)) (mem_effDom_iff.1 hdom) hδ ht hle

/-- Sufficient decrease of the `y`-backtracking subproblem (`Lg + δ ≤ t * θ₂`, Remark 3.5). -/
theorem backtracking_y_sufficient_decrease (hg_diff : Differentiable ℝ g)
    (hg_lip : ∀ y₁ y₂, ‖gradient g y₁ - gradient g y₂‖ ≤ Lg * ‖y₁ - y₂‖)
    (hϕ₂_diff : Differentiable ℝ ϕ₂) (hϕ₂_sc : StrongConvexOn Set.univ θ₂ ϕ₂) (hθ₂ : 0 < θ₂)
    (hQ_bot : ∀ z, Q z ≠ ⊥) (hdom : jointPair xNext yHat ∈ effDom Q) (hδ : 0 < δ)
    (ht : Lg + δ ≤ t * θ₂)
    (hmin : IsMinOn (scaledYSubproblemObj Q g ϕ₂ t xNext yHat) Set.univ yNext) :
    jointPair xNext yNext ∈ effDom Q ∧
      (Q (jointPair xNext yNext)).toReal + g yNext ≤
        (Q (jointPair xNext yHat)).toReal + g yHat - (δ / 2) * ‖yNext - yHat‖ ^ 2 ∧
      Q (jointPair xNext yNext) + (g yNext : EReal) ≤ Q (jointPair xNext yHat) + (g yHat : EReal) -
        (((δ / 2) * ‖yNext - yHat‖ ^ 2 : ℝ) : EReal) := by
  have hle : scaledYSubproblemObj Q g ϕ₂ t xNext yHat yNext ≤
      scaledYSubproblemObj Q g ϕ₂ t xNext yHat yHat := hmin (mem_univ yHat)
  rw [scaledYSubproblemObj_def, scaledYSubproblemObj_def] at hle
  simpa only [mem_effDom_iff] using backtracking_block_decrease hg_diff hg_lip hϕ₂_diff hϕ₂_sc hθ₂
    (fun y ↦ hQ_bot (jointPair xNext y)) (mem_effDom_iff.1 hdom) hδ ht hle

/-- **Finite-step backtracking termination** for `x` (Remark 3.5). -/
theorem exists_backtracking_power_x (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (hdom : jointPair xHat yHat ∈ effDom Q) (ht₀ : 0 < t₀) (hρ : 1 < ρ) (hδ : 0 < δ) :
    ∃ j : ℕ, let t := ρ ^ j * t₀
      Lf + δ ≤ t * θ₁ ∧ (∃ u, IsMinOn (scaledXSubproblemObj f Q ϕ₁ t xHat yHat) Set.univ u) ∧
      ∀ u, IsMinOn (scaledXSubproblemObj f Q ϕ₁ t xHat yHat) Set.univ u →
        jointPair u yHat ∈ effDom Q ∧
          (Q (jointPair u yHat)).toReal + f u ≤
            (Q (jointPair xHat yHat)).toReal + f xHat - (δ / 2) * ‖u - xHat‖ ^ 2 ∧
          Q (jointPair u yHat) + (f u : EReal) ≤ Q (jointPair xHat yHat) + (f xHat : EReal) -
            (((δ / 2) * ‖u - xHat‖ ^ 2 : ℝ) : EReal) := by
  obtain ⟨hQ_bot, _⟩ := isProper_iff_nonempty_effDom.1 hA1.proper_Q
  obtain ⟨j, hj⟩ := exists_pow_mul_gt hρ (mul_pos ht₀ hA1.θ₁_pos) (Lf + δ)
  obtain ⟨u₀, hmin, _⟩ :=
    exists_isMinOn_scaledXSubproblemObj hA1 (t := ρ ^ j * t₀) (by linarith) hdom
  exact ⟨j, by linarith, ⟨u₀, hmin⟩, fun u hu ↦ backtracking_x_sufficient_decrease
    (hA1.contDiff_f.differentiable one_ne_zero) hA1.lip_grad_f hA1.diff_ϕ₁ hA1.strongConvex_ϕ₁
    hA1.θ₁_pos hQ_bot hdom hδ (by linarith) hu⟩

/-- **Finite-step backtracking termination** for `y` (Remark 3.5, line 605). -/
theorem exists_backtracking_power_y (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (hdom : jointPair xNext yHat ∈ effDom Q) (ht₀ : 0 < t₀) (hρ : 1 < ρ) (hδ : 0 < δ) :
    ∃ j : ℕ, let t := ρ ^ j * t₀
      Lg + δ ≤ t * θ₂ ∧ (∃ v, IsMinOn (scaledYSubproblemObj Q g ϕ₂ t xNext yHat) Set.univ v) ∧
      ∀ v, IsMinOn (scaledYSubproblemObj Q g ϕ₂ t xNext yHat) Set.univ v →
        jointPair xNext v ∈ effDom Q ∧
          (Q (jointPair xNext v)).toReal + g v ≤
            (Q (jointPair xNext yHat)).toReal + g yHat - (δ / 2) * ‖v - yHat‖ ^ 2 ∧
          Q (jointPair xNext v) + (g v : EReal) ≤ Q (jointPair xNext yHat) + (g yHat : EReal) -
            (((δ / 2) * ‖v - yHat‖ ^ 2 : ℝ) : EReal) := by
  obtain ⟨hQ_bot, _⟩ := isProper_iff_nonempty_effDom.1 hA1.proper_Q
  obtain ⟨j, hj⟩ := exists_pow_mul_gt hρ (mul_pos ht₀ hA1.θ₂_pos) (Lg + δ)
  obtain ⟨v₀, hmin, _⟩ :=
    exists_isMinOn_scaledYSubproblemObj hA1 (t := ρ ^ j * t₀) (by linarith) hdom
  exact ⟨j, by linarith, ⟨v₀, hmin⟩, fun v hv ↦ backtracking_y_sufficient_decrease
    (hA1.contDiff_g.differentiable one_ne_zero) hA1.lip_grad_g hA1.diff_ϕ₂ hA1.strongConvex_ϕ₂
    hA1.θ₂_pos hQ_bot hdom hδ (by linarith) hv⟩

/-- **Remark 3.2 objective monotonicity** (lines 474–476): under `IsBregmanSplitting`,
`k ↦ objectiveL f Q g (jointPair (x k) (y k))` is `Antitone` along every Algorithm 1 trajectory. -/
theorem IsTiBASAPTrace.antitone_objectiveL_of_isBregmanSplitting
    {x xHat : ℕ → EuclideanSpace ℝ (Fin n)} {y yHat : ℕ → EuclideanSpace ℝ (Fin m)}
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) :
    Antitone (fun k ↦ objectiveL f Q g (jointPair (x k) (y k))) := by
  obtain ⟨hQ_bot, _⟩ := isProper_iff_nonempty_effDom.1 hA1.proper_Q
  refine antitone_nat_of_succ_le fun k ↦ ?_
  obtain ⟨_, hdom_hat, hdom_mid⟩ := htr.mem_effDom hQ_bot k
  obtain ⟨hdom_next, _, _⟩ := htr.mem_effDom hQ_bot (k + 1)
  have hx_dec := (backtracking_x_sufficient_decrease (t := 1)
    (hA1.contDiff_f.differentiable one_ne_zero) hA1.lip_grad_f hA1.diff_ϕ₁ hA1.strongConvex_ϕ₁
    hA1.θ₁_pos hQ_bot hdom_hat (sub_pos.2 hA1.lt_θ₁) (by linarith)
    (by simpa only [scaledXSubproblemObj_one] using htr.isMin_x k)).2.1
  have hy_dec := (backtracking_y_sufficient_decrease (t := 1)
    (hA1.contDiff_g.differentiable one_ne_zero) hA1.lip_grad_g hA1.diff_ϕ₂ hA1.strongConvex_ϕ₂
    hA1.θ₂_pos hQ_bot hdom_mid (sub_pos.2 hA1.lt_θ₂) (by linarith)
    (by simpa only [scaledYSubproblemObj_one] using htr.isMin_y k)).2.1
  refine (?_ : objectiveL f Q g (jointPair (x (k + 1)) (y (k + 1))) ≤
    objectiveL f Q g (jointPair (xHat k) (yHat k))).trans (htr.objectiveL_hat_le k)
  rw [objectiveL_eq_coe_of_mem_effDom hQ_bot hdom_next,
    objectiveL_eq_coe_of_mem_effDom hQ_bot hdom_hat, jointPair_fst, jointPair_snd,
    jointPair_fst, jointPair_snd, EReal.coe_le_coe_iff]
  nlinarith [sq_nonneg ‖x (k + 1) - xHat k‖, sq_nonneg ‖y (k + 1) - yHat k‖, hA1.lt_θ₁, hA1.lt_θ₂]

end SplittingBacktracking

end BacktrackingAndMonotonicity

end Papers.arxiv_2306_04208
