module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masako Kishida, "Greedy Synthesis of Event- and Self-Triggered Controls with Control
Lyapunov-Barrier Function", arXiv:2302.12435 (v1), https://arxiv.org/abs/2302.12435. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2302.12435/README.md. -/

public import Papers.arxiv_2302_12435.DoubleIntegrator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Double Integrator Closed-Loop Benchmark Witnesses for Event- and Self-Triggered Control

Explicit closed-loop trajectory witnesses for the double integrator benchmark system of
`Papers.«arxiv-2302.12435».DoubleIntegrator`:

1. **Event-triggered MIET witness**
   (`Papers.«arxiv-2302.12435».exists_doubleIntegrator_miet_witness`): constructs a genuine
   non-equilibrium piecewise-smooth closed-loop trajectory starting at
   `x 0 = vec2 (-(2 + √2) / 4) (1 / 2) ∈ safeSet diBarrier diDomain`, verifies greedy
   `CLF-CBF-R-QP` primal optimality at every event execution time `tSeq k` (`∀ k : ℕ`), verifies
   every recursive `nextEventTime` equation, and certifies strict positivity of the uniform MIET
   lower bound `τ* > 0` (`tₖ₊₁ - tₖ ≥ τ*` and `tₖ ≥ k * τ*`).
2. **Self-triggered and digital witness**
   (`Papers.«arxiv-2302.12435».exists_doubleIntegrator_selfTriggered_witness`): constructs the
   closed-loop trajectory from `x₀ = (2, 1)` under the unique greedy QP control `-731 / 300`,
   verifies the unique implicit velocity-horizon fixed point `(Γ₀, M₀)`, certifies
   `0 + Γ₀ ∈ Papers.«arxiv-2302.12435».repairedAdmissibleHorizonSet`, and verifies positive digital
   step count and bounded `digitalSelfTriggeredMap` horizon for `Δ = 1 / 5`, `τ_min = 0`,
   `τ_max = 4`.

## Main declarations

- `Papers.«arxiv-2302.12435».exists_doubleIntegrator_miet_witness`
- `Papers.«arxiv-2302.12435».exists_doubleIntegrator_selfTriggered_witness`

## Source correspondence

- Source preprint: `arXiv:2302.12435v1` (`arxiv.tex`,
  `\label{sec:ex}`, `figures/fig1.pdf`–`figures/fig5.pdf`).
- Event-triggered MIET witness (`\label{thm:lbound}` applied to `\label{eq:example}`):
  `Papers.«arxiv-2302.12435».exists_doubleIntegrator_miet_witness`.
- Self-triggered and digital witness (`\label{eq:st_app}`, `\label{eq:st_app3}`, Section 5):
  `Papers.«arxiv-2302.12435».exists_doubleIntegrator_selfTriggered_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2302_12435

open Filter Metric Set
open scoped BigOperators Matrix NNReal

section JointNonVacuityWitnesses

/-- Closed-loop trajectory witness for event-triggered control on the double
integrator: constructs a genuine non-equilibrium closed-loop piecewise-smooth trajectory
`x : ℝ → ℝ²` starting at `x 0 = vec2 (-(2 + √2) / 4) (1 / 2) ∈ safeSet diBarrier diDomain`
with greedy-optimal QP controls at every event execution time `tSeq k` (`∀ k : ℕ`) and strictly
positive uniform MIET lower bound `τ* > 0` (`tₖ₊₁ - tₖ ≥ τ*` and `tₖ ≥ k * τ*` for all
`k ∈ ℕ`). -/
theorem exists_doubleIntegrator_miet_witness :
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin 2))
      (vSeq : ℕ → Fin 1 ⊕ Fin 2 → ℝ)
      (tSeq : ℕ → WithTop ℝ)
      (τStar : ℝ),
      x 0 ∈ safeSet diBarrier diDomain ∧
      x 0 ≠ 0 ∧
      ContinuousOn x (Set.Ici 0) ∧
      (∀ s : ℝ, 0 ≤ s → x s ∈ diDomain) ∧
      (∀ k : ℕ, ∀ tₖ : ℝ, tSeq k = (tₖ : WithTop ℝ) →
        Optimization.IsQPPrimalOpt
          (greedyBlockQ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (greedyBlockC (m := 1) 1 0)
          (greedyQPMat diInput diLyap diBarrier (x tₖ))
          (greedyQPRhs diDrift diLyap diBarrier id id (1 / 10) (x tₖ))
          (vSeq k)) ∧
      (∀ k : ℕ, ∀ tₖ tNext : ℝ,
        tSeq k = (tₖ : WithTop ℝ) → tSeq (k + 1) = (tNext : WithTop ℝ) →
          ∀ s ∈ Set.Icc tₖ tNext,
            HasDerivWithinAt x (ODE.controlAffineField diDrift diInput (vSeq k ∘ Sum.inl) (x s))
              (Set.Icc tₖ tNext) s) ∧
      0 < τStar ∧
      tSeq 0 = (0 : ℝ) ∧
      tSeq 1 = ((2 + Real.sqrt 2 : ℝ) : WithTop ℝ) ∧
      (∀ k : ℕ, ∀ tₖ : ℝ, tSeq k = (tₖ : WithTop ℝ) →
        tSeq (k + 1) = nextEventTime
          (fun s ↦ EventTriggerCondition diDrift diInput diLyap diBarrier id (1 / 10) (1 / 2)
            (x tₖ) (vSeq k ∘ Sum.inl) tₖ s (x s))
          (tₖ : WithTop ℝ)) ∧
      (∀ k : ℕ, ∀ tₖ tNext : ℝ,
        tSeq k = (tₖ : WithTop ℝ) → tSeq (k + 1) = (tNext : WithTop ℝ) →
          τStar ≤ tNext - tₖ) ∧
      (∀ k : ℕ, ∀ tₖ : ℝ, tSeq k = (tₖ : WithTop ℝ) → (k : ℝ) * τStar ≤ tₖ) := by
  let r₂ : ℝ := Real.sqrt 2
  have hr₂_sq : r₂ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr₂_lo : (7 / 5 : ℝ) < r₂ := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr₂_hi : r₂ < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  let T : ℝ := 2 + r₂
  let c : ℝ := (2 - r₂) / 4
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_lo : (1 / 8 : ℝ) < c := by dsimp only [c]; linarith
  have hc_hi : c < 3 / 20 := by dsimp only [c]; linarith
  have hT_gt : (3 : ℝ) < T := by dsimp only [T]; linarith
  have hT_lt : T < 4 := by dsimp only [T]; linarith
  have hcT : c * T = 1 / 2 := by
    dsimp only [c, T]
    linear_combination -hr₂_sq / 4
  have hx0_zero : -(1 / 2 : ℝ) * c * T ^ 2 = -(1 / 4 : ℝ) * T := by
    linear_combination -(1 / 2 : ℝ) * T * hcT
  let xPoly : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    vec2 (-(1 / 2 : ℝ) * c * (T - t) ^ 2) (c * (T - t))
  have hxPoly_deriv : ∀ t : ℝ, HasDerivAt xPoly (vec2 (c * (T - t)) (-c)) t := fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1 : ℝ) t := by
      convert (hasDerivAt_const t T).sub (hasDerivAt_id' t) using 1
      ring
    have h1 : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * c * (T - s) ^ 2) (c * (T - t)) t := by
      convert (hsub.pow 2).const_mul (-(1 / 2 : ℝ) * c) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ c * (T - s)) (-c) t := by
      convert hsub.const_mul c using 1
      ring
    exact hasDerivAt_vec2 h1 h2
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    if t ≤ T then xPoly t else vec2 0 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := vec2 (-(1 / 2 : ℝ) * c * T ^ 2) (c * T)
  have hx0_eq : x 0 = x₀ := by
    simp only [x, xPoly, show (0 : ℝ) ≤ T by linarith, ↓reduceIte, sub_zero]
    rfl
  have hxPoly_T : xPoly T = vec2 0 0 := by
    ext i
    fin_cases i <;> simp [xPoly]
  have hx_eq_zero : ∀ s : ℝ, T ≤ s → x s = vec2 0 0 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hgt
    · simp only [x, le_rfl, ↓reduceIte, hxPoly_T]
    · simp only [x, not_le.mpr hgt, ↓reduceIte]
  have hx_cont : Continuous x := by
    refine Continuous.if (fun t ht ↦ ?_)
      (continuous_iff_continuousAt.mpr fun t ↦ (hxPoly_deriv t).continuousAt) continuous_const
    change t ∈ frontier (Set.Iic T) at ht
    rw [frontier_Iic, Set.mem_singleton_iff] at ht
    rw [ht, hxPoly_T]
  have hx_dom : ∀ t : ℝ, 0 ≤ t → x t ∈ diDomain := by
    intro t ht
    rw [mem_diDomain_iff, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    dsimp only [x]
    split_ifs with hle
    · have hσ0 : 0 ≤ T - t := by linarith
      have hσT : T - t ≤ T := by linarith
      have hx0_abs : |xPoly t 0| ≤ 2 := by
        simp only [xPoly, vec2_apply_zero]
        have hsq : (T - t) ^ 2 ≤ 16 := by nlinarith
        have hnonpos : -(1 / 2 : ℝ) * c * (T - t) ^ 2 ≤ 0 := by
          nlinarith [sq_nonneg (T - t)]
        have hlo : -(2 : ℝ) ≤ -(1 / 2 : ℝ) * c * (T - t) ^ 2 := by nlinarith
        exact abs_le.mpr ⟨hlo, by linarith⟩
      have hx1_lo : (0 : ℝ) ≤ xPoly t 1 := by
        simp only [xPoly, vec2_apply_one]
        positivity
      have hx1_hi : xPoly t 1 ≤ 1 / 2 := by
        simp only [xPoly, vec2_apply_one]
        nlinarith
      refine ⟨?_, Or.inl ?_⟩
      · have h0sq : ‖xPoly t 0‖ ^ 2 ≤ 2 ^ 2 := by
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (xPoly t 0)]) hx0_abs
        have h1sq : ‖xPoly t 1‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          rw [Real.norm_eq_abs, abs_of_nonneg hx1_lo]
          exact sq_le_sq' (by linarith) hx1_hi
        have hsq : ‖xPoly t 0‖ ^ 2 + ‖xPoly t 1‖ ^ 2 ≤ 5 ^ 2 := by linarith
        calc
          Real.sqrt (‖xPoly t 0‖ ^ 2 + ‖xPoly t 1‖ ^ 2) ≤ Real.sqrt (5 ^ 2) :=
            Real.sqrt_le_sqrt hsq
          _ = 5 := Real.sqrt_sq (by norm_num)
      · exact (by linarith : (1 / 10 : ℝ) ≤ 2 * xPoly t 1 + 1).trans (le_abs_self _)
    · exact ⟨by simp, Or.inl (by simp; norm_num)⟩
  have hx0_dom : x 0 ∈ diDomain := hx_dom 0 le_rfl
  have hx_zero_dom : vec2 0 0 ∈ diDomain :=
    hx_eq_zero (T + 1) (by linarith) ▸ hx_dom (T + 1) (by linarith)
  have hx0_safe : x 0 ∈ safeSet diBarrier diDomain := by
    refine ⟨hx0_dom, ?_⟩
    rw [hx0_eq, diBarrier_apply, vec2_apply_zero, vec2_apply_one, hcT]
    have hnn : 0 ≤ (1 / 2 : ℝ) * c * T ^ 2 := by positivity
    have h1 : (1 / 4 : ℝ) ≤ (-(1 / 2 : ℝ) * c * T ^ 2 - 1 / 2) ^ 2 := by
      nlinarith [sq_nonneg (-(1 / 2 : ℝ) * c * T ^ 2 - 1 / 2), hnn]
    linarith
  have hx0_ne : x 0 ≠ 0 := by
    intro hzero
    have h1 : x 0 1 = 0 := by rw [hzero]; rfl
    rw [hx0_eq, vec2_apply_one, hcT] at h1
    norm_num at h1
  have hu0_eq : diGreedyControl x₀ = fun _ ↦ -c := by
    ext j
    fin_cases j
    rw [diGreedyControl_def, diGreedyU_def]
    dsimp only
    have ha_eq : x₀ 0 + 2 * x₀ 1 = c := by
      simp only [x₀, vec2_apply_zero, vec2_apply_one, hx0_zero, hcT]
      dsimp only [c, T]
      ring
    have hb_eq : 2 * x₀ 1 + 1 = 2 := by
      simp only [x₀, vec2_apply_one, hcT]
      ring
    have hcond : (1 / 10 : ℝ) - bCbf diDrift diBarrier id x₀ ≤
        -(x₀ 0 + 2 * x₀ 1) * (2 * x₀ 1 + 1) := by
      rw [ha_eq, hb_eq, bCbf_apply, lieDeriv_diBarrier, id_eq, diBarrier_apply]
      simp only [x₀, vec2_apply_zero, vec2_apply_one, hx0_zero, hcT]
      dsimp only [c, T]
      nlinarith [hr₂_sq, hr₂_lo, hr₂_hi]
    split_ifs with h
    · rw [ha_eq]
    · exact absurd hcond h
  let v₀ : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim (diGreedyControl x₀) ![diGreedySlack₁ x₀, 1 / 10]
  have hv₀_opt : Optimization.IsQPPrimalOpt
      (greedyBlockQ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (greedyBlockC (m := 1) 1 0)
      (greedyQPMat diInput diLyap diBarrier (x 0))
      (greedyQPRhs diDrift diLyap diBarrier id id (1 / 10) (x 0))
      v₀ := by
    rw [hx0_eq]
    exact isQPPrimalOpt_diGreedyQP (hx0_eq ▸ hx0_dom)
  let tReal : ℕ → ℝ
    | 0 => 0
    | k + 1 => T + (k : ℝ) / 2
  let tSeq : ℕ → WithTop ℝ := fun k ↦ ((tReal k : ℝ) : WithTop ℝ)
  let vSeq : ℕ → Fin 1 ⊕ Fin 2 → ℝ := fun k ↦
    if k = 0 then v₀ else
      Sum.elim (fun _ ↦ (0 : ℝ)) ![bClf diDrift diLyap id (vec2 0 0), 1 / 10]
  have huSeq_zero : vSeq 0 ∘ Sum.inl = fun _ ↦ -c := by
    ext j
    simp [vSeq, v₀, hu0_eq]
  have huSeq_succ : ∀ k : ℕ, vSeq (k + 1) ∘ Sum.inl = fun _ ↦ (0 : ℝ) := fun k ↦ by
    ext j
    simp [vSeq]
  have hp₀_eval : ∀ s : ℝ, s ≤ T →
      clfMargin diDrift diInput diLyap (vSeq 0 ∘ Sum.inl) (x s) =
        c ^ 2 * (T - s) * (((T - s) - 3 / 4) ^ 2 + 23 / 16) := by
    intro s hs
    rw [clfMargin_apply, lieDeriv_diLyap, lieDerivVec_diLyap, huSeq_zero]
    simp only [x, hs, ↓reduceIte, xPoly, vec2_apply_zero, vec2_apply_one, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    ring
  have hp₀_at_zero : (1 / 10 : ℝ) ≤ clfMargin diDrift diInput diLyap (vSeq 0 ∘ Sum.inl) (x 0) := by
    rw [hp₀_eval 0 (by linarith), sub_zero]
    have hsq : (81 / 16 : ℝ) ≤ (T - 3 / 4) ^ 2 := by nlinarith
    have hcsq : (1 / 64 : ℝ) ≤ c ^ 2 := by nlinarith
    calc
      (1 / 10 : ℝ) ≤ (1 / 64 : ℝ) * 3 * (81 / 16 + 23 / 16) := by norm_num
      _ ≤ c ^ 2 * T * ((T - 3 / 4) ^ 2 + 23 / 16) := by gcongr
  have hp₀_pos_Ico : ∀ s : ℝ, 0 ≤ s → s < T →
      0 < clfMargin diDrift diInput diLyap (vSeq 0 ∘ Sum.inl) (x s) := by
    intro s _ hs
    rw [hp₀_eval s hs.le]
    have hσ : 0 < T - s := sub_pos.mpr hs
    positivity
  have hq₀_pos_all : ∀ s : ℝ, 0 ≤ s →
      0 < cbfMargin diDrift diInput diBarrier id (vSeq 0 ∘ Sum.inl) (x s) := by
    intro s hs
    rw [cbfMargin_apply, bCbf_apply, lieDeriv_diBarrier, lieDerivVec_diBarrier, id_eq,
      diBarrier_apply, huSeq_zero]
    dsimp only [x]
    split_ifs with hle
    · simp only [xPoly, vec2_apply_zero, vec2_apply_one, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      have hid : (2 * (c * (T - s)) + 1) * (-c) +
          (2 * (-(1 / 2) * c * (T - s) ^ 2 - 1 / 2) * (c * (T - s)) +
            ((-(1 / 2) * c * (T - s) ^ 2 - 1 / 2) ^ 2 + (c * (T - s) + 1 / 2) ^ 2 -
              (3 / 10) ^ 2)) =
          (41 / 100 - c - c ^ 2) + c ^ 2 * (T - s - 1) ^ 2 +
            (1 / 2) * c * (T - s) ^ 2 * (1 - 2 * c * (T - s)) +
            (1 / 4) * c ^ 2 * (T - s) ^ 4 := by
        ring
      rw [hid]
      have h1 : (0 : ℝ) < 41 / 100 - c - c ^ 2 := by nlinarith
      have h2 : 0 ≤ c ^ 2 * (T - s - 1) ^ 2 := by positivity
      have hcσ : c * (T - s) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (by linarith) hc_pos.le).trans hcT.le
      have h3 : 0 ≤ (1 / 2 : ℝ) * c * (T - s) ^ 2 * (1 - 2 * c * (T - s)) :=
        mul_nonneg (by positivity) (by linarith)
      have h4 : 0 ≤ (1 / 4 : ℝ) * c ^ 2 * (T - s) ^ 4 := by positivity
      linarith
    · simp only [vec2_apply_zero, vec2_apply_one, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      linarith
  have hp₀_ge_T : ∀ s : ℝ, T ≤ s →
      clfMargin diDrift diInput diLyap (vSeq 0 ∘ Sum.inl) (x s) = 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hgt
    · rw [hp₀_eval T le_rfl, sub_self, mul_zero, zero_mul]
    · rw [clfMargin_apply, lieDeriv_diLyap, lieDerivVec_diLyap]
      simp [x, not_le.mpr hgt]
  have htSucc : ∀ k : ℕ, tSeq (k + 1) = nextEventTime
      (fun s ↦ EventTriggerCondition diDrift diInput diLyap diBarrier id (1 / 10) (1 / 2)
        (x (if k = 0 then 0 else 2 + Real.sqrt 2 + ((k - 1 : ℕ) : ℝ) / 2))
        (vSeq k ∘ Sum.inl)
        (if k = 0 then 0 else 2 + Real.sqrt 2 + ((k - 1 : ℕ) : ℝ) / 2) s (x s))
      (tSeq k) := by
    intro k
    cases k with
    | zero =>
      simp only [tSeq, tReal, ↓reduceIte, Nat.cast_zero, zero_div, add_zero]
      have hset : {s : ℝ | (0 : ℝ) < s ∧ EventTriggerCondition diDrift diInput diLyap diBarrier id
          (1 / 10) (1 / 2) (x 0) (vSeq 0 ∘ Sum.inl) 0 s (x s)} = {s : ℝ | T ≤ s} := by
        ext s
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
          eventTriggerCondition_pos_branch (hp := hp₀_at_zero)]
        constructor
        · rintro ⟨hs0, hp0 | hq0⟩
          · by_contra hlt
            push Not at hlt
            exact (hp₀_pos_Ico s hs0.le hlt).ne' hp0
          · exact absurd hq0 (hq₀_pos_all s hs0.le).ne'
        · exact fun hsT ↦ ⟨by linarith, Or.inl (hp₀_ge_T s hsT)⟩
      rw [nextEventTime_coe]
      dsimp only
      rw [hset]
      have hne : ({s : ℝ | T ≤ s} : Set ℝ).Nonempty := ⟨T, Set.mem_ofPred_eq.mpr le_rfl⟩
      split_ifs
      rw [WithTop.coe_eq_coe]
      exact le_antisymm (le_csInf hne fun _ hs ↦ hs)
        (csInf_le ⟨T, fun _ hs ↦ hs⟩ (Set.mem_ofPred_eq.mpr le_rfl))
    | succ m =>
      simp only [tSeq, tReal, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      let tk : ℝ := T + (m : ℝ) / 2
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have htk_ge : T ≤ tk := by dsimp only [tk]; linarith
      have hx_tk : x tk = vec2 0 0 := hx_eq_zero tk htk_ge
      have hp_not : ¬ (1 / 10 : ℝ) ≤
          clfMargin diDrift diInput diLyap (vSeq (m + 1) ∘ Sum.inl) (x tk) := by
        rw [hx_tk, huSeq_succ, clfMargin_apply, lieDeriv_diLyap, lieDerivVec_diLyap]
        simp only [vec2_apply_zero, vec2_apply_one, dotProduct, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
        norm_num
      have hset : {s : ℝ | tk < s ∧ EventTriggerCondition diDrift diInput diLyap diBarrier id
          (1 / 10) (1 / 2) (x tk) (vSeq (m + 1) ∘ Sum.inl) tk s (x s)} = {tk + 1 / 2} := by
        ext s
        rw [Set.mem_ofPred_eq, Set.mem_singleton_iff,
          eventTriggerCondition_else_branch (hp := hp_not)]
        constructor
        · rintro ⟨hts, hq0 | hsEq⟩
          · exfalso
            rw [hx_eq_zero s (by linarith [htk_ge]), huSeq_succ, cbfMargin_apply, bCbf_apply,
              lieDeriv_diBarrier, lieDerivVec_diBarrier, id_eq, diBarrier_apply] at hq0
            simp only [vec2_apply_zero, vec2_apply_one, dotProduct, Finset.univ_unique,
              Fin.default_eq_zero, Finset.sum_singleton] at hq0
            norm_num at hq0
          · exact hsEq
        · exact fun hsEq ↦ ⟨by linarith, Or.inr hsEq⟩
      change ((T + ((m + 1 : ℕ) : ℝ) / 2 : ℝ) : WithTop ℝ) =
        nextEventTime (fun s ↦ EventTriggerCondition diDrift diInput diLyap diBarrier id
          (1 / 10) (1 / 2) (x tk) (vSeq (m + 1) ∘ Sum.inl) tk s (x s)) (tk : WithTop ℝ)
      rw [nextEventTime_coe]
      dsimp only
      rw [hset]
      have hne : ({tk + 1 / 2} : Set ℝ).Nonempty := Set.singleton_nonempty _
      split_ifs
      rw [WithTop.coe_eq_coe, csInf_singleton]
      push_cast
      ring
  have hvOpt : ∀ k : ℕ, ∀ tₖ : ℝ, tSeq k = (tₖ : WithTop ℝ) →
      Optimization.IsQPPrimalOpt
        (greedyBlockQ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (greedyBlockC (m := 1) 1 0)
        (greedyQPMat diInput diLyap diBarrier (x tₖ))
        (greedyQPRhs diDrift diLyap diBarrier id id (1 / 10) (x tₖ))
        (vSeq k) := by
    intro k tₖ htk
    rw [WithTop.coe_eq_coe] at htk
    subst htk
    cases k with
    | zero =>
      simp only [tReal, vSeq, ↓reduceIte]
      exact hv₀_opt
    | succ m =>
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [hx_eq_zero (tReal (m + 1)) (by simp only [tReal]; linarith)]
      have hu_zero : diGreedyControl (vec2 0 0) = fun _ ↦ (0 : ℝ) := by
        ext j
        fin_cases j
        rw [diGreedyControl_def, diGreedyU_def, bCbf_apply, lieDeriv_diBarrier, id_eq,
          diBarrier_apply]
        simp only [vec2_apply_zero, vec2_apply_one]
        split_ifs <;> norm_num
      have hs_zero : diGreedySlack₁ (vec2 0 0) = bClf diDrift diLyap id (vec2 0 0) := by
        rw [diGreedySlack₁_def, diGreedyU_def, bCbf_apply, lieDeriv_diBarrier, id_eq,
          diBarrier_apply]
        simp only [vec2_apply_zero, vec2_apply_one]
        split_ifs <;> norm_num
      have hv_eq : vSeq (m + 1) =
          Sum.elim (diGreedyControl (vec2 0 0)) ![diGreedySlack₁ (vec2 0 0), 1 / 10] := by
        simp only [vSeq, Nat.succ_ne_zero, ↓reduceIte, hu_zero, hs_zero]
      rw [hv_eq]
      exact isQPPrimalOpt_diGreedyQP hx_zero_dom
  have hvFeas : ∀ k (tₖ : ℝ), tSeq k = (tₖ : WithTop ℝ) →
      Optimization.IsQPFeasible (greedyQPMat diInput diLyap diBarrier (x tₖ))
        (greedyQPRhs diDrift diLyap diBarrier id id (1 / 10) (x tₖ)) (vSeq k) :=
    fun k tₖ htk ↦ (hvOpt k tₖ htk).feasible
  have hxOde : ∀ k (tₖ tNext : ℝ), tSeq k = (tₖ : WithTop ℝ) → tSeq (k + 1) = (tNext : WithTop ℝ) →
      ∀ s ∈ Set.Icc tₖ tNext,
        HasDerivWithinAt x (ODE.controlAffineField diDrift diInput (vSeq k ∘ Sum.inl) (x s))
          (Set.Icc tₖ tNext) s := by
    intro k tₖ tNext htk htNext s hs
    rw [WithTop.coe_eq_coe] at htk htNext
    subst htk htNext
    cases k with
    | zero =>
      simp only [tReal, Nat.cast_zero, zero_div, add_zero] at hs ⊢
      have hcongr : ∀ τ ∈ Set.Icc (0 : ℝ) T, x τ = xPoly τ := fun τ hτ ↦ by
        simp only [x, hτ.2, ↓reduceIte]
      have hderiv := (hxPoly_deriv s).hasDerivWithinAt.congr hcongr (hcongr s hs)
      convert hderiv using 1
      ext i
      fin_cases i <;>
        simp [ODE.controlAffineField_apply, x, hs.2, xPoly, huSeq_zero]
    | succ m =>
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have htk_ge : T ≤ tReal (m + 1) := by simp only [tReal]; linarith
      have hcongr : ∀ τ ∈ Set.Icc (tReal (m + 1)) (tReal (m + 2)), x τ = vec2 0 0 :=
        fun τ hτ ↦ hx_eq_zero τ (le_trans htk_ge hτ.1)
      have hconst := (hasDerivWithinAt_const s (Set.Icc (tReal (m + 1)) (tReal (m + 2)))
        (vec2 0 0)).congr hcongr (hcongr s hs)
      convert hconst using 1
      ext i
      fin_cases i <;>
        simp [ODE.controlAffineField_apply, hcongr s hs, huSeq_succ]
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    if k = 0 then x 0 else vec2 0 0
  have hxSeq : ∀ k : ℕ, xSeq k ∈ diDomain := fun k ↦ by
    dsimp only [xSeq]
    split_ifs
    · exact hx0_dom
    · exact hx_zero_dom
  let B := diEventTriggerLipschitzBounds xSeq hxSeq
  have huEq : ∀ k : ℕ, diGreedyControl (xSeq k) = vSeq k ∘ Sum.inl := fun k ↦ by
    cases k with
    | zero =>
      ext j
      simp [xSeq, vSeq, v₀, hx0_eq]
    | succ m =>
      ext j
      fin_cases j
      simp only [xSeq, Nat.succ_ne_zero, ↓reduceIte, huSeq_succ]
      rw [diGreedyControl_def, diGreedyU_def, bCbf_apply, lieDeriv_diBarrier, id_eq,
        diBarrier_apply]
      simp only [vec2_apply_zero, vec2_apply_one]
      split_ifs <;> norm_num
  have htSucc' : ∀ k : ℕ, ∀ tₖ : ℝ, tSeq k = (tₖ : WithTop ℝ) →
      tSeq (k + 1) = nextEventTime
        (fun s ↦ EventTriggerCondition diDrift diInput diLyap diBarrier id (1 / 10) (1 / 2)
          (x tₖ) (vSeq k ∘ Sum.inl) tₖ s (x s))
        (tₖ : WithTop ℝ) := by
    intro k tₖ htk
    rw [WithTop.coe_eq_coe] at htk
    subst htk
    cases k with
    | zero => simpa [tSeq, tReal] using htSucc 0
    | succ m => simpa [tSeq, tReal, T, r₂] using htSucc (m + 1)
  let τStar : ℝ := mietLowerBound (1 / 10) (1 / 10) (1 / 2) B.velBound B.lipClf B.lipCbf
  have hmiet := mietLowerBound_le_eventTime_succ_sub B
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (0 : ℝ) < 1 / 2)
    x vSeq huEq tSeq rfl (fun _ htop ↦ by cases htop)
    (fun k tₖ htk ↦ by
      simpa [← huEq k] using htSucc' k tₖ htk)
    hvFeas hx_cont.continuousOn hx_dom
    (fun k tₖ tNext htk htNext s hs ↦ (huEq k).symm ▸ hxOde k tₖ tNext htk htNext s hs)
  refine ⟨x, vSeq, tSeq, τStar, hx0_safe, hx0_ne, hx_cont.continuousOn, hx_dom, hvOpt, hxOde,
    hmiet.1, rfl, ?_, htSucc', hmiet.2.1, hmiet.2.2⟩
  simp [tSeq, tReal, T, r₂]

/-- Closed-loop trajectory witness for self-triggered control and digital implementation on the
double integrator starting at `x₀ = vec2 2 1 ∈ safeSet diBarrier diDomain`:
1. Constructs the closed-loop trajectory `x(t) = vec2 (2 + t - (731 / 600) t²) (1 - (731 / 300) t)`
   under the unique greedy QP control `u₀ = diGreedyControl (vec2 2 1) = -731 / 300`.
2. Obtains the unique implicit velocity-horizon fixed point `(Γ₀, M₀)` via
   `Papers.«arxiv-2302.12435».existsUnique_selfTriggered_fixedPoint` with `0 < Γ₀ ≤ 1 / 4` and
   `M₀ = √(1 + (731 / 300)²)`.
3. Verifies `0 + Γ₀ ∈ Papers.«arxiv-2302.12435».repairedAdmissibleHorizonSet` via
   `Papers.«arxiv-2302.12435».selfTriggeredStep_mem_repairedAdmissibleHorizonSet` and
   `Γ₀ ≤ sSup (Papers.«arxiv-2302.12435».repairedAdmissibleHorizonSet ...) - 0`.
4. Verifies positive digital step count `1 ≤ digitalStepCount 20 pS qS` and bounded digital
   self-triggered horizon `1 / 5 ≤ digitalSelfTriggeredMap 0 (1 / 5) 20 pS qS ≤ 4` for the
   benchmark sampling parameters `Δ = 1 / 5`, `τ_min = 0`, `τ_max = 4`. -/
theorem exists_doubleIntegrator_selfTriggered_witness :
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin 2))
      (v₀ : Fin 1 ⊕ Fin 2 → ℝ)
      (Γ₀ M₀ : ℝ),
      x 0 = vec2 2 1 ∧
      x 0 ∈ safeSet diBarrier diDomain ∧
      Optimization.IsQPPrimalOpt
        (greedyBlockQ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (greedyBlockC (m := 1) 1 0)
        (greedyQPMat diInput diLyap diBarrier (x 0))
        (greedyQPRhs diDrift diLyap diBarrier id id (1 / 10) (x 0))
        v₀ ∧
      (∀ t : ℝ, HasDerivAt x (ODE.controlAffineField diDrift diInput (v₀ ∘ Sum.inl) (x t)) t) ∧
      0 < Γ₀ ∧ Γ₀ ≤ 1 / 4 ∧ 0 < M₀ ∧
      M₀ = localVelSup diDrift diInput (v₀ ∘ Sum.inl) x 0 Γ₀ ∧
      Γ₀ = selfTriggeredStep (1 / 10) (1 / 10) (1 / 2) 3630 2441 M₀
        (clfMargin diDrift diInput diLyap (v₀ ∘ Sum.inl) (x 0)) ∧
      0 + Γ₀ ∈ repairedAdmissibleHorizonSet diDrift diInput diLyap diBarrier id (1 / 10) (1 / 2)
        x 0 (v₀ ∘ Sum.inl) ∧
      Γ₀ ≤ sSup (repairedAdmissibleHorizonSet diDrift diInput diLyap diBarrier id (1 / 10) (1 / 2)
        x 0 (v₀ ∘ Sum.inl)) - 0 ∧
      (let pS := digitalSampleP diDrift diInput diLyap (v₀ ∘ Sum.inl) x 0 (1 / 5)
       let qS := digitalSampleQ diDrift diInput diBarrier id (v₀ ∘ Sum.inl) x 0 (1 / 5)
       1 ≤ digitalStepCount 20 pS qS ∧
       1 / 5 ≤ digitalSelfTriggeredMap 0 (1 / 5) 20 pS qS ∧
       digitalSelfTriggeredMap 0 (1 / 5) 20 pS qS ≤ 4) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := vec2 2 1
  let u₀ : Fin 1 → ℝ := diGreedyControl x₀
  let v₀ : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim u₀ ![diGreedySlack₁ x₀, 1 / 10]
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    vec2 (2 + t - (731 / 600) * t ^ 2) (1 - (731 / 300) * t)
  have hx0 : x 0 = x₀ := by
    ext i
    fin_cases i <;> simp [x, x₀]
  have hu0_eq : u₀ = fun _ ↦ -(731 / 300 : ℝ) := by
    ext j
    fin_cases j
    dsimp only [u₀, x₀]
    rw [diGreedyControl_def, diGreedyU_def, bCbf_apply, lieDeriv_diBarrier, id_eq, diBarrier_apply]
    simp only [vec2_apply_zero, vec2_apply_one]
    split_ifs <;> norm_num
  have hx_dom_Icc : ∀ τ ∈ Set.Icc (0 : ℝ) (1 / 4), x τ ∈ diDomain := by
    intro τ hτ
    rw [mem_diDomain_iff, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    have hx0_lo : (2 : ℝ) ≤ x τ 0 := by simp only [x, vec2_apply_zero]; nlinarith [hτ.1, hτ.2]
    have hx0_hi : x τ 0 ≤ 9 / 4 := by
      simp only [x, vec2_apply_zero]; nlinarith [hτ.1, hτ.2, sq_nonneg τ]
    have hx1_lo : (469 / 1200 : ℝ) ≤ x τ 1 := by simp only [x, vec2_apply_one]; linarith [hτ.2]
    have hx1_hi : x τ 1 ≤ 1 := by simp only [x, vec2_apply_one]; linarith [hτ.1]
    refine ⟨?_, Or.inl ?_⟩
    · have hsq : ‖x τ 0‖ ^ 2 + ‖x τ 1‖ ^ 2 ≤ 5 ^ 2 := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        nlinarith
      calc
        Real.sqrt (‖x τ 0‖ ^ 2 + ‖x τ 1‖ ^ 2) ≤ Real.sqrt (5 ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 5 := Real.sqrt_sq (by norm_num)
    · exact (by linarith : (1 / 10 : ℝ) ≤ 2 * x τ 1 + 1).trans (le_abs_self _)
  have hx₀_dom : x₀ ∈ diDomain := hx0 ▸ hx_dom_Icc 0 ⟨le_rfl, by norm_num⟩
  have hx₀_safe : x 0 ∈ safeSet diBarrier diDomain := by
    refine ⟨hx0.symm ▸ hx₀_dom, ?_⟩
    rw [hx0, diBarrier_apply, vec2_apply_zero, vec2_apply_one]
    norm_num
  have hv₀_opt : Optimization.IsQPPrimalOpt
      (greedyBlockQ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (greedyBlockC (m := 1) 1 0)
      (greedyQPMat diInput diLyap diBarrier (x 0))
      (greedyQPRhs diDrift diLyap diBarrier id id (1 / 10) (x 0))
      v₀ := by
    rw [hx0]
    exact isQPPrimalOpt_diGreedyQP hx₀_dom
  have hx_deriv :
      ∀ t : ℝ, HasDerivAt x (ODE.controlAffineField diDrift diInput (v₀ ∘ Sum.inl) (x t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 + s - (731 / 600) * s ^ 2) (1 - (731 / 300) * t) t := by
      have ha := (hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_id' t)
      have hb := (hasDerivAt_pow 2 t).const_mul (731 / 600 : ℝ)
      convert ha.sub hb using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - (731 / 300) * s) (-(731 / 300 : ℝ)) t := by
      have ha := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul (731 / 300 : ℝ))
      convert ha using 1
      ring
    have hd := hasDerivAt_vec2 h1 h2
    convert hd using 1
    ext i
    fin_cases i <;> simp [ODE.controlAffineField_apply, x, v₀, u₀, hu0_eq]
  have hv₀_ge_one : (1 : ℝ) ≤ ‖ODE.controlAffineField diDrift diInput (v₀ ∘ Sum.inl) (x 0)‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : (1 : ℝ) ^ 2 ≤
        ‖ODE.controlAffineField diDrift diInput (v₀ ∘ Sum.inl) (x 0) 0‖ ^ 2 +
        ‖ODE.controlAffineField diDrift diInput (v₀ ∘ Sum.inl) (x 0) 1‖ ^ 2 := by
      simp [ODE.controlAffineField_apply, x, v₀, u₀, hu0_eq]; norm_num
    exact (by norm_num : (1 : ℝ) = Real.sqrt ((1 : ℝ) ^ 2)).trans_le (Real.sqrt_le_sqrt hsq)
  have hv₀_pos : 0 < ‖ODE.controlAffineField diDrift diInput (v₀ ∘ Sum.inl) (x 0)‖ :=
    lt_of_lt_of_le zero_lt_one hv₀_ge_one
  have hv_cont_all : Continuous
      (fun τ ↦ ‖ODE.controlAffineField diDrift diInput (v₀ ∘ Sum.inl) (x τ)‖) := by
    have heq : (fun τ ↦ ‖ODE.controlAffineField diDrift diInput (v₀ ∘ Sum.inl) (x τ)‖) =
        fun τ ↦ ‖vec2 (1 - (731 / 300 : ℝ) * τ) (-(731 / 300 : ℝ))‖ := by
      ext τ; congr 1; ext i
      fin_cases i <;> simp [ODE.controlAffineField_apply, x, v₀, u₀, hu0_eq]
    rw [heq]
    have hcont : Continuous (fun τ : ℝ ↦ vec2 (1 - (731 / 300 : ℝ) * τ) (-(731 / 300 : ℝ))) := by
      rw [continuous_iff_continuousAt]
      intro τ
      have ha : HasDerivAt (fun s : ℝ ↦ 1 - (731 / 300) * s) (-(731 / 300 : ℝ)) τ := by
        have h := (hasDerivAt_const τ (1 : ℝ)).sub
          ((hasDerivAt_id' τ).const_mul (731 / 300 : ℝ))
        convert h using 1; ring
      exact (hasDerivAt_vec2 ha (hasDerivAt_const τ (-(731 / 300 : ℝ)))).continuousAt
    exact hcont.norm
  have hv₀_cont : ContinuousOn
      (fun τ ↦ ‖ODE.controlAffineField diDrift diInput (v₀ ∘ Sum.inl) (x τ)‖)
      (Set.Icc 0 (0 + selfTriggeredStep (1 / 10) (1 / 10) (1 / 2) 3630 2441
        ‖ODE.controlAffineField diDrift diInput (v₀ ∘ Sum.inl) (x 0)‖
        (clfMargin diDrift diInput diLyap (v₀ ∘ Sum.inl) (x 0)))) :=
    hv_cont_all.continuousOn
  obtain ⟨⟨Γ₀, M₀⟩, ⟨hΓ₀_pos, hM₀_pos, hM₀_eq, hΓ₀_eq⟩, _⟩ :=
    existsUnique_selfTriggered_fixedPoint diDrift diInput (v₀ ∘ Sum.inl) x 0
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 3630)
      (by norm_num : (0 : ℝ) < 2441)
      (clfMargin diDrift diInput diLyap (v₀ ∘ Sum.inl) (x 0)) hv₀_pos hv₀_cont
  dsimp only at hΓ₀_pos hM₀_pos hM₀_eq hΓ₀_eq
  have hM₀_ge_one : (1 : ℝ) ≤ M₀ := by
    have hbdd : BddAbove
        ((fun τ ↦ ‖ODE.controlAffineField diDrift diInput (v₀ ∘ Sum.inl) (x τ)‖) ''
          Set.Ico 0 (0 + Γ₀)) :=
      (isCompact_Icc.image_of_continuousOn hv_cont_all.continuousOn).bddAbove.mono
        (Set.image_mono Set.Ico_subset_Icc_self)
    rw [hM₀_eq, localVelSup_def]
    exact hv₀_ge_one.trans (le_csSup hbdd ⟨0, ⟨le_rfl, by linarith⟩, rfl⟩)
  have hΓ₀_le : Γ₀ ≤ 1 / 4 := by
    rw [hΓ₀_eq, selfTriggeredStep_def]
    split_ifs
    · have h1 : (1 / 10 : ℝ) / (3630 * M₀) ≤ (1 / 10 : ℝ) / (3630 * 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      exact (min_le_left _ _).trans (by linarith)
    · have h1 : (1 / 10 : ℝ) / (2441 * M₀) ≤ (1 / 10 : ℝ) / (2441 * 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      exact (min_le_left _ _).trans (by linarith)
  let B := diEventTriggerLipschitzBounds (fun _ ↦ x₀) (fun _ ↦ hx₀_dom)
  have huEq : (fun _ : ℕ ↦ diGreedyControl x₀) 0 = v₀ ∘ Sum.inl := rfl
  have hmem_rep : 0 + Γ₀ ∈ repairedAdmissibleHorizonSet diDrift diInput diLyap diBarrier id
      (1 / 10) (1 / 2) x 0 (v₀ ∘ Sum.inl) :=
    selfTriggeredStep_mem_repairedAdmissibleHorizonSet B (by norm_num) (by norm_num)
      (by norm_num) 0 huEq hM₀_pos hΓ₀_eq hM₀_eq hv₀_opt.feasible
      (fun τ hτ ↦ hx_dom_Icc τ ⟨hτ.1, by linarith [hτ.2]⟩)
      (fun τ _ ↦ (hx_deriv τ).hasDerivWithinAt)
  have hp₀_ge : (1 / 10 : ℝ) ≤ clfMargin diDrift diInput diLyap (v₀ ∘ Sum.inl) (x 0) := by
    rw [clfMargin_apply, lieDeriv_diLyap, lieDerivVec_diLyap]
    simp only [v₀, u₀, hu0_eq, Sum.elim_comp_inl, x, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, add_zero, vec2_apply_zero, vec2_apply_one,
      dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    norm_num
  have hbdd_rep : BddAbove (repairedAdmissibleHorizonSet diDrift diInput diLyap diBarrier id
      (1 / 10) (1 / 2) x 0 (v₀ ∘ Sum.inl)) := by
    refine ⟨3, fun t ht ↦ ?_⟩
    simp only [repairedAdmissibleHorizonSet_def, Set.mem_ofPred_eq, hp₀_ge, ↓reduceIte] at ht
    by_contra hgt
    push Not at hgt
    have h3 := (ht.2 3 ⟨by norm_num, hgt.le⟩).1
    rw [clfMargin_apply, lieDeriv_diLyap, lieDerivVec_diLyap] at h3
    simp only [v₀, u₀, hu0_eq, Sum.elim_comp_inl, x, vec2_apply_zero, vec2_apply_one,
      dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at h3
    norm_num at h3
  have hsup_le : Γ₀ ≤ sSup (repairedAdmissibleHorizonSet diDrift diInput diLyap diBarrier id
      (1 / 10) (1 / 2) x 0 (v₀ ∘ Sum.inl)) - 0 :=
    selfTriggeredStep_le_repaired_real_sup B (by norm_num) (by norm_num) (by norm_num) 0
      huEq hM₀_pos hΓ₀_eq hM₀_eq hv₀_opt.feasible
      (fun τ hτ ↦ hx_dom_Icc τ ⟨hτ.1, by linarith [hτ.2]⟩)
      (fun τ _ ↦ (hx_deriv τ).hasDerivWithinAt) hbdd_rep
  refine ⟨x, v₀, Γ₀, M₀, hx0, hx₀_safe, hv₀_opt, hx_deriv, hΓ₀_pos, hΓ₀_le, hM₀_pos,
    hM₀_eq, hΓ₀_eq, hmem_rep, hsup_le, ?_⟩
  dsimp only
  let pS := digitalSampleP diDrift diInput diLyap (v₀ ∘ Sum.inl) x 0 (1 / 5)
  let qS := digitalSampleQ diDrift diInput diBarrier id (v₀ ∘ Sum.inl) x 0 (1 / 5)
  have hn_ge : 1 ≤ digitalStepCount 20 pS qS := by
    refine le_digitalStepCount_of_forall (by decide) fun m hm ↦ ?_
    have hm1 : m = 1 := by simp only [Finset.mem_Icc] at hm; omega
    subst hm1
    refine ⟨?_, ?_⟩
    · dsimp only [pS]
      rw [digitalSampleP_def, clfMargin_apply, lieDeriv_diLyap, lieDerivVec_diLyap]
      simp only [v₀, u₀, hu0_eq, Sum.elim_comp_inl, x, Nat.cast_one, one_mul, zero_add,
        vec2_apply_zero, vec2_apply_one, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Fin.isValue, Finset.sum_singleton]
      norm_num
    · dsimp only [qS]
      rw [digitalSampleQ_def, cbfMargin_apply, bCbf_apply, lieDeriv_diBarrier,
        lieDerivVec_diBarrier, id_eq, diBarrier_apply]
      simp only [v₀, u₀, hu0_eq, Sum.elim_comp_inl, x, Nat.cast_one, one_mul, zero_add,
        vec2_apply_zero, vec2_apply_one, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Fin.isValue, Finset.sum_singleton]
      norm_num
  have hdig_lo : (1 / 5 : ℝ) ≤ digitalSelfTriggeredMap 0 (1 / 5) 20 pS qS := by
    rw [digitalSelfTriggeredMap_def]
    have hn_cast : (1 : ℝ) ≤ (digitalStepCount 20 pS qS : ℝ) := Nat.one_le_cast.mpr hn_ge
    exact le_trans (by linarith) (le_max_right _ _)
  have hdig_hi : digitalSelfTriggeredMap 0 (1 / 5) 20 pS qS ≤ 4 := by
    have hfl : Nat.floor ((4 : ℝ) / (1 / 5 : ℝ)) = 20 := by
      have h20 : (4 : ℝ) / (1 / 5 : ℝ) = ((20 : ℕ) : ℝ) := by norm_num
      rw [h20, Nat.floor_natCast]
    have hbds := digitalSelfTriggeredMap_bounds (by norm_num : (0 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) < 1 / 5) pS qS
    rw [hfl] at hbds
    exact hbds.2.1
  exact ⟨hn_ge, hdig_lo, hdig_hi⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2302_12435
