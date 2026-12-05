module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13171.EquidistantEuler

/-!
# Adaptive Path-Independent Step-Size Control in $\chi_{noneq}^{\bar{M}}$ (Section 4.2)

This module formalizes Section 4.2 (`\label{sec:step_size}`, Fact 1 `\label{fact:stepsize}`, and
equations `(27)`–`(38)`) of Łukasz Stępień, *Adaptive step-size control for global approximation of
SDEs driven by countably dimensional Wiener process* (`arXiv:2303.13171v1`, submitted 2023-03-23)
under standard Lean axioms:

1. **Step-size control sequence (`IsStepControlSeq`)**: formalizes condition `(27)`
   (`\label{eq:varepsilon_prop}`: $\varepsilon_n > 0$ non-increasing with $\varepsilon_n \to 0$ and
   $(n \varepsilon_n^2)^{-1} \to 0$) and proves concrete power-law instances
   `isStepControlSeq_rpow` and `isStepControlSeq_defaultStepControlSeq` ($\varepsilon_n =
   (n + 1)^{-1/4}$, matching Section 5.2).
2. **Adaptive deterministic mesh and Fact 1**: defines the recursive
   step-size sequence `adaptiveRawGrid`, proves finite termination at or
   past $T$, defines `adaptiveSteps` ($k_n^*$) and the clamped `TimePartition T`
   `adaptivePartition` ($\Delta_n^*$), constructs `adaptiveEulerMethod`
   ($X_{M_n^*, k_n^*}^* \in \chi_{noneq}$), and proves Fact 1 (a), (b), and (c) (`fact_stepsize`).
3. **Exact asymptotic error limit and optimality**: proves the
   auxiliary sum bounds `(29)`–`(37)` for $\widetilde{S}_{M_n^*, n}^l$ and $\hat{S}_{M_n^*, n}^l$,
   establishes $\lim_{n \to \infty} (k_n^*)^{1/2} \|X - X_{M_n^*, k_n^*}^*\|_2 =
   \mathcal{C}_{noneq}$ (`step_cnoneq_limit_1`), and proves asymptotic optimality
   `adaptiveEulerMethod_asympEq` (`main.tex:682`) in $\chi_{noneq}^{\bar{M}}$.

## Main declarations

* `Papers.arxiv_2303_13171.IsStepControlSeq`,
  `Papers.arxiv_2303_13171.defaultStepControlSeq`,
  `Papers.arxiv_2303_13171.isStepControlSeq_rpow`,
  `Papers.arxiv_2303_13171.isStepControlSeq_defaultStepControlSeq`
* `Papers.arxiv_2303_13171.adaptiveRawGrid`,
  `Papers.arxiv_2303_13171.adaptiveSteps`,
  `Papers.arxiv_2303_13171.adaptivePartition`,
  `Papers.arxiv_2303_13171.adaptiveEulerMethod`,
  `Papers.arxiv_2303_13171.fact_stepsize`
* `Papers.arxiv_2303_13171.adaptiveSumTilde`,
  `Papers.arxiv_2303_13171.adaptiveSumHat`,
  `Papers.arxiv_2303_13171.step_sum1_integral`,
  `Papers.arxiv_2303_13171.step_limit_square`,
  `Papers.arxiv_2303_13171.step_cnoneq_limit_1`,
  `Papers.arxiv_2303_13171.adaptiveEulerMethod_asympEq`

## Source correspondence

* `main.tex` (`arXiv:2303.13171v1`, lines 539–685):
  * `\label{eq:varepsilon_prop}`: `IsStepControlSeq`.
  * `\label{eq:step_size}`, `\label{eq:stepsize_vs_conditional}`:
    `adaptiveRawGrid`, `adaptiveSteps`, `adaptivePartition`, `adaptiveEulerMethod`.
  * Fact 1: `fact_stepsize`.
  * `\label{eq:stepsize_s_star_def}`–`\label{eq:step_limit_square}`:
    `adaptiveSumTilde`, `adaptiveSumHat`, `step_sum1_integral`, `step_limit_square`.
  * `\label{eq:step_limit_change}`–`\label{eq:step_cnoneq_limit_1}`:
    `step_limit_change`, `step_cnoneq_limit_1`, `adaptiveEulerMethod_asympEq`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_13171

/-! ### Section 1: Step-size control parameter sequence -/

section StepControlSeq

/-- Condition `(27)` (`\label{eq:varepsilon_prop}`, `main.tex:544-547`): a positive non-increasing
sequence `ε : ℕ → ℝ` satisfying `ε n → 0` and `1 / (n * (ε n)^2) → 0` as `n → +∞`. -/
def IsStepControlSeq (ε : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < ε n) ∧ Antitone ε ∧ Tendsto ε atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) * (ε n) ^ 2)) atTop (𝓝 0)

/-- Characterization of `IsStepControlSeq`. -/
@[simp, grind =]
theorem isStepControlSeq_iff {ε : ℕ → ℝ} :
    IsStepControlSeq ε ↔
      (∀ n : ℕ, 0 < ε n) ∧ Antitone ε ∧ Tendsto ε atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) * (ε n) ^ 2)) atTop (𝓝 0) :=
  Iff.rfl

/-- Power-law step-size control sequences `ε n = (n + 1)^(-p)` satisfy `IsStepControlSeq` for every
`p ∈ (0, 1 / 2)`. -/
theorem isStepControlSeq_rpow {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    IsStepControlSeq (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) := by
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ⟨fun n ↦ Real.rpow_pos_of_pos (by positivity) _, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    rw [Real.rpow_neg hi_pos.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hi_pos p) (Real.rpow_le_rpow hi_pos.le hij' hp0.le)
  · exact (tendsto_rpow_neg_atTop hp0).comp htop
  · have h2p : 0 < 1 - 2 * p := by linarith
    have hdom : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1) ^ (-(1 - 2 * p))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop h2p).comp htop).const_mul 2
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn_ge : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hsq : (((n : ℝ) + 1) ^ (-p)) ^ 2 = ((n : ℝ) + 1) ^ (-(2 * p)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le]
        congr 1; push_cast; ring
      rw [hsq]
      have hden_ge : (((n : ℝ) + 1) / 2) * ((n : ℝ) + 1) ^ (-(2 * p)) ≤
          (n : ℝ) * ((n : ℝ) + 1) ^ (-(2 * p)) :=
        mul_le_mul_of_nonneg_right hn_ge (Real.rpow_nonneg hn1_pos.le _)
      have hden_pos : 0 < (((n : ℝ) + 1) / 2) * ((n : ℝ) + 1) ^ (-(2 * p)) :=
        mul_pos (by positivity) (Real.rpow_pos_of_pos hn1_pos _)
      calc 1 / ((n : ℝ) * ((n : ℝ) + 1) ^ (-(2 * p)))
          ≤ 1 / ((((n : ℝ) + 1) / 2) * ((n : ℝ) + 1) ^ (-(2 * p))) :=
            one_div_le_one_div_of_le hden_pos hden_ge
        _ = 2 * (((n : ℝ) + 1) ^ (-1 : ℝ) * ((n : ℝ) + 1) ^ (2 * p)) := by
            rw [Real.rpow_neg_one, Real.rpow_neg hn1_pos.le]
            field_simp [hn1_pos.ne']
        _ = 2 * ((n : ℝ) + 1) ^ (-(1 - 2 * p)) := by
            rw [← Real.rpow_add hn1_pos]
            congr 2; ring

/-- Canonical step-size control sequence $\varepsilon_n = (n + 1)^{-1/4}$ (`main.tex:880`). -/
noncomputable def defaultStepControlSeq (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))

/-- `defaultStepControlSeq` satisfies `IsStepControlSeq`. -/
theorem isStepControlSeq_defaultStepControlSeq : IsStepControlSeq defaultStepControlSeq :=
  isStepControlSeq_rpow (by norm_num) (by norm_num)

/-- Under `IsStepControlSeq ε`, eventually `Real.sqrt n ≤ n * ε n`. -/
theorem eventually_sqrt_le_mul_of_isStepControlSeq {ε : ℕ → ℝ} (hε : IsStepControlSeq ε) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) ≤ (n : ℝ) * ε n := by
  have hev := hε.2.2.2.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hev, eventually_ge_atTop 1] with n hlt hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hε_pos : 0 < ε n := hε.1 n
  have hden_pos : 0 < (n : ℝ) * (ε n) ^ 2 := by positivity
  have h1 : 1 < (n : ℝ) * (ε n) ^ 2 := (div_lt_one hden_pos).mp hlt
  have hsq : (n : ℝ) ≤ ((n : ℝ) * ε n) ^ 2 := by nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- Under `IsStepControlSeq ε`, `(n * ε n)⁻¹ → 0` as `n → +∞`. -/
theorem tendsto_inv_mul_of_isStepControlSeq {ε : ℕ → ℝ} (hε : IsStepControlSeq ε) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * ε n)⁻¹) atTop (𝓝 0) := by
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.sqrt x) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max 0 b ^ 2, fun x hx ↦ ?_⟩
      calc b ≤ max 0 b := le_max_right 0 b
        _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    exact h1.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp hsqrt_top)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have : 0 < ε n := hε.1 n
    positivity
  · filter_upwards [eventually_sqrt_le_mul_of_isStepControlSeq hε, eventually_ge_atTop 1]
      with n hle hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact inv_anti₀ (Real.sqrt_pos.mpr hn_pos) hle

end StepControlSeq

/-! ### Section 2: Adaptive mesh `\hat{\Delta}_n`, `\Delta_n^*`, and Fact 1 -/

section AdaptiveMesh

/-- Unclamped adaptive mesh nodes `\hat{t}_{j, n}` (`\label{eq:step_size}`, `main.tex:549-551`),
using `max 1 n` so the recursion is well-defined at `n = 0` and coincides identically with `(28)`
for every `n ≥ 1`. -/
noncomputable def adaptiveRawGrid (T : ℝ) (σ : ℝ → SeqL2) (M : ℕ → ℕ) (ε : ℕ → ℝ) (n : ℕ) :
    ℕ → ℝ
  | 0 => 0
  | j + 1 =>
      let t_prev := adaptiveRawGrid T σ M ε n j
      t_prev + T / (((max 1 n : ℕ) : ℝ) * max (ε n) ‖projL2 (M n) (σ t_prev)‖)

/-- Initial node `adaptiveRawGrid T σ M ε n 0 = 0`. -/
@[simp, grind =]
theorem adaptiveRawGrid_zero (T : ℝ) (σ : ℝ → SeqL2) (M : ℕ → ℕ) (ε : ℕ → ℝ) (n : ℕ) :
    adaptiveRawGrid T σ M ε n 0 = 0 := by
  rw [adaptiveRawGrid]

/-- One-step recursion for `adaptiveRawGrid`. -/
theorem adaptiveRawGrid_succ (T : ℝ) (σ : ℝ → SeqL2) (M : ℕ → ℕ) (ε : ℕ → ℝ) (n j : ℕ) :
    adaptiveRawGrid T σ M ε n (j + 1) =
      adaptiveRawGrid T σ M ε n j +
        T / (((max 1 n : ℕ) : ℝ) *
          max (ε n) ‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n j))‖) := by
  rw [adaptiveRawGrid]

private lemma adaptiveRawGrid_step_pos {T : ℝ} (hT : 0 < T) (σ : ℝ → SeqL2) (M : ℕ → ℕ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (n j : ℕ) :
    0 < adaptiveRawGrid T σ M ε n (j + 1) - adaptiveRawGrid T σ M ε n j := by
  rw [adaptiveRawGrid_succ]
  have hmax : 0 < max (ε n) ‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n j))‖ :=
    (hε n).trans_le (le_max_left _ _)
  have hn : (0 : ℝ) < ((max 1 n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_left 1 n))
  linarith [div_pos hT (mul_pos hn hmax)]

private lemma adaptiveRawGrid_strictMono {T : ℝ} (hT : 0 < T) (σ : ℝ → SeqL2) (M : ℕ → ℕ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (n : ℕ) :
    StrictMono (adaptiveRawGrid T σ M ε n) :=
  strictMono_nat_of_lt_succ fun j ↦ sub_pos.mp (adaptiveRawGrid_step_pos hT σ M hε n j)

private lemma adaptiveRawGrid_nonneg {T : ℝ} (hT : 0 < T) (σ : ℝ → SeqL2) (M : ℕ → ℕ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (n j : ℕ) :
    0 ≤ adaptiveRawGrid T σ M ε n j := by
  rw [← adaptiveRawGrid_zero T σ M ε n]
  exact (adaptiveRawGrid_strictMono hT σ M hε n).monotone (Nat.zero_le j)

private lemma adaptiveRawGrid_step_le {T : ℝ} (hT : 0 < T) (σ : ℝ → SeqL2) (M : ℕ → ℕ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (n j : ℕ) :
    adaptiveRawGrid T σ M ε n (j + 1) - adaptiveRawGrid T σ M ε n j ≤
      T / (((max 1 n : ℕ) : ℝ) * ε n) := by
  rw [adaptiveRawGrid_succ, add_sub_cancel_left]
  have hn : (0 : ℝ) < ((max 1 n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_left 1 n))
  exact div_le_div_of_nonneg_left hT.le (mul_pos hn (hε n))
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hn.le)

private lemma adaptiveRawGrid_le_mul {T : ℝ} (hT : 0 < T) (σ : ℝ → SeqL2) (M : ℕ → ℕ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (n j : ℕ) :
    adaptiveRawGrid T σ M ε n j ≤ (j : ℝ) * (T / (((max 1 n : ℕ) : ℝ) * ε n)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := adaptiveRawGrid_step_le hT σ M hε n j
    rw [Nat.cast_add, Nat.cast_one]
    linarith

/-- Finite termination of the adaptive step-size recursion: for every `n`, some iterate reaches or
exceeds `T` (`main.tex:581-586`). -/
theorem exists_adaptiveRawGrid_ge_T {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) (M : ℕ → ℕ) {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (n : ℕ) :
    ∃ j : ℕ, T ≤ adaptiveRawGrid T σ M ε n j := by
  by_contra hall
  push Not at hall
  have hT := hσ.pos_T
  let B : ℝ := ε 0 + C₂ * (1 + T)
  have hB_pos : 0 < B := by dsimp [B]; positivity [hε.1 0, hσ.pos_C₂, hT]
  have hn_pos : (0 : ℝ) < ((max 1 n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_left 1 n))
  let δ_min : ℝ := T / (((max 1 n : ℕ) : ℝ) * B)
  have hδ_pos : 0 < δ_min := div_pos hT (mul_pos hn_pos hB_pos)
  have hstep_ge (j : ℕ) :
      δ_min ≤ adaptiveRawGrid T σ M ε n (j + 1) - adaptiveRawGrid T σ M ε n j := by
    have hj_icc : adaptiveRawGrid T σ M ε n j ∈ Icc 0 T :=
      ⟨adaptiveRawGrid_nonneg hT σ M hε.1 n j, (hall j).le⟩
    have hnorm_le : ‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n j))‖ ≤ C₂ * (1 + T) :=
      (norm_projL2_le _ _).trans (hσ.norm_le hj_icc)
    have hε_le : ε n ≤ ε 0 := hε.2.1 (Nat.zero_le n)
    have hc2_nn : 0 ≤ C₂ * (1 + T) := by positivity [hσ.pos_C₂, hT]
    have hmax_le : max (ε n) ‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n j))‖ ≤ B := by
      dsimp only [B]
      exact max_le (by linarith) (by linarith [hε.1 0])
    have hmax_pos : 0 < max (ε n) ‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n j))‖ :=
      (hε.1 n).trans_le (le_max_left _ _)
    rw [adaptiveRawGrid_succ, add_sub_cancel_left]
    exact div_le_div_of_nonneg_left hT.le (mul_pos hn_pos hmax_pos)
      (mul_le_mul_of_nonneg_left hmax_le hn_pos.le)
  have hlow_j (j : ℕ) : (j : ℝ) * δ_min ≤ adaptiveRawGrid T σ M ε n j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := hstep_ge j
      push_cast
      linarith
  let j₀ : ℕ := ⌈T / δ_min⌉₊ + 1
  have hj₀_gt : T / δ_min < (j₀ : ℝ) := by
    dsimp [j₀]
    push_cast
    linarith [Nat.le_ceil (T / δ_min)]
  have hT_lt : T < adaptiveRawGrid T σ M ε n j₀ :=
    ((div_lt_iff₀ hδ_pos).mp hj₀_gt).trans_le (hlow_j j₀)
  exact (hall j₀).not_ge hT_lt.le

/-- Deterministic adaptive step count $k_n^* = \inf \{j \in \mathbb{N} \mid \hat{t}_{j, n} \ge T\}$
(`main.tex:552`). -/
noncomputable def adaptiveSteps {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_adaptiveRawGrid_ge_T hσ M hε n)

/-- Terminal property `T ≤ adaptiveRawGrid T σ M ε n (adaptiveSteps hσ hε M n)`. -/
theorem le_adaptiveRawGrid_adaptiveSteps {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) (n : ℕ) :
    T ≤ adaptiveRawGrid T σ M ε n (adaptiveSteps hσ hε M n) := by
  classical
  exact Nat.find_spec (exists_adaptiveRawGrid_ge_T hσ M hε n)

/-- Minimality of `adaptiveSteps`: for every `j < adaptiveSteps hσ hε M n`,
`adaptiveRawGrid T σ M ε n j < T`. -/
theorem adaptiveRawGrid_lt_T_of_lt {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) (n : ℕ) {j : ℕ} (hj : j < adaptiveSteps hσ hε M n) :
    adaptiveRawGrid T σ M ε n j < T := by
  classical
  exact not_le.mp (Nat.find_min (exists_adaptiveRawGrid_ge_T hσ M hε n) hj)

/-- Strict positivity `0 < adaptiveSteps hσ hε M n`. -/
theorem adaptiveSteps_pos {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) (n : ℕ) :
    0 < adaptiveSteps hσ hε M n := by
  by_contra h0
  have hz : adaptiveSteps hσ hε M n = 0 := Nat.eq_zero_of_not_pos h0
  have hge := le_adaptiveRawGrid_adaptiveSteps hσ hε M n
  rw [hz, adaptiveRawGrid_zero] at hge
  linarith [hσ.pos_T]

/-- Quantitative lower and upper bounds on `adaptiveSteps` (`main.tex:581-586`):
`max 1 n * ε n ≤ k_n^* ≤ (ε 0 + C₂ * (1 + T) + 1) * max 1 n`. -/
theorem adaptiveSteps_bounds {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) (n : ℕ) :
    (((max 1 n : ℕ) : ℝ) * ε n) ≤ (adaptiveSteps hσ hε M n : ℝ) ∧
      (adaptiveSteps hσ hε M n : ℝ) ≤
        (ε 0 + C₂ * (1 + T) + 1) * ((max 1 n : ℕ) : ℝ) := by
  have hT := hσ.pos_T
  let k := adaptiveSteps hσ hε M n
  have hk_pos : 0 < k := adaptiveSteps_pos hσ hε M n
  have hn_pos : (0 : ℝ) < ((max 1 n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_left 1 n))
  refine ⟨?_, ?_⟩
  · have h1 := (le_adaptiveRawGrid_adaptiveSteps hσ hε M n).trans
      (adaptiveRawGrid_le_mul hT σ M hε.1 n k)
    have hden_pos : 0 < ((max 1 n : ℕ) : ℝ) * ε n := mul_pos hn_pos (hε.1 n)
    have h2 : ((max 1 n : ℕ) : ℝ) * ε n * T ≤ (k : ℝ) * T := by
      have hm := mul_le_mul_of_nonneg_left h1 hden_pos.le
      have hrhs : (((max 1 n : ℕ) : ℝ) * ε n) *
          ((k : ℝ) * (T / (((max 1 n : ℕ) : ℝ) * ε n))) = (k : ℝ) * T := by
        field_simp [hn_pos.ne', (hε.1 n).ne']
      rwa [hrhs] at hm
    exact le_of_mul_le_mul_right h2 hT
  · let B : ℝ := ε 0 + C₂ * (1 + T)
    have hB_pos : 0 < B := by dsimp [B]; positivity [hε.1 0, hσ.pos_C₂, hT]
    let δ_min : ℝ := T / (((max 1 n : ℕ) : ℝ) * B)
    have hδ_pos : 0 < δ_min := div_pos hT (mul_pos hn_pos hB_pos)
    have hstep_ge : ∀ j < k,
        δ_min ≤ adaptiveRawGrid T σ M ε n (j + 1) - adaptiveRawGrid T σ M ε n j := by
      intro j hj
      have hj_icc : adaptiveRawGrid T σ M ε n j ∈ Icc 0 T :=
        ⟨adaptiveRawGrid_nonneg hT σ M hε.1 n j, (adaptiveRawGrid_lt_T_of_lt hσ hε M n hj).le⟩
      have hnorm_le : ‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n j))‖ ≤ C₂ * (1 + T) :=
        (norm_projL2_le _ _).trans (hσ.norm_le hj_icc)
      have hε_le : ε n ≤ ε 0 := hε.2.1 (Nat.zero_le n)
      have hc2_nn : 0 ≤ C₂ * (1 + T) := by positivity [hσ.pos_C₂, hT]
      have hmax_le : max (ε n) ‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n j))‖ ≤ B := by
        dsimp only [B]
        exact max_le (by linarith) (by linarith [hε.1 0])
      have hmax_pos : 0 < max (ε n) ‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n j))‖ :=
        (hε.1 n).trans_le (le_max_left _ _)
      rw [adaptiveRawGrid_succ, add_sub_cancel_left]
      exact div_le_div_of_nonneg_left hT.le (mul_pos hn_pos hmax_pos)
        (mul_le_mul_of_nonneg_left hmax_le hn_pos.le)
    have hlow_m : ∀ m ≤ k, (m : ℝ) * δ_min ≤ adaptiveRawGrid T σ M ε n m := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hs := hstep_ge m (Nat.lt_of_succ_le hm)
        have ih' := ih (Nat.le_of_succ_le hm)
        push_cast
        linarith
    have hk1_lt : adaptiveRawGrid T σ M ε n (k - 1) < T :=
      adaptiveRawGrid_lt_T_of_lt hσ hε M n (Nat.sub_lt hk_pos Nat.one_pos)
    have hlt_T : ((k - 1 : ℕ) : ℝ) * δ_min < T := (hlow_m (k - 1) (Nat.sub_le k 1)).trans_lt hk1_lt
    have hk1_bd : ((k - 1 : ℕ) : ℝ) < ((max 1 n : ℕ) : ℝ) * B := by
      have hm := mul_lt_mul_of_pos_right hlt_T (mul_pos hn_pos hB_pos)
      have hlhs : ((k - 1 : ℕ) : ℝ) * δ_min * (((max 1 n : ℕ) : ℝ) * B) =
          ((k - 1 : ℕ) : ℝ) * T := by
        dsimp only [δ_min]
        field_simp [hn_pos.ne', hB_pos.ne']
      rw [hlhs, mul_comm T] at hm
      exact lt_of_mul_lt_mul_right hm hT.le
    have hk_sub : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one]
    have hn_ge1 : (1 : ℝ) ≤ ((max 1 n : ℕ) : ℝ) := by
      exact_mod_cast le_max_left 1 n
    dsimp only [B] at hk1_bd
    linarith

/-- Clamped adaptive temporal partition $\Delta_n^*$ (`main.tex:561`), setting
$t_{j, n}^* = \hat{t}_{j, n}$ for $j < k_n^*$ and $t_{k_n^*, n}^* = T$. -/
noncomputable def adaptivePartition {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) (n : ℕ) : TimePartition T :=
  let k := adaptiveSteps hσ hε M n
  { steps := k
    pos_steps := adaptiveSteps_pos hσ hε M n
    grid := fun j ↦ if j < k then adaptiveRawGrid T σ M ε n j else T
    grid_zero := by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (adaptiveSteps_pos hσ hε M n) h, adaptiveRawGrid_zero]
    grid_last := ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)
    strictMono := fun i hi j hj hij ↦ by
      dsimp only
      have hi_lt : i < k := lt_of_lt_of_le hij hj
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi_lt h]
      by_cases hjk : j < k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjk h]
        exact adaptiveRawGrid_strictMono hσ.pos_T σ M hε.1 n hij
      · have hjeq : j = k := le_antisymm hj (not_lt.mp hjk)
        subst hjeq
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
        exact adaptiveRawGrid_lt_T_of_lt hσ hε M n hi_lt }

/-- Step count of `adaptivePartition hσ hε M n` equals `adaptiveSteps hσ hε M n`. -/
@[simp, grind =]
theorem adaptivePartition_steps {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) (n : ℕ) :
    (adaptivePartition hσ hε M n).steps = adaptiveSteps hσ hε M n := by
  rw [adaptivePartition]

/-- Implementable adaptive step-size Euler method $X_{M_n^*, k_n^*}^* \in \chi_{noneq}$
(`main.tex`, Section 4.2, lines 553–569). -/
noncomputable def adaptiveEulerMethod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) (hM : M ∈ admissibleTruncations δ) :
    AdmissibleMethod W P T δ where
  M := M
  π := fun n ↦ adaptivePartition hσ hε M n
  Φ := fun n ↦ eulerInterpMap a σ x₀ (M n) (adaptivePartition hσ hε M n)
  mem_trunc := hM
  steps_bounds := by
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (eventually_sqrt_le_mul_of_isStepControlSeq hε)
    let Cbar₁ : ℝ := ε 0 + C₂ * (1 + T) + 1
    have hCbar₁ : 0 < Cbar₁ := by dsimp [Cbar₁]; positivity [hε.1 0, hσ.pos_C₂, hσ.pos_T]
    refine ⟨Cbar₁, hCbar₁, 1, zero_lt_one, max 1 n₀, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 n₀).trans hn
    have hnn₀ : n₀ ≤ n := (le_max_right 1 n₀).trans hn
    obtain ⟨hlow, hhigh⟩ := adaptiveSteps_bounds hσ hε M n
    rw [max_eq_right hn1] at hlow hhigh
    change 1 * Real.sqrt (n : ℝ) ≤ (adaptiveSteps hσ hε M n : ℝ) ∧
      (adaptiveSteps hσ hε M n : ℝ) ≤ Cbar₁ * (n : ℝ)
    rw [one_mul]
    exact ⟨(hn₀ n hnn₀).trans hlow, hhigh⟩
  measurable_Φ := fun n ↦ measurable_eulerInterpMap ha σ x₀ (M n) (adaptivePartition hσ hε M n)
  memLp_eval := fun n ↦ memLp_prod_eulerInterpMap hW ha hσ x₀ (M n) (adaptivePartition hσ hε M n)

/-- Mesh-size bound `(adaptivePartition hσ hε M n).meshSize ≤ T / (max 1 n * ε n)` (`Fact 1(c)`). -/
theorem adaptivePartition_meshSize_le {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) (n : ℕ) :
    (adaptivePartition hσ hε M n).meshSize ≤ T / (((max 1 n : ℕ) : ℝ) * ε n) := by
  let π := adaptivePartition hσ hε M n
  change π.meshSize ≤ _
  rw [TimePartition.meshSize_def]
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  have hj_lt : j < adaptiveSteps hσ hε M n := Finset.mem_range.mp hj
  have hj_grid : π.grid j = adaptiveRawGrid T σ M ε n j :=
    ite_eq_left_iff.mpr fun h ↦ absurd hj_lt h
  have hj1_le : π.grid (j + 1) ≤ adaptiveRawGrid T σ M ε n (j + 1) := by
    dsimp only [π, adaptivePartition]
    split_ifs with hlt1
    · exact le_rfl
    · have heq : j + 1 = adaptiveSteps hσ hε M n := by omega
      rw [heq]
      exact le_adaptiveRawGrid_adaptiveSteps hσ hε M n
  calc π.grid (j + 1) - π.grid j
      ≤ adaptiveRawGrid T σ M ε n (j + 1) - adaptiveRawGrid T σ M ε n j := by
        rw [hj_grid]; linarith
    _ ≤ T / (((max 1 n : ℕ) : ℝ) * ε n) :=
        adaptiveRawGrid_step_le hσ.pos_T σ M hε.1 n j

/-- **Fact 1 (`\label{fact:stepsize}`, `main.tex:571-578`)**:
(a) `adaptivePartition` attains `T` at index `k_n^*` and `adaptiveEulerMethod` lies in
    `AdmissibleMethod` (`\chi_{noneq}`) regardless of the choice of `M ∈ \mathcal{G}_\delta` and
    `ε` satisfying `IsStepControlSeq`;
(b) `k_n^*` is deterministic and tends to `+∞` as `n → +∞`;
(c) `meshSize(Δ_n^*) ≤ T / (n * ε n)` for `n ≥ 1`, and `meshSize(Δ_n^*) → 0` as `n → +∞`. -/
theorem fact_stepsize {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) :
    (∀ n : ℕ, (adaptivePartition hσ hε M n).grid (adaptiveSteps hσ hε M n) = T) ∧
    Tendsto (fun n : ℕ ↦ (adaptiveSteps hσ hε M n : ℝ)) atTop atTop ∧
    (∀ n : ℕ, 1 ≤ n →
      (adaptivePartition hσ hε M n).meshSize ≤ T / ((n : ℝ) * ε n)) ∧
    Tendsto (fun n : ℕ ↦ (adaptivePartition hσ hε M n).meshSize) atTop (𝓝 0) := by
  refine ⟨fun n ↦ (adaptivePartition hσ hε M n).grid_last, ?_, ?_, ?_⟩
  · have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.sqrt x) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        refine ⟨max 0 b ^ 2, fun x hx ↦ ?_⟩
        calc b ≤ max 0 b := le_max_right 0 b
          _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
          _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
      exact h1.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ hsqrt_top
    filter_upwards [eventually_sqrt_le_mul_of_isStepControlSeq hε, eventually_ge_atTop 1]
      with n hsq hn1
    have hlow := (adaptiveSteps_bounds hσ hε M n).1
    rw [max_eq_right hn1] at hlow
    exact hsq.trans hlow
  · intro n hn1
    simpa [max_eq_right hn1] using adaptivePartition_meshSize_le hσ hε M n
  · have hrhs_lim : Tendsto (fun n : ℕ ↦ T * ((n : ℝ) * ε n)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_mul_of_isStepControlSeq hε).const_mul T
    refine squeeze_zero'
      (Eventually.of_forall fun n ↦ (adaptivePartition hσ hε M n).meshSize_pos.le) ?_ hrhs_lim
    filter_upwards [eventually_ge_atTop 1] with n hn1
    simpa [max_eq_right hn1, div_eq_mul_inv] using adaptivePartition_meshSize_le hσ hε M n

end AdaptiveMesh

/-! ### Section 3: Auxiliary sums `\widetilde{S}^l, \hat{S}^l` and exact asymptotic constant -/

section AdaptiveOptimality

/-- Clamped-mesh adaptive auxiliary sum $\widetilde{S}_{M_n^*, n}^l$
(`\label{eq:stepsize_s_star_def}`, `main.tex:590`). -/
noncomputable def adaptiveSumTilde {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) (n l : ℕ) : ℝ :=
  let π := adaptivePartition hσ hε M n
  ∑ j ∈ range π.steps,
    max ((ε n) ^ l) (‖projL2 (M n) (σ (π.grid j))‖ ^ l) * (π.grid (j + 1) - π.grid j) ^ l

/-- Unclamped-mesh adaptive auxiliary sum $\hat{S}_{M_n^*, n}^l$ (`\label{eq:stepsize_s_dash_def}`,
`main.tex:594`). -/
noncomputable def adaptiveSumHat {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) (n l : ℕ) : ℝ :=
  let k := adaptiveSteps hσ hε M n
  let t_hat := adaptiveRawGrid T σ M ε n
  ∑ j ∈ range k,
    max ((ε n) ^ l) (‖projL2 (M n) (σ (t_hat j))‖ ^ l) * (t_hat (j + 1) - t_hat j) ^ l

private lemma max_pow_eq_pow_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : ℕ) :
    max (a ^ l) (b ^ l) = (max a b) ^ l := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h l)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h l)]

/-- Exact closed form `\label{eq:step_sum_hat}` (`main.tex:623`): for `n ≥ 1`,
`adaptiveSumHat hσ hε M n l = k_n^* * (T / n)^l`. -/
theorem adaptiveSumHat_eq {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    adaptiveSumHat hσ hε M n l = (adaptiveSteps hσ hε M n : ℝ) * (T / (n : ℝ)) ^ l := by
  dsimp only [adaptiveSumHat]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm : ∀ j ∈ range (adaptiveSteps hσ hε M n),
      max ((ε n) ^ l) (‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n j))‖ ^ l) *
        (adaptiveRawGrid T σ M ε n (j + 1) - adaptiveRawGrid T σ M ε n j) ^ l =
      (T / (n : ℝ)) ^ l := by
    intro j _
    have hm_pos : 0 < max (ε n) ‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n j))‖ :=
      (hε.1 n).trans_le (le_max_left _ _)
    rw [max_pow_eq_pow_max (hε.1 n).le (norm_nonneg _) l, ← mul_pow,
      adaptiveRawGrid_succ, add_sub_cancel_left, max_eq_right hn]
    congr 1
    field_simp [hn_pos.ne', hm_pos.ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Equation `(33)` (`\label{eq:step_sum1_integral}`, `main.tex:632`): quantitative approximation
of `∫_0^T ‖σ(t)‖ dt` by `k_n^* * T / n`. -/
theorem step_sum1_integral {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) :
    ∃ K₅ : ℝ, 0 < K₅ ∧ ∀ n : ℕ, 1 ≤ n →
      |(adaptiveSteps hσ hε M n : ℝ) * T / (n : ℝ) - ∫ t in (0 : ℝ)..T, ‖σ t‖| ≤
        K₅ * (ε n + ((n : ℝ) * ε n)⁻¹ + δ (M n)) := by
  have hT := hσ.pos_T
  let K₅ : ℝ := T + C₂ * T ^ 2 + C₂ * T + T * ε 0
  have hK₅_pos : 0 < K₅ := by dsimp [K₅]; positivity [hT, hσ.pos_C₂, hε.1 0]
  refine ⟨K₅, hK₅_pos, fun n hn ↦ ?_⟩
  let π := adaptivePartition hσ hε M n
  let k := adaptiveSteps hσ hε M n
  have hk_pos : 0 < k := adaptiveSteps_pos hσ hε M n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hstep_bd : ∀ j < π.steps, π.grid (j + 1) - π.grid j ≤ T * ((n : ℝ) * ε n)⁻¹ := by
    intro j hj
    refine (π.step_le_meshSize hj).trans ?_
    simpa [max_eq_right hn, div_eq_mul_inv] using adaptivePartition_meshSize_le hσ hε M n
  have hfact2 := norm_sum_projL2_sub_integral_le hσ π.grid_zero π.grid_last π.monotoneOn
    hstep_bd (M n)
  let R1 : ℝ := ∑ j ∈ range π.steps, ‖projL2 (M n) (σ (π.grid j))‖ * (π.grid (j + 1) - π.grid j)
  have htilde_sub_R1 : |adaptiveSumTilde hσ hε M n 1 - R1| ≤ T * ε n := by
    have hdiff : adaptiveSumTilde hσ hε M n 1 - R1 =
        ∑ j ∈ range π.steps,
          (max (ε n) ‖projL2 (M n) (σ (π.grid j))‖ - ‖projL2 (M n) (σ (π.grid j))‖) *
            (π.grid (j + 1) - π.grid j) := by
      dsimp only [adaptiveSumTilde, R1]
      simp only [pow_one]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hnn : 0 ≤ adaptiveSumTilde hσ hε M n 1 - R1 := by
      rw [hdiff]
      exact Finset.sum_nonneg fun j hj ↦
        mul_nonneg (sub_nonneg.mpr (le_max_right _ _)) (π.step_pos (Finset.mem_range.mp hj)).le
    have hle : adaptiveSumTilde hσ hε M n 1 - R1 ≤ T * ε n := by
      rw [hdiff]
      calc ∑ j ∈ range π.steps,
              (max (ε n) ‖projL2 (M n) (σ (π.grid j))‖ - ‖projL2 (M n) (σ (π.grid j))‖) *
                (π.grid (j + 1) - π.grid j)
          ≤ ∑ j ∈ range π.steps, ε n * (π.grid (j + 1) - π.grid j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hmax_sub : max (ε n) ‖projL2 (M n) (σ (π.grid j))‖ -
                ‖projL2 (M n) (σ (π.grid j))‖ ≤ ε n := by
              rcases max_choice (ε n) ‖projL2 (M n) (σ (π.grid j))‖ with hm | hm <;>
                rw [hm] <;> linarith [norm_nonneg (projL2 (M n) (σ (π.grid j))), hε.1 n]
            exact mul_le_mul_of_nonneg_right hmax_sub (π.step_pos (Finset.mem_range.mp hj)).le
        _ = ε n * ∑ j ∈ range π.steps, (π.grid (j + 1) - π.grid j) := (Finset.mul_sum _ _ _).symm
        _ = T * ε n := by rw [π.sum_steps_eq_T, mul_comm]
    rw [abs_of_nonneg hnn]
    exact hle
  have hhat_sub_tilde : |adaptiveSumHat hσ hε M n 1 - adaptiveSumTilde hσ hε M n 1| ≤
      (T * ε 0) * ((n : ℝ) * ε n)⁻¹ := by
    have hk_split : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
    have hpre_eq : ∀ j ∈ range (k - 1),
        max ((ε n) ^ 1) (‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n j))‖ ^ 1) *
          (adaptiveRawGrid T σ M ε n (j + 1) - adaptiveRawGrid T σ M ε n j) ^ 1 =
        max ((ε n) ^ 1) (‖projL2 (M n) (σ (π.grid j))‖ ^ 1) * (π.grid (j + 1) - π.grid j) ^ 1 := by
      intro j hj
      have hj_lt : j < k - 1 := Finset.mem_range.mp hj
      have hj_k : j < k := by omega
      have hj1_k : j + 1 < k := by omega
      have hg0 : π.grid j = adaptiveRawGrid T σ M ε n j :=
        ite_eq_left_iff.mpr fun h ↦ absurd hj_k h
      have hg1 : π.grid (j + 1) = adaptiveRawGrid T σ M ε n (j + 1) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hj1_k h
      rw [hg0, hg1]
    have hdiff_last : adaptiveSumHat hσ hε M n 1 - adaptiveSumTilde hσ hε M n 1 =
        max (ε n) ‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n (k - 1)))‖ *
          (adaptiveRawGrid T σ M ε n k - T) := by
      dsimp only [adaptiveSumHat, adaptiveSumTilde]
      change (∑ j ∈ range k, _) - (∑ j ∈ range k, _) = _
      conv_lhs => rw [hk_split, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [Finset.sum_congr rfl hpre_eq]
      have hg_km1 : π.grid (k - 1) = adaptiveRawGrid T σ M ε n (k - 1) :=
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_lt hk_pos Nat.one_pos) h
      have hg_k : π.grid (k - 1 + 1) = T := by
        rw [← hk_split]; exact π.grid_last
      rw [hg_km1, hg_k, ← hk_split]
      simp only [pow_one]
      ring
    rw [hdiff_last]
    have hT_le_raw := le_adaptiveRawGrid_adaptiveSteps hσ hε M n
    have hraw_km1_lt : adaptiveRawGrid T σ M ε n (k - 1) < T :=
      adaptiveRawGrid_lt_T_of_lt hσ hε M n (Nat.sub_lt hk_pos Nat.one_pos)
    have hnn_last : 0 ≤ max (ε n) ‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n (k - 1)))‖ *
        (adaptiveRawGrid T σ M ε n k - T) :=
      mul_nonneg ((hε.1 n).le.trans (le_max_left _ _)) (sub_nonneg.mpr hT_le_raw)
    rw [abs_of_nonneg hnn_last]
    have hsub_le : adaptiveRawGrid T σ M ε n k - T ≤
        adaptiveRawGrid T σ M ε n (k - 1 + 1) - adaptiveRawGrid T σ M ε n (k - 1) := by
      rw [← hk_split]; linarith
    have hm_pos : 0 < max (ε n) ‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n (k - 1)))‖ :=
      (hε.1 n).trans_le (le_max_left _ _)
    calc max (ε n) ‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n (k - 1)))‖ *
            (adaptiveRawGrid T σ M ε n k - T)
        ≤ max (ε n) ‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n (k - 1)))‖ *
            (adaptiveRawGrid T σ M ε n (k - 1 + 1) -
              adaptiveRawGrid T σ M ε n (k - 1)) :=
          mul_le_mul_of_nonneg_left hsub_le hm_pos.le
      _ = T / (n : ℝ) := by
          rw [adaptiveRawGrid_succ, add_sub_cancel_left, max_eq_right hn]
          field_simp [hn_pos.ne', hm_pos.ne']
      _ = (T * ε n) * ((n : ℝ) * ε n)⁻¹ := by
          field_simp [hn_pos.ne', (hε.1 n).ne']
      _ ≤ (T * ε 0) * ((n : ℝ) * ε n)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hε.2.1 (Nat.zero_le n)) hT.le)
            (inv_nonneg.mpr (mul_pos hn_pos (hε.1 n)).le)
  have hhat_eq : adaptiveSumHat hσ hε M n 1 = (k : ℝ) * T / (n : ℝ) := by
    rw [adaptiveSumHat_eq hσ hε M hn 1, pow_one, mul_div_assoc]
  rw [← hhat_eq]
  have htri : |adaptiveSumHat hσ hε M n 1 - ∫ t in (0 : ℝ)..T, ‖σ t‖| ≤
      |adaptiveSumHat hσ hε M n 1 - adaptiveSumTilde hσ hε M n 1| +
      |adaptiveSumTilde hσ hε M n 1 - R1| +
      |R1 - ∫ t in (0 : ℝ)..T, ‖σ t‖| := by
    have h1 := abs_sub_le (adaptiveSumHat hσ hε M n 1) (adaptiveSumTilde hσ hε M n 1)
      (∫ t in (0 : ℝ)..T, ‖σ t‖)
    have h2 := abs_sub_le (adaptiveSumTilde hσ hε M n 1) R1 (∫ t in (0 : ℝ)..T, ‖σ t‖)
    linarith
  have hfact2' : |R1 - ∫ t in (0 : ℝ)..T, ‖σ t‖| ≤
      (C₂ * T ^ 2) * ((n : ℝ) * ε n)⁻¹ + (C₂ * T) * δ (M n) := by
    change |R1 - ∫ t in (0 : ℝ)..T, ‖σ t‖| ≤ _ at hfact2
    linarith [hfact2, show C₂ * T * (T * ((n : ℝ) * ε n)⁻¹ + δ (M n)) =
      (C₂ * T ^ 2) * ((n : ℝ) * ε n)⁻¹ + (C₂ * T) * δ (M n) by ring]
  have hx_nn : 0 ≤ ε n := (hε.1 n).le
  have hy_nn : 0 ≤ ((n : ℝ) * ε n)⁻¹ := inv_nonneg.mpr (mul_pos hn_pos (hε.1 n)).le
  have hz_nn : 0 ≤ δ (M n) := (hσ.decay.pos (M n)).le
  have hc1_nn : 0 ≤ C₂ * T ^ 2 := by positivity [hσ.pos_C₂, hT]
  have hc2_nn : 0 ≤ C₂ * T := by positivity [hσ.pos_C₂, hT]
  have hc3_nn : 0 ≤ T * ε 0 := by positivity [hT, hε.1 0]
  dsimp only [K₅]
  nlinarith [hT, htri, hfact2', htilde_sub_R1, hhat_sub_tilde]

/-- Equation `(36)` (`\label{eq:step_limit_square}`, `main.tex:657-660`): quantitative convergence
of `k_n^* * adaptiveSumTilde hσ hε M n 2` to `(∫_0^T ‖σ(t)‖ dt)^2`. -/
theorem step_limit_square {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) :
    ∃ K₉ : ℝ, 0 < K₉ ∧ ∀ n : ℕ, 1 ≤ n →
      |(adaptiveSteps hσ hε M n : ℝ) * adaptiveSumTilde hσ hε M n 2 -
        (∫ t in (0 : ℝ)..T, ‖σ t‖) ^ 2| ≤
        K₉ * (ε n + ((n : ℝ) * ε n)⁻¹ + ((n : ℝ) * (ε n) ^ 2)⁻¹ + δ (M n)) := by
  have hT := hσ.pos_T
  obtain ⟨K₅, hK₅_pos, hK₅⟩ := step_sum1_integral hσ hε M
  let C_step : ℝ := ε 0 + C₂ * (1 + T) + 1
  have hC_step_pos : 0 < C_step := by dsimp [C_step]; positivity [hε.1 0, hσ.pos_C₂, hT]
  let I1 : ℝ := ∫ t in (0 : ℝ)..T, ‖σ t‖
  have hI1_nn : 0 ≤ I1 := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _
  let K₆ : ℝ := (C_step * T + I1) * K₅
  let K₈ : ℝ := C_step * T ^ 2 * (ε 0) ^ 2
  let K₉ : ℝ := K₆ + K₈ + 1
  have hK₉_pos : 0 < K₉ := by dsimp [K₉, K₆, K₈]; positivity [hC_step_pos, hT, hK₅_pos, hε.1 0]
  refine ⟨K₉, hK₉_pos, fun n hn ↦ ?_⟩
  let k := adaptiveSteps hσ hε M n
  let π := adaptivePartition hσ hε M n
  have hk_pos : 0 < k := adaptiveSteps_pos hσ hε M n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_bd : (k : ℝ) ≤ C_step * (n : ℝ) := by
    have h := (adaptiveSteps_bounds hσ hε M n).2
    rwa [max_eq_right hn] at h
  -- Identity k * \hat{S}^2 = (\hat{S}^1)^2:
  have hhat_sq_id : (k : ℝ) * adaptiveSumHat hσ hε M n 2 = (adaptiveSumHat hσ hε M n 1) ^ 2 := by
    rw [adaptiveSumHat_eq hσ hε M hn 2, adaptiveSumHat_eq hσ hε M hn 1, pow_one]
    ring
  have hhat1_le : |adaptiveSumHat hσ hε M n 1| ≤ C_step * T := by
    rw [adaptiveSumHat_eq hσ hε M hn 1, pow_one,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (div_nonneg hT.le hn_pos.le))]
    calc (k : ℝ) * (T / (n : ℝ))
        ≤ (C_step * (n : ℝ)) * (T / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_bd (div_nonneg hT.le hn_pos.le)
      _ = C_step * T := by field_simp [hn_pos.ne']
  have hsq_diff : |(k : ℝ) * adaptiveSumHat hσ hε M n 2 - I1 ^ 2| ≤
      K₆ * (ε n + ((n : ℝ) * ε n)⁻¹ + δ (M n)) := by
    rw [hhat_sq_id]
    have hfac : (adaptiveSumHat hσ hε M n 1) ^ 2 - I1 ^ 2 =
        (adaptiveSumHat hσ hε M n 1 + I1) * (adaptiveSumHat hσ hε M n 1 - I1) := by ring
    rw [hfac, abs_mul]
    have hsum_le : |adaptiveSumHat hσ hε M n 1 + I1| ≤ C_step * T + I1 :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg hI1_nn]; linarith)
    have hsub_le : |adaptiveSumHat hσ hε M n 1 - I1| ≤
        K₅ * (ε n + ((n : ℝ) * ε n)⁻¹ + δ (M n)) := by
      rw [adaptiveSumHat_eq hσ hε M hn 1, pow_one, ← mul_div_assoc]
      exact hK₅ n hn
    calc |adaptiveSumHat hσ hε M n 1 + I1| * |adaptiveSumHat hσ hε M n 1 - I1|
        ≤ (C_step * T + I1) * (K₅ * (ε n + ((n : ℝ) * ε n)⁻¹ + δ (M n))) :=
          mul_le_mul hsum_le hsub_le (abs_nonneg _) (by positivity)
      _ = K₆ * (ε n + ((n : ℝ) * ε n)⁻¹ + δ (M n)) := by dsimp [K₆]; ring
  -- Difference |k * \hat{S}^2 - k * \widetilde{S}^2|:
  have hhat2_sub_tilde2 :
      |(k : ℝ) * adaptiveSumHat hσ hε M n 2 - (k : ℝ) * adaptiveSumTilde hσ hε M n 2| ≤
        K₈ * ((n : ℝ) * (ε n) ^ 2)⁻¹ := by
    have hk_split : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
    have hpre_eq : ∀ j ∈ range (k - 1),
        max ((ε n) ^ 2) (‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n j))‖ ^ 2) *
          (adaptiveRawGrid T σ M ε n (j + 1) - adaptiveRawGrid T σ M ε n j) ^ 2 =
        max ((ε n) ^ 2) (‖projL2 (M n) (σ (π.grid j))‖ ^ 2) * (π.grid (j + 1) - π.grid j) ^ 2 := by
      intro j hj
      have hj_lt : j < k - 1 := Finset.mem_range.mp hj
      have hg0 : π.grid j = adaptiveRawGrid T σ M ε n j :=
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j < k) h
      have hg1 : π.grid (j + 1) = adaptiveRawGrid T σ M ε n (j + 1) :=
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j + 1 < k) h
      rw [hg0, hg1]
    have hdiff2 : adaptiveSumHat hσ hε M n 2 - adaptiveSumTilde hσ hε M n 2 =
        max ((ε n) ^ 2) (‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n (k - 1)))‖ ^ 2) *
          ((adaptiveRawGrid T σ M ε n k - adaptiveRawGrid T σ M ε n (k - 1)) ^ 2 -
            (T - adaptiveRawGrid T σ M ε n (k - 1)) ^ 2) := by
      dsimp only [adaptiveSumHat, adaptiveSumTilde]
      change (∑ j ∈ range k, _) - (∑ j ∈ range k, _) = _
      conv_lhs => rw [hk_split, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [Finset.sum_congr rfl hpre_eq]
      have hg_km1 : π.grid (k - 1) = adaptiveRawGrid T σ M ε n (k - 1) :=
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_lt hk_pos Nat.one_pos) h
      have hg_k : π.grid (k - 1 + 1) = T := by rw [← hk_split]; exact π.grid_last
      rw [hg_km1, hg_k, ← hk_split]
      ring
    have hT_le_raw := le_adaptiveRawGrid_adaptiveSteps hσ hε M n
    have hraw_km1_lt : adaptiveRawGrid T σ M ε n (k - 1) < T :=
      adaptiveRawGrid_lt_T_of_lt hσ hε M n (Nat.sub_lt hk_pos Nat.one_pos)
    have hsq_ge : (T - adaptiveRawGrid T σ M ε n (k - 1)) ^ 2 ≤
        (adaptiveRawGrid T σ M ε n k - adaptiveRawGrid T σ M ε n (k - 1)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hdiff2_nn : 0 ≤ adaptiveSumHat hσ hε M n 2 - adaptiveSumTilde hσ hε M n 2 := by
      rw [hdiff2]
      exact mul_nonneg (le_trans (sq_nonneg _) (le_max_left _ _)) (sub_nonneg.mpr hsq_ge)
    have hdiff2_le : adaptiveSumHat hσ hε M n 2 - adaptiveSumTilde hσ hε M n 2 ≤
        (T / (n : ℝ)) ^ 2 := by
      rw [hdiff2]
      set m2 := max ((ε n) ^ 2) (‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n (k - 1)))‖ ^ 2)
      have hm2_nn : 0 ≤ m2 := le_trans (sq_nonneg _) (le_max_left _ _)
      have h1 : m2 * ((adaptiveRawGrid T σ M ε n k - adaptiveRawGrid T σ M ε n (k - 1)) ^ 2 -
          (T - adaptiveRawGrid T σ M ε n (k - 1)) ^ 2) ≤
          m2 * (adaptiveRawGrid T σ M ε n (k - 1 + 1) -
            adaptiveRawGrid T σ M ε n (k - 1)) ^ 2 := by
        rw [← hk_split]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (T - adaptiveRawGrid T σ M ε n (k - 1))]) hm2_nn
      refine h1.trans_eq ?_
      dsimp only [m2]
      have hm1_pos : 0 < max (ε n) ‖projL2 (M n) (σ (adaptiveRawGrid T σ M ε n (k - 1)))‖ :=
        (hε.1 n).trans_le (le_max_left _ _)
      rw [max_pow_eq_pow_max (hε.1 n).le (norm_nonneg _) 2, ← mul_pow,
        adaptiveRawGrid_succ, add_sub_cancel_left, max_eq_right hn]
      congr 1
      field_simp [hn_pos.ne', hm1_pos.ne']
    rw [← mul_sub, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hdiff2_nn)]
    have hε_le : (ε n) ^ 2 ≤ (ε 0) ^ 2 :=
      pow_le_pow_left₀ (hε.1 n).le (hε.2.1 (Nat.zero_le n)) 2
    calc (k : ℝ) * (adaptiveSumHat hσ hε M n 2 - adaptiveSumTilde hσ hε M n 2)
        ≤ (C_step * (n : ℝ)) * (T / (n : ℝ)) ^ 2 :=
          mul_le_mul hk_bd hdiff2_le hdiff2_nn (by positivity)
      _ = C_step * T ^ 2 * (ε n) ^ 2 * ((n : ℝ) * (ε n) ^ 2)⁻¹ := by
          field_simp [hn_pos.ne', (hε.1 n).ne']
      _ ≤ C_step * T ^ 2 * (ε 0) ^ 2 * ((n : ℝ) * (ε n) ^ 2)⁻¹ := by
          gcongr
      _ = K₈ * ((n : ℝ) * (ε n) ^ 2)⁻¹ := rfl
  have htri : |(k : ℝ) * adaptiveSumTilde hσ hε M n 2 - I1 ^ 2| ≤
      |(k : ℝ) * adaptiveSumHat hσ hε M n 2 - (k : ℝ) * adaptiveSumTilde hσ hε M n 2| +
      |(k : ℝ) * adaptiveSumHat hσ hε M n 2 - I1 ^ 2| := by
    rw [abs_sub_comm ((k : ℝ) * adaptiveSumHat hσ hε M n 2)]
    exact abs_sub_le _ _ _
  have h1 : 0 ≤ ε n := (hε.1 n).le
  have h2 : 0 ≤ ((n : ℝ) * ε n)⁻¹ := inv_nonneg.mpr (mul_pos hn_pos (hε.1 n)).le
  have h3 : 0 ≤ ((n : ℝ) * (ε n) ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
  have h4 : 0 ≤ δ (M n) := (hσ.decay.pos (M n)).le
  have hK₆_nn : 0 ≤ K₆ := by dsimp [K₆]; positivity
  have hK₈_nn : 0 ≤ K₈ := by dsimp [K₈]; positivity
  dsimp only [K₉]
  nlinarith

/-- Equation `(37)` (`\label{eq:step_limit_change}`, `main.tex:664-669`): quantitative bound on
`(k_n^*)^{1/2} * |‖X - X^*‖₂ - ‖X̃^E - eulerInterp‖₂|`. -/
theorem step_limit_change {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) (hM : M ∈ admissibleTruncations δ) :
    ∃ K₁₀ : ℝ, 0 < K₁₀ ∧ ∀ n : ℕ, 1 ≤ n →
      let k := adaptiveSteps hσ hε M n
      let π := adaptivePartition hσ hε M n
      let alg := adaptiveEulerMethod hW ha hσ x₀ hε M hM
      Real.sqrt (k : ℝ) *
        |l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) -
          l2ProcessNorm P T
            (fun t ω ↦ eulerProcess W a σ x₀ (M n) π t ω - eulerInterp W a σ x₀ (M n) π t ω)| ≤
        K₁₀ * (Real.sqrt (1 / ((n : ℝ) * (ε n) ^ 2)) + Real.sqrt (k : ℝ) * δ (M n)) := by
  have := hW.isProbabilityMeasure
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := l2ProcessNorm_sol_sub_eulerProcess_le hW ha hσ x₀
  let C_step : ℝ := ε 0 + C₂ * (1 + T) + 1
  have hC_pos : 0 < C_step := by dsimp [C_step]; positivity [hε.1 0, hσ.pos_C₂, hσ.pos_T]
  let K₁₀ : ℝ := max (Real.sqrt C_step * Real.sqrt T * K₀ * T) (Real.sqrt T * K₀)
  have hK₁₀_pos : 0 < K₁₀ := lt_of_lt_of_le (by positivity [hσ.pos_T]) (le_max_right _ _)
  refine ⟨K₁₀, hK₁₀_pos, fun n hn ↦ ?_⟩
  intro k π alg
  have hX := memLp_prod_sol hW ha hσ x₀
  have hE := memLp_prod_eulerProcess hW ha hσ x₀ (M n) π
  have hI := memLp_prod_eulerInterp hW ha hσ x₀ (M n) π
  have heval : l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) =
      l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - eulerInterp W a σ x₀ (M n) π t ω) := by
    have hfn : (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) =
        fun t ω ↦ sol ℱ W P T a σ x₀ t ω -
          eulerInterpMap a σ x₀ (M n) π (gridWienerVec W (M n) π.steps π.grid ω, t) := by
      ext t ω; simp [alg, adaptiveEulerMethod, π]
    rw [hfn]
    exact l2ProcessNorm_sub_eulerInterpMap_eq hW ha hσ x₀ (M n) π hX
  rw [heval]
  have htri := mul_le_mul_of_nonneg_left
    (abs_l2ProcessNorm_sub_sub_le hσ.pos_T.le hX hE hI) (Real.sqrt_nonneg (k : ℝ))
  have hup := mul_le_mul_of_nonneg_left (hK₀ (M n) π) (Real.sqrt_nonneg (k : ℝ))
  have hmesh := adaptivePartition_meshSize_le hσ hε M n
  rw [max_eq_right hn] at hmesh
  have hk_bd := (adaptiveSteps_bounds hσ hε M n).2
  rw [max_eq_right hn] at hk_bd
  have hsqk_le : Real.sqrt (k : ℝ) ≤ Real.sqrt C_step * Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_mul hC_pos.le]
    exact Real.sqrt_le_sqrt hk_bd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hε_pos : 0 < ε n := hε.1 n
  have hterm1 : Real.sqrt (k : ℝ) * (Real.sqrt T * K₀ * π.meshSize) ≤
      K₁₀ * Real.sqrt (1 / ((n : ℝ) * (ε n) ^ 2)) := by
    have hsq_id : Real.sqrt (n : ℝ) * (T / ((n : ℝ) * ε n)) =
        T * Real.sqrt (1 / ((n : ℝ) * (ε n) ^ 2)) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul hn_pos.le,
        Real.sqrt_sq hε_pos.le]
      field_simp [hsqn_pos.ne', hε_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]
      ring
    calc Real.sqrt (k : ℝ) * (Real.sqrt T * K₀ * π.meshSize)
        ≤ (Real.sqrt C_step * Real.sqrt (n : ℝ)) *
            (Real.sqrt T * K₀ * (T / ((n : ℝ) * ε n))) := by
          refine mul_le_mul hsqk_le ?_ (by positivity [hσ.pos_T, π.meshSize_pos])
            (by positivity)
          exact mul_le_mul_of_nonneg_left hmesh (by positivity [hσ.pos_T])
      _ = (Real.sqrt C_step * Real.sqrt T * K₀) * (Real.sqrt (n : ℝ) * (T / ((n : ℝ) * ε n))) := by
          ring
      _ = (Real.sqrt C_step * Real.sqrt T * K₀ * T) *
            Real.sqrt (1 / ((n : ℝ) * (ε n) ^ 2)) := by
          rw [hsq_id]; ring
      _ ≤ K₁₀ * Real.sqrt (1 / ((n : ℝ) * (ε n) ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have hterm2 : Real.sqrt (k : ℝ) * (Real.sqrt T * K₀ * δ (M n)) ≤
      K₁₀ * (Real.sqrt (k : ℝ) * δ (M n)) := by
    calc Real.sqrt (k : ℝ) * (Real.sqrt T * K₀ * δ (M n))
        = (Real.sqrt T * K₀) * (Real.sqrt (k : ℝ) * δ (M n)) := by ring
      _ ≤ K₁₀ * (Real.sqrt (k : ℝ) * δ (M n)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (mul_nonneg (Real.sqrt_nonneg _) (hσ.decay.pos (M n)).le)
  have hexp : Real.sqrt (k : ℝ) * (Real.sqrt T * K₀ * (π.meshSize + δ (M n))) =
      Real.sqrt (k : ℝ) * (Real.sqrt T * K₀ * π.meshSize) +
      Real.sqrt (k : ℝ) * (Real.sqrt T * K₀ * δ (M n)) := by ring
  linarith [htri, hup, hterm1, hterm2, hexp]

/-- Equation `(38)` (`\label{eq:step_cnoneq_limit_1}`, `main.tex:678`): exact asymptotic limit
$\lim_{n \to \infty} (k_n^*)^{1/2} \|X - X_{M_n^*, k_n^*}^*\|_2 = \mathcal{C}_{noneq}$. -/
theorem step_cnoneq_limit_1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) (hM : M ∈ admissibleTruncations δ) :
    Tendsto (fun n : ℕ ↦
        Real.sqrt ((adaptiveSteps hσ hε M n : ℝ) / 6 * adaptiveSumTilde hσ hε M n 2))
      atTop (𝓝 (constNoneq T σ)) ∧
    Tendsto (fun n : ℕ ↦
        Real.sqrt (adaptiveSteps hσ hε M n : ℝ) *
          l2ProcessNorm P T
            (fun t ω ↦ eulerProcess W a σ x₀ (M n) (adaptivePartition hσ hε M n) t ω -
              eulerInterp W a σ x₀ (M n) (adaptivePartition hσ hε M n) t ω))
      atTop (𝓝 (constNoneq T σ)) ∧
    Tendsto (fun n : ℕ ↦
        Real.sqrt (adaptiveSteps hσ hε M n : ℝ) *
          l2ProcessNorm P T
            (fun t ω ↦ sol ℱ W P T a σ x₀ t ω -
              (adaptiveEulerMethod hW ha hσ x₀ hε M hM).eval n t ω))
      atTop (𝓝 (constNoneq T σ)) := by
  have hT := hσ.pos_T
  let I1 : ℝ := ∫ t in (0 : ℝ)..T, ‖σ t‖
  have hI1_nn : 0 ≤ I1 := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _
  have hc_eq : Real.sqrt ((1 / 6 : ℝ) * I1 ^ 2) = constNoneq T σ := by
    rw [constNoneq_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 6), Real.sqrt_sq hI1_nn,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  -- Part 1: k_n^* * \widetilde{S}^2 → I1^2:
  obtain ⟨K₉, _, hK₉⟩ := step_limit_square hσ hε M
  have hδM_lim : Tendsto (fun n ↦ δ (M n)) atTop (𝓝 0) :=
    hσ.decay.tendsto.comp (mem_admissibleTruncations_iff.mp hM).2.1
  have hinv2_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (ε n) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using hε.2.2.2
  have hsq_tilde_lim : Tendsto (fun n : ℕ ↦
      (adaptiveSteps hσ hε M n : ℝ) * adaptiveSumTilde hσ hε M n 2) atTop (𝓝 (I1 ^ 2)) := by
    rw [← zero_add (I1 ^ 2)]
    have hdiff_zero : Tendsto (fun n : ℕ ↦
        (adaptiveSteps hσ hε M n : ℝ) * adaptiveSumTilde hσ hε M n 2 - I1 ^ 2) atTop (𝓝 0) := by
      have hrhs_lim : Tendsto (fun n : ℕ ↦
          K₉ * (ε n + ((n : ℝ) * ε n)⁻¹ + ((n : ℝ) * (ε n) ^ 2)⁻¹ + δ (M n))) atTop (𝓝 0) := by
        simpa using (((hε.2.2.1.add (tendsto_inv_mul_of_isStepControlSeq hε)).add
          hinv2_lim).add hδM_lim).const_mul K₉
      refine squeeze_zero_norm' ?_ hrhs_lim
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.norm_eq_abs]
      exact hK₉ n hn
    exact (hdiff_zero.add_const (I1 ^ 2)).congr fun _ ↦ sub_add_cancel _ _
  have hpart1 : Tendsto (fun n : ℕ ↦
      Real.sqrt ((adaptiveSteps hσ hε M n : ℝ) / 6 * adaptiveSumTilde hσ hε M n 2))
      atTop (𝓝 (constNoneq T σ)) := by
    have hmul : Tendsto (fun n : ℕ ↦
        (1 / 6 : ℝ) * ((adaptiveSteps hσ hε M n : ℝ) * adaptiveSumTilde hσ hε M n 2))
        atTop (𝓝 ((1 / 6 : ℝ) * I1 ^ 2)) := hsq_tilde_lim.const_mul (1 / 6)
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hmul
    rw [hc_eq] at hsq
    refine hsq.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    congr 1; ring
  -- Part 2: Compare true bridge sum B_n with \widetilde{S}^2:
  let B_n (n : ℕ) : ℝ :=
    let π := adaptivePartition hσ hε M n
    ∑ j ∈ range π.steps, ‖projL2 (M n) (σ (π.grid j))‖ ^ 2 * (π.grid (j + 1) - π.grid j) ^ 2
  have hB_diff_lim : Tendsto (fun n : ℕ ↦
      (adaptiveSteps hσ hε M n : ℝ) * adaptiveSumTilde hσ hε M n 2 -
        (adaptiveSteps hσ hε M n : ℝ) * B_n n) atTop (𝓝 0) := by
    let C_step : ℝ := ε 0 + C₂ * (1 + T) + 1
    have hrhs : Tendsto (fun n : ℕ ↦ C_step * T ^ 2 * ε n) atTop (𝓝 0) := by
      simpa using hε.2.2.1.const_mul (C_step * T ^ 2)
    refine squeeze_zero' ?_ ?_ hrhs
    · filter_upwards [eventually_ge_atTop 1] with n _
      rw [← mul_sub]
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      dsimp only [adaptiveSumTilde, B_n]
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
      exact Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (sub_nonneg.mpr (le_max_right _ _)) (sq_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      let π := adaptivePartition hσ hε M n
      let k := adaptiveSteps hσ hε M n
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hε_pos : 0 < ε n := hε.1 n
      have hk_bd : (k : ℝ) ≤ C_step * (n : ℝ) := by
        simpa [max_eq_right hn] using (adaptiveSteps_bounds hσ hε M n).2
      have hmesh_bd : π.meshSize ≤ T / ((n : ℝ) * ε n) := by
        simpa [max_eq_right hn] using adaptivePartition_meshSize_le hσ hε M n
      have hsum_bd : adaptiveSumTilde hσ hε M n 2 - B_n n ≤
          (ε n) ^ 2 * (T / ((n : ℝ) * ε n)) * T := by
        dsimp only [adaptiveSumTilde, B_n]
        change (∑ j ∈ range π.steps, _) - (∑ j ∈ range π.steps, _) ≤ _
        rw [← Finset.sum_sub_distrib]
        simp_rw [← sub_mul]
        calc ∑ j ∈ range π.steps,
                (max ((ε n) ^ 2) (‖projL2 (M n) (σ (π.grid j))‖ ^ 2) -
                  ‖projL2 (M n) (σ (π.grid j))‖ ^ 2) * (π.grid (j + 1) - π.grid j) ^ 2
            ≤ ∑ j ∈ range π.steps,
                (ε n) ^ 2 * ((T / ((n : ℝ) * ε n)) * (π.grid (j + 1) - π.grid j)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_lt : j < π.steps := Finset.mem_range.mp hj
              have hstep_pos := π.step_pos hj_lt
              have h1 : max ((ε n) ^ 2) (‖projL2 (M n) (σ (π.grid j))‖ ^ 2) -
                  ‖projL2 (M n) (σ (π.grid j))‖ ^ 2 ≤ (ε n) ^ 2 := by
                rcases max_choice ((ε n) ^ 2) (‖projL2 (M n) (σ (π.grid j))‖ ^ 2) with hm | hm <;>
                  rw [hm] <;> linarith [sq_nonneg ‖projL2 (M n) (σ (π.grid j))‖, sq_nonneg (ε n)]
              have h2 : (π.grid (j + 1) - π.grid j) ^ 2 ≤
                  (T / ((n : ℝ) * ε n)) * (π.grid (j + 1) - π.grid j) := by
                rw [sq]
                exact mul_le_mul_of_nonneg_right ((π.step_le_meshSize hj_lt).trans hmesh_bd)
                  hstep_pos.le
              exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
          _ = (ε n) ^ 2 * (T / ((n : ℝ) * ε n)) *
                ∑ j ∈ range π.steps, (π.grid (j + 1) - π.grid j) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
          _ = (ε n) ^ 2 * (T / ((n : ℝ) * ε n)) * T := by rw [π.sum_steps_eq_T]
      have hdiff_nn : 0 ≤ adaptiveSumTilde hσ hε M n 2 - B_n n := by
        dsimp only [adaptiveSumTilde, B_n]
        rw [← Finset.sum_sub_distrib]
        simp_rw [← sub_mul]
        exact Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (sub_nonneg.mpr (le_max_right _ _)) (sq_nonneg _)
      rw [← mul_sub]
      calc (k : ℝ) * (adaptiveSumTilde hσ hε M n 2 - B_n n)
          ≤ (C_step * (n : ℝ)) * ((ε n) ^ 2 * (T / ((n : ℝ) * ε n)) * T) :=
            mul_le_mul hk_bd hsum_bd hdiff_nn
              (mul_nonneg (by dsimp [C_step]; positivity [hε.1 0, hσ.pos_C₂, hT]) hn_pos.le)
        _ = C_step * T ^ 2 * ε n := by
            field_simp [hn_pos.ne', hε_pos.ne']
  have hkB_lim : Tendsto (fun n : ℕ ↦ (adaptiveSteps hσ hε M n : ℝ) * B_n n)
      atTop (𝓝 (I1 ^ 2)) := by
    rw [← sub_zero (I1 ^ 2)]
    exact (hsq_tilde_lim.sub hB_diff_lim).congr fun _ ↦ sub_sub_cancel _ _
  have hpart2 : Tendsto (fun n : ℕ ↦
      Real.sqrt (adaptiveSteps hσ hε M n : ℝ) *
        l2ProcessNorm P T
          (fun t ω ↦ eulerProcess W a σ x₀ (M n) (adaptivePartition hσ hε M n) t ω -
            eulerInterp W a σ x₀ (M n) (adaptivePartition hσ hε M n) t ω))
      atTop (𝓝 (constNoneq T σ)) := by
    have hmul : Tendsto (fun n : ℕ ↦
        (1 / 6 : ℝ) * ((adaptiveSteps hσ hε M n : ℝ) * B_n n))
        atTop (𝓝 ((1 / 6 : ℝ) * I1 ^ 2)) := hkB_lim.const_mul (1 / 6)
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hmul
    rw [hc_eq] at hsq
    refine hsq.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [l2ProcessNorm_def, l2ProcessNormSq_eulerProcess_sub_eulerInterp hW,
      ← Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 1; dsimp only [B_n]; ring
  -- Part 3: Transfer from bridge residual to `sol - alg.eval n` via `step_limit_change`:
  obtain ⟨K₁₀, _, hK₁₀⟩ := step_limit_change hW ha hσ x₀ hε M hM
  let C_step : ℝ := ε 0 + C₂ * (1 + T) + 1
  have hC_pos : 0 < C_step := by dsimp [C_step]; positivity [hε.1 0, hσ.pos_C₂, hT]
  have hchange_lim : Tendsto (fun n : ℕ ↦
      Real.sqrt (adaptiveSteps hσ hε M n : ℝ) *
        l2ProcessNorm P T
          (fun t ω ↦ sol ℱ W P T a σ x₀ t ω -
            (adaptiveEulerMethod hW ha hσ x₀ hε M hM).eval n t ω) -
      Real.sqrt (adaptiveSteps hσ hε M n : ℝ) *
        l2ProcessNorm P T
          (fun t ω ↦ eulerProcess W a σ x₀ (M n) (adaptivePartition hσ hε M n) t ω -
            eulerInterp W a σ x₀ (M n) (adaptivePartition hσ hε M n) t ω))
      atTop (𝓝 0) := by
    have hrhs_lim : Tendsto (fun n : ℕ ↦
        K₁₀ * (Real.sqrt (1 / ((n : ℝ) * (ε n) ^ 2)) +
          Real.sqrt C_step * (Real.sqrt (n : ℝ) * δ (M n)))) atTop (𝓝 0) := by
      have hp1 : Tendsto (fun n : ℕ ↦ Real.sqrt (1 / ((n : ℝ) * (ε n) ^ 2))) atTop (𝓝 0) := by
        rw [← Real.sqrt_zero]
        exact (Real.continuous_sqrt.continuousAt.tendsto.comp hε.2.2.2).congr fun _ ↦ rfl
      have hp2 : Tendsto (fun n : ℕ ↦ Real.sqrt C_step * (Real.sqrt (n : ℝ) * δ (M n)))
          atTop (𝓝 0) := by
        simpa using (mem_admissibleTruncations_iff.mp hM).2.2.const_mul (Real.sqrt C_step)
      simpa using (hp1.add hp2).const_mul K₁₀
    refine squeeze_zero_norm' ?_ hrhs_lim
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hk_bd : (adaptiveSteps hσ hε M n : ℝ) ≤ C_step * (n : ℝ) := by
      simpa [max_eq_right hn] using (adaptiveSteps_bounds hσ hε M n).2
    have hsqk : Real.sqrt (adaptiveSteps hσ hε M n : ℝ) ≤
        Real.sqrt C_step * Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul hC_pos.le]
      exact Real.sqrt_le_sqrt hk_bd
    refine (hK₁₀ n hn).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
    calc Real.sqrt (adaptiveSteps hσ hε M n : ℝ) * δ (M n)
        ≤ (Real.sqrt C_step * Real.sqrt (n : ℝ)) * δ (M n) :=
          mul_le_mul_of_nonneg_right hsqk (hσ.decay.pos (M n)).le
      _ = Real.sqrt C_step * (Real.sqrt (n : ℝ) * δ (M n)) := by ring
  refine ⟨hpart1, hpart2, ?_⟩
  rw [← zero_add (constNoneq T σ)]
  exact (hchange_lim.add hpart2).congr fun _ ↦ sub_add_cancel _ _

/-- Asymptotic optimality of `adaptiveEulerMethod` in $\chi_{noneq}^{\bar{M}}$ (`main.tex:682`):
when $\sigma \not\equiv 0$ on $[0, T]$,
`√(methodCost ...) * ‖X - X^*_n‖₂ ≈ √(M_n) * constNoneq T σ`. -/
theorem adaptiveEulerMethod_asympEq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (hσ_ne : ∃ t ∈ Icc 0 T, σ t ≠ 0)
    {ε : ℕ → ℝ} (hε : IsStepControlSeq ε)
    (M : ℕ → ℕ) (hM : M ∈ admissibleTruncations δ) :
    let alg := adaptiveEulerMethod hW ha hσ x₀ hε M hM
    AsympEq (fun n ↦ Real.sqrt (methodCost T σ alg n) *
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω))
      (fun n ↦ Real.sqrt (M n : ℝ) * constNoneq T σ) := by
  intro alg
  have hc_pos : 0 < constNoneq T σ := (constNoneq_pos_iff hσ).mpr hσ_ne
  have hM_pos : ∀ᶠ n in atTop, 1 ≤ M n :=
    (mem_admissibleTruncations_iff.mp hM).2.1.eventually_ge_atTop 1
  have hb_pos : ∀ᶠ n in atTop, 0 < Real.sqrt (M n : ℝ) * constNoneq T σ := by
    filter_upwards [hM_pos] with n hn
    have : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [asympEq_iff]
  refine ⟨hb_pos, ?_⟩
  have hlim := (step_cnoneq_limit_1 hW ha hσ x₀ hε M hM).2.2
  have hquot : Tendsto (fun n ↦
      (Real.sqrt (adaptiveSteps hσ hε M n : ℝ) *
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) /
        constNoneq T σ) atTop (𝓝 1) := by
    simpa [div_self hc_pos.ne'] using hlim.div_const (constNoneq T σ)
  refine hquot.congr' ?_
  filter_upwards [hM_pos] with n hM1
  have hM_real : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqM_ne : Real.sqrt (M n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_real).ne'
  have hsteps : (alg.π n).steps = adaptiveSteps hσ hε M n := by
    simp [alg, adaptiveEulerMethod]
  rw [methodCost_of_exists_ne_zero hσ_ne, hsteps]
  change (Real.sqrt (adaptiveSteps hσ hε M n : ℝ) *
      l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) /
      constNoneq T σ =
    (Real.sqrt ((M n : ℝ) * (adaptiveSteps hσ hε M n : ℝ)) *
      l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) /
      (Real.sqrt (M n : ℝ) * constNoneq T σ)
  rw [Real.sqrt_mul hM_real.le, mul_assoc, mul_div_mul_left _ _ hsqM_ne]

end AdaptiveOptimality

end Papers.arxiv_2303_13171
