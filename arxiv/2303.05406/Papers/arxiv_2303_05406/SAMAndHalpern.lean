module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horaţiu Cheval, Laurenţiu Leuştean, "Linear
   rates of asymptotic regularity for Halpern-type iterations", arXiv:2303.05406 (v3),
   https://arxiv.org/abs/2303.05406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05406.Preliminaries
public import PaperLib.Optimization.MonotoneOperator.Halpern

/-!
# Linear Rates of Asymptotic Regularity for SAM and Halpern Iterations

This module formalizes in `namespace Papers.arxiv_2303_05406` the linear rates of asymptotic
regularity and $T$-asymptotic regularity for the sequential averaging method (SAM) and Halpern
iteration on $W$-hyperbolic spaces (applying automatically to every
`W.toConicalBicombing.IsConvex` subset via `Metric.WHyperbolicSpace.subtype`), together with
Lieder's exact $O(1 / (n + 1))$ residual bound and rate in real inner product spaces.

## Main declarations

- **SAM & Halpern (Section 3.2)**: `samSeq_dist_succ_le`, `samSeq_dist_apply_le`,
  `samSeq_dist_fixedPt_le`, `samSeq_dist_f_apply_le`, `samSeq_dist_succ_le_div`,
  `samSeq_dist_apply_le_div`, `samSeq_rates`, `halpernSeq_dist_succ_le_div`,
  `halpernSeq_dist_apply_le_div`, `halpernSeq_rates`.
- **Shifted Halpern & Lieder (Section 3.1)**: `halpernSeq_shifted_succ_eq`,
  `halpernSeq_rates_shifted`, `halpernSeq_rates_shifted_of_diam_le`,
  `halpernSeq_ofNormedSpace_eq_halpernIter`, `norm_sub_halpernSeq_le_lieder`,
  `halpernSeq_lieder_rate`, `dist_halpernSeq_le_lieder_subtype`,
  `halpernSeq_lieder_rate_subtype`.
- **Witnesses**: `sam_halpern_convex_subset_witness`,
  `halpernSeq_const_one_not_asymptoticallyRegular_witness`.

## Source correspondence

Formalization of Sections 3.1 and 3.2 of `main.tex` (lines 146–310):
- Section 3.1: `\label{Halpern-rates}`, bounded-set remark, and
  `\label{ineq-Lieder}` (`halpernSeq_shifted_succ_eq`, `halpernSeq_rates_shifted`,
  `halpernSeq_rates_shifted_of_diam_le`, `halpernSeq_ofNormedSpace_eq_halpernIter`,
  `norm_sub_halpernSeq_le_lieder`, `halpernSeq_lieder_rate`, `dist_halpernSeq_le_lieder_subtype`,
  `halpernSeq_lieder_rate_subtype`).
- Section 3.2: `\label{lem:SAM}`, and Corollary 3.4
  (`samSeq_dist_succ_le`, `samSeq_dist_apply_le`, `samSeq_dist_fixedPt_le`,
  `samSeq_dist_f_apply_le`, `samSeq_dist_succ_le_div`, `samSeq_dist_apply_le_div`, `samSeq_rates`,
  `halpernSeq_dist_succ_le_div`, `halpernSeq_dist_apply_le_div`, `halpernSeq_rates`).
-/

public section

namespace Papers.arxiv_2303_05406

open Set Metric Metric.WHyperbolicSpace
open scoped InnerProductSpace NNReal

/-! ### 1. Private Metric and Rate-Extraction Helpers -/

section Helpers

private lemma samParam_zero_eq :
    (fun m : ℕ ↦ 1 - 2 / ((1 - (0 : ℝ)) * ((m : ℝ) + ((2 * ⌈1 / (1 - (0 : ℝ))⌉₊ : ℕ) : ℝ)))) =
      fun m : ℕ ↦ 1 - 2 / ((m : ℝ) + 2) := funext fun _ ↦ by simp

private lemma contraction_fixedPt_step {X : Type*} [PseudoMetricSpace X] {f : X → X} {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hf : ∀ a b, dist (f a) (f b) ≤ ρ * dist a b)
    {p y : X} {M : ℝ} (hyp : dist y p ≤ M) (hfM : dist p (f p) / (1 - ρ) ≤ M) :
    dist p (f y) ≤ M := by
  have hfp : dist p (f p) ≤ (1 - ρ) * M := by rw [div_le_iff₀ (sub_pos.2 hρ₁)] at hfM; linarith
  calc dist p (f y) ≤ dist p (f p) + dist (f p) (f y) := dist_triangle _ _ _
    _ ≤ dist p (f p) + ρ * dist y p := by
        gcongr; exact (hf p y).trans_eq (by rw [dist_comm p y])
    _ ≤ (1 - ρ) * M + ρ * M := by gcongr
    _ = M := by ring

private lemma dist_apply_fixedPt_le {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : LipschitzWith 1 T) {p y : X} (hp : Function.IsFixedPt T p) {M : ℝ} (hyp : dist y p ≤ M) :
    dist (T y) p ≤ M :=
  (by simpa only [hp.eq, NNReal.coe_one, one_mul] using hT.dist_le_mul y p :
    dist (T y) p ≤ dist y p).trans hyp

private lemma dist_step_zero_le_two_mul {X : Type*} [PseudoMetricSpace X] {a b p : X} {M : ℝ}
    (ha : dist a p ≤ M) (hb : dist b p ≤ M) : dist a b ≤ 2 * M := by
  linarith [dist_triangle a p b, dist_comm p b]

private lemma rates_zero_simplify {X : Type*} [PseudoMetricSpace X] {T : X → X} {seq : ℕ → X}
    {M : ℕ}
    (h : IsConvergenceRate (fun n ↦ dist (seq n) (seq (n + 1)))
          (fun k ↦ 4 * M * ⌈1 / (1 - (0 : ℝ))⌉₊ ^ 2 * (k + 1) - 2 * ⌈1 / (1 - (0 : ℝ))⌉₊) ∧
        IsAsymptoticallyRegular seq ∧
        IsConvergenceRate (fun n ↦ dist (seq n) (T (seq n)))
          (fun k ↦ (4 * M * ⌈1 / (1 - (0 : ℝ))⌉₊ ^ 2 + 4 * M * ⌈1 / (1 - (0 : ℝ))⌉₊) * (k + 1) -
            2 * ⌈1 / (1 - (0 : ℝ))⌉₊) ∧ IsMapAsymptoticallyRegular T seq) :
    IsConvergenceRate (fun n ↦ dist (seq n) (seq (n + 1))) (fun k ↦ 4 * M * (k + 1) - 2) ∧
      IsAsymptoticallyRegular seq ∧
      IsConvergenceRate (fun n ↦ dist (seq n) (T (seq n))) (fun k ↦ 8 * M * (k + 1) - 2) ∧
      IsMapAsymptoticallyRegular T seq := by
  have hK : ⌈1 / (1 - (0 : ℝ))⌉₊ = 1 := by norm_num
  simpa only [hK, show (fun k : ℕ ↦ 4 * M * 1 ^ 2 * (k + 1) - 2 * 1) =
      fun k ↦ 4 * M * (k + 1) - 2 by funext _; ring_nf,
    show (fun k : ℕ ↦ (4 * M * 1 ^ 2 + 4 * M * 1) * (k + 1) - 2 * 1) =
      fun k ↦ 8 * M * (k + 1) - 2 by funext _; ring_nf] using h

private lemma isConvergenceRate_shifted_double {b : ℕ → ℝ} {c : ℕ} (hc : 1 ≤ c)
    (hb : IsConvergenceRate (fun m ↦ b (m + 1)) (fun k ↦ c * (k + 1) - 2)) :
    IsConvergenceRate b (fun k ↦ 2 * c * (k + 1) - 1) := by
  intro k n hn; dsimp only at hn
  have h2c : 2 ≤ 2 * c * (k + 1) :=
    (by omega : 2 ≤ 2 * c).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hcle : c * (k + 1) ≤ 2 * c * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega : c ≤ 2 * c)
  exact hb k m (show c * (k + 1) - 2 ≤ m by omega)

end Helpers

/-! ### 2. Sequential Averaging Method (SAM) and Halpern Specialization (Section 3.2) -/

section SAM

variable {X : Type*} [PseudoMetricSpace X]

/-- One-step displacement inequality for SAM (`\eqref{main-ineq-SAM}`): for $1$-Lipschitz `T`,
`ρ`-Lipschitz `f`, and `α n ∈ [0, 1]`, `dist (x (n + 2)) (x (n + 1)) ≤`
`(1 - (1 - ρ) * (1 - α (n + 1))) * dist (x (n + 1)) (x n) + |α (n +
  1) - α n| * dist (f (x n)) (T (x n))`. -/
theorem samSeq_dist_succ_le (W : WHyperbolicSpace X) {T f : X → X} {α : ℕ → ℝ} {ρ : ℝ}
    (hT : LipschitzWith 1 T) (hf : ∀ a b, dist (f a) (f b) ≤ ρ * dist a b)
    (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (x : X) (n : ℕ) :
    dist (samSeq W T f α x (n + 2)) (samSeq W T f α x (n + 1)) ≤
      (1 - (1 - ρ) * (1 - α (n + 1))) * dist (samSeq W T f α x (n + 1)) (samSeq W T f α x n) +
        |α (n + 1) - α n| * dist (f (samSeq W T f α x n)) (T (samSeq W T f α x n)) := by
  set y := samSeq W T f α x n; set y' := samSeq W T f α x (n + 1)
  have h1α : 0 ≤ 1 - α (n + 1) := sub_nonneg.2 (hα (n + 1)).2
  have hα0 : 0 ≤ α (n + 1) := (hα (n + 1)).1
  calc dist (samSeq W T f α x (n + 2)) (samSeq W T f α x (n + 1))
      = dist (W (f y') (T y') (α (n + 1))) (W (f y) (T y) (α n)) := by
          simp only [samSeq_succ, y, y']
    _ ≤ (1 - α (n + 1)) * dist (f y') (f y) + α (n + 1) * dist (T y') (T y) +
          |α (n + 1) - α n| * dist (f y) (T y) := W.dist_conical_hetero (hα (n + 1)) (hα n)
    _ ≤ (1 - α (n + 1)) * (ρ * dist y' y) + α (n + 1) * dist y' y +
          |α (n + 1) - α n| * dist (f y) (T y) := by
        gcongr
        · exact hf y' y
        · simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul y' y
    _ = (1 - (1 - ρ) * (1 - α (n + 1))) * dist y' y +
          |α (n + 1) - α n| * dist (f y) (T y) := by ring

/-- Residual inequality for SAM at step `n` with `α n ∈ [0, 1]` (`\eqref{main-ineq-SAM-2}`):
`dist (x n) (T (x n)) ≤ dist (x n) (x (n + 1)) + (1 - α n) * dist (f (x n)) (T (x n))`. -/
theorem samSeq_dist_apply_le (W : WHyperbolicSpace X) (T f : X → X) {α : ℕ → ℝ} (x : X)
    {n : ℕ} (hαn : α n ∈ Icc (0 : ℝ) 1) :
    dist (samSeq W T f α x n) (T (samSeq W T f α x n)) ≤
      dist (samSeq W T f α x n) (samSeq W T f α x (n + 1)) +
        (1 - α n) * dist (f (samSeq W T f α x n)) (T (samSeq W T f α x n)) := by
  simpa only [samSeq_succ, W.dist_apply_target _ _ hαn] using
    dist_triangle (samSeq W T f α x n) (samSeq W T f α x (n + 1)) (T (samSeq W T f α x n))

/-- Uniform fixed-point ball invariance for SAM (`\eqref{xnp-SAM}`): every SAM iterate stays within
distance `M` of a fixed point `p` of `T` whenever `dist x p ≤ M` and `dist p (f p) / (1 - ρ) ≤
  M`. -/
theorem samSeq_dist_fixedPt_le (W : WHyperbolicSpace X) {T f : X → X} {α : ℕ → ℝ} {ρ : ℝ}
    (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ a b, dist (f a) (f b) ≤ ρ * dist a b) (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    {p : X} (hp : Function.IsFixedPt T p) {x : X} {M : ℝ}
    (hxM : dist x p ≤ M) (hfM : dist p (f p) / (1 - ρ) ≤ M) (n : ℕ) :
    dist (samSeq W T f α x n) p ≤ M := by
  induction n with
  | zero => simpa only [samSeq_zero] using hxM
  | succ n ih =>
    set y := samSeq W T f α x n
    have h1α : 0 ≤ 1 - α n := sub_nonneg.2 (hα n).2; have hα0 : 0 ≤ α n := (hα n).1
    calc dist (samSeq W T f α x (n + 1)) p = dist p (W (f y) (T y) (α n)) := by
          rw [samSeq_succ, dist_comm]
      _ ≤ (1 - α n) * dist p (f y) + α n * dist p (T y) := W.dist_le_convex_comb (hα n)
      _ ≤ (1 - α n) * M + α n * M := by
          gcongr
          · exact contraction_fixedPt_step hρ₀ hρ₁ hf ih hfM
          · rw [dist_comm]; exact dist_apply_fixedPt_le hT hp ih
      _ = M := by ring

/-- Uniform displacement bound `dist (f (x n)) (T (x n)) ≤ 2 * M` (`\eqref{fxn-Txn-SAM}`) for SAM
under the fixed-point radius hypotheses of `samSeq_dist_fixedPt_le`. -/
theorem samSeq_dist_f_apply_le (W : WHyperbolicSpace X) {T f : X → X} {α : ℕ → ℝ} {ρ : ℝ}
    (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ a b, dist (f a) (f b) ≤ ρ * dist a b) (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    {p : X} (hp : Function.IsFixedPt T p) {x : X} {M : ℝ}
    (hxM : dist x p ≤ M) (hfM : dist p (f p) / (1 - ρ) ≤ M) (n : ℕ) :
    dist (f (samSeq W T f α x n)) (T (samSeq W T f α x n)) ≤ 2 * M := by
  have hyp := samSeq_dist_fixedPt_le W hT hρ₀ hρ₁ hf hα hp hxM hfM n
  exact dist_step_zero_le_two_mul
    (by rw [dist_comm]; exact contraction_fixedPt_step hρ₀ hρ₁ hf hyp hfM)
    (dist_apply_fixedPt_le hT hp hyp)

/-- Explicit $O(1 / (n + J))$ step-displacement bound (`\eqref{SAM-as-reg}`) for SAM with step
sequence `α n = 1 - 2 / ((1 - ρ) * (n + J))` where `J = 2 * ⌈1 / (1 - ρ)⌉₊`. -/
theorem samSeq_dist_succ_le_div (W : WHyperbolicSpace X) {T f : X → X} {ρ : ℝ}
    (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ a b, dist (f a) (f b) ≤ ρ * dist a b)
    {p : X} (hp : Function.IsFixedPt T p) {x : X} {M : ℝ}
    (hxM : dist x p ≤ M) (hfM : dist p (f p) / (1 - ρ) ≤ M) (n : ℕ) :
    dist (samSeq W T f
          (fun m ↦ 1 - 2 / ((1 - ρ) * ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x (n + 1))
        (samSeq W T f
          (fun m ↦ 1 - 2 / ((1 - ρ) * ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x n) ≤
      2 * M * ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ) /
        ((1 - ρ) * ((n : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ))) := by
  set α : ℕ → ℝ := fun m ↦ 1 - 2 / ((1 - ρ) * ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))
  have hα : ∀ m, α m ∈ Icc (0 : ℝ) 1 := samSeq_param_mem_Icc hρ₁
  exact samParam_sabach_shtern_div (seq := samSeq W T f α x)
    (c := fun m ↦ dist (f (samSeq W T f α x m)) (T (samSeq W T f α x m)))
    hρ₀ hρ₁ (dist_nonneg.trans hxM)
    (dist_step_zero_le_two_mul (samSeq_dist_fixedPt_le W hT hρ₀ hρ₁ hf hα hp hxM hfM 1)
      (by simpa only [samSeq_zero] using hxM))
    (samSeq_dist_f_apply_le W hT hρ₀ hρ₁ hf hα hp hxM hfM)
    (fun m ↦ samSeq_dist_succ_le W hT hf hα x m) n

/-- Explicit $O(1 / (n + J))$ fixed-point residual bound (`\eqref{SAM-T-as-reg}`) for SAM with step
sequence `α n = 1 - 2 / ((1 - ρ) * (n + J))` where `J = 2 * ⌈1 / (1 - ρ)⌉₊`. -/
theorem samSeq_dist_apply_le_div (W : WHyperbolicSpace X) {T f : X → X} {ρ : ℝ}
    (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ a b, dist (f a) (f b) ≤ ρ * dist a b)
    {p : X} (hp : Function.IsFixedPt T p) {x : X} {M : ℝ}
    (hxM : dist x p ≤ M) (hfM : dist p (f p) / (1 - ρ) ≤ M) (n : ℕ) :
    dist (T (samSeq W T f
          (fun m ↦ 1 - 2 / ((1 - ρ) * ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x n))
        (samSeq W T f
          (fun m ↦ 1 - 2 / ((1 - ρ) * ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x n) ≤
      2 * M * (((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ) + 2) /
        ((1 - ρ) * ((n : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ))) := by
  set α : ℕ → ℝ := fun m ↦ 1 - 2 / ((1 - ρ) * ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))
  have hα : ∀ m, α m ∈ Icc (0 : ℝ) 1 := samSeq_param_mem_Icc hρ₁
  have hstep := samSeq_dist_apply_le W T f (α := α) x (hα n)
  rw [dist_comm (samSeq W T f α x n) (samSeq W T f α x (n + 1))] at hstep
  exact samParam_apply_le_div hρ₁ n hstep
    (samSeq_dist_succ_le_div W hT hρ₀ hρ₁ hf hp hxM hfM n)
    (samSeq_dist_f_apply_le W hT hρ₀ hρ₁ hf hα hp hxM hfM n)

/-- Linear rates of asymptotic regularity and $T$-asymptotic regularity
(`\eqref{def-rate-as-reg-SAM}`, `\eqref{def-rate-T-as-reg-SAM}`) for SAM in a $W$-hyperbolic space
with `K = ⌈1 / (1 - ρ)⌉₊`, `J = 2 * K`, and `α n = 1 - 2 / ((1 - ρ) * (n + J))`. -/
theorem samSeq_rates (W : WHyperbolicSpace X) {T f : X → X} {ρ : ℝ}
    (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ a b, dist (f a) (f b) ≤ ρ * dist a b)
    {p : X} (hp : Function.IsFixedPt T p) {x : X} {M : ℕ} (hM : 1 ≤ M)
    (hxM : dist x p ≤ (M : ℝ)) (hfM : dist p (f p) / (1 - ρ) ≤ (M : ℝ)) :
    IsConvergenceRate (fun n ↦ dist
          (samSeq W T f (fun m ↦ 1 - 2 / ((1 - ρ) *
            ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x n)
          (samSeq W T f (fun m ↦ 1 - 2 / ((1 - ρ) *
            ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x (n + 1)))
        (fun k ↦ 4 * M * ⌈1 / (1 - ρ)⌉₊ ^ 2 * (k + 1) - 2 * ⌈1 / (1 - ρ)⌉₊) ∧
      IsAsymptoticallyRegular (samSeq W T f (fun m ↦ 1 - 2 / ((1 - ρ) *
        ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x) ∧
      IsConvergenceRate (fun n ↦ dist
          (samSeq W T f (fun m ↦ 1 - 2 / ((1 - ρ) *
            ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x n)
          (T (samSeq W T f (fun m ↦ 1 - 2 / ((1 - ρ) *
            ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x n)))
        (fun k ↦ (4 * M * ⌈1 / (1 - ρ)⌉₊ ^ 2 + 4 * M * ⌈1 / (1 - ρ)⌉₊) * (k + 1) -
          2 * ⌈1 / (1 - ρ)⌉₊) ∧
      IsMapAsymptoticallyRegular T (samSeq W T f (fun m ↦ 1 - 2 / ((1 - ρ) *
        ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x) :=
  rates_of_sam_hyperbolic_bounds hρ₁ hM
    (samSeq_dist_succ_le_div W hT hρ₀ hρ₁ hf hp hxM hfM)
    (samSeq_dist_apply_le_div W hT hρ₀ hρ₁ hf hp hxM hfM)

/-- Explicit $O(1 / (n + 2))$ step-displacement bound (Corollary 3.4) for the Halpern iteration
with step sequence `α n = 1 - 2 / (n + 2)` (`ρ = 0` specialization of SAM). -/
theorem halpernSeq_dist_succ_le_div (W : WHyperbolicSpace X) {T : X → X}
    (hT : LipschitzWith 1 T) {p : X} (hp : Function.IsFixedPt T p)
    {u x : X} {M : ℝ} (hxM : dist x p ≤ M) (huM : dist u p ≤ M) (n : ℕ) :
    dist (halpernSeq W T (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) u x (n + 1))
        (halpernSeq W T (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) u x n) ≤ 4 * M / ((n : ℝ) + 2) := by
  have h := samSeq_dist_succ_le_div W hT (f := fun _ ↦ u) (ρ := 0) le_rfl zero_lt_one
    (fun _ _ ↦ by simp) hp hxM (by simpa [dist_comm] using huM) n
  rw [samParam_zero_eq, samSeq_const_eq_halpernSeq] at h
  simpa [show ⌈1 / (1 - (0 : ℝ))⌉₊ = 1 by norm_num, show (2 : ℝ) * M * 2 = 4 * M by ring] using h

/-- Explicit $O(1 / (n + 2))$ fixed-point residual bound (Corollary 3.4) for the Halpern iteration
with step sequence `α n = 1 - 2 / (n + 2)` (`ρ = 0` specialization of SAM). -/
theorem halpernSeq_dist_apply_le_div (W : WHyperbolicSpace X) {T : X → X}
    (hT : LipschitzWith 1 T) {p : X} (hp : Function.IsFixedPt T p)
    {u x : X} {M : ℝ} (hxM : dist x p ≤ M) (huM : dist u p ≤ M) (n : ℕ) :
    dist (T (halpernSeq W T (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) u x n))
        (halpernSeq W T (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) u x n) ≤ 8 * M / ((n : ℝ) + 2) := by
  have h := samSeq_dist_apply_le_div W hT (f := fun _ ↦ u) (ρ := 0) le_rfl zero_lt_one
    (fun _ _ ↦ by simp) hp hxM (by simpa [dist_comm] using huM) n
  rw [samParam_zero_eq, samSeq_const_eq_halpernSeq] at h
  simpa [show ⌈1 / (1 - (0 : ℝ))⌉₊ = 1 by norm_num, show 2 * M * ((2 : ℝ) + 2) = 8 * M by ring]
    using h

/-- Linear rates `4 * M * (k + 1) - 2` of asymptotic regularity and `8 * M * (k + 1) - 2` of
$T$-asymptotic regularity (Corollary 3.4) for the Halpern iteration with `α n = 1 - 2 / (n + 2)`. -/
theorem halpernSeq_rates (W : WHyperbolicSpace X) {T : X → X}
    (hT : LipschitzWith 1 T) {p : X} (hp : Function.IsFixedPt T p)
    {u x : X} {M : ℕ} (hM : 1 ≤ M) (hxM : dist x p ≤ (M : ℝ)) (huM : dist u p ≤ (M : ℝ)) :
    IsConvergenceRate (fun n ↦ dist (halpernSeq W T (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) u x n)
          (halpernSeq W T (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) u x (n + 1)))
        (fun k ↦ 4 * M * (k + 1) - 2) ∧
      IsAsymptoticallyRegular (halpernSeq W T (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) u x) ∧
      IsConvergenceRate (fun n ↦ dist (halpernSeq W T (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) u x n)
          (T (halpernSeq W T (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) u x n)))
        (fun k ↦ 8 * M * (k + 1) - 2) ∧
      IsMapAsymptoticallyRegular T (halpernSeq W T (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) u x) := by
  have h := samSeq_rates W hT (f := fun _ ↦ u) (ρ := 0) le_rfl zero_lt_one
    (fun _ _ ↦ by simp) hp hM hxM (by simpa [dist_comm] using huM)
  rw [samParam_zero_eq, samSeq_const_eq_halpernSeq] at h; exact rates_zero_simplify h

end SAM

/-! ### 3. Shifted Halpern Iteration and Lieder's Hilbert-Space Rate (Section 3.1) -/

section HalpernAndLieder

variable {X : Type*} [PseudoMetricSpace X]

/-- Index-shift identity for the Halpern iteration with `α 0 = 0` and `α n = 1 - 2 / (n + 1)` for
`n ≥ 1`: since `α 0 = 0` resets `x 1 = u`, `x (m + 1)` equals the Halpern sequence at `u`. -/
theorem halpernSeq_shifted_succ_eq (W : WHyperbolicSpace X) (T : X → X) (u x : X) (m : ℕ) :
    halpernSeq W T (fun n ↦ if n = 0 then (0 : ℝ) else 1 - 2 / ((n : ℝ) + 1)) u x (m + 1) =
      halpernSeq W T (fun k ↦ 1 - 2 / ((k : ℝ) + 2)) u u m := by
  induction m with
  | zero => simp only [halpernSeq_succ, halpernSeq_zero, ↓reduceIte, W.apply_zero]
  | succ m ih =>
    have hstep : (if m + 1 = 0 then (0 : ℝ) else 1 - 2 / (((m + 1 : ℕ) : ℝ) + 1)) =
        1 - 2 / ((m : ℝ) + 2) := by simp only [Nat.succ_ne_zero, ↓reduceIte]; push_cast; ring
    rw [halpernSeq_succ, ih, hstep, halpernSeq_succ]

/-- Linear rates `8 * M * (k + 1) - 1` and `16 * M * (k + 1) - 1` for the shifted Halpern
iteration (`α 0 = 0`, `α n = 1 - 2 / (n + 1)`).
Because `α 0 = 0` sets `x 1 = u`, the rates hold for every `x : X` assuming only `dist u p ≤ M`. -/
theorem halpernSeq_rates_shifted (W : WHyperbolicSpace X) {T : X → X}
    (hT : LipschitzWith 1 T) {p : X} (hp : Function.IsFixedPt T p)
    {u : X} (x : X) {M : ℕ} (hM : 1 ≤ M) (huM : dist u p ≤ (M : ℝ)) :
    IsConvergenceRate (fun n ↦ dist
          (halpernSeq W T (fun m ↦ if m = 0 then (0 : ℝ) else 1 - 2 / ((m : ℝ) + 1)) u x n)
          (halpernSeq W T (fun m ↦ if m = 0 then (0 : ℝ) else 1 - 2 / ((m : ℝ) + 1)) u x (n + 1)))
        (fun k ↦ 8 * M * (k + 1) - 1) ∧
      IsAsymptoticallyRegular
        (halpernSeq W T (fun m ↦ if m = 0 then (0 : ℝ) else 1 - 2 / ((m : ℝ) + 1)) u x) ∧
      IsConvergenceRate (fun n ↦ dist
          (halpernSeq W T (fun m ↦ if m = 0 then (0 : ℝ) else 1 - 2 / ((m : ℝ) + 1)) u x n)
          (T (halpernSeq W T (fun m ↦ if m = 0 then (0 : ℝ) else 1 - 2 / ((m : ℝ) + 1)) u x n)))
        (fun k ↦ 16 * M * (k + 1) - 1) ∧
      IsMapAsymptoticallyRegular T
        (halpernSeq W T (fun m ↦ if m = 0 then (0 : ℝ) else 1 - 2 / ((m : ℝ) + 1)) u x) := by
  obtain ⟨hsucc, _, happ, _⟩ := halpernSeq_rates W hT hp hM huM huM
  set s := halpernSeq W T (fun m ↦ if m = 0 then (0 : ℝ) else 1 - 2 / ((m : ℝ) + 1)) u x
  have hr1 : IsConvergenceRate (fun n ↦ dist (s n) (s (n + 1))) (fun k ↦ 8 * M * (k + 1) - 1) := by
    simpa only [show 2 * (4 * M) = 8 * M by omega] using isConvergenceRate_shifted_double
      (b := fun n ↦ dist (s n) (s (n + 1))) (c := 4 * M) (by omega)
      (by simpa only [s, halpernSeq_shifted_succ_eq] using hsucc)
  have hr2 : IsConvergenceRate (fun n ↦ dist (s n) (T (s n))) (fun k ↦ 16 * M * (k + 1) - 1) := by
    simpa only [show 2 * (8 * M) = 16 * M by omega] using isConvergenceRate_shifted_double
      (b := fun n ↦ dist (s n) (T (s n))) (c := 8 * M) (by omega)
      (by simpa only [s, halpernSeq_shifted_succ_eq] using happ)
  exact ⟨hr1, hr1.isAsymptoticallyRegular, hr2, hr2.isMapAsymptoticallyRegular⟩

/-- Bounded-space corollary of `halpernSeq_rates_shifted` when `dist a b ≤ M` (`1 ≤ M`) on `X`. -/
theorem halpernSeq_rates_shifted_of_diam_le (W : WHyperbolicSpace X) {T : X → X}
    (hT : LipschitzWith 1 T) (hFix : (Function.fixedPoints T).Nonempty)
    {M : ℕ} (hM : 1 ≤ M) (hdiam : ∀ a b : X, dist a b ≤ (M : ℝ)) (u x : X) :
    IsConvergenceRate (fun n ↦ dist
          (halpernSeq W T (fun m ↦ if m = 0 then (0 : ℝ) else 1 - 2 / ((m : ℝ) + 1)) u x n)
          (halpernSeq W T (fun m ↦ if m = 0 then (0 : ℝ) else 1 - 2 / ((m : ℝ) + 1)) u x (n + 1)))
        (fun k ↦ 8 * M * (k + 1) - 1) ∧
      IsAsymptoticallyRegular
        (halpernSeq W T (fun m ↦ if m = 0 then (0 : ℝ) else 1 - 2 / ((m : ℝ) + 1)) u x) ∧
      IsConvergenceRate (fun n ↦ dist
          (halpernSeq W T (fun m ↦ if m = 0 then (0 : ℝ) else 1 - 2 / ((m : ℝ) + 1)) u x n)
          (T (halpernSeq W T (fun m ↦ if m = 0 then (0 : ℝ) else 1 - 2 / ((m : ℝ) + 1)) u x n)))
        (fun k ↦ 16 * M * (k + 1) - 1) ∧
      IsMapAsymptoticallyRegular T
        (halpernSeq W T (fun m ↦ if m = 0 then (0 : ℝ) else 1 - 2 / ((m : ℝ) + 1)) u x) :=
  let ⟨p, hp⟩ := hFix; halpernSeq_rates_shifted W hT hp x hM (hdiam u p)

/-- Identification of `halpernSeq` (`u = x`, `α n = 1 - 1 / (n + 2)`) with `halpernIter`. -/
theorem halpernSeq_ofNormedSpace_eq_halpernIter {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (T : E → E) (x : E) :
    halpernSeq (ofNormedSpace E) T (fun n ↦ 1 - 1 / ((n : ℝ) + 2)) x x =
      MonotoneOperator.halpernIter T x := funext fun n ↦ by
  induction n with
  | zero => simp [halpernSeq_zero]
  | succ n ih =>
    have hpos : ((n : ℝ) + 2) ≠ 0 := by positivity
    rw [halpernSeq_succ, MonotoneOperator.halpernIter_succ, ih, ofNormedSpace_apply,
      show 1 - (1 - 1 / ((n : ℝ) + 2)) = 1 / ((n : ℝ) + 2) by ring,
      show 1 - 1 / ((n : ℝ) + 2) = ((n : ℝ) + 1) / ((n : ℝ) + 2) by field_simp [hpos]; ring,
      add_comm]

/-- Lieder's $O(1 / (n + 1))$ residual bound in a real inner product
space. -/
theorem norm_sub_halpernSeq_le_lieder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E → E} (hT : LipschitzWith 1 T) {p : E} (hp : Function.IsFixedPt T p)
    (x : E) (n : ℕ) :
    ‖halpernSeq (ofNormedSpace E) T (fun k ↦ 1 - 1 / ((k : ℝ) + 2)) x x n -
        T (halpernSeq (ofNormedSpace E) T (fun k ↦ 1 - 1 / ((k : ℝ) + 2)) x x n)‖ ≤
      2 * ‖x - p‖ / ((n : ℝ) + 1) := by
  rw [halpernSeq_ofNormedSpace_eq_halpernIter]
  exact MonotoneOperator.norm_sub_halpernIter_le hT hp x n

/-- Linear $T$-asymptotic regularity rate `2 * M * (k + 1) - 1` from Lieder's residual bound. -/
theorem halpernSeq_lieder_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E → E} (hT : LipschitzWith 1 T) {p : E} (hp : Function.IsFixedPt T p)
    {x : E} {M : ℕ} (hM : 1 ≤ M) (hxM : ‖x - p‖ ≤ (M : ℝ)) :
    IsConvergenceRate (fun n ↦ dist
          (halpernSeq (ofNormedSpace E) T (fun k ↦ 1 - 1 / ((k : ℝ) + 2)) x x n)
          (T (halpernSeq (ofNormedSpace E) T (fun k ↦ 1 - 1 / ((k : ℝ) + 2)) x x n)))
        (fun k ↦ 2 * M * (k + 1) - 1) ∧
      IsMapAsymptoticallyRegular T
        (halpernSeq (ofNormedSpace E) T (fun k ↦ 1 - 1 / ((k : ℝ) + 2)) x x) := by
  set s := halpernSeq (ofNormedSpace E) T (fun k ↦ 1 - 1 / ((k : ℝ) + 2)) x x
  have hrate : IsConvergenceRate (fun n ↦ dist (s n) (T (s n))) (fun k ↦ 2 * M * (k + 1) - 1) :=
    isConvergenceRate_nat_sub (N₀ := 0) (K := 2 * M) (D := 1) (by omega) (by omega) fun n _ ↦ by
      rw [dist_eq_norm]
      calc ‖s n - T (s n)‖ ≤ 2 * ‖x - p‖ / ((n : ℝ) + 1) := norm_sub_halpernSeq_le_lieder hT hp x n
        _ ≤ 2 * (M : ℝ) / ((n : ℝ) + 1) := by gcongr
        _ = ((2 * M : ℕ) : ℝ) / ((n : ℝ) + ((1 : ℕ) : ℝ)) := by push_cast; ring
  exact ⟨hrate, hrate.isMapAsymptoticallyRegular⟩

private lemma lieder_param_mem_Icc (k : ℕ) :
    (1 - 1 / ((k : ℝ) + 2)) ∈ Icc (0 : ℝ) 1 := by
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  exact ⟨sub_nonneg.2 ((div_le_one hk2).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])),
    sub_le_self _ (by positivity)⟩

private lemma lieder_potential_nonpos_subtype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (hC : (ofNormedSpace E).toConicalBicombing.IsConvex C)
    {T : C → C} (hT : LipschitzWith 1 T) (x : C) :
    ∀ k : ℕ,
      let s := halpernSeq ((ofNormedSpace E).subtype hC) T (fun m ↦ 1 - 1 / ((m : ℝ) + 2)) x x
      let z : ℕ → E := fun m ↦ (s m).1
      let Tz : ℕ → E := fun m ↦ (T (s m)).1
      ((k : ℝ) * ((k : ℝ) + 1) / 2) * ‖z k - Tz k‖ ^ 2 +
        ((k : ℝ) + 1) * ⟪z k - Tz k, z k - (x : E)⟫_ℝ ≤ 0 := by
  intro k
  dsimp only
  set s := halpernSeq ((ofNormedSpace E).subtype hC) T (fun m ↦ 1 - 1 / ((m : ℝ) + 2)) x x
  set z : ℕ → E := fun m ↦ (s m).1
  set Tz : ℕ → E := fun m ↦ (T (s m)).1
  induction k with
  | zero => simp [s]
  | succ k ih =>
    set a := z k - Tz k; set b := z (k + 1) - Tz (k + 1)
    set step := z (k + 1) - z k; set n : ℝ := (k : ℝ) + 1
    have hn1_pos : (0 : ℝ) < n + 1 := by positivity
    have hz' : z (k + 1) = (n / (n + 1)) • Tz k + (1 / (n + 1)) • (x : E) := by
      have hcoe : z (k + 1) =
          (1 - (1 - 1 / ((k : ℝ) + 2))) • (x : E) + (1 - 1 / ((k : ℝ) + 2)) • Tz k := by
        dsimp only [z, Tz, s]
        rw [halpernSeq_succ,
          (ofNormedSpace E).subtype_coe_apply_mem hC x (T (s k)) (lieder_param_mem_Icc k),
          ofNormedSpace_apply]
      have hn1_eq : (k : ℝ) + 2 = n + 1 := by dsimp only [n]; ring
      rw [hcoe, hn1_eq,
        show 1 - (1 - 1 / (n + 1)) = 1 / (n + 1) by ring,
        show 1 - 1 / (n + 1) = n / (n + 1) by field_simp [hn1_pos.ne']; ring,
        add_comm]
    have hns : (n + 1) • step = -(n • a) - (z k - (x : E)) := by
      calc (n + 1) • step
          = (n + 1) • ((n / (n + 1)) • Tz k + (1 / (n + 1)) • (x : E) - z k) := by
              dsimp only [step]; rw [hz']
        _ = ((n + 1) * (n / (n + 1))) • Tz k + ((n + 1) * (1 / (n + 1))) • (x : E) -
              (n + 1) • z k := by rw [smul_sub, smul_add, smul_smul, smul_smul]
        _ = n • Tz k + (1 : ℝ) • (x : E) - (n + 1) • z k := by
              rw [mul_div_cancel₀ _ hn1_pos.ne', mul_div_cancel₀ _ hn1_pos.ne']
        _ = -(n • a) - (z k - (x : E)) := by
              rw [one_smul, show (n + 1) • z k = n • z k + z k by rw [add_smul, one_smul],
                smul_sub n (z k) (Tz k)]; abel
    have hdz : z k - (x : E) = -((n + 1) • step) - n • a := by
      have h := congrArg (fun v ↦ v - (n + 1) • step + (z k - (x : E))) hns
      calc z k - (x : E) = (n + 1) • step - (n + 1) • step + (z k - (x : E)) := by abel
        _ = (-(n • a) - (z k - (x : E))) - (n + 1) • step + (z k - (x : E)) := h
        _ = -((n + 1) • step) - n • a := by abel
    have hdz' : z (k + 1) - (x : E) = -(n • (step + a)) := by
      calc z (k + 1) - (x : E) = (z k - (x : E)) + step := by dsimp only [step]; abel
        _ = -((n + 1) • step) - n • a + step := by rw [hdz]
        _ = -(n • (step + a)) := by rw [add_smul, one_smul, smul_add]; abel
    have hMk : ((k : ℝ) * ((k : ℝ) + 1) / 2) * ‖a‖ ^ 2 +
        ((k : ℝ) + 1) * ⟪a, z k - (x : E)⟫_ℝ =
      -(n * (n + 1) / 2) * (‖a‖ ^ 2 + 2 * ⟪a, step⟫_ℝ) := by
      rw [hdz, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, show (k : ℝ) = n - 1 by dsimp only [n]; ring]; ring
    have hMk1 : (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / 2) * ‖b‖ ^ 2 +
        (((k + 1 : ℕ) : ℝ) + 1) * ⟪b, z (k + 1) - (x : E)⟫_ℝ =
      (n * (n + 1) / 2) * (‖b‖ ^ 2 - 2 * ⟪b, step + a⟫_ℝ) := by
      rw [show ((k + 1 : ℕ) : ℝ) = n by dsimp only [n]; push_cast; ring, hdz', inner_neg_right,
        real_inner_smul_right]; ring
    have hdiff_id :
        (n * (n + 1) / 2) * (‖b‖ ^ 2 - 2 * ⟪b, step + a⟫_ℝ) -
          (-(n * (n + 1) / 2) * (‖a‖ ^ 2 + 2 * ⟪a, step⟫_ℝ)) =
        (n * (n + 1) / 2) * (‖Tz (k + 1) - Tz k‖ ^ 2 - ‖step‖ ^ 2) := by
      rw [show Tz (k + 1) - Tz k = (step + a) - b by dsimp only [step, a, b]; abel,
        norm_sub_sq_real (step + a) b, norm_add_sq_real step a, real_inner_comm (step + a) b,
        real_inner_comm step a]; ring
    have hlip : ‖Tz (k + 1) - Tz k‖ ≤ ‖step‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      change dist (T (s (k + 1))) (T (s k)) ≤ dist (s (k + 1)) (s k)
      simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul (s (k + 1)) (s k)
    have hstep_le : (n * (n + 1) / 2) * (‖Tz (k + 1) - Tz k‖ ^ 2 - ‖step‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2; linarith)
    have ih' : -(n * (n + 1) / 2) * (‖a‖ ^ 2 + 2 * ⟪a, step⟫_ℝ) ≤ 0 := by rwa [hMk] at ih
    rw [hMk1]; linarith [hdiff_id, hstep_le, ih']

/-- Lieder's $O(1 / (n + 1))$ residual bound for a nonexpansive self-map
`T : C → C` on an arbitrary convex subset `C` of a real inner product space `E`. -/
theorem dist_halpernSeq_le_lieder_subtype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (hC : (ofNormedSpace E).toConicalBicombing.IsConvex C)
    {T : C → C} (hT : LipschitzWith 1 T) {p : C} (hp : Function.IsFixedPt T p)
    (x : C) (n : ℕ) :
    let WC := (ofNormedSpace E).subtype hC
    let s := halpernSeq WC T (fun k ↦ 1 - 1 / ((k : ℝ) + 2)) x x
    dist (s n) (T (s n)) ≤ 2 * dist x p / ((n : ℝ) + 1) := by
  intro WC s
  set z : ℕ → E := fun m ↦ (s m).1
  set Tz : ℕ → E := fun m ↦ (T (s m)).1
  set u := z n - Tz n
  have hMk : ((n : ℝ) * ((n : ℝ) + 1) / 2) * ‖u‖ ^ 2 +
      ((n : ℝ) + 1) * ⟪u, z n - (x : E)⟫_ℝ ≤ 0 :=
    lieder_potential_nonpos_subtype hC hT x n
  have hfix : ‖Tz n - (p : E)‖ ≤ ‖z n - (p : E)‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    change dist (T (s n)) p ≤ dist (s n) p
    have h1 : dist (T (s n)) (T p) ≤ dist (s n) p := by
      simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul (s n) p
    rwa [hp.eq] at h1
  have hfix_sq : ‖Tz n - (p : E)‖ ^ 2 ≤ ‖z n - (p : E)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hfix 2
  rw [show Tz n - (p : E) = (z n - (p : E)) - u by dsimp only [u]; abel,
    norm_sub_sq_real (z n - (p : E)) u, real_inner_comm u (z n - (p : E))] at hfix_sq
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfix_scaled : (((n : ℝ) + 1) / 2) * ‖u‖ ^ 2 +
      ((n : ℝ) + 1) * ⟪u, (p : E) - z n⟫_ℝ ≤ 0 := by
    rw [show ⟪u, (p : E) - z n⟫_ℝ = -⟪u, z n - (p : E)⟫_ℝ by
      rw [← neg_sub (z n) (p : E), inner_neg_right]]; nlinarith [hfix_sq]
  have hsum : (((n : ℝ) + 1) ^ 2 / 2) * ‖u‖ ^ 2 ≤
      ((n : ℝ) + 1) * ⟪u, (x : E) - (p : E)⟫_ℝ := by
    have hinner : ⟪u, z n - (x : E)⟫_ℝ + ⟪u, (p : E) - z n⟫_ℝ = -⟪u, (x : E) - (p : E)⟫_ℝ := by
      rw [← inner_add_right, show (z n - (x : E)) + ((p : E) - z n) = -((x : E) - (p : E)) by abel,
        inner_neg_right]
    nlinarith [hMk, hfix_scaled, hinner]
  have hquad : (((n : ℝ) + 1) ^ 2 / 2) * ‖u‖ ^ 2 ≤
      ((n : ℝ) + 1) * (‖u‖ * ‖(x : E) - (p : E)‖) :=
    hsum.trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_real_inner_le_norm u ((x : E) - (p : E)))) hn1.le)
  have hdist_u : dist (s n) (T (s n)) = ‖u‖ := by
    rw [Subtype.dist_eq, dist_eq_norm]
  have hdist_xp : dist x p = ‖(x : E) - (p : E)‖ := by
    rw [Subtype.dist_eq, dist_eq_norm]
  rw [hdist_u, hdist_xp]
  by_cases hu : ‖u‖ = 0
  · rw [hu]; exact div_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) hn1.le
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    rw [le_div_iff₀ hn1]
    have hfac : ((n : ℝ) + 1) * ‖u‖ * (((n : ℝ) + 1) * ‖u‖) ≤
        ((n : ℝ) + 1) * ‖u‖ * (2 * ‖(x : E) - (p : E)‖) := by nlinarith
    linarith [le_of_mul_le_mul_left hfac (mul_pos hn1 hu_pos)]

/-- Linear $T$-asymptotic regularity rate `2 * M * (k + 1) - 1` from Lieder's residual bound on an
arbitrary convex subset `C` of a real inner product space `E`. -/
theorem halpernSeq_lieder_rate_subtype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (hC : (ofNormedSpace E).toConicalBicombing.IsConvex C)
    {T : C → C} (hT : LipschitzWith 1 T) {p : C} (hp : Function.IsFixedPt T p)
    {x : C} {M : ℕ} (hM : 1 ≤ M) (hxM : dist x p ≤ (M : ℝ)) :
    let WC := (ofNormedSpace E).subtype hC
    let s := halpernSeq WC T (fun k ↦ 1 - 1 / ((k : ℝ) + 2)) x x
    IsConvergenceRate (fun n ↦ dist (s n) (T (s n))) (fun k ↦ 2 * M * (k + 1) - 1) ∧
      IsMapAsymptoticallyRegular T s := by
  intro WC s
  have hrate : IsConvergenceRate (fun n ↦ dist (s n) (T (s n))) (fun k ↦ 2 * M * (k + 1) - 1) :=
    isConvergenceRate_nat_sub (N₀ := 0) (K := 2 * M) (D := 1) (by omega) (by omega) fun n _ ↦ by
      calc dist (s n) (T (s n)) ≤ 2 * dist x p / ((n : ℝ) + 1) :=
            dist_halpernSeq_le_lieder_subtype hC hT hp x n
        _ ≤ 2 * (M : ℝ) / ((n : ℝ) + 1) := by gcongr
        _ = ((2 * M : ℕ) : ℝ) / ((n : ℝ) + ((1 : ℕ) : ℝ)) := by push_cast; ring
  exact ⟨hrate, hrate.isMapAsymptoticallyRegular⟩

end HalpernAndLieder

/-! ### 4. Active Convex-Subset and Negative Sharpness Witnesses -/

section Witnesses

/-- Active non-vacuity witness on `C = Set.Icc (-1 : ℝ) 1` with `(ofNormedSpace ℝ).subtype`:
with `T y = -y`, `f y = (1 / 2) * y`, `x₀ = 1`, `p = 0`, and `M = 1`, all hypotheses of
`samSeq_rates`, `halpernSeq_rates`, `halpernSeq_rates_shifted`, `halpernSeq_lieder_rate` (on `ℝ`),
and `halpernSeq_lieder_rate_subtype` (on `C`) are jointly satisfied with `dist x₀ p = 1` and
non-constant iterates. -/
theorem sam_halpern_convex_subset_witness :
    let WC := (ofNormedSpace ℝ).subtype isConvex_Icc_neg_one_one
    let T : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 :=
      fun y ↦ ⟨-y.1, ⟨by linarith [y.2.2], by linarith [y.2.1]⟩⟩
    let f : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 :=
      fun y ↦ ⟨(1 / 2 : ℝ) * y.1, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩
    let x₀ : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
    let p : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
    let αSAM : ℕ → ℝ := fun m ↦ 1 - 2 / ((1 - (1 / 2 : ℝ)) *
      ((m : ℝ) + ((2 * ⌈1 / (1 - (1 / 2 : ℝ))⌉₊ : ℕ) : ℝ)))
    let seqSAM := samSeq WC T f αSAM x₀
    let seqHalp := halpernSeq WC T (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) x₀ x₀
    let seqShift := halpernSeq WC T
      (fun n ↦ if n = 0 then (0 : ℝ) else 1 - 2 / ((n : ℝ) + 1)) x₀ x₀
    let seqLieder := halpernSeq (ofNormedSpace ℝ) (fun y : ℝ ↦ -y)
      (fun k ↦ 1 - 1 / ((k : ℝ) + 2)) (1 : ℝ) (1 : ℝ)
    let seqLiederSub := halpernSeq WC T (fun k ↦ 1 - 1 / ((k : ℝ) + 2)) x₀ x₀
    Nontrivial (Icc (-1 : ℝ) 1) ∧ dist x₀ p = 1 ∧
      seqSAM 1 ≠ seqSAM 0 ∧ seqHalp 2 ≠ seqHalp 1 ∧
      seqShift 3 ≠ seqShift 2 ∧ seqLieder 1 ≠ seqLieder 0 ∧
      seqLiederSub 1 ≠ seqLiederSub 0 ∧
      (IsConvergenceRate (fun n ↦ dist (seqSAM n) (seqSAM (n + 1))) (fun k ↦ 16 * (k + 1) - 4) ∧
        IsAsymptoticallyRegular seqSAM ∧
        IsConvergenceRate (fun n ↦ dist (seqSAM n) (T (seqSAM n))) (fun k ↦ 24 * (k + 1) - 4) ∧
        IsMapAsymptoticallyRegular T seqSAM) ∧
      (IsConvergenceRate (fun n ↦ dist (seqHalp n) (seqHalp (n + 1))) (fun k ↦ 4 * (k + 1) - 2) ∧
        IsAsymptoticallyRegular seqHalp ∧
        IsConvergenceRate (fun n ↦ dist (seqHalp n) (T (seqHalp n))) (fun k ↦ 8 * (k + 1) - 2) ∧
        IsMapAsymptoticallyRegular T seqHalp) ∧
      (IsConvergenceRate (fun n ↦ dist (seqShift n) (seqShift (n + 1))) (fun k ↦ 8 * (k + 1) - 1) ∧
        IsAsymptoticallyRegular seqShift ∧
        IsConvergenceRate (fun n ↦ dist (seqShift n) (T (seqShift n))) (fun k ↦ 16 * (k + 1) - 1) ∧
        IsMapAsymptoticallyRegular T seqShift) ∧
      (IsConvergenceRate (fun n ↦ dist (seqLieder n) (-seqLieder n)) (fun k ↦ 2 * (k + 1) - 1) ∧
        IsMapAsymptoticallyRegular (fun y : ℝ ↦ -y) seqLieder) ∧
      (IsConvergenceRate (fun n ↦ dist (seqLiederSub n) (T (seqLiederSub n)))
          (fun k ↦ 2 * (k + 1) - 1) ∧
        IsMapAsymptoticallyRegular T seqLiederSub) := by
  intro WC T f x₀ p αSAM seqSAM seqHalp seqShift seqLieder seqLiederSub
  have hT : LipschitzWith 1 T := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp only [T]; rw [show -a.1 - -b.1 = -(a.1 - b.1) by ring, abs_neg]
  have hf : ∀ a b : Icc (-1 : ℝ) 1, dist (f a) (f b) ≤ (1 / 2 : ℝ) * dist a b := fun a b ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]; dsimp only [f]
    rw [show (1 / 2 : ℝ) * a.1 - (1 / 2 : ℝ) * b.1 = (1 / 2 : ℝ) * (a.1 - b.1) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hp : Function.IsFixedPt T p := Subtype.ext (by simp [T, p])
  have hdist_x₀p : dist x₀ p = 1 := by rw [Subtype.dist_eq, Real.dist_eq]; norm_num [x₀, p]
  have hxM : dist x₀ p ≤ ((1 : ℕ) : ℝ) := by rw [hdist_x₀p]; norm_num
  have hfM : dist p (f p) / (1 - (1 / 2 : ℝ)) ≤ ((1 : ℕ) : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq]; norm_num [f, p]
  have hK : ⌈1 / (1 - (1 / 2 : ℝ))⌉₊ = 2 := by
    rw [show 1 / (1 - (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  have hαSAM0 : αSAM 0 = 0 := by dsimp only [αSAM]; rw [hK]; norm_num
  have hSAM_ne : seqSAM 1 ≠ seqSAM 0 := fun h ↦ by
    have hval := congrArg Subtype.val h
    have h1 : (seqSAM 1).1 = 1 / 2 := by
      dsimp only [seqSAM]; rw [samSeq_succ, samSeq_zero, hαSAM0, WC.apply_zero]; norm_num [f, x₀]
    have h0 : (seqSAM 0).1 = 1 := by dsimp only [seqSAM]; rw [samSeq_zero]
    linarith
  have hHalp1 : seqHalp 1 = x₀ := by
    dsimp only [seqHalp]; rw [halpernSeq_succ, halpernSeq_zero,
      show 1 - 2 / (((0 : ℕ) : ℝ) + 2) = 0 by norm_num, WC.apply_zero]
  have hHalp_ne : seqHalp 2 ≠ seqHalp 1 := fun h ↦ by
    have hval := congrArg Subtype.val h
    have h2 : (seqHalp 2).1 = 1 / 3 := by
      have hseq2 : seqHalp 2 = WC x₀ (T (seqHalp 1)) (1 - 2 / (((1 : ℕ) : ℝ) + 2)) := by
        dsimp only [seqHalp]; rw [halpernSeq_succ]
      rw [hseq2, hHalp1, show 1 - 2 / (((1 : ℕ) : ℝ) + 2) = 1 / 3 by norm_num]; dsimp only [WC]
      rw [(ofNormedSpace ℝ).subtype_coe_apply_mem isConvex_Icc_neg_one_one _ _ (by norm_num),
        ofNormedSpace_apply]; norm_num [T, x₀]
    linarith [show (seqHalp 1).1 = 1 by rw [hHalp1]]
  have hr1 : (fun k : ℕ ↦ 4 * 1 * 2 ^ 2 * (k + 1) - 2 * 2) = fun k ↦ 16 * (k + 1) - 4 :=
    funext fun _ ↦ by ring_nf
  have hr2 : (fun k : ℕ ↦ (4 * 1 * 2 ^ 2 + 4 * 1 * 2) * (k + 1) - 2 * 2) =
      fun k ↦ 24 * (k + 1) - 4 := funext fun _ ↦ by ring_nf
  refine ⟨⟨⟨x₀, p, fun heq ↦ by have := congrArg Subtype.val heq; norm_num [x₀, p] at this⟩⟩,
    hdist_x₀p, hSAM_ne, hHalp_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show seqShift 3 = seqHalp 2 from halpernSeq_shifted_succ_eq WC T x₀ x₀ 2,
      show seqShift 2 = seqHalp 1 from halpernSeq_shifted_succ_eq WC T x₀ x₀ 1]; exact hHalp_ne
  · dsimp only [seqLieder]; rw [halpernSeq_succ, halpernSeq_zero, ofNormedSpace_apply]; norm_num
  · intro h
    have hval := congrArg Subtype.val h
    have h1 : (seqLiederSub 1).1 = 0 := by
      dsimp only [seqLiederSub]; rw [halpernSeq_succ, halpernSeq_zero]; dsimp only [WC]
      rw [(ofNormedSpace ℝ).subtype_coe_apply_mem isConvex_Icc_neg_one_one _ _ (by norm_num),
        ofNormedSpace_apply]; norm_num [T, x₀]
    have h0 : (seqLiederSub 0).1 = 1 := by dsimp only [seqLiederSub]; rw [halpernSeq_zero]
    linarith
  · dsimp only [seqSAM, αSAM]; simpa only [hK, hr1, hr2] using
      samSeq_rates WC hT (by norm_num) (by norm_num) hf hp le_rfl hxM hfM
  · simpa only [mul_one] using halpernSeq_rates WC hT hp le_rfl hxM hxM
  · simpa only [mul_one] using halpernSeq_rates_shifted WC hT hp x₀ le_rfl hxM
  · have hTr : LipschitzWith 1 (fun y : ℝ ↦ -y) := LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
        show -a - -b = -(a - b) by ring, abs_neg]
    simpa only [mul_one] using halpernSeq_lieder_rate hTr (p := (0 : ℝ))
      (by simp [Function.IsFixedPt]) (x := (1 : ℝ)) (M := 1) le_rfl (by norm_num)
  · simpa only [mul_one] using
      halpernSeq_lieder_rate_subtype isConvex_Icc_neg_one_one hT hp le_rfl hxM

/-- Negative sharpness witness on `C = Set.Icc (-1 : ℝ) 1`: for `T y = -y` and `x₀ = 1`, constant
weight `α n = 1` (Picard iteration) yields alternating iterates with step distance and residual `2`,
so neither asymptotic regularity nor $T$-asymptotic regularity holds. -/
theorem halpernSeq_const_one_not_asymptoticallyRegular_witness :
    let WC := (ofNormedSpace ℝ).subtype isConvex_Icc_neg_one_one
    let T : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 :=
      fun y ↦ ⟨-y.1, ⟨by linarith [y.2.2], by linarith [y.2.1]⟩⟩
    let x₀ : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
    let seq := halpernSeq WC T (fun _ ↦ (1 : ℝ)) x₀ x₀
    ¬ IsAsymptoticallyRegular seq ∧ ¬ IsMapAsymptoticallyRegular T seq := by
  intro WC T x₀ seq
  have hval : ∀ n : ℕ, (seq n).1 = (-1 : ℝ) ^ n := fun n ↦ by
    induction n with | zero => simp [seq, x₀] | succ n ih =>
      dsimp only [seq]; rw [halpernSeq_succ, WC.apply_one]
      change -(seq n).1 = (-1 : ℝ) ^ (n + 1); rw [ih, pow_succ]; ring
  have h2 : ∀ n : ℕ, |(-1 : ℝ) ^ n - -((-1 : ℝ) ^ n)| = 2 := fun n ↦ by
    rw [show (-1 : ℝ) ^ n - -((-1 : ℝ) ^ n) = 2 * (-1 : ℝ) ^ n by ring, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, mul_one, abs_of_pos two_pos]
  have hsucc : (fun n : ℕ ↦ dist (seq n) (seq (n + 1))) = fun _ ↦ (2 : ℝ) := funext fun n ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, hval n, hval (n + 1), pow_succ, mul_neg_one]; exact h2 n
  have hT : (fun n : ℕ ↦ dist (seq n) (T (seq n))) = fun _ ↦ (2 : ℝ) := funext fun n ↦ by
    rw [Subtype.dist_eq, Real.dist_eq]; change |(seq n).1 - -(seq n).1| = 2; rw [hval n]; exact h2 n
  exact ⟨fun h ↦ by rw [isAsymptoticallyRegular_iff, hsucc] at h
                    linarith [tendsto_nhds_unique tendsto_const_nhds h],
    fun h ↦ by rw [isMapAsymptoticallyRegular_iff, hT] at h
               linarith [tendsto_nhds_unique tendsto_const_nhds h]⟩

end Witnesses

end Papers.arxiv_2303_05406
