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

/-!
# Alternative Iterative Method (`arXiv:2303.05406`, Section 3.3)

This module formalizes Section 3.3 (`\label{aim-main-lemma}`, `\eqref{aim-main-ineq}`,
`\eqref{aim-main-T-ineq}`, lines 313–347 of
`main.tex`) of Cheval and Leuștean (`arXiv:2303.05406v3`): linear
rates of asymptotic regularity and $T$-asymptotic regularity for the alternative iterative method
(AIM) $x_{n+1} = T((1 - \alpha_n) f(x_n) + \alpha_n x_n)$ and Xu's alternative regularization
method ($f \equiv u$, $\rho = 0$) in $W$-hyperbolic spaces, together with active convex-subset and
negative sharpness witnesses.

## Main declarations

- **Section 3.3**: `altIterSeq_dist_succ_le`,
  `altIterSeq_dist_apply_le`, `altIterSeq_dist_fixedPt_le`, `altIterSeq_dist_self_f_le`.
- **Section 3.3 linear rates**: `altIterSeq_dist_succ_le_div`, `altIterSeq_dist_apply_le_div`,
  `altIterSeq_rates`, `altIterSeq_const_rates`.
- **Witnesses**: `altIterSeq_convex_subset_witness`,
  `altIterSeq_const_one_not_asymptoticallyRegular_witness`.
-/

public section

namespace Papers.arxiv_2303_05406

open Set Metric Metric.WHyperbolicSpace
open scoped NNReal

/-! ### 1. Local Arithmetic and Contraction Helpers -/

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
    _ ≤ dist p (f p) + ρ * dist p y := by gcongr; exact hf p y
    _ = dist p (f p) + ρ * dist y p := by rw [dist_comm p y]
    _ ≤ (1 - ρ) * M + ρ * M := by gcongr
    _ = M := by ring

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
  have hr1 : (fun k : ℕ ↦ 4 * M * 1 ^ 2 * (k + 1) - 2 * 1) = fun k ↦ 4 * M * (k + 1) - 2 :=
    funext fun _ ↦ by ring_nf
  have hr2 : (fun k : ℕ ↦ (4 * M * 1 ^ 2 + 4 * M * 1) * (k + 1) - 2 * 1) =
      fun k ↦ 8 * M * (k + 1) - 2 := funext fun _ ↦ by ring_nf
  simpa only [hK, hr1, hr2] using h

end Helpers

/-! ### 2. Section 3.3: Alternative Iterative Method -/

section AIM

variable {X : Type*} [PseudoMetricSpace X]

/-- One-step displacement inequality for AIM (`\eqref{aim-main-ineq}`): for a $1$-Lipschitz map `T`,
a `ρ`-Lipschitz map `f`, and weights `α n ∈ [0, 1]`,
`dist (x (n + 2)) (x (n + 1)) ≤ (1 - (1 - ρ) * (1 - α (n + 1))) * dist (x (n + 1)) (x n) +`
`|α n - α (n + 1)| * dist (x n) (f (x n))`. -/
theorem altIterSeq_dist_succ_le (W : WHyperbolicSpace X) {T f : X → X} {α : ℕ → ℝ} {ρ : ℝ}
    (hT : LipschitzWith 1 T) (hf : ∀ a b, dist (f a) (f b) ≤ ρ * dist a b)
    (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (x : X) (n : ℕ) :
    dist (altIterSeq W T f α x (n + 2)) (altIterSeq W T f α x (n + 1)) ≤
      (1 - (1 - ρ) * (1 - α (n + 1))) *
          dist (altIterSeq W T f α x (n + 1)) (altIterSeq W T f α x n) +
        |α n - α (n + 1)| * dist (altIterSeq W T f α x n) (f (altIterSeq W T f α x n)) := by
  set y := altIterSeq W T f α x n; set y' := altIterSeq W T f α x (n + 1)
  have h1α : 0 ≤ 1 - α (n + 1) := sub_nonneg.2 (hα (n + 1)).2
  calc dist (altIterSeq W T f α x (n + 2)) (altIterSeq W T f α x (n + 1))
      = dist (T (W (f y') y' (α (n + 1)))) (T (W (f y) y (α n))) := by
          simp only [y, y', altIterSeq_succ]
    _ ≤ dist (W (f y') y' (α (n + 1))) (W (f y) y (α n)) := by
        simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul _ _
    _ ≤ (1 - α (n + 1)) * dist (f y') (f y) + α (n + 1) * dist y' y +
          |α (n + 1) - α n| * dist (f y) y := W.dist_conical_hetero (hα (n + 1)) (hα n)
    _ ≤ (1 - α (n + 1)) * (ρ * dist y' y) + α (n + 1) * dist y' y +
          |α (n + 1) - α n| * dist (f y) y := by gcongr; exact hf y' y
    _ = (1 - (1 - ρ) * (1 - α (n + 1))) * dist y' y +
          |α n - α (n + 1)| * dist y (f y) := by
        rw [abs_sub_comm (α (n + 1)) (α n), dist_comm (f y) y]; ring

/-- Residual inequality for AIM (`\eqref{aim-main-T-ineq}`) at step `n` with $1$-Lipschitz `T` and
`α n ∈ [0, 1]`: `dist (x n) (T (x n)) ≤ dist (x (n + 1)) (x n) + (1 - α n) * dist (x n) (f (x n))`.
-/
theorem altIterSeq_dist_apply_le (W : WHyperbolicSpace X) {T : X → X} (f : X → X) {α : ℕ → ℝ}
    (hT : LipschitzWith 1 T) (x : X) {n : ℕ} (hαn : α n ∈ Icc (0 : ℝ) 1) :
    dist (altIterSeq W T f α x n) (T (altIterSeq W T f α x n)) ≤
      dist (altIterSeq W T f α x (n + 1)) (altIterSeq W T f α x n) +
        (1 - α n) * dist (altIterSeq W T f α x n) (f (altIterSeq W T f α x n)) := by
  set y := altIterSeq W T f α x n
  calc dist y (T y)
      ≤ dist y (altIterSeq W T f α x (n + 1)) + dist (altIterSeq W T f α x (n + 1)) (T y) :=
        dist_triangle _ _ _
    _ = dist (altIterSeq W T f α x (n + 1)) y + dist (T (W (f y) y (α n))) (T y) := by
        rw [dist_comm y (altIterSeq W T f α x (n + 1)), altIterSeq_succ]
    _ ≤ dist (altIterSeq W T f α x (n + 1)) y + dist (W (f y) y (α n)) y := by
        gcongr; simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul _ _
    _ = dist (altIterSeq W T f α x (n + 1)) y + (1 - α n) * dist y (f y) := by
        rw [W.dist_apply_target _ _ hαn, dist_comm (f y) y]

/-- Uniform fixed-point ball invariance for AIM: for a $1$-Lipschitz map `T`
with fixed point `p`, a `ρ`-contraction `f` (`0 ≤ ρ < 1`), weights `α n ∈ [0, 1]`, and `M`
satisfying `dist x p ≤ M` and `dist p (f p) / (1 - ρ) ≤ M`, every AIM iterate stays within distance
`M` of `p`. -/
theorem altIterSeq_dist_fixedPt_le (W : WHyperbolicSpace X) {T f : X → X} {α : ℕ → ℝ} {ρ : ℝ}
    (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ a b, dist (f a) (f b) ≤ ρ * dist a b) (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    {p : X} (hp : Function.IsFixedPt T p) {x : X} {M : ℝ}
    (hxM : dist x p ≤ M) (hfM : dist p (f p) / (1 - ρ) ≤ M) (n : ℕ) :
    dist (altIterSeq W T f α x n) p ≤ M := by
  induction n with
  | zero => rw [altIterSeq_zero]; exact hxM
  | succ n ih =>
    set y := altIterSeq W T f α x n
    have h1α : 0 ≤ 1 - α n := sub_nonneg.2 (hα n).2; have hα0 : 0 ≤ α n := (hα n).1
    calc dist (altIterSeq W T f α x (n + 1)) p
        = dist (T (W (f y) y (α n))) (T p) := by rw [altIterSeq_succ, hp.eq]
      _ ≤ dist (W (f y) y (α n)) p := by
          simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul _ _
      _ = dist p (W (f y) y (α n)) := dist_comm _ _
      _ ≤ (1 - α n) * dist p (f y) + α n * dist p y := W.dist_le_convex_comb (hα n)
      _ ≤ (1 - α n) * M + α n * M := by
          gcongr
          · exact contraction_fixedPt_step hρ₀ hρ₁ hf ih hfM
          · rwa [dist_comm]
      _ = M := by ring

/-- Uniform bound `dist (x n) (f (x n)) ≤ 2 * M` for AIM under the fixed-point
radius hypotheses of `altIterSeq_dist_fixedPt_le`. -/
theorem altIterSeq_dist_self_f_le (W : WHyperbolicSpace X) {T f : X → X} {α : ℕ → ℝ} {ρ : ℝ}
    (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ a b, dist (f a) (f b) ≤ ρ * dist a b) (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    {p : X} (hp : Function.IsFixedPt T p) {x : X} {M : ℝ}
    (hxM : dist x p ≤ M) (hfM : dist p (f p) / (1 - ρ) ≤ M) (n : ℕ) :
    dist (altIterSeq W T f α x n) (f (altIterSeq W T f α x n)) ≤ 2 * M := by
  have hyp := altIterSeq_dist_fixedPt_le W hT hρ₀ hρ₁ hf hα hp hxM hfM n
  exact dist_step_zero_le_two_mul hyp
    (by rw [dist_comm]; exact contraction_fixedPt_step hρ₀ hρ₁ hf hyp hfM)

/-- Explicit $O(1 / (n + J))$ step-displacement bound for AIM with step sequence
`α n = 1 - 2 / ((1 - ρ) * (n + J))` where `J = 2 * ⌈1 / (1 - ρ)⌉₊`. -/
theorem altIterSeq_dist_succ_le_div (W : WHyperbolicSpace X) {T f : X → X} {ρ : ℝ}
    (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ a b, dist (f a) (f b) ≤ ρ * dist a b)
    {p : X} (hp : Function.IsFixedPt T p) {x : X} {M : ℝ}
    (hxM : dist x p ≤ M) (hfM : dist p (f p) / (1 - ρ) ≤ M) (n : ℕ) :
    dist (altIterSeq W T f
          (fun m ↦ 1 - 2 / ((1 - ρ) * ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x (n + 1))
        (altIterSeq W T f
          (fun m ↦ 1 - 2 / ((1 - ρ) * ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x n) ≤
      2 * M * ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ) /
        ((1 - ρ) * ((n : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ))) := by
  set α : ℕ → ℝ := fun m ↦ 1 - 2 / ((1 - ρ) * ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))
  have hα : ∀ m, α m ∈ Icc (0 : ℝ) 1 := samSeq_param_mem_Icc hρ₁
  exact samParam_sabach_shtern_div (seq := altIterSeq W T f α x)
    (c := fun m ↦ dist (altIterSeq W T f α x m) (f (altIterSeq W T f α x m)))
    hρ₀ hρ₁ (dist_nonneg.trans hxM)
    (dist_step_zero_le_two_mul (altIterSeq_dist_fixedPt_le W hT hρ₀ hρ₁ hf hα hp hxM hfM 1)
      (altIterSeq_dist_fixedPt_le W hT hρ₀ hρ₁ hf hα hp hxM hfM 0))
    (altIterSeq_dist_self_f_le W hT hρ₀ hρ₁ hf hα hp hxM hfM)
    (fun m ↦ by simpa only [abs_sub_comm] using altIterSeq_dist_succ_le W hT hf hα x m) n

/-- Explicit $O(1 / (n + J))$ fixed-point residual bound for AIM with step sequence
`α n = 1 - 2 / ((1 - ρ) * (n + J))` where `J = 2 * ⌈1 / (1 - ρ)⌉₊`. -/
theorem altIterSeq_dist_apply_le_div (W : WHyperbolicSpace X) {T f : X → X} {ρ : ℝ}
    (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ a b, dist (f a) (f b) ≤ ρ * dist a b)
    {p : X} (hp : Function.IsFixedPt T p) {x : X} {M : ℝ}
    (hxM : dist x p ≤ M) (hfM : dist p (f p) / (1 - ρ) ≤ M) (n : ℕ) :
    dist (T (altIterSeq W T f
          (fun m ↦ 1 - 2 / ((1 - ρ) * ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x n))
        (altIterSeq W T f
          (fun m ↦ 1 - 2 / ((1 - ρ) * ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x n) ≤
      2 * M * (((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ) + 2) /
        ((1 - ρ) * ((n : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ))) := by
  have hα := samSeq_param_mem_Icc hρ₁
  exact samParam_apply_le_div hρ₁ n (altIterSeq_dist_apply_le W f hT x (hα n))
    (altIterSeq_dist_succ_le_div W hT hρ₀ hρ₁ hf hp hxM hfM n)
    (altIterSeq_dist_self_f_le W hT hρ₀ hρ₁ hf hα hp hxM hfM n)

/-- Linear rates of asymptotic regularity and $T$-asymptotic regularity for AIM in a $W$-hyperbolic
space with `K = ⌈1 / (1 - ρ)⌉₊`, `J = 2 * K`, and `α n = 1 - 2 / ((1 - ρ) * (n + J))`. -/
theorem altIterSeq_rates (W : WHyperbolicSpace X) {T f : X → X} {ρ : ℝ}
    (hT : LipschitzWith 1 T) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ a b, dist (f a) (f b) ≤ ρ * dist a b)
    {p : X} (hp : Function.IsFixedPt T p) {x : X} {M : ℕ} (hM : 1 ≤ M)
    (hxM : dist x p ≤ (M : ℝ)) (hfM : dist p (f p) / (1 - ρ) ≤ (M : ℝ)) :
    IsConvergenceRate (fun n ↦ dist
          (altIterSeq W T f (fun m ↦ 1 - 2 / ((1 - ρ) *
            ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x n)
          (altIterSeq W T f (fun m ↦ 1 - 2 / ((1 - ρ) *
            ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x (n + 1)))
        (fun k ↦ 4 * M * ⌈1 / (1 - ρ)⌉₊ ^ 2 * (k + 1) - 2 * ⌈1 / (1 - ρ)⌉₊) ∧
      IsAsymptoticallyRegular (altIterSeq W T f (fun m ↦ 1 - 2 / ((1 - ρ) *
        ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x) ∧
      IsConvergenceRate (fun n ↦ dist
          (altIterSeq W T f (fun m ↦ 1 - 2 / ((1 - ρ) *
            ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x n)
          (T (altIterSeq W T f (fun m ↦ 1 - 2 / ((1 - ρ) *
            ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x n)))
        (fun k ↦ (4 * M * ⌈1 / (1 - ρ)⌉₊ ^ 2 + 4 * M * ⌈1 / (1 - ρ)⌉₊) * (k + 1) -
          2 * ⌈1 / (1 - ρ)⌉₊) ∧
      IsMapAsymptoticallyRegular T (altIterSeq W T f (fun m ↦ 1 - 2 / ((1 - ρ) *
        ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) x) :=
  rates_of_sam_hyperbolic_bounds hρ₁ hM
    (altIterSeq_dist_succ_le_div W hT hρ₀ hρ₁ hf hp hxM hfM)
    (altIterSeq_dist_apply_le_div W hT hρ₀ hρ₁ hf hp hxM hfM)

/-- Linear rates `4 * M * (k + 1) - 2` and `8 * M * (k + 1) - 2` for Xu's alternative
regularization method (`altIterSeq` with constant contraction `f = fun _ ↦ u`, `ρ = 0`, and
`α n = 1 - 2 / (n + 2)`). -/
theorem altIterSeq_const_rates (W : WHyperbolicSpace X) {T : X → X}
    (hT : LipschitzWith 1 T) {p : X} (hp : Function.IsFixedPt T p)
    {u x : X} {M : ℕ} (hM : 1 ≤ M) (hxM : dist x p ≤ (M : ℝ)) (huM : dist u p ≤ (M : ℝ)) :
    IsConvergenceRate (fun n ↦ dist
          (altIterSeq W T (fun _ ↦ u) (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) x n)
          (altIterSeq W T (fun _ ↦ u) (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) x (n + 1)))
        (fun k ↦ 4 * M * (k + 1) - 2) ∧
      IsAsymptoticallyRegular (altIterSeq W T (fun _ ↦ u) (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) x) ∧
      IsConvergenceRate (fun n ↦ dist
          (altIterSeq W T (fun _ ↦ u) (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) x n)
          (T (altIterSeq W T (fun _ ↦ u) (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) x n)))
        (fun k ↦ 8 * M * (k + 1) - 2) ∧
      IsMapAsymptoticallyRegular T
        (altIterSeq W T (fun _ ↦ u) (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) x) := by
  have h := altIterSeq_rates W hT (f := fun _ ↦ u) (ρ := 0) le_rfl zero_lt_one
    (fun _ _ ↦ by simp) hp hM hxM (by simpa [dist_comm] using huM)
  rw [samParam_zero_eq] at h; exact rates_zero_simplify h

end AIM

/-! ### 3. Active Convex-Subset and Negative Sharpness Witnesses -/

section Witnesses

/-- Active non-vacuity witness on the nontrivial convex subset `C = Set.Icc (-1 : ℝ) 1` equipped
with `(ofNormedSpace ℝ).subtype`: with `T y = -y`, `f y = (1 / 2) * y`, `x₀ = 1`, `p = 0`, and
`M = 1`, all hypotheses of `altIterSeq_rates` and `altIterSeq_const_rates` are jointly satisfied
with nonzero initial distance `dist x₀ p = 1`, non-constant iterates, and explicit linear rates. -/
theorem altIterSeq_convex_subset_witness :
    let WC := (ofNormedSpace ℝ).subtype isConvex_Icc_neg_one_one
    let T : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 :=
      fun y ↦ ⟨-y.1, ⟨by linarith [y.2.2], by linarith [y.2.1]⟩⟩
    let f : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 :=
      fun y ↦ ⟨(1 / 2 : ℝ) * y.1, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩
    let x₀ : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
    let p : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
    let αAIM : ℕ → ℝ := fun m ↦ 1 - 2 / ((1 - (1 / 2 : ℝ)) *
      ((m : ℝ) + ((2 * ⌈1 / (1 - (1 / 2 : ℝ))⌉₊ : ℕ) : ℝ)))
    let seqAIM := altIterSeq WC T f αAIM x₀
    let seqConst := altIterSeq WC T (fun _ ↦ x₀) (fun m ↦ 1 - 2 / ((m : ℝ) + 2)) x₀
    Nontrivial (Icc (-1 : ℝ) 1) ∧ dist x₀ p = 1 ∧
      seqAIM 1 ≠ seqAIM 0 ∧ seqConst 1 ≠ seqConst 0 ∧
      (IsConvergenceRate (fun n ↦ dist (seqAIM n) (seqAIM (n + 1))) (fun k ↦ 16 * (k + 1) - 4) ∧
        IsAsymptoticallyRegular seqAIM ∧
        IsConvergenceRate (fun n ↦ dist (seqAIM n) (T (seqAIM n))) (fun k ↦ 24 * (k + 1) - 4) ∧
        IsMapAsymptoticallyRegular T seqAIM) ∧
      (IsConvergenceRate (fun n ↦ dist (seqConst n) (seqConst (n + 1))) (fun k ↦ 4 * (k + 1) - 2) ∧
        IsAsymptoticallyRegular seqConst ∧
        IsConvergenceRate (fun n ↦ dist (seqConst n) (T (seqConst n))) (fun k ↦ 8 * (k + 1) - 2) ∧
        IsMapAsymptoticallyRegular T seqConst) := by
  intro WC T f x₀ p αAIM seqAIM seqConst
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
  have hαAIM0 : αAIM 0 = 0 := by dsimp only [αAIM]; rw [hK]; norm_num
  have hAIM_ne : seqAIM 1 ≠ seqAIM 0 := fun h ↦ by
    have hval := congrArg Subtype.val h
    have h1 : (seqAIM 1).1 = -(1 / 2 : ℝ) := by
      dsimp only [seqAIM]; rw [altIterSeq_succ, altIterSeq_zero, hαAIM0, WC.apply_zero]
      norm_num [T, f, x₀]
    have h0 : (seqAIM 0).1 = 1 := by dsimp only [seqAIM]; rw [altIterSeq_zero]
    linarith
  have hConst_ne : seqConst 1 ≠ seqConst 0 := fun h ↦ by
    have hval := congrArg Subtype.val h
    have h1 : (seqConst 1).1 = -1 := by
      dsimp only [seqConst]; rw [altIterSeq_succ, altIterSeq_zero,
        show 1 - 2 / (((0 : ℕ) : ℝ) + 2) = 0 by norm_num, WC.apply_zero]
    have h0 : (seqConst 0).1 = 1 := by dsimp only [seqConst]; rw [altIterSeq_zero]
    linarith
  have hr1 : (fun k : ℕ ↦ 4 * 1 * 2 ^ 2 * (k + 1) - 2 * 2) = fun k ↦ 16 * (k + 1) - 4 :=
    funext fun _ ↦ by ring_nf
  have hr2 : (fun k : ℕ ↦ (4 * 1 * 2 ^ 2 + 4 * 1 * 2) * (k + 1) - 2 * 2) =
      fun k ↦ 24 * (k + 1) - 4 := funext fun _ ↦ by ring_nf
  refine ⟨⟨⟨x₀, p, fun heq ↦ by have := congrArg Subtype.val heq; norm_num [x₀, p] at this⟩⟩,
    hdist_x₀p, hAIM_ne, hConst_ne, ?_, ?_⟩
  · dsimp only [seqAIM, αAIM]; simpa only [hK, hr1, hr2] using
      altIterSeq_rates WC hT (by norm_num) (by norm_num) hf hp le_rfl hxM hfM
  · dsimp only [seqConst]; simpa only [mul_one] using
      altIterSeq_const_rates WC hT hp le_rfl hxM hxM

/-- Negative sharpness witness on `C = Set.Icc (-1 : ℝ) 1`: for `T y = -y`, `f y = (1 / 2) * y`,
and `x₀ = 1`, taking constant weight `α n = 1` yields alternating iterates with constant step
distance and residual `2`, so neither asymptotic regularity nor $T$-asymptotic regularity holds. -/
theorem altIterSeq_const_one_not_asymptoticallyRegular_witness :
    let WC := (ofNormedSpace ℝ).subtype isConvex_Icc_neg_one_one
    let T : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 :=
      fun y ↦ ⟨-y.1, ⟨by linarith [y.2.2], by linarith [y.2.1]⟩⟩
    let f : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 :=
      fun y ↦ ⟨(1 / 2 : ℝ) * y.1, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩
    let x₀ : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
    let seq := altIterSeq WC T f (fun _ ↦ (1 : ℝ)) x₀
    ¬ IsAsymptoticallyRegular seq ∧ ¬ IsMapAsymptoticallyRegular T seq := by
  intro WC T f x₀ seq
  have hval : ∀ n : ℕ, (seq n).1 = (-1 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => dsimp only [seq]; rw [altIterSeq_zero]; norm_num [x₀]
    | succ n ih =>
      dsimp only [seq]; rw [altIterSeq_succ, WC.apply_one]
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
