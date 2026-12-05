/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rich\'ard Gr\"unwald and Zsolt P\'ales, "On
   the invariance of the arithmetic mean with respect to generalized Bajraktarevi\'c means",
   arXiv:2303.10997 (v1), https://arxiv.org/abs/2303.10997v1 (DOI:
   https://doi.org/10.1007/s10474-022-01230-5). Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10997.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Open-Interval Calculus and Differentiability Order API

Foundational one-dimensional calculus on nonempty open real intervals `Real.IsOpenInterval` and
$n$-times differentiability (`DiffOrderOn`) for `arXiv:2303.10997v1`.

## Main declarations

- **Open-interval helpers on `Real.IsOpenInterval`**:
  `isOpenInterval_mem_nhds`, `isOpenInterval_uIcc_subset`, `isOpenInterval_Icc_subset`,
  `isOpenInterval_exists_ne_mem`, `eq_const_of_deriv_eq_zero`, `eqOn_iteratedDeriv`,
  `exists_open_ball_prod_subset_ne`, `exists_open_ball_prod_subset`.
- **Differentiability order `DiffOrderOn` API and closure rules**:
  `diffOrderOn_zero_iff`, `diffOrderOn_one_iff`, `diffOrderOn_succ_iff`,
  `diffOrderOn_succ_succ_iff_deriv`, `diffOrderOn_empty`, `DiffOrderOn.zero`,
  `DiffOrderOn.succ`, `DiffOrderOn.deriv`, `DiffOrderOn.mono`, `DiffOrderOn.continuousOn`,
  `DiffOrderOn.differentiableOn`, `DiffOrderOn.differentiableOn_iteratedDeriv`,
  `DiffOrderOn.continuousOn_iteratedDeriv`, `DiffOrderOn.of_le`, `DiffOrderOn.congrOn`,
  `DiffOrderOn.differentiableAt`, `DiffOrderOn.differentiableAt_iteratedDeriv`,
  `DiffOrderOn.hasDerivAt`, `DiffOrderOn.iteratedDeriv_succ`, `DiffOrderOn.contDiffOn_pred`,
  `diffOrderOn_of_contDiffOn`, `DiffOrderOn.const`, `DiffOrderOn.id`, `DiffOrderOn.fun_id`,
  `DiffOrderOn.neg`, `DiffOrderOn.smul`, `DiffOrderOn.add`, `DiffOrderOn.sub`,
  `DiffOrderOn.mul`, `DiffOrderOn.div`, `DiffOrderOn.comp`, `DiffOrderOn.intervalInv`.

## Source correspondence

- `main.tex` (`arXiv:2303.10997v1`):
  - Section 1 (`I` nonempty open real interval): open-interval topological and derivative helpers.
  - Section 2: `exists_open_ball_prod_subset`, `exists_open_ball_prod_subset_ne`,
    and the `DiffOrderOn` regularity calculus.

## Formalization notes

None.
-/

namespace Papers.arxiv_2303_10997

open Filter PaperLib Set Topology
open scoped Nat

public section

/-! ### 1. Open-Interval Helpers on `Real.IsOpenInterval` -/

/-- An open interval is a neighborhood of each of its points. -/
theorem isOpenInterval_mem_nhds {I : Set ℝ} (hI : Real.IsOpenInterval I) {x : ℝ} (hx : x ∈ I) :
    I ∈ 𝓝 x :=
  hI.isOpen.mem_nhds hx

/-- The closed unordered interval between two points of `I` lies in `I`. -/
theorem isOpenInterval_uIcc_subset {I : Set ℝ} (hI : Real.IsOpenInterval I) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) : uIcc x y ⊆ I :=
  hI.ordConnected.uIcc_subset hx hy

/-- The closed interval `[x, y]` between two points of `I` lies in `I`. -/
theorem isOpenInterval_Icc_subset {I : Set ℝ} (hI : Real.IsOpenInterval I) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) : Icc x y ⊆ I :=
  hI.ordConnected.out hx hy

/-- Any point `x₀` in an open interval `I` admits another point `x ∈ I` distinct from `x₀`. -/
theorem isOpenInterval_exists_ne_mem {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) : ∃ x ∈ I, x ≠ x₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI.isOpen x₀ hx₀
  refine ⟨x₀ + r / 2, hball ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
  exact half_lt_self hr

/-- A differentiable function on an open interval with vanishing derivative is constant on `I`. -/
theorem eq_const_of_deriv_eq_zero {I : Set ℝ} (hI : Real.IsOpenInterval I) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hderiv : ∀ x ∈ I, deriv f x = 0)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : f x = f y :=
  hI.isOpen.is_const_of_deriv_eq_zero hI.isPreconnected hf hderiv hx hy

/-- On an open interval `I`, functions agreeing on `I` have equal iterated derivatives on `I`. -/
theorem eqOn_iteratedDeriv {I : Set ℝ} (hI : Real.IsOpenInterval I) {f g : ℝ → ℝ}
    (heq : EqOn f g I) (k : ℕ) : EqOn (iteratedDeriv k f) (iteratedDeriv k g) I := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using heq
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (isOpenInterval_mem_nhds hI hx) ih)

/-- For any open set `U ⊆ ℝ × ℝ` containing the diagonal of an open interval `I` and any
`x₀ ∈ I`, there exist `x ∈ I` with `x ≠ x₀` and `ε > 0` such that `Metric.ball x₀ ε ⊆ I`,
`x ∉ Metric.ball x₀ ε`, and `{x} ×ˢ Metric.ball x₀ ε ⊆ U`. -/
theorem exists_open_ball_prod_subset_ne {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hdiag : ∀ x ∈ I, (x, x) ∈ U)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    ∃ x ∈ I, x ≠ x₀ ∧ ∃ ε > 0,
      Metric.ball x₀ ε ⊆ I ∧ x ∉ Metric.ball x₀ ε ∧ {x} ×ˢ Metric.ball x₀ ε ⊆ U := by
  have hU₁ : IsOpen {z : ℝ | z ∈ I ∧ (z, x₀) ∈ U} :=
    hI.isOpen.inter (hU.preimage (continuous_id.prodMk continuous_const))
  obtain ⟨δ, hδ, hball₁⟩ := Metric.isOpen_iff.mp hU₁ x₀ ⟨hx₀, hdiag x₀ hx₀⟩
  set x := x₀ + δ / 2
  have hxball : x ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hxI : x ∈ I := (hball₁ hxball).1
  have hxx₀ : (x, x₀) ∈ U := (hball₁ hxball).2
  have hxne : x ≠ x₀ := by dsimp only [x]; linarith
  have hU₂ : IsOpen {y : ℝ | y ∈ I ∧ (x, y) ∈ U} :=
    hI.isOpen.inter (hU.preimage (continuous_const.prodMk continuous_id))
  obtain ⟨ε₀, hε₀, hball₂⟩ := Metric.isOpen_iff.mp hU₂ x₀ ⟨hx₀, hxx₀⟩
  refine ⟨x, hxI, hxne, min ε₀ (δ / 2), lt_min hε₀ (half_pos hδ), ?_, ?_, ?_⟩
  · exact (Metric.ball_subset_ball (min_le_left _ _)).trans (fun y hy ↦ (hball₂ hy).1)
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ), not_lt]
    exact min_le_right _ _
  · rintro ⟨z, y⟩ ⟨hz, hy⟩
    rw [mem_singleton_iff] at hz
    subst hz
    exact (hball₂ (Metric.ball_subset_ball (min_le_left _ _) hy)).2

/-- For any open set `U ⊆ ℝ × ℝ` containing the diagonal of an open interval `I` and any
`x₀ ∈ I`, there exist `x ∈ I` with `x ≠ x₀` and `ε > 0` such that `Metric.ball x₀ ε ⊆ I`
and `{x} ×ˢ Metric.ball x₀ ε ⊆ U`. -/
theorem exists_open_ball_prod_subset {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hdiag : ∀ x ∈ I, (x, x) ∈ U)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    ∃ x ∈ I, x ≠ x₀ ∧ ∃ ε > 0, Metric.ball x₀ ε ⊆ I ∧ {x} ×ˢ Metric.ball x₀ ε ⊆ U := by
  obtain ⟨x, hx, hne, ε, hε, hball, -, hUball⟩ :=
    exists_open_ball_prod_subset_ne hI hU hdiag hx₀
  exact ⟨x, hx, hne, ε, hε, hball, hUball⟩

/-! ### 2. `DiffOrderOn` API and Differentiability Order Calculus -/

/-- `DiffOrderOn 0 f I` is equivalent to `ContinuousOn f I`. -/
theorem diffOrderOn_zero_iff (f : ℝ → ℝ) (I : Set ℝ) :
    DiffOrderOn 0 f I ↔ ContinuousOn f I := by
  simp [diffOrderOn_iff]

/-- `DiffOrderOn 1 f I` is equivalent to `DifferentiableOn ℝ f I`. -/
theorem diffOrderOn_one_iff (f : ℝ → ℝ) (I : Set ℝ) :
    DiffOrderOn 1 f I ↔ DifferentiableOn ℝ f I := by
  rw [diffOrderOn_iff]
  constructor
  · intro hf
    simpa using hf.2 0 Nat.zero_lt_one
  · intro hfd
    refine ⟨hfd.continuousOn, fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    simpa using hfd

/-- `DiffOrderOn (n + 1) f I` in terms of `DiffOrderOn n f I` and differentiability of
`iteratedDeriv n f`. -/
theorem diffOrderOn_succ_iff (n : ℕ) (f : ℝ → ℝ) (I : Set ℝ) :
    DiffOrderOn (n + 1) f I ↔
      DiffOrderOn n f I ∧ DifferentiableOn ℝ (iteratedDeriv n f) I := by
  rw [diffOrderOn_iff, diffOrderOn_iff]
  constructor
  · intro ⟨h0, hdiff⟩
    exact ⟨⟨h0, fun k hk ↦ hdiff k (Nat.lt_succ_of_lt hk)⟩, hdiff n (Nat.lt_succ_self n)⟩
  · rintro ⟨⟨h0, hdiff⟩, hdn⟩
    refine ⟨h0, fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact hdiff k hk
    · exact hdn

/-- For order `n + 2 ≥ 2`, `DiffOrderOn (n + 2) f I` is equivalent to differentiability of `f`
on `I` and `DiffOrderOn (n + 1) (deriv f) I`. -/
theorem diffOrderOn_succ_succ_iff_deriv (n : ℕ) (f : ℝ → ℝ) (I : Set ℝ) :
    DiffOrderOn (n + 2) f I ↔ DifferentiableOn ℝ f I ∧ DiffOrderOn (n + 1) (deriv f) I := by
  rw [diffOrderOn_iff, diffOrderOn_iff]
  constructor
  · intro ⟨_, hdiff⟩
    refine ⟨by simpa using hdiff 0 (Nat.zero_lt_succ _), ?_⟩
    refine ⟨?_, fun k hk ↦ ?_⟩
    · simpa using (hdiff 1 (by omega)).continuousOn
    · simpa only [← iteratedDeriv_succ'] using hdiff (k + 1) (Nat.succ_lt_succ hk)
  · rintro ⟨hfd, _, hdiff⟩
    refine ⟨hfd.continuousOn, fun k hk ↦ ?_⟩
    rcases k with _ | k
    · simpa using hfd
    · simpa only [iteratedDeriv_succ'] using hdiff k (Nat.succ_lt_succ_iff.mp hk)

/-- Every function satisfies `DiffOrderOn n f ∅`. -/
theorem diffOrderOn_empty (n : ℕ) (f : ℝ → ℝ) : DiffOrderOn n f ∅ :=
  (diffOrderOn_iff n f ∅).mpr ⟨continuousOn_empty f, fun _ _ ↦ differentiableOn_empty⟩

namespace DiffOrderOn

variable {m n : ℕ} {f g : ℝ → ℝ} {I J : Set ℝ}

/-- A continuous function on `I` has differentiability order `0` on `I`. -/
theorem zero (hf : ContinuousOn f I) : DiffOrderOn 0 f I :=
  (diffOrderOn_zero_iff f I).mpr hf

/-- Upgrade `DiffOrderOn n f I` to `DiffOrderOn (n + 1) f I` given differentiability of
`iteratedDeriv n f` on `I`. -/
theorem succ (hf : DiffOrderOn n f I) (hd : DifferentiableOn ℝ (iteratedDeriv n f) I) :
    DiffOrderOn (n + 1) f I :=
  (diffOrderOn_succ_iff n f I).mpr ⟨hf, hd⟩

/-- If `f` is `(n + 2)`-times differentiable on `I`, then `deriv f` is `(n + 1)`-times
differentiable on `I`. -/
theorem deriv (hf : DiffOrderOn (n + 2) f I) : DiffOrderOn (n + 1) (_root_.deriv f) I :=
  ((diffOrderOn_succ_succ_iff_deriv n f I).mp hf).2

/-- Restrict `DiffOrderOn` to a subset. -/
theorem mono (hf : DiffOrderOn n f I) (hJI : J ⊆ I) : DiffOrderOn n f J := by
  rw [diffOrderOn_iff] at hf ⊢
  exact ⟨hf.1.mono hJI, fun k hk ↦ (hf.2 k hk).mono hJI⟩

/-- Continuity of `f` on `I` from `DiffOrderOn n f I`. -/
theorem continuousOn (hf : DiffOrderOn n f I) : ContinuousOn f I :=
  ((diffOrderOn_iff n f I).mp hf).1

/-- Differentiability of `iteratedDeriv k f` on `I` for `k < n`. -/
theorem differentiableOn_iteratedDeriv (hf : DiffOrderOn n f I) {k : ℕ} (hk : k < n) :
    DifferentiableOn ℝ (iteratedDeriv k f) I :=
  ((diffOrderOn_iff n f I).mp hf).2 k hk

/-- Differentiability of `f` on `I` from `DiffOrderOn n f I` when `1 ≤ n`. -/
theorem differentiableOn (hf : DiffOrderOn n f I) (hn : 1 ≤ n) : DifferentiableOn ℝ f I := by
  simpa using hf.differentiableOn_iteratedDeriv hn

/-- Continuity of `iteratedDeriv k f` on `I` for `k < n`. -/
theorem continuousOn_iteratedDeriv (hf : DiffOrderOn n f I) {k : ℕ} (hk : k < n) :
    ContinuousOn (iteratedDeriv k f) I :=
  (hf.differentiableOn_iteratedDeriv hk).continuousOn

/-- Weaken differentiability order `n` to `m ≤ n`. -/
theorem of_le (hf : DiffOrderOn n f I) (hmn : m ≤ n) : DiffOrderOn m f I :=
  (diffOrderOn_iff m f I).mpr
    ⟨hf.continuousOn, fun _ hk ↦ hf.differentiableOn_iteratedDeriv (hk.trans_le hmn)⟩

/-- Transport `DiffOrderOn` along pointwise equality on an open interval `I`. -/
theorem congrOn (hf : DiffOrderOn n f I) (hI : Real.IsOpenInterval I) (heq : EqOn f g I) :
    DiffOrderOn n g I :=
  (diffOrderOn_iff n g I).mpr
    ⟨hf.continuousOn.congr (fun _ hx ↦ (heq hx).symm),
      fun k hk ↦ (hf.differentiableOn_iteratedDeriv hk).congr
        (fun _ hx ↦ (eqOn_iteratedDeriv hI heq k hx).symm)⟩

/-- Pointwise differentiability of `f` at `x ∈ I` on an open interval when `1 ≤ n`. -/
theorem differentiableAt (hf : DiffOrderOn n f I) (hI : Real.IsOpenInterval I) (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ I) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn hn).differentiableAt (isOpenInterval_mem_nhds hI hx)

/-- Pointwise differentiability of `iteratedDeriv k f` at `x ∈ I` on an open interval for
`k < n`. -/
theorem differentiableAt_iteratedDeriv (hf : DiffOrderOn n f I) (hI : Real.IsOpenInterval I)
    {k : ℕ} (hk : k < n) {x : ℝ} (hx : x ∈ I) : DifferentiableAt ℝ (iteratedDeriv k f) x :=
  (hf.differentiableOn_iteratedDeriv hk).differentiableAt (isOpenInterval_mem_nhds hI hx)

/-- `HasDerivAt` for `f` at `x ∈ I` on an open interval when `1 ≤ n`. -/
theorem hasDerivAt (hf : DiffOrderOn n f I) (hI : Real.IsOpenInterval I) (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ I) : HasDerivAt f (_root_.deriv f x) x :=
  (hf.differentiableAt hI hn hx).hasDerivAt

/-- `HasDerivAt` for `iteratedDeriv k f` with derivative `iteratedDeriv (k + 1) f x` at
`x ∈ I` on an open interval for `k < n`. -/
theorem iteratedDeriv_succ (hf : DiffOrderOn n f I) (hI : Real.IsOpenInterval I)
    {k : ℕ} (hk : k < n) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [_root_.iteratedDeriv_succ]
  exact (hf.differentiableAt_iteratedDeriv hI hk hx).hasDerivAt

/-- Any `n`-times differentiable function on an open interval `I` (`1 ≤ n`) is `C^{n-1}` on `I`. -/
theorem contDiffOn_pred (hf : DiffOrderOn n f I) (hI : Real.IsOpenInterval I) (hn : 1 ≤ n) :
    ContDiffOn ℝ (n - 1 : ℕ) f I := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hI.isOpen.uniqueDiffOn]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · have hm' : m < n := by omega
    exact (continuousOn_congr (iteratedDerivWithin_of_isOpen hI.isOpen)).2
      (hf.continuousOn_iteratedDeriv hm')
  · have hm' : m < n := by omega
    exact (differentiableOn_congr (iteratedDerivWithin_of_isOpen hI.isOpen)).2
      (hf.differentiableOn_iteratedDeriv hm')

end DiffOrderOn

/-- On an open interval `I`, any `C^n` function is `n`-times differentiable. -/
theorem diffOrderOn_of_contDiffOn {n : ℕ} {f : ℝ → ℝ} {I : Set ℝ}
    (hf : ContDiffOn ℝ n f I) (hI : Real.IsOpenInterval I) : DiffOrderOn n f I := by
  have hcd :=
    (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hI.isOpen.uniqueDiffOn).mp hf
  refine (diffOrderOn_iff n f I).mpr ⟨hf.continuousOn, fun k hk ↦ ?_⟩
  exact (differentiableOn_congr (iteratedDerivWithin_of_isOpen hI.isOpen)).mp (hcd.2 k hk)

namespace DiffOrderOn

variable {n : ℕ} {f g : ℝ → ℝ} {I J : Set ℝ}

/-- Constant functions have differentiability order `n` on any set. -/
theorem const (n : ℕ) (c : ℝ) (I : Set ℝ) : DiffOrderOn n (fun _ ↦ c) I := by
  refine (diffOrderOn_iff n _ I).mpr ⟨continuousOn_const, fun k _ ↦ ?_⟩
  rw [show iteratedDeriv k (fun _ : ℝ ↦ c) = fun _ ↦ if k = 0 then c else 0 from
    funext fun _ ↦ iteratedDeriv_const]
  exact differentiableOn_const _

/-- The identity function has differentiability order `n` on any set. -/
theorem id (n : ℕ) (I : Set ℝ) : DiffOrderOn n _root_.id I := by
  refine (diffOrderOn_iff n _root_.id I).mpr ⟨continuousOn_id, fun k _ ↦ ?_⟩
  rw [show iteratedDeriv k (_root_.id : ℝ → ℝ) =
      fun x ↦ if k = 0 then x else if k = 1 then 1 else 0 from funext fun _ ↦ iteratedDeriv_id]
  rcases k with _ | _ | k
  · exact differentiableOn_id
  · exact differentiableOn_const _
  · exact differentiableOn_const _

/-- The identity function `fun x ↦ x` has differentiability order `n` on any set. -/
theorem fun_id (n : ℕ) (I : Set ℝ) : DiffOrderOn n (fun x ↦ x) I :=
  DiffOrderOn.id n I

/-- Negation of a function of differentiability order `n` on `I`. -/
theorem neg (hf : DiffOrderOn n f I) : DiffOrderOn n (fun x ↦ -f x) I := by
  refine (diffOrderOn_iff n _ I).mpr ⟨hf.continuousOn.neg, fun k hk ↦ ?_⟩
  rw [show iteratedDeriv k (fun x ↦ -f x) = fun x ↦ -iteratedDeriv k f x from
    funext fun _ ↦ iteratedDeriv_fun_neg k f _]
  exact (hf.differentiableOn_iteratedDeriv hk).neg

/-- Constant scalar multiple of a function of differentiability order `n` on `I`. -/
theorem smul (hf : DiffOrderOn n f I) (c : ℝ) : DiffOrderOn n (fun x ↦ c * f x) I := by
  refine (diffOrderOn_iff n _ I).mpr ⟨continuousOn_const.mul hf.continuousOn, fun k hk ↦ ?_⟩
  rw [show iteratedDeriv k (fun x ↦ c * f x) = fun x ↦ c * iteratedDeriv k f x from
    funext fun _ ↦ iteratedDeriv_const_mul_field c f]
  exact (hf.differentiableOn_iteratedDeriv hk).const_mul c

/-- Sum of two functions of differentiability order `n` on an open interval. -/
theorem add (hf : DiffOrderOn n f I) (hI : Real.IsOpenInterval I) (hg : DiffOrderOn n g I) :
    DiffOrderOn n (fun x ↦ f x + g x) I := by
  induction n generalizing f g with
  | zero =>
    exact (diffOrderOn_zero_iff _ _).mpr (hf.continuousOn.add hg.continuousOn)
  | succ m ih =>
    rcases m with _ | k
    · exact (diffOrderOn_one_iff _ _).mpr
        ((hf.differentiableOn le_rfl).add (hg.differentiableOn le_rfl))
    · refine (diffOrderOn_succ_succ_iff_deriv k _ I).mpr ?_
      refine ⟨(hf.differentiableOn (by omega)).add (hg.differentiableOn (by omega)), ?_⟩
      refine (ih hf.deriv hg.deriv).congrOn hI fun x hx ↦ ?_
      exact (deriv_fun_add (hf.differentiableAt hI (by omega) hx)
        (hg.differentiableAt hI (by omega) hx)).symm

/-- Difference of two functions of differentiability order `n` on an open interval. -/
theorem sub (hf : DiffOrderOn n f I) (hI : Real.IsOpenInterval I) (hg : DiffOrderOn n g I) :
    DiffOrderOn n (fun x ↦ f x - g x) I :=
  (hf.add hI hg.neg).congrOn hI fun x _ ↦ (sub_eq_add_neg (f x) (g x)).symm

/-- Product of two functions of differentiability order `n` on an open interval. -/
theorem mul (hf : DiffOrderOn n f I) (hI : Real.IsOpenInterval I) (hg : DiffOrderOn n g I) :
    DiffOrderOn n (fun x ↦ f x * g x) I := by
  induction n generalizing f g with
  | zero =>
    exact (diffOrderOn_zero_iff _ _).mpr (hf.continuousOn.mul hg.continuousOn)
  | succ m ih =>
    rcases m with _ | k
    · exact (diffOrderOn_one_iff _ _).mpr
        ((hf.differentiableOn le_rfl).mul (hg.differentiableOn le_rfl))
    · refine (diffOrderOn_succ_succ_iff_deriv k _ I).mpr ?_
      refine ⟨(hf.differentiableOn (by omega)).mul (hg.differentiableOn (by omega)), ?_⟩
      have hprod := (ih hf.deriv (hg.of_le (by omega))).add hI
        (ih (hf.of_le (by omega)) hg.deriv)
      refine hprod.congrOn hI fun x hx ↦ ?_
      exact (deriv_fun_mul (hf.differentiableAt hI (by omega) hx)
        (hg.differentiableAt hI (by omega) hx)).symm

/-- Quotient of two functions of differentiability order `n` on an open interval where the
denominator does not vanish. -/
theorem div (hf : DiffOrderOn n f I) (hI : Real.IsOpenInterval I) (hg : DiffOrderOn n g I)
    (hg0 : ∀ x ∈ I, g x ≠ 0) : DiffOrderOn n (fun x ↦ f x / g x) I := by
  induction n generalizing f g with
  | zero =>
    exact (diffOrderOn_zero_iff _ _).mpr (hf.continuousOn.div hg.continuousOn hg0)
  | succ m ih =>
    rcases m with _ | k
    · exact (diffOrderOn_one_iff _ _).mpr
        ((hf.differentiableOn le_rfl).div (hg.differentiableOn le_rfl) hg0)
    · refine (diffOrderOn_succ_succ_iff_deriv k _ I).mpr ?_
      refine ⟨(hf.differentiableOn (by omega)).div (hg.differentiableOn (by omega)) hg0, ?_⟩
      have hnum : DiffOrderOn (k + 1)
          (fun x ↦ _root_.deriv f x * g x - f x * _root_.deriv g x) I :=
        (hf.deriv.mul hI (hg.of_le (by omega))).sub hI ((hf.of_le (by omega)).mul hI hg.deriv)
      have hden : DiffOrderOn (k + 1) (fun x ↦ g x * g x) I :=
        (hg.of_le (by omega)).mul hI (hg.of_le (by omega))
      have hquot := ih hnum hden (fun x hx ↦ mul_ne_zero (hg0 x hx) (hg0 x hx))
      refine hquot.congrOn hI fun x hx ↦ ?_
      dsimp only
      rw [← sq]
      exact (deriv_fun_div (hf.differentiableAt hI (by omega) hx)
        (hg.differentiableAt hI (by omega) hx) (hg0 x hx)).symm

/-- Composition of two functions of differentiability order `n` on open intervals. -/
theorem comp (hf : DiffOrderOn n f J) (hJ : Real.IsOpenInterval J) (hg : DiffOrderOn n g I)
    (hI : Real.IsOpenInterval I) (hmaps : MapsTo g I J) :
    DiffOrderOn n (fun x ↦ f (g x)) I := by
  induction n generalizing f g with
  | zero =>
    exact (diffOrderOn_zero_iff _ _).mpr (hf.continuousOn.comp hg.continuousOn hmaps)
  | succ m ih =>
    rcases m with _ | k
    · exact (diffOrderOn_one_iff _ _).mpr
        ((hf.differentiableOn le_rfl).comp (hg.differentiableOn le_rfl) hmaps)
    · refine (diffOrderOn_succ_succ_iff_deriv k _ I).mpr ?_
      refine ⟨(hf.differentiableOn (by omega)).comp (hg.differentiableOn (by omega)) hmaps, ?_⟩
      have hcomp := (ih hf.deriv (hg.of_le (by omega)) hmaps).mul hI hg.deriv
      refine hcomp.congrOn hI fun x hx ↦ ?_
      exact (((hf.differentiableAt hJ (by omega) (hmaps hx)).hasDerivAt.comp x
        (hg.differentiableAt hI (by omega) hx).hasDerivAt).deriv).symm

/-- The inverse `Real.intervalInv I f` of a function of differentiability order `n` (`1 ≤ n`) with
nonvanishing derivative on an open interval `I` has differentiability order `n` on `f '' I`. -/
theorem intervalInv (hf : DiffOrderOn n f I) (hI : Real.IsOpenInterval I) (hn : 1 ≤ n)
    (hderiv : ∀ x ∈ I, _root_.deriv f x ≠ 0) :
    DiffOrderOn n (Real.intervalInv I f) (f '' I) := by
  have hf_mono : StrictMonoOn f I ∨ StrictAntiOn f I :=
    hI.strictMonoOn_or_strictAntiOn (hf.differentiableOn hn) hderiv
  have himg : Real.IsOpenInterval (f '' I) := hI.image hf.continuousOn hf_mono
  have hdiff1 : DifferentiableOn ℝ (Real.intervalInv I f) (f '' I) := by
    intro y hy
    have hx : Real.intervalInv I f y ∈ I := Real.intervalInv_mem hy
    have hfx : f (Real.intervalInv I f y) = y := Real.apply_intervalInv_eq hy
    have hd := Real.hasDerivAt_intervalInv hI (hf.differentiableOn hn) hderiv hx
    rw [hfx] at hd
    exact hd.differentiableAt.differentiableWithinAt
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | k
    · exact (diffOrderOn_one_iff _ _).mpr hdiff1
    · refine (diffOrderOn_succ_succ_iff_deriv k _ (f '' I)).mpr ⟨hdiff1, ?_⟩
      have hinv_ih : DiffOrderOn (k + 1) (Real.intervalInv I f) (f '' I) :=
        ih (hf.of_le (by omega)) (by omega)
      have hmaps : MapsTo (Real.intervalInv I f) (f '' I) I :=
        fun _ hy ↦ Real.intervalInv_mem hy
      have hden :
          DiffOrderOn (k + 1) (fun y ↦ _root_.deriv f (Real.intervalInv I f y)) (f '' I) :=
        hf.deriv.comp hI hinv_ih himg hmaps
      have hquot : DiffOrderOn (k + 1)
          (fun y ↦ 1 / _root_.deriv f (Real.intervalInv I f y)) (f '' I) :=
        (DiffOrderOn.const (k + 1) 1 (f '' I)).div himg hden
          (fun y hy ↦ hderiv _ (Real.intervalInv_mem hy))
      refine hquot.congrOn himg fun y hy ↦ ?_
      have hx : Real.intervalInv I f y ∈ I := Real.intervalInv_mem hy
      have hfx : f (Real.intervalInv I f y) = y := Real.apply_intervalInv_eq hy
      have hd := Real.hasDerivAt_intervalInv hI (hf.differentiableOn (by omega)) hderiv hx
      rw [hfx] at hd
      dsimp only
      rw [hd.deriv, one_div]

end DiffOrderOn

end

end Papers.arxiv_2303_10997
