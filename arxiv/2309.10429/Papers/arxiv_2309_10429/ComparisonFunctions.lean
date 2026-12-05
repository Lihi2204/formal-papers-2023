module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoran D. Mitrovic, Ivan D. Arandjelovic,
   "Some fixed points results for extended nonlinear contractions defined on $d-CS$ spaces",
   arXiv:2309.10429, https://arxiv.org/abs/2309.10429. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Comparison Functions, Contraction Classes, and Picard Iteration

This module formalizes under standard Lean axioms the fixed-point iteration preliminaries,
contraction classes, comparison functions on $[0, +\infty)$ (modeled canonically on `ℝ≥0`),
directional upper limits, and the comparison-function class $\Phi$ studied by Aranđelović and
Mitrović in `arXiv:2309.10429`.

## Main declarations

* `Papers.arxiv_2309_10429.picardIter`: the sequence of Picard iterates $f^n(x_0)$ of a
  self-map $f : X \to X$.
* `Papers.arxiv_2309_10429.IsContraction`, `IsNonlinearContraction`,
  `IsExtendedNonlinearContraction`: Banach contractions, nonlinear contractions, and extended
  nonlinear contractions with respect to a distance functional $d : X \to X \to \mathbb{R}$.
* `Papers.arxiv_2309_10429.unique_fixedPt_and_tendsto_picardIter_of_iterate`,
  `tendsto_iterate_of_forall_iterate`, `tendsto_comp_picardIter_of_forall_iterate`: deduction of
  unique fixed points and global Picard-iterate convergence for $f$ from those of a positive
  iterate $f^l$.
* `Papers.arxiv_2309_10429.IsComparisonFun`: comparison functions $\varphi : \mathbb{R}_{\ge 0}
  \to \mathbb{R}_{\ge 0}$ satisfying $\varphi(0) = 0$ and $\varphi(r) < r$ for all $r > 0$.
* `Papers.arxiv_2309_10429.isComparisonFun_of_monotone_tendsto_iterate_zero`: Zitarosa's
  observation that monotonicity together with $\varphi^n(r) \to 0$ for all $r > 0$ implies the
  comparison-function axioms.
* `Papers.arxiv_2309_10429.rightLimsup`, `leftLimsup`: guarded right and left upper limits
  $\limsup_{t \to r^+} \varphi(t)$ and $\limsup_{t \to r^-} \varphi(t)$ on `ℝ≥0`, together with
  Boyd–Wong and Browder comparison-function bridges and $\varepsilon$-$\delta$ characterizations.
* `Papers.arxiv_2309_10429.exists_Ioo_eq_of_monotone_rightLimsup_eq`: flat-interval constancy
  on $(r, r + \varepsilon)$ for monotone comparison functions with iterate convergence to $0$
  whenever $\limsup_{t \to r^+} \varphi(t) = r$.
* `Papers.arxiv_2309_10429.tendsto_iterate_zero_of_rightLimsup_lt`,
  `tendsto_iterate_zero_of_exists_Ioo_le`,
  `tendsto_iterate_zero_of_rightLimsup_lt_or_exists_Ioo_le`: convergence $\varphi^n(s) \to 0$
  under Boyd–Wong or Pasicki right-neighborhood conditions.
* `Papers.arxiv_2309_10429.MemPhi`, `supComparison`: the comparison-function class $\Phi$,
  its prefix-supremum monotone envelope $\phi(t) = \sup_{u \in [0, t]} \varphi(u)$, closure of
  $\Phi$ under `supComparison`, positive iterates of monotone members, and finite maxima.
* `Papers.arxiv_2309_10429.truncatedHalfPhi`: concrete witness in $\Phi$ given by
  $\varphi(t) = t / 2$ on $[0, 1/2]$ and $\varphi(t) = 1 / 2$ on $(1/2, +\infty)$, exercising the
  critical equality case $\limsup_{t \to (1/2)^+} \varphi(t) = 1 / 2$.

## Source correspondence

* Section 2.1, Picard iterates and contractions `(1)`–`(3)`: `picardIter`, `IsContraction`,
  `IsNonlinearContraction`, `IsExtendedNonlinearContraction`,
  `IsContraction.isNonlinearContraction`, `IsNonlinearContraction.isExtendedNonlinearContraction`.
* Section 2.1, Remarks 2.1–2.3 (Zitarosa, Bianchini–Grandolfi, Boyd–Wong, Browder):
  `isComparisonFun_of_monotone_tendsto_iterate_zero`,
  `isComparisonFun_of_monotone_summable_iterate`, `rightLimsup_lt_of_rightLimsup_le_apply`,
  `exists_rightLimsup_le_of_rightLimsup_lt`, `rightLimsup_eq_of_continuousWithinAt`,
  `tendsto_iterate_zero_of_continuousWithinAt`.
* Section 2.1, Lemma 2.4: `isFixedPt_iff_of_iterate_unique`,
  `existsUnique_fixedPt_of_iterate`, `tendsto_iterate_of_forall_iterate`,
  `tendsto_picardIter_of_forall_iterate`, `tendsto_comp_picardIter_of_forall_iterate`,
  `unique_fixedPt_and_tendsto_picardIter_of_iterate`.
* Section 2.3, Comparison functions and Proposition 2.8: `IsComparisonFun`,
  `rightLimsup`, `leftLimsup`, `exists_Ioo_eq_of_monotone_rightLimsup_eq`.
* Section 2.3, Proposition 2.9: `tendsto_iterate_zero_of_rightLimsup_lt`,
  `tendsto_iterate_zero_of_exists_Ioo_le`,
  `tendsto_iterate_zero_of_rightLimsup_lt_or_exists_Ioo_le`.
* Section 2.3, Lemma 2.10 and Section 4, class $\Phi$: `MemPhi`, `supComparison`,
  `monotone_supComparison`, `le_supComparison`, `isComparisonFun_supComparison`,
  `memPhi_supComparison`, `tendsto_iterate_supComparison_zero`, `MemPhi.tendsto_iterate_zero`,
  `MemPhi.iterate_of_monotone`.
* Section 4, Example 4.1 and Lemma 4.2: `truncatedHalfPhi`,
  `memPhi_truncatedHalfPhi`, `rightLimsup_truncatedHalfPhi_half`, `MemPhi.sup`,
  `MemPhi.finset_sup'`, `exists_monotone_memPhi_le`, `exists_monotone_memPhi_le_three`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal Topology
open Filter Set Function

namespace Papers.arxiv_2309_10429

/-! ### Picard iterates and contraction classes -/

/-- The sequence of Picard iterates (orbit) `n ↦ f^[n] x₀` of a self-map `f : X → X` starting at
`x₀ : X`. -/
def picardIter {X : Type*} (f : X → X) (x₀ : X) (n : ℕ) : X :=
  f^[n] x₀

/-- Definitional unfolding of `picardIter`. -/
theorem picardIter_def {X : Type*} (f : X → X) (x₀ : X) (n : ℕ) :
    picardIter f x₀ n = f^[n] x₀ :=
  rfl

/-- Evaluation of `picardIter` at step `n`. -/
@[simp, grind =]
theorem picardIter_apply {X : Type*} (f : X → X) (x₀ : X) (n : ℕ) :
    picardIter f x₀ n = f^[n] x₀ :=
  rfl

/-- The zeroth Picard iterate is the initial point `x₀`. -/
@[simp]
theorem picardIter_zero {X : Type*} (f : X → X) (x₀ : X) :
    picardIter f x₀ 0 = x₀ :=
  rfl

/-- The `(n + 1)`-th Picard iterate applies `f` to the `n`-th Picard iterate. -/
theorem picardIter_succ {X : Type*} (f : X → X) (x₀ : X) (n : ℕ) :
    picardIter f x₀ (n + 1) = f (picardIter f x₀ n) :=
  Function.iterate_succ_apply' f n x₀

/-- Addition law for Picard iterates. -/
theorem picardIter_add {X : Type*} (f : X → X) (x₀ : X) (m n : ℕ) :
    picardIter f x₀ (m + n) = picardIter f (picardIter f x₀ n) m :=
  Function.iterate_add_apply f m n x₀

/-- Subsequence law relating `l * k` steps of `picardIter f` to `k` steps of `picardIter (f^[l])`.
-/
theorem picardIter_mul {X : Type*} (f : X → X) (x₀ : X) (l k : ℕ) :
    picardIter f x₀ (l * k) = picardIter (f^[l]) x₀ k := by
  simp [Function.iterate_mul]

/-- A self-map `f : X → X` is a Banach contraction with respect to `d : X → X → ℝ` if there exists
`α ∈ [0, 1)` such that `d (f x) (f y) ≤ α * d x y` for all `x, y : X`. -/
def IsContraction {X : Type*} (d : X → X → ℝ) (f : X → X) : Prop :=
  ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ ∀ x y, d (f x) (f y) ≤ α * d x y

/-- Definitional unfolding of `IsContraction`. -/
theorem isContraction_def {X : Type*} (d : X → X → ℝ) (f : X → X) :
    IsContraction d f = (∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ ∀ x y, d (f x) (f y) ≤ α * d x y) :=
  rfl

/-- Characterization of `IsContraction`. -/
@[simp, grind =]
theorem isContraction_iff {X : Type*} {d : X → X → ℝ} {f : X → X} :
    IsContraction d f ↔ ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ ∀ x y, d (f x) (f y) ≤ α * d x y :=
  Iff.rfl

/-- A self-map `f : X → X` is a nonlinear contraction with respect to `d : X → X → ℝ` if there
exists `φ : ℝ≥0 → ℝ≥0` with `φ r < r` for all `r > 0` such that
`d (f x) (f y) ≤ φ (Real.toNNReal (d x y))` for all `x, y : X`. -/
def IsNonlinearContraction {X : Type*} (d : X → X → ℝ) (f : X → X) : Prop :=
  ∃ φ : ℝ≥0 → ℝ≥0, (∀ r > 0, φ r < r) ∧ ∀ x y, d (f x) (f y) ≤ (φ (Real.toNNReal (d x y)) : ℝ)

/-- Definitional unfolding of `IsNonlinearContraction`. -/
theorem isNonlinearContraction_def {X : Type*} (d : X → X → ℝ) (f : X → X) :
    IsNonlinearContraction d f =
      (∃ φ : ℝ≥0 → ℝ≥0, (∀ r > 0, φ r < r) ∧
        ∀ x y, d (f x) (f y) ≤ (φ (Real.toNNReal (d x y)) : ℝ)) :=
  rfl

/-- Characterization of `IsNonlinearContraction`. -/
@[simp, grind =]
theorem isNonlinearContraction_iff {X : Type*} {d : X → X → ℝ} {f : X → X} :
    IsNonlinearContraction d f ↔
      ∃ φ : ℝ≥0 → ℝ≥0, (∀ r > 0, φ r < r) ∧
        ∀ x y, d (f x) (f y) ≤ (φ (Real.toNNReal (d x y)) : ℝ) :=
  Iff.rfl

/-- A self-map `f : X → X` is an extended nonlinear contraction with respect to `d : X → X → ℝ`
if there exists `φ : ℝ≥0 → ℝ≥0` with `φ r < r` for all `r > 0` such that
`d (f x) (f y) ≤ max (φ (d x y)) (max (φ (d x (f x))) (φ (d y (f y))))` for all `x, y : X`. -/
def IsExtendedNonlinearContraction {X : Type*} (d : X → X → ℝ) (f : X → X) : Prop :=
  ∃ φ : ℝ≥0 → ℝ≥0, (∀ r > 0, φ r < r) ∧ ∀ x y,
    d (f x) (f y) ≤ max (φ (Real.toNNReal (d x y)) : ℝ)
      (max (φ (Real.toNNReal (d x (f x))) : ℝ) (φ (Real.toNNReal (d y (f y))) : ℝ))

/-- Definitional unfolding of `IsExtendedNonlinearContraction`. -/
theorem isExtendedNonlinearContraction_def {X : Type*} (d : X → X → ℝ) (f : X → X) :
    IsExtendedNonlinearContraction d f =
      (∃ φ : ℝ≥0 → ℝ≥0, (∀ r > 0, φ r < r) ∧ ∀ x y,
        d (f x) (f y) ≤ max (φ (Real.toNNReal (d x y)) : ℝ)
          (max (φ (Real.toNNReal (d x (f x))) : ℝ) (φ (Real.toNNReal (d y (f y))) : ℝ))) :=
  rfl

/-- Characterization of `IsExtendedNonlinearContraction`. -/
@[simp, grind =]
theorem isExtendedNonlinearContraction_iff {X : Type*} {d : X → X → ℝ} {f : X → X} :
    IsExtendedNonlinearContraction d f ↔
      ∃ φ : ℝ≥0 → ℝ≥0, (∀ r > 0, φ r < r) ∧ ∀ x y,
        d (f x) (f y) ≤ max (φ (Real.toNNReal (d x y)) : ℝ)
          (max (φ (Real.toNNReal (d x (f x))) : ℝ) (φ (Real.toNNReal (d y (f y))) : ℝ)) :=
  Iff.rfl

private lemma coe_toNNReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : (Real.toNNReal r : ℝ) = r :=
  Real.coe_toNNReal r hr

/-- Every Banach contraction on a nonnegative distance functional is a nonlinear contraction via
the linear comparison function `r ↦ α * r`. -/
theorem IsContraction.isNonlinearContraction {X : Type*} {d : X → X → ℝ} {f : X → X}
    (hd : ∀ x y, 0 ≤ d x y) (hf : IsContraction d f) :
    IsNonlinearContraction d f := by
  rcases hf with ⟨α, hα₀, hα₁, hcontr⟩
  refine ⟨fun r ↦ Real.toNNReal α * r, fun r hr ↦ ?_, fun x y ↦ ?_⟩
  · have hlt : Real.toNNReal α < 1 := by
      rw [← Real.toNNReal_one]
      exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg hα₀).mpr hα₁
    simpa using mul_lt_mul_of_pos_right hlt hr
  · rw [NNReal.coe_mul, Real.coe_toNNReal α hα₀, Real.coe_toNNReal (d x y) (hd x y)]
    exact hcontr x y

/-- Every nonlinear contraction is an extended nonlinear contraction. -/
theorem IsNonlinearContraction.isExtendedNonlinearContraction {X : Type*} {d : X → X → ℝ}
    {f : X → X} (hf : IsNonlinearContraction d f) :
    IsExtendedNonlinearContraction d f := by
  rcases hf with ⟨φ, hφ, hcontr⟩
  exact ⟨φ, hφ, fun x y ↦ (hcontr x y).trans (le_max_left _ _)⟩

/-- Every Banach contraction on a nonnegative distance functional is an extended nonlinear
contraction. -/
theorem IsContraction.isExtendedNonlinearContraction {X : Type*} {d : X → X → ℝ} {f : X → X}
    (hd : ∀ x y, 0 ≤ d x y) (hf : IsContraction d f) :
    IsExtendedNonlinearContraction d f :=
  (hf.isNonlinearContraction hd).isExtendedNonlinearContraction

/-! ### Fixed points and Picard convergence from positive iterates -/

/-- If `u` is the unique fixed point of an iterate `f^[l]`, then `u` is also the unique fixed
point of `f`. -/
theorem isFixedPt_iff_of_iterate_unique {X : Type*} {f : X → X} {l : ℕ} {u : X}
    (hu : ∀ x, IsFixedPt (f^[l]) x ↔ x = u) (x : X) :
    IsFixedPt f x ↔ x = u := by
  refine ⟨fun hx ↦ (hu x).mp (hx.iterate l), ?_⟩
  rintro rfl
  have hul : IsFixedPt (f^[l]) x := (hu x).mpr rfl
  have hfu : IsFixedPt (f^[l]) (f x) := by
    change f^[l] (f x) = f x
    rw [← Function.iterate_succ_apply f l x, Function.iterate_succ_apply' f l x, hul.eq]
  exact (hu (f x)).mp hfu

/-- Uniqueness and existence of a fixed point descend from any iterate `f^[l]` to `f`. -/
theorem existsUnique_fixedPt_of_iterate {X : Type*} {f : X → X} {l : ℕ}
    (h : ∃! u, IsFixedPt (f^[l]) u) :
    ∃! u, IsFixedPt f u := by
  rcases h with ⟨u, hu, huniq⟩
  have hiff : ∀ x, IsFixedPt (f^[l]) x ↔ x = u :=
    fun x ↦ ⟨fun hx ↦ huniq x hx, fun hx ↦ hx ▸ hu⟩
  refine ⟨u, (isFixedPt_iff_of_iterate_unique hiff u).mpr rfl, fun x hx ↦ ?_⟩
  exact (isFixedPt_iff_of_iterate_unique hiff x).mp hx

/-- If for a positive integer `l`, the Picard iterates `(f^[l])^[k] y` converge along a filter `ℒ`
for every starting point `y : X`, then `f^[n] x` converges along `ℒ` for every `x : X`. -/
theorem tendsto_iterate_of_forall_iterate {X : Type*} {f : X → X} {l : ℕ} (hl : 0 < l)
    {ℒ : Filter X} (hconv : ∀ y : X, Tendsto (fun k ↦ (f^[l])^[k] y) atTop ℒ) (x : X) :
    Tendsto (fun n ↦ f^[n] x) atTop ℒ := by
  rw [Filter.tendsto_def]
  intro s hs
  have hfin : ∀ r : Fin l, ∀ᶠ k in atTop, (f^[l])^[k] (f^[r.1] x) ∈ s :=
    fun r ↦ (hconv (f^[r.1] x)) hs
  rw [← Filter.eventually_all, Filter.eventually_atTop] at hfin
  rcases hfin with ⟨K, hK⟩
  rw [Filter.mem_atTop_sets]
  refine ⟨l * K, fun n hn ↦ ?_⟩
  let k := n / l
  let r : Fin l := ⟨n % l, Nat.mod_lt n hl⟩
  have hk : K ≤ k := by
    have hmul : (l * K) / l ≤ n / l := Nat.div_le_div_right hn
    rwa [Nat.mul_div_cancel_left K hl] at hmul
  have hdecomp : l * k + r.1 = n := Nat.div_add_mod n l
  have hiter : f^[n] x = (f^[l])^[k] (f^[r.1] x) := by
    rw [← hdecomp, Function.iterate_add_apply, Function.iterate_mul]
  rw [Set.mem_preimage, hiter]
  exact hK k hk r

/-- Topological Picard-iterate convergence from a positive iterate: if `l > 0` and every sequence
of Picard iterates of `f^[l]` converges to `u`, then every sequence of Picard iterates of `f`
converges to `u`. -/
theorem tendsto_picardIter_of_forall_iterate {X : Type*} [TopologicalSpace X] {f : X → X}
    {l : ℕ} (hl : 0 < l) {u : X}
    (hconv : ∀ y : X, Tendsto (picardIter (f^[l]) y) atTop (𝓝 u)) (x : X) :
    Tendsto (picardIter f x) atTop (𝓝 u) :=
  tendsto_iterate_of_forall_iterate hl hconv x

/-- Observable/distance Picard-iterate convergence from a positive iterate: if `l > 0` and
`k ↦ g ((f^[l])^[k] y)` tends to `ℱ` for every `y : X`, then `n ↦ g (f^[n] x)` tends to `ℱ` for
every `x : X`. -/
theorem tendsto_comp_picardIter_of_forall_iterate {X Y : Type*} {f : X → X} {g : X → Y}
    {l : ℕ} (hl : 0 < l) {ℱ : Filter Y}
    (hconv : ∀ y : X, Tendsto (fun k ↦ g (picardIter (f^[l]) y k)) atTop ℱ) (x : X) :
    Tendsto (fun n ↦ g (picardIter f x n)) atTop ℱ := by
  change Tendsto (g ∘ fun n ↦ f^[n] x) atTop ℱ
  rw [← Filter.tendsto_comap_iff]
  refine tendsto_iterate_of_forall_iterate hl (fun y ↦ ?_) x
  rw [Filter.tendsto_comap_iff]
  exact hconv y

/-- Aranđelović–Kečkić iterate principle: if `l > 0`, `u` is the unique fixed point of `f^[l]`,
and every Picard-iterate sequence of `f^[l]` converges to `u` in a topological space `X`, then `u`
is the unique fixed point of `f` and every Picard-iterate sequence of `f` converges to `u`. -/
theorem unique_fixedPt_and_tendsto_picardIter_of_iterate {X : Type*} [TopologicalSpace X]
    {f : X → X} {l : ℕ} (hl : 0 < l) {u : X}
    (hu : ∀ x, IsFixedPt (f^[l]) x ↔ x = u)
    (hconv : ∀ x : X, Tendsto (picardIter (f^[l]) x) atTop (𝓝 u)) :
    (∀ x, IsFixedPt f x ↔ x = u) ∧ ∀ x : X, Tendsto (picardIter f x) atTop (𝓝 u) :=
  ⟨isFixedPt_iff_of_iterate_unique hu, tendsto_picardIter_of_forall_iterate hl hconv⟩

/-- Single-orbit topological Picard convergence when `f` is continuous at the limit fixed point
`u`. -/
theorem tendsto_picardIter_of_iterate_continuousAt {X : Type*} [TopologicalSpace X] {f : X → X}
    {l : ℕ} (hl : 0 < l) {u : X} (hfix : IsFixedPt f u) (hcont : ContinuousAt f u) {x : X}
    (hconv : Tendsto (picardIter (f^[l]) x) atTop (𝓝 u)) :
    Tendsto (picardIter f x) atTop (𝓝 u) := by
  have hcont_iter : ∀ m : ℕ, ContinuousAt (f^[m]) u := by
    intro m
    induction m with
    | zero => exact continuousAt_id
    | succ m ih =>
      rw [Function.iterate_succ']
      have hfu : ContinuousAt f (f^[m] u) := by
        rw [(hfix.iterate m).eq]
        exact hcont
      exact hfu.comp ih
  rw [Filter.tendsto_def]
  intro s hs
  have hfin : ∀ r : Fin l, ∀ᶠ k in atTop, f^[r.1] ((f^[l])^[k] x) ∈ s := by
    intro r
    have hr : Tendsto (fun k ↦ f^[r.1] ((f^[l])^[k] x)) atTop (𝓝 u) := by
      have hru : f^[r.1] u = u := (hfix.iterate r.1).eq
      rw [← hru]
      exact (hcont_iter r.1).tendsto.comp hconv
    exact hr hs
  rw [← Filter.eventually_all, Filter.eventually_atTop] at hfin
  rcases hfin with ⟨K, hK⟩
  rw [Filter.mem_atTop_sets]
  refine ⟨l * K, fun n hn ↦ ?_⟩
  let k := n / l
  let r : Fin l := ⟨n % l, Nat.mod_lt n hl⟩
  have hk : K ≤ k := by
    have hmul : (l * K) / l ≤ n / l := Nat.div_le_div_right hn
    rwa [Nat.mul_div_cancel_left K hl] at hmul
  have hdecomp : r.1 + l * k = n := by
    rw [add_comm]
    exact Nat.div_add_mod n l
  have hiter : f^[n] x = f^[r.1] ((f^[l])^[k] x) := by
    rw [← hdecomp, Function.iterate_add_apply, Function.iterate_mul]
  simpa [picardIter, hiter] using hK k hk r

/-! ### Comparison functions and classical remarks -/

/-- A function `φ : ℝ≥0 → ℝ≥0` is a comparison function if `φ 0 = 0` and `φ r < r` for every
`r > 0`. -/
def IsComparisonFun (φ : ℝ≥0 → ℝ≥0) : Prop :=
  φ 0 = 0 ∧ ∀ r > 0, φ r < r

/-- Definitional unfolding of `IsComparisonFun`. -/
theorem isComparisonFun_def (φ : ℝ≥0 → ℝ≥0) :
    IsComparisonFun φ = (φ 0 = 0 ∧ ∀ r > 0, φ r < r) :=
  rfl

/-- Characterization of `IsComparisonFun`. -/
@[simp, grind =]
theorem isComparisonFun_iff {φ : ℝ≥0 → ℝ≥0} :
    IsComparisonFun φ ↔ φ 0 = 0 ∧ ∀ r > 0, φ r < r :=
  Iff.rfl

/-- A comparison function maps `0` to `0`. -/
theorem IsComparisonFun.map_zero {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) : φ 0 = 0 :=
  hφ.1

/-- A comparison function is strictly contractive on positive arguments. -/
theorem IsComparisonFun.lt_self {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) {r : ℝ≥0}
    (hr : 0 < r) : φ r < r :=
  hφ.2 r hr

/-- Every comparison function satisfies `φ r ≤ r` on all of `ℝ≥0`. -/
theorem IsComparisonFun.le_self {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) (r : ℝ≥0) :
    φ r ≤ r := by
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ r) with h0 | hr
  · change (0 : ℝ≥0) = r at h0
    rw [← h0, hφ.map_zero]
  · exact (hφ.lt_self hr).le

/-- Every iterate of a comparison function maps `0` to `0`. -/
theorem IsComparisonFun.iterate_map_zero {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) (n : ℕ) :
    φ^[n] 0 = 0 :=
  Function.iterate_fixed hφ.map_zero n

/-- For any comparison function `φ` and `r : ℝ≥0`, the sequence `n ↦ φ^[n] r` is antitone. -/
theorem IsComparisonFun.antitone_iterate {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) (r : ℝ≥0) :
    Antitone (fun n ↦ φ^[n] r) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact hφ.le_self (φ^[n] r)

/-- Every iterate of a comparison function satisfies `φ^[n] r ≤ r`. -/
theorem IsComparisonFun.iterate_le_self {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) (n : ℕ)
    (r : ℝ≥0) : φ^[n] r ≤ r := by
  simpa using hφ.antitone_iterate r (Nat.zero_le n)

/-- Every positive iterate of a comparison function is again a comparison function. -/
theorem IsComparisonFun.iterate {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) {n : ℕ} (hn : 0 < n) :
    IsComparisonFun (φ^[n]) := by
  refine ⟨hφ.iterate_map_zero n, fun r hr ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Function.iterate_succ_apply]
  exact (hφ.iterate_le_self k (φ r)).trans_lt (hφ.lt_self hr)

/-- Every comparison function is continuous at `0` (`φ t → 0` as `t → 0`). -/
theorem IsComparisonFun.tendsto_zero {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) :
    Tendsto φ (𝓝 0) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_id
    (fun _ ↦ bot_le) hφ.le_self

/-- Self-absorption elimination for a comparison function: `b ≤ max (φ a) (φ b)` implies
`b ≤ φ a`. -/
theorem IsComparisonFun.le_of_le_max_self {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) {a b : ℝ≥0}
    (h : b ≤ max (φ a) (φ b)) : b ≤ φ a := by
  rcases le_max_iff.mp h with hab | hbb
  · exact hab
  · rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ b) with hb0 | hb
    · rw [← hb0]
      exact bot_le
    · exact absurd (hbb.trans_lt (hφ.lt_self hb)) (lt_irrefl b)

/-- Three-term self-absorption elimination for a comparison function:
`b ≤ max (φ a₁) (max (φ a₂) (φ b))` implies `b ≤ max (φ a₁) (φ a₂)`. -/
theorem IsComparisonFun.le_of_le_max_three_right {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ)
    {a₁ a₂ b : ℝ≥0} (h : b ≤ max (φ a₁) (max (φ a₂) (φ b))) :
    b ≤ max (φ a₁) (φ a₂) := by
  rw [← max_assoc] at h
  rcases le_max_iff.mp h with hab | hbb
  · exact hab
  · rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ b) with hb0 | hb
    · rw [← hb0]
      exact bot_le
    · exact absurd (hbb.trans_lt (hφ.lt_self hb)) (lt_irrefl b)

/-- Iterated distance bound along a monotone comparison function `ϕ : ℝ≥0 → ℝ≥0` for a nonnegative
distance functional `d : X → X → ℝ`. -/
theorem iterate_dist_le_of_monotone {X : Type*} {d : X → X → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {f : X → X} {ϕ : ℝ≥0 → ℝ≥0} (hmono : Monotone ϕ)
    (hf : ∀ x y, d (f x) (f y) ≤ (ϕ (Real.toNNReal (d x y)) : ℝ))
    (n : ℕ) (x y : X) :
    d (f^[n] x) (f^[n] y) ≤ (ϕ^[n] (Real.toNNReal (d x y)) : ℝ) := by
  have hnn : ∀ n x y, Real.toNNReal (d (f^[n] x) (f^[n] y)) ≤ ϕ^[n] (Real.toNNReal (d x y)) := by
    intro m
    induction m with
    | zero => intro x y; simp
    | succ m ih =>
      intro x y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hstep : Real.toNNReal (d (f (f^[m] x)) (f (f^[m] y))) ≤
          ϕ (Real.toNNReal (d (f^[m] x) (f^[m] y))) :=
        Real.toNNReal_le_iff_le_coe.mpr (hf (f^[m] x) (f^[m] y))
      exact hstep.trans (hmono (ih x y))
  exact (Real.coe_toNNReal _ (hd (f^[n] x) (f^[n] y))) ▸ NNReal.coe_le_coe.mpr (hnn n x y)

/-- Zitarosa's observation: if `φ : ℝ≥0 → ℝ≥0` is monotone and `φ^[n] r → 0` for every `r > 0`,
then `φ 0 = 0` and `φ r < r` for every `r > 0`, so `φ` is automatically a comparison function. -/
theorem isComparisonFun_of_monotone_tendsto_iterate_zero {φ : ℝ≥0 → ℝ≥0} (hmono : Monotone φ)
    (hiter : ∀ r > 0, Tendsto (fun n ↦ φ^[n] r) atTop (𝓝 0)) :
    IsComparisonFun φ := by
  have hlt : ∀ r > 0, φ r < r := by
    intro r hr
    by_contra! hle
    have hall : ∀ n : ℕ, r ≤ φ^[n] r := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hle.trans (hmono ih)
    have hev : ∀ᶠ n in atTop, φ^[n] r < r := (hiter r hr).eventually (Iio_mem_nhds hr)
    rcases hev.exists with ⟨n, hn⟩
    exact (hall n).not_gt hn
  refine ⟨?_, hlt⟩
  by_cases h0 : φ 0 = 0
  · exact h0
  · have hpos : 0 < φ 0 := pos_iff_ne_zero.mpr h0
    have hφ0 : φ (φ 0) < φ 0 := hlt (φ 0) hpos
    have hle : φ 0 ≤ φ (φ 0) := hmono (by simp : (0 : ℝ≥0) ≤ φ 0)
    exact absurd hφ0 hle.not_gt

/-- Bianchini–Grandolfi summability bridge: if `φ : ℝ≥0 → ℝ≥0` is monotone and `∑ n, φ^[n] r`
converges for every `r > 0`, then `φ^[n] r → 0` for every `r > 0` and `φ` is a comparison
function. -/
theorem isComparisonFun_of_monotone_summable_iterate {φ : ℝ≥0 → ℝ≥0} (hmono : Monotone φ)
    (hsum : ∀ r > 0, Summable (fun n : ℕ ↦ φ^[n] r)) :
    IsComparisonFun φ :=
  isComparisonFun_of_monotone_tendsto_iterate_zero hmono fun r hr ↦
    NNReal.tendsto_atTop_zero_of_summable (hsum r hr)

/-! ### Directional upper limits (`rightLimsup` and `leftLimsup`) -/

/-- The right upper limit `limsup_{t → r+} φ(t)` of `φ : ℝ≥0 → ℝ≥0` at `r : ℝ≥0`. -/
noncomputable def rightLimsup (φ : ℝ≥0 → ℝ≥0) (r : ℝ≥0) : ℝ≥0 :=
  Filter.limsup φ (𝓝[>] r)

/-- Definitional unfolding of `rightLimsup`. -/
theorem rightLimsup_def (φ : ℝ≥0 → ℝ≥0) (r : ℝ≥0) :
    rightLimsup φ r = Filter.limsup φ (𝓝[>] r) :=
  rfl

/-- The left upper limit `limsup_{t → r-} φ(t)` of `φ : ℝ≥0 → ℝ≥0` at `r : ℝ≥0`. -/
noncomputable def leftLimsup (φ : ℝ≥0 → ℝ≥0) (r : ℝ≥0) : ℝ≥0 :=
  Filter.limsup φ (𝓝[<] r)

/-- Definitional unfolding of `leftLimsup`. -/
theorem leftLimsup_def (φ : ℝ≥0 → ℝ≥0) (r : ℝ≥0) :
    leftLimsup φ r = Filter.limsup φ (𝓝[<] r) :=
  rfl

/-- Every comparison function is bounded above on the right punctured neighborhood filter
`𝓝[>] r`. -/
theorem IsComparisonFun.isBoundedUnder_nhdsGT {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ)
    (r : ℝ≥0) : IsBoundedUnder (· ≤ ·) (𝓝[>] r) φ := by
  refine ⟨r + 1, eventually_map.mpr ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_add_one r)] with t ht
  exact (hφ.le_self t).trans ht.2.le

/-- Every comparison function is bounded above on the left punctured neighborhood filter
`𝓝[<] r`. -/
theorem IsComparisonFun.isBoundedUnder_nhdsLT {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ)
    (r : ℝ≥0) : IsBoundedUnder (· ≤ ·) (𝓝[<] r) φ := by
  refine ⟨r, eventually_map.mpr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hφ.le_self t).trans (le_of_lt ht)

/-- If `φ t ≤ c` for all `t ∈ (r, r + δ)` with `δ > 0`, then `rightLimsup φ r ≤ c`. -/
theorem rightLimsup_le_of_Ioo_le {φ : ℝ≥0 → ℝ≥0} {r c δ : ℝ≥0} (hδ : 0 < δ)
    (h : ∀ t ∈ Ioo r (r + δ), φ t ≤ c) :
    rightLimsup φ r ≤ c := by
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right r hδ)] with t ht
  exact h t ht

/-- If `φ` is bounded above near `r+` and `rightLimsup φ r < b`, then there exist `c < b` and
`δ > 0` such that `φ t ≤ c` for all `t ∈ (r, r + δ)`. -/
theorem exists_Ioo_le_of_rightLimsup_lt {φ : ℝ≥0 → ℝ≥0} {r b : ℝ≥0}
    (hbdd : IsBoundedUnder (· ≤ ·) (𝓝[>] r) φ) (h : rightLimsup φ r < b) :
    ∃ c < b, ∃ δ > 0, ∀ t ∈ Ioo r (r + δ), φ t ≤ c := by
  obtain ⟨c, hc₁, hc₂⟩ := exists_between h
  have hev : ∀ᶠ t in 𝓝[>] r, φ t < c := Filter.eventually_lt_of_limsup_lt hc₁ hbdd
  obtain ⟨u, hru, hu⟩ := (nhdsGT_basis r).eventually_iff.mp hev
  refine ⟨c, hc₂, u - r, tsub_pos_of_lt hru, fun t ht ↦ ?_⟩
  rw [add_tsub_cancel_of_le hru.le] at ht
  exact (hu ht).le

/-- Strict right-neighborhood bound from `rightLimsup φ r < b`. -/
theorem exists_Ioo_lt_of_rightLimsup_lt {φ : ℝ≥0 → ℝ≥0} {r b : ℝ≥0}
    (hbdd : IsBoundedUnder (· ≤ ·) (𝓝[>] r) φ) (h : rightLimsup φ r < b) :
    ∃ δ > 0, ∀ t ∈ Ioo r (r + δ), φ t < b := by
  obtain ⟨c, hcb, δ, hδ, hle⟩ := exists_Ioo_le_of_rightLimsup_lt hbdd h
  exact ⟨δ, hδ, fun t ht ↦ (hle t ht).trans_lt hcb⟩

/-- If `r > 0`, `δ > 0`, and `φ t ≤ c` for all `t ∈ (r - δ, r)`, then `leftLimsup φ r ≤ c`. -/
theorem leftLimsup_le_of_Ioo_le {φ : ℝ≥0 → ℝ≥0} {r c δ : ℝ≥0} (hr : 0 < r) (hδ : 0 < δ)
    (h : ∀ t ∈ Ioo (r - δ) r, φ t ≤ c) :
    leftLimsup φ r ≤ c := by
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsLT (tsub_lt_self hr hδ)] with t ht
  exact h t ht

/-- If `r > 0`, `φ` is bounded above near `r-`, and `leftLimsup φ r < b`, then there exist `c < b`
and `δ ∈ (0, r]` such that `φ t ≤ c` for all `t ∈ (r - δ, r)`. -/
theorem exists_Ioo_le_of_leftLimsup_lt {φ : ℝ≥0 → ℝ≥0} {r b : ℝ≥0}
    (hbdd : IsBoundedUnder (· ≤ ·) (𝓝[<] r) φ) (hr : 0 < r) (h : leftLimsup φ r < b) :
    ∃ c < b, ∃ δ > 0, δ ≤ r ∧ ∀ t ∈ Ioo (r - δ) r, φ t ≤ c := by
  obtain ⟨c, hc₁, hc₂⟩ := exists_between h
  have hev : ∀ᶠ t in 𝓝[<] r, φ t < c := Filter.eventually_lt_of_limsup_lt hc₁ hbdd
  obtain ⟨l, hlr, hl⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hr).mp hev
  have hsub : r - (r - l) = l := tsub_tsub_cancel_of_le hlr.le
  refine ⟨c, hc₂, r - l, tsub_pos_of_lt hlr, tsub_le_self, fun t ht ↦ ?_⟩
  rw [hsub] at ht
  exact (hl ht).le

/-- Every comparison function satisfies `rightLimsup φ r ≤ r` for all `r : ℝ≥0`. -/
theorem IsComparisonFun.rightLimsup_le {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) (r : ℝ≥0) :
    rightLimsup φ r ≤ r := by
  rw [rightLimsup_def, Filter.limsup_le_iff (by isBoundedDefault) (hφ.isBoundedUnder_nhdsGT r)]
  intro y hry
  filter_upwards [Ioo_mem_nhdsGT hry] with t ht
  exact (hφ.le_self t).trans_lt ht.2

/-- Every comparison function satisfies `rightLimsup φ 0 = 0`. -/
theorem IsComparisonFun.rightLimsup_zero {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) :
    rightLimsup φ 0 = 0 :=
  le_antisymm (hφ.rightLimsup_le 0) bot_le

/-- Every comparison function satisfies `leftLimsup φ r ≤ r` for all `r : ℝ≥0`. -/
theorem IsComparisonFun.leftLimsup_le {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) (r : ℝ≥0) :
    leftLimsup φ r ≤ r := by
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hφ.le_self t).trans (le_of_lt ht)

/-- For any monotone function `ψ : ℝ≥0 → ℝ≥0` and `r > 0`, `leftLimsup ψ r ≤ ψ r`. -/
theorem leftLimsup_le_of_monotone {ψ : ℝ≥0 → ℝ≥0} (hmono : Monotone ψ) {r : ℝ≥0} (hr : 0 < r) :
    leftLimsup ψ r ≤ ψ r :=
  leftLimsup_le_of_Ioo_le hr hr fun _ ht ↦ hmono ht.2.le

/-- `rightLimsup` commutes with pointwise binary `max` for functions bounded above near `r+`. -/
theorem rightLimsup_max {φ₁ φ₂ : ℝ≥0 → ℝ≥0} {r : ℝ≥0}
    (h₁ : IsBoundedUnder (· ≤ ·) (𝓝[>] r) φ₁) (h₂ : IsBoundedUnder (· ≤ ·) (𝓝[>] r) φ₂) :
    rightLimsup (fun t ↦ max (φ₁ t) (φ₂ t)) r = max (rightLimsup φ₁ r) (rightLimsup φ₂ r) :=
  limsup_max (h₃ := h₁) (h₄ := h₂)

/-- `leftLimsup` commutes with pointwise binary `max` for functions bounded above near `r-`. -/
theorem leftLimsup_max {φ₁ φ₂ : ℝ≥0 → ℝ≥0} {r : ℝ≥0}
    (h₁ : IsBoundedUnder (· ≤ ·) (𝓝[<] r) φ₁) (h₂ : IsBoundedUnder (· ≤ ·) (𝓝[<] r) φ₂) :
    leftLimsup (fun t ↦ max (φ₁ t) (φ₂ t)) r = max (leftLimsup φ₁ r) (leftLimsup φ₂ r) :=
  limsup_max (h₃ := h₁) (h₄ := h₂)

/-- Boyd–Wong implication from right upper semicontinuity `(a)` to strict right upper limit bound
`(b)` on positive arguments. -/
theorem rightLimsup_lt_of_rightLimsup_le_apply {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ)
    (husc : ∀ r : ℝ≥0, rightLimsup φ r ≤ φ r) {r : ℝ≥0} (hr : 0 < r) :
    rightLimsup φ r < r :=
  (husc r).trans_lt (hφ.lt_self hr)

/-- Boyd–Wong converse envelope: if `φ` is a comparison function satisfying
`rightLimsup φ r < r` for every `r > 0`, then `ψ r := max (φ r) (rightLimsup φ r)` is a
right-upper-semicontinuous comparison function dominating `φ`. -/
theorem exists_rightLimsup_le_of_rightLimsup_lt {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ)
    (hb : ∀ r > 0, rightLimsup φ r < r) :
    ∃ ψ : ℝ≥0 → ℝ≥0, IsComparisonFun ψ ∧ (∀ r, φ r ≤ ψ r) ∧ ∀ r, rightLimsup ψ r ≤ ψ r := by
  let ψ : ℝ≥0 → ℝ≥0 := fun r ↦ max (φ r) (rightLimsup φ r)
  have hψ_comp : IsComparisonFun ψ := by
    refine ⟨?_, fun r hr ↦ max_lt (hφ.lt_self hr) (hb r hr)⟩
    simp [ψ, hφ.map_zero, hφ.rightLimsup_zero]
  refine ⟨ψ, hψ_comp, fun r ↦ le_max_left _ _, fun r ↦ ?_⟩
  rw [rightLimsup_def, Filter.limsup_le_iff (by isBoundedDefault) (hψ_comp.isBoundedUnder_nhdsGT r)]
  intro y hy
  obtain ⟨c, hψc, hcy⟩ := exists_between hy
  have hlim_lt : rightLimsup φ r < c := (le_max_right (φ r) (rightLimsup φ r)).trans_lt hψc
  obtain ⟨δ, hδ, hφc⟩ := exists_Ioo_lt_of_rightLimsup_lt (hφ.isBoundedUnder_nhdsGT r) hlim_lt
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right r hδ)] with s hs
  have hs_lim : rightLimsup φ s ≤ c := by
    refine rightLimsup_le_of_Ioo_le (tsub_pos_of_lt hs.2) fun t ht ↦ ?_
    rw [add_tsub_cancel_of_le hs.2.le] at ht
    exact (hφc t ⟨hs.1.trans ht.1, ht.2⟩).le
  exact (max_le (hφc s hs).le hs_lim).trans_lt hcy

/-- Browder right-continuity bridge: if `φ` is continuous from the right at `r`, then
`rightLimsup φ r = φ r`. -/
theorem rightLimsup_eq_of_continuousWithinAt {φ : ℝ≥0 → ℝ≥0} {r : ℝ≥0}
    (hcont : ContinuousWithinAt φ (Ioi r) r) :
    rightLimsup φ r = φ r :=
  Filter.Tendsto.limsup_eq hcont

/-! ### Flat intervals and iterate convergence for comparison functions -/

/-- If `φ : ℝ≥0 → ℝ≥0` is monotone with `φ^[n] s → 0` for all `s > 0` (which automatically
implies `IsComparisonFun φ`), and `rightLimsup φ r = r` for some `r > 0`, then `φ` is constantly
equal to `r` on `(r, r + ε)` for some `ε > 0`. -/
theorem exists_Ioo_eq_of_monotone_rightLimsup_eq {φ : ℝ≥0 → ℝ≥0}
    (hmono : Monotone φ) (hiter : ∀ s > 0, Tendsto (fun n ↦ φ^[n] s) atTop (𝓝 0))
    {r : ℝ≥0} (hr : 0 < r) (hlim : rightLimsup φ r = r) :
    ∃ ε > 0, ∀ t ∈ Ioo r (r + ε), φ t = r := by
  have hge : ∀ t > r, r ≤ φ t := by
    intro t hrt
    have hle : rightLimsup φ r ≤ φ t := by
      refine rightLimsup_le_of_Ioo_le (tsub_pos_of_lt hrt) fun u hu ↦ ?_
      rw [add_tsub_cancel_of_le hrt.le] at hu
      exact hmono hu.2.le
    exact hlim.symm.trans_le hle
  by_contra! hnot
  have hgt_all : ∀ s > r, r < φ s := by
    intro s hrs
    obtain ⟨t, ht, hne⟩ := hnot (s - r) (tsub_pos_of_lt hrs)
    rw [add_tsub_cancel_of_le hrs.le] at ht
    have hrt : r < φ t := lt_of_le_of_ne (hge t ht.1) hne.symm
    exact hrt.trans_le (hmono ht.2.le)
  have hiter_gt : ∀ n : ℕ, r < φ^[n] (r + 1) := by
    intro n
    induction n with
    | zero => exact lt_add_one r
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hgt_all (φ^[n] (r + 1)) ih
  have hpos : 0 < r + 1 := hr.trans (lt_add_one r)
  have hev : ∀ᶠ n in atTop, φ^[n] (r + 1) < r :=
    (hiter (r + 1) hpos).eventually (Iio_mem_nhds hr)
  rcases hev.exists with ⟨n, hn⟩
  exact (hiter_gt n).not_gt hn

/-- Pasicki iterate-convergence criterion: if `φ` is a comparison function and for every `s > 0`
there exists `ε > 0` such that `φ t ≤ s` on `(s, s + ε)`, then `φ^[n] s → 0` as `n → ∞` for every
`s : ℝ≥0`. -/
theorem tendsto_iterate_zero_of_exists_Ioo_le {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ)
    (hβ : ∀ s > 0, ∃ ε > 0, ∀ t ∈ Ioo s (s + ε), φ t ≤ s) (s : ℝ≥0) :
    Tendsto (fun n ↦ φ^[n] s) atTop (𝓝 0) := by
  let a : ℕ → ℝ≥0 := fun n ↦ φ^[n] s
  have hanti : Antitone a := hφ.antitone_iterate s
  let b : ℝ≥0 := ⨅ n, a n
  have hconv : Tendsto a atTop (𝓝 b) := tendsto_atTop_ciInf hanti (OrderBot.bddBelow _)
  have hle : ∀ n, b ≤ a n := fun n ↦ ciInf_le (OrderBot.bddBelow _) n
  suffices hb0 : b = 0 by simpa [a, hb0] using hconv
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ b) with hb0 | hbpos
  · exact hb0.symm
  · obtain ⟨ε, hε, hφε⟩ := hβ b hbpos
    have hev : ∀ᶠ n in atTop, a n < b + ε :=
      hconv.eventually (Iio_mem_nhds (lt_add_of_pos_right b hε))
    rcases hev.exists with ⟨N, hN⟩
    rcases eq_or_lt_of_le (hle N) with hEq | hLt
    · have hnext : a (N + 1) < b := by
        have hstep : a (N + 1) = φ (a N) := Function.iterate_succ_apply' φ N s
        rw [hstep, ← hEq]
        exact hφ.lt_self hbpos
      exact absurd hnext (not_lt_of_ge (hle (N + 1)))
    · have hle_b : a (N + 1) ≤ b := by
        have hstep : a (N + 1) = φ (a N) := Function.iterate_succ_apply' φ N s
        rw [hstep]
        exact hφε (a N) ⟨hLt, hN⟩
      have hEq1 : a (N + 1) = b := le_antisymm hle_b (hle (N + 1))
      have hnext2 : a (N + 2) < b := by
        have hstep : a (N + 2) = φ (a (N + 1)) := Function.iterate_succ_apply' φ (N + 1) s
        rw [hstep, hEq1]
        exact hφ.lt_self hbpos
      exact absurd hnext2 (not_lt_of_ge (hle (N + 2)))

/-- Boyd–Wong iterate-convergence criterion: if `φ` is a comparison function satisfying
`rightLimsup φ s < s` for every `s > 0`, then `φ^[n] s → 0` as `n → ∞` for every `s : ℝ≥0`. -/
theorem tendsto_iterate_zero_of_rightLimsup_lt {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ)
    (hα : ∀ s > 0, rightLimsup φ s < s) (s : ℝ≥0) :
    Tendsto (fun n ↦ φ^[n] s) atTop (𝓝 0) :=
  tendsto_iterate_zero_of_exists_Ioo_le hφ
    (fun r hr ↦
      let ⟨ε, hε, hlt⟩ := exists_Ioo_lt_of_rightLimsup_lt (hφ.isBoundedUnder_nhdsGT r) (hα r hr)
      ⟨ε, hε, fun t ht ↦ (hlt t ht).le⟩)
    s

/-- Combined disjunctive iterate-convergence criterion under either `rightLimsup φ s < s` for all
`s > 0` or `∃ ε > 0, ∀ t ∈ (s, s + ε), φ t ≤ s` for all `s > 0`. -/
theorem tendsto_iterate_zero_of_rightLimsup_lt_or_exists_Ioo_le {φ : ℝ≥0 → ℝ≥0}
    (hφ : IsComparisonFun φ)
    (h : (∀ s > 0, rightLimsup φ s < s) ∨ ∀ s > 0, ∃ ε > 0, ∀ t ∈ Ioo s (s + ε), φ t ≤ s)
    (s : ℝ≥0) :
    Tendsto (fun n ↦ φ^[n] s) atTop (𝓝 0) := by
  rcases h with hα | hβ
  · exact tendsto_iterate_zero_of_rightLimsup_lt hφ hα s
  · exact tendsto_iterate_zero_of_exists_Ioo_le hφ hβ s

/-- Browder iterate-convergence corollary: every right-continuous comparison function satisfies
both Boyd–Wong conditions and `φ^[n] s → 0` for all `s : ℝ≥0`. -/
theorem tendsto_iterate_zero_of_continuousWithinAt {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ)
    (hcont : ∀ r : ℝ≥0, ContinuousWithinAt φ (Ioi r) r) (s : ℝ≥0) :
    Tendsto (fun n ↦ φ^[n] s) atTop (𝓝 0) := by
  refine tendsto_iterate_zero_of_rightLimsup_lt hφ (fun r hr ↦ ?_) s
  rw [rightLimsup_eq_of_continuousWithinAt (hcont r)]
  exact hφ.lt_self hr

/-! ### The comparison-function class `Φ` (`MemPhi`) and `supComparison` -/

/-- Membership in the Aranđelović–Mitrović comparison-function class `Φ`: `φ` is a comparison
function such that `leftLimsup φ r < r` and `rightLimsup φ r ≤ r` for all `r > 0`, and whenever
`s > 0` satisfies `rightLimsup φ s = s`, `φ` equals `s` on `(s, s + ε)` for some `ε > 0`. -/
def MemPhi (φ : ℝ≥0 → ℝ≥0) : Prop :=
  IsComparisonFun φ ∧
    (∀ r > 0, leftLimsup φ r < r) ∧
    (∀ r > 0, rightLimsup φ r ≤ r) ∧
    ∀ s > 0, rightLimsup φ s = s → ∃ ε > 0, ∀ t ∈ Ioo s (s + ε), φ t = s

/-- Definitional unfolding of `MemPhi`. -/
theorem memPhi_def (φ : ℝ≥0 → ℝ≥0) :
    MemPhi φ =
      (IsComparisonFun φ ∧
        (∀ r > 0, leftLimsup φ r < r) ∧
        (∀ r > 0, rightLimsup φ r ≤ r) ∧
        ∀ s > 0, rightLimsup φ s = s → ∃ ε > 0, ∀ t ∈ Ioo s (s + ε), φ t = s) :=
  rfl

/-- Characterization of `MemPhi`. -/
@[simp, grind =]
theorem memPhi_iff {φ : ℝ≥0 → ℝ≥0} :
    MemPhi φ ↔
      IsComparisonFun φ ∧
        (∀ r > 0, leftLimsup φ r < r) ∧
        (∀ r > 0, rightLimsup φ r ≤ r) ∧
        ∀ s > 0, rightLimsup φ s = s → ∃ ε > 0, ∀ t ∈ Ioo s (s + ε), φ t = s :=
  Iff.rfl

/-- Every member of `Φ` is a comparison function. -/
theorem MemPhi.isComparisonFun {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ) : IsComparisonFun φ :=
  hφ.1

/-- Every member of `Φ` satisfies `leftLimsup φ r < r` for `r > 0`. -/
theorem MemPhi.leftLimsup_lt {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ) {r : ℝ≥0} (hr : 0 < r) :
    leftLimsup φ r < r :=
  hφ.2.1 r hr

/-- Every member of `Φ` satisfies `rightLimsup φ r ≤ r` for `r > 0`. -/
theorem MemPhi.rightLimsup_le {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ) {r : ℝ≥0} (hr : 0 < r) :
    rightLimsup φ r ≤ r :=
  hφ.2.2.1 r hr

/-- Every member of `Φ` is constant equal to `s` on `(s, s + ε)` whenever `s > 0` and
`rightLimsup φ s = s`. -/
theorem MemPhi.exists_Ioo_eq_of_rightLimsup_eq {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ) {s : ℝ≥0}
    (hs : 0 < s) (hlim : rightLimsup φ s = s) :
    ∃ ε > 0, ∀ t ∈ Ioo s (s + ε), φ t = s :=
  hφ.2.2.2 s hs hlim

/-- Constructor for `MemPhi` discharging `rightLimsup φ r ≤ r` automatically from
`IsComparisonFun φ`. -/
theorem MemPhi.of_isComparisonFun {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ)
    (hleft : ∀ r > 0, leftLimsup φ r < r)
    (hflat : ∀ s > 0, rightLimsup φ s = s → ∃ ε > 0, ∀ t ∈ Ioo s (s + ε), φ t = s) :
    MemPhi φ :=
  ⟨hφ, hleft, fun r _ ↦ hφ.rightLimsup_le r, hflat⟩

/-- Every `φ` in `Φ` satisfies Pasicki's local upper bound on `(s, s + ε)` for every `s > 0`. -/
theorem MemPhi.exists_Ioo_le {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ) {s : ℝ≥0} (hs : 0 < s) :
    ∃ ε > 0, ∀ t ∈ Ioo s (s + ε), φ t ≤ s := by
  rcases lt_or_eq_of_le (hφ.rightLimsup_le hs) with hlt | heq
  · obtain ⟨ε, hε, hlt'⟩ :=
      exists_Ioo_lt_of_rightLimsup_lt (hφ.isComparisonFun.isBoundedUnder_nhdsGT s) hlt
    exact ⟨ε, hε, fun t ht ↦ (hlt' t ht).le⟩
  · obtain ⟨ε, hε, heq'⟩ := hφ.exists_Ioo_eq_of_rightLimsup_eq hs heq
    exact ⟨ε, hε, fun t ht ↦ (heq' t ht).le⟩

/-- For every `φ` in `Φ` and every `r : ℝ≥0`, `φ^[n] r → 0` as `n → ∞`. -/
theorem MemPhi.tendsto_iterate_zero {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ) (r : ℝ≥0) :
    Tendsto (fun n ↦ φ^[n] r) atTop (𝓝 0) :=
  tendsto_iterate_zero_of_exists_Ioo_le hφ.isComparisonFun (fun _ hs ↦ hφ.exists_Ioo_le hs) r

/-- Density of strict Boyd–Wong points for any `φ` in `Φ`: for every `ε₀ > 0`, there exists
`ε ∈ (0, ε₀)` such that `rightLimsup φ ε < ε`. -/
theorem MemPhi.exists_Ioo_rightLimsup_lt {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ) {ε₀ : ℝ≥0}
    (hε₀ : 0 < ε₀) :
    ∃ ε ∈ Ioo 0 ε₀, rightLimsup φ ε < ε := by
  let s : ℝ≥0 := ε₀ / 2
  have hs_pos : 0 < s := half_pos hε₀
  have hs_lt : s < ε₀ := NNReal.half_lt_self hε₀.ne'
  rcases lt_or_eq_of_le (hφ.rightLimsup_le hs_pos) with hlt | heq
  · exact ⟨s, ⟨hs_pos, hs_lt⟩, hlt⟩
  · obtain ⟨δ, hδ, hflat⟩ := hφ.exists_Ioo_eq_of_rightLimsup_eq hs_pos heq
    let η : ℝ≥0 := min (δ / 2) (s / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos hs_pos)
    let ε : ℝ≥0 := s + η
    have hsε : s < ε := lt_add_of_pos_right s hη_pos
    have hε_lt_δ : ε < s + δ := by
      have h1 : η < δ := (min_le_left _ _).trans_lt (NNReal.half_lt_self hδ.ne')
      simpa [add_comm] using add_lt_add_left h1 s
    have hε_lt_ε₀ : ε < ε₀ := by
      have h2 : η < s := (min_le_right _ _).trans_lt (NNReal.half_lt_self hs_pos.ne')
      calc
        s + η < s + s := by simpa [add_comm] using add_lt_add_left h2 s
        _ = ε₀ := add_halves ε₀
    refine ⟨ε, ⟨hs_pos.trans hsε, hε_lt_ε₀⟩, ?_⟩
    have hle_s : rightLimsup φ ε ≤ s := by
      refine rightLimsup_le_of_Ioo_le (tsub_pos_of_lt hε_lt_δ) fun t ht ↦ ?_
      rw [add_tsub_cancel_of_le hε_lt_δ.le] at ht
      exact (hflat t ⟨hsε.trans ht.1, ht.2⟩).le
    exact hle_s.trans_lt hsε

/-- The prefix-supremum monotone envelope `ϕ(t) = sup_{u ∈ [0, t]} φ(u)` of a function
`φ : ℝ≥0 → ℝ≥0`. -/
noncomputable def supComparison (φ : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  sSup (φ '' Icc 0 t)

/-- Definitional unfolding of `supComparison`. -/
theorem supComparison_def (φ : ℝ≥0 → ℝ≥0) (t : ℝ≥0) :
    supComparison φ t = sSup (φ '' Icc 0 t) :=
  rfl

/-- At `0`, `supComparison φ 0 = φ 0`. -/
@[simp, grind =]
theorem supComparison_zero (φ : ℝ≥0 → ℝ≥0) : supComparison φ 0 = φ 0 := by
  simp [supComparison_def]

/-- For a comparison function `φ`, `supComparison φ 0 = 0`. -/
theorem supComparison_zero_of_isComparisonFun {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) :
    supComparison φ 0 = 0 := by
  rw [supComparison_zero, hφ.map_zero]

/-- For a comparison function `φ`, the image `φ '' [0, t]` is bounded above by `t`. -/
theorem bddAbove_image_Icc_of_isComparisonFun {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ)
    (t : ℝ≥0) : BddAbove (φ '' Icc 0 t) := by
  refine ⟨t, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (hφ.le_self u).trans hu.2

/-- Universal upper-bound characterization of `supComparison φ t ≤ c` for a comparison function
`φ`. -/
theorem supComparison_le_iff {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) {t c : ℝ≥0} :
    supComparison φ t ≤ c ↔ ∀ u ≤ t, φ u ≤ c := by
  have hne : (φ '' Icc 0 t).Nonempty := ⟨φ 0, mem_image_of_mem φ ⟨le_rfl, bot_le⟩⟩
  rw [supComparison_def, csSup_le_iff (bddAbove_image_Icc_of_isComparisonFun hφ t) hne]
  constructor
  · intro h u hut
    exact h (φ u) (mem_image_of_mem φ ⟨bot_le, hut⟩)
  · rintro h _ ⟨u, hu, rfl⟩
    exact h u hu.2

/-- Every comparison function is pointwise dominated by its `supComparison` envelope. -/
theorem le_supComparison {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) (t : ℝ≥0) :
    φ t ≤ supComparison φ t :=
  le_csSup (bddAbove_image_Icc_of_isComparisonFun hφ t) (mem_image_of_mem φ ⟨bot_le, le_rfl⟩)

/-- For `u ≤ t`, `φ u ≤ supComparison φ t` when `φ` is a comparison function. -/
theorem apply_le_supComparison_of_le {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) {u t : ℝ≥0}
    (hut : u ≤ t) : φ u ≤ supComparison φ t :=
  (supComparison_le_iff hφ).mp le_rfl u hut

/-- For any comparison function `φ`, `supComparison φ` is monotone non-decreasing. -/
theorem monotone_supComparison {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) :
    Monotone (supComparison φ) := by
  intro t₁ t₂ ht
  rw [supComparison_le_iff hφ]
  intro u hu
  exact apply_le_supComparison_of_le hφ (hu.trans ht)

/-- If `φ` belongs to `Φ`, then `supComparison φ` is a comparison function. -/
theorem isComparisonFun_supComparison {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ) :
    IsComparisonFun (supComparison φ) := by
  refine ⟨by simp [hφ.isComparisonFun.map_zero], fun t ht ↦ ?_⟩
  obtain ⟨c₁, hc₁, δ, hδ_pos, _, hleft⟩ :=
    exists_Ioo_le_of_leftLimsup_lt (hφ.isComparisonFun.isBoundedUnder_nhdsLT t) ht
      (hφ.leftLimsup_lt ht)
  let M : ℝ≥0 := max (max c₁ (φ t)) (t - δ)
  have hMt : M < t :=
    max_lt (max_lt hc₁ (hφ.isComparisonFun.lt_self ht)) (tsub_lt_self ht hδ_pos)
  refine lt_of_le_of_lt ?_ hMt
  rw [supComparison_le_iff hφ.isComparisonFun]
  intro u hut
  rcases le_or_gt u (t - δ) with hle | hgt
  · exact ((hφ.isComparisonFun.le_self u).trans hle).trans (le_max_right _ _)
  · rcases eq_or_lt_of_le hut with rfl | hlt
    · exact (le_max_right c₁ (φ u)).trans (le_max_left _ _)
    · exact ((hleft u ⟨hgt, hlt⟩).trans (le_max_left c₁ (φ t))).trans (le_max_left _ _)

/-- The class `Φ` (`MemPhi`) is closed under `supComparison`. -/
theorem memPhi_supComparison {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ) :
    MemPhi (supComparison φ) := by
  have hcomp : IsComparisonFun (supComparison φ) := isComparisonFun_supComparison hφ
  have hmono : Monotone (supComparison φ) := monotone_supComparison hφ.isComparisonFun
  refine MemPhi.of_isComparisonFun hcomp
    (fun r hr ↦ (leftLimsup_le_of_monotone hmono hr).trans_lt (hcomp.lt_self hr)) ?_
  intro s hs hlim
  have hφ_lim_eq : rightLimsup φ s = s := by
    refine le_antisymm (hφ.rightLimsup_le hs) ?_
    by_contra! hlt
    obtain ⟨c, hcs, δ, hδ, hφc⟩ :=
      exists_Ioo_le_of_rightLimsup_lt (hφ.isComparisonFun.isBoundedUnder_nhdsGT s) hlt
    let M : ℝ≥0 := max (supComparison φ s) c
    have hMs : M < s := max_lt (hcomp.lt_self hs) hcs
    have hsup_le : rightLimsup (supComparison φ) s ≤ M := by
      refine rightLimsup_le_of_Ioo_le hδ fun t ht ↦ ?_
      rw [supComparison_le_iff hφ.isComparisonFun]
      intro u hut
      rcases le_or_gt u s with hus | hsu
      · exact (apply_le_supComparison_of_le hφ.isComparisonFun hus).trans (le_max_left _ _)
      · exact (hφc u ⟨hsu, hut.trans_lt ht.2⟩).trans (le_max_right _ _)
    exact absurd (hlim.symm.trans_le hsup_le) (not_le_of_gt hMs)
  obtain ⟨ε, hε, hflat⟩ := hφ.exists_Ioo_eq_of_rightLimsup_eq hs hφ_lim_eq
  refine ⟨ε, hε, fun t ht ↦ le_antisymm ?_ ?_⟩
  · rw [supComparison_le_iff hφ.isComparisonFun]
    intro u hut
    rcases le_or_gt u s with hus | hsu
    · exact (apply_le_supComparison_of_le hφ.isComparisonFun hus).trans (hcomp.le_self s)
    · exact (hflat u ⟨hsu, hut.trans_lt ht.2⟩).le
  · obtain ⟨u₀, hsu₀, hu₀t⟩ := exists_between ht.1
    have hval : φ u₀ = s := hflat u₀ ⟨hsu₀, hu₀t.trans ht.2⟩
    exact hval ▸ apply_le_supComparison_of_le hφ.isComparisonFun hu₀t.le

/-- For every `φ` in `Φ` and `r : ℝ≥0`, the iterates `(supComparison φ)^[n] r` converge to `0`. -/
theorem tendsto_iterate_supComparison_zero {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ) (r : ℝ≥0) :
    Tendsto (fun n ↦ (supComparison φ)^[n] r) atTop (𝓝 0) :=
  (memPhi_supComparison hφ).tendsto_iterate_zero r

/-! ### Closure of `Φ` under iterates of monotone members -/

/-- For any `ϕ` in `Φ` and any integer `j ≥ 2`, `ϕ^[j]` satisfies Boyd–Wong's strict inequality
`rightLimsup (ϕ^[j]) s < s` for every `s > 0` (even at flat-interval jump points of `ϕ`). -/
theorem MemPhi.rightLimsup_iterate_lt_of_two_le {ϕ : ℝ≥0 → ℝ≥0} (hϕ : MemPhi ϕ)
    {j : ℕ} (hj : 2 ≤ j) {s : ℝ≥0} (hs : 0 < s) :
    rightLimsup (ϕ^[j]) s < s := by
  have hj_le : ∀ t : ℝ≥0, ϕ^[j] t ≤ ϕ (ϕ t) := by
    intro t
    have hsplit : j = (j - 2) + 2 := (Nat.sub_add_cancel hj).symm
    rw [hsplit, Function.iterate_add_apply]
    exact hϕ.isComparisonFun.iterate_le_self (j - 2) (ϕ^[2] t)
  rcases lt_or_eq_of_le (hϕ.rightLimsup_le hs) with hlt | heq
  · obtain ⟨c, hcs, δ, hδ, hϕc⟩ :=
      exists_Ioo_le_of_rightLimsup_lt (hϕ.isComparisonFun.isBoundedUnder_nhdsGT s) hlt
    have hle : rightLimsup (ϕ^[j]) s ≤ c := by
      refine rightLimsup_le_of_Ioo_le hδ fun t ht ↦ ?_
      exact (hj_le t).trans ((hϕ.isComparisonFun.le_self (ϕ t)).trans (hϕc t ht))
    exact hle.trans_lt hcs
  · obtain ⟨ε, hε, hflat⟩ := hϕ.exists_Ioo_eq_of_rightLimsup_eq hs heq
    have hle : rightLimsup (ϕ^[j]) s ≤ ϕ s := by
      refine rightLimsup_le_of_Ioo_le hε fun t ht ↦ ?_
      exact (hj_le t).trans (by rw [hflat t ht])
    exact hle.trans_lt (hϕ.isComparisonFun.lt_self hs)

/-- If `ϕ` belongs to `Φ` and is monotone, then `ϕ^[j]` belongs to `Φ` for every `j > 0`. -/
theorem MemPhi.iterate_of_monotone {ϕ : ℝ≥0 → ℝ≥0} (hϕ : MemPhi ϕ) (hmono : Monotone ϕ)
    {j : ℕ} (hj : 0 < j) :
    MemPhi (ϕ^[j]) := by
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hj2 | rfl
  · have hcomp : IsComparisonFun (ϕ^[j]) := hϕ.isComparisonFun.iterate hj
    refine MemPhi.of_isComparisonFun hcomp
      (fun r hr ↦ (leftLimsup_le_of_monotone (hmono.iterate j) hr).trans_lt (hcomp.lt_self hr)) ?_
    intro s hs hlim
    exact absurd hlim (hϕ.rightLimsup_iterate_lt_of_two_le hj2 hs).ne
  · simpa using hϕ

/-! ### Concrete flat-interval witness (`truncatedHalfPhi`) and finite maxima in `Φ` -/

/-- The canonical non-Boyd–Wong witness in `Φ`: `truncatedHalfPhi t = t / 2` for `t ≤ 1 / 2` and
`1 / 2` for `t > 1 / 2`. -/
noncomputable def truncatedHalfPhi (t : ℝ≥0) : ℝ≥0 :=
  if t ≤ (1 / 2 : ℝ≥0) then t / 2 else (1 / 2 : ℝ≥0)

/-- Definitional unfolding of `truncatedHalfPhi`. -/
theorem truncatedHalfPhi_def (t : ℝ≥0) :
    truncatedHalfPhi t = if t ≤ (1 / 2 : ℝ≥0) then t / 2 else (1 / 2 : ℝ≥0) :=
  rfl

/-- `truncatedHalfPhi` vanishes at `0`. -/
@[simp, grind =]
theorem truncatedHalfPhi_zero : truncatedHalfPhi 0 = 0 := by
  simp [truncatedHalfPhi_def]

/-- Evaluation of `truncatedHalfPhi` on `[0, 1/2]`. -/
@[grind =]
theorem truncatedHalfPhi_of_le {t : ℝ≥0} (ht : t ≤ 1 / 2) :
    truncatedHalfPhi t = t / 2 := by
  rw [truncatedHalfPhi_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `truncatedHalfPhi` on `(1/2, +∞)`. -/
@[grind =]
theorem truncatedHalfPhi_of_lt {t : ℝ≥0} (ht : 1 / 2 < t) :
    truncatedHalfPhi t = 1 / 2 := by
  rw [truncatedHalfPhi_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ht)

/-- `truncatedHalfPhi` is monotone non-decreasing on `ℝ≥0`. -/
theorem monotone_truncatedHalfPhi : Monotone truncatedHalfPhi := by
  intro a b hab
  by_cases ha : a ≤ 1 / 2
  · by_cases hb : b ≤ 1 / 2
    · rw [truncatedHalfPhi_of_le ha, truncatedHalfPhi_of_le hb]
      exact div_le_div_of_nonneg_right hab zero_le
    · rw [truncatedHalfPhi_of_le ha, truncatedHalfPhi_of_lt (lt_of_not_ge hb)]
      calc
        a / 2 ≤ (1 / 2 : ℝ≥0) / 2 := div_le_div_of_nonneg_right ha zero_le
        _ ≤ 1 / 2 := half_le_self bot_le
  · have hb : 1 / 2 < b := (lt_of_not_ge ha).trans_le hab
    rw [truncatedHalfPhi_of_lt (lt_of_not_ge ha), truncatedHalfPhi_of_lt hb]

/-- `truncatedHalfPhi` is a comparison function. -/
theorem isComparisonFun_truncatedHalfPhi : IsComparisonFun truncatedHalfPhi := by
  refine ⟨by simp, fun r hr ↦ ?_⟩
  by_cases hle : r ≤ 1 / 2
  · rw [truncatedHalfPhi_of_le hle]
    exact NNReal.half_lt_self hr.ne'
  · have hgt : 1 / 2 < r := lt_of_not_ge hle
    rwa [truncatedHalfPhi_of_lt hgt]

/-- At `r = 1 / 2`, `truncatedHalfPhi` achieves the critical equality
`rightLimsup truncatedHalfPhi (1 / 2) = 1 / 2` (so it does not satisfy Boyd–Wong's strict right
upper limit condition). -/
theorem rightLimsup_truncatedHalfPhi_half :
    rightLimsup truncatedHalfPhi (1 / 2) = 1 / 2 := by
  have hev : truncatedHalfPhi =ᶠ[𝓝[>] (1 / 2 : ℝ≥0)] fun _ ↦ (1 / 2 : ℝ≥0) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact truncatedHalfPhi_of_lt ht
  rw [rightLimsup_def, Filter.limsup_congr hev, Filter.limsup_const]

/-- `truncatedHalfPhi` belongs to the class `Φ` (`MemPhi`). -/
theorem memPhi_truncatedHalfPhi : MemPhi truncatedHalfPhi := by
  refine MemPhi.of_isComparisonFun isComparisonFun_truncatedHalfPhi
    (fun r hr ↦
      (leftLimsup_le_of_monotone monotone_truncatedHalfPhi hr).trans_lt
        (isComparisonFun_truncatedHalfPhi.lt_self hr)) ?_
  intro s hs hlim
  rcases lt_trichotomy s (1 / 2) with hlt | rfl | hgt
  · have hδ : 0 < 1 / 2 - s := tsub_pos_of_lt hlt
    let δ : ℝ≥0 := min (s / 2) (1 / 2 - s)
    have hδ_pos : 0 < δ := lt_min (half_pos hs) hδ
    have hle : rightLimsup truncatedHalfPhi s ≤ (s + δ) / 2 := by
      refine rightLimsup_le_of_Ioo_le hδ_pos fun t ht ↦ ?_
      have ht_half : t ≤ 1 / 2 := by
        calc
          t ≤ s + δ := ht.2.le
          _ ≤ s + (1 / 2 - s) := add_le_add_right (min_le_right _ _) s
          _ = 1 / 2 := add_tsub_cancel_of_le hlt.le
      rw [truncatedHalfPhi_of_le ht_half]
      exact div_le_div_of_nonneg_right ht.2.le zero_le
    have hstrict : (s + δ) / 2 < s := by
      have h1 : s + δ ≤ s + s / 2 := add_le_add_right (min_le_left _ _) s
      have h2 : s + s / 2 < s + s := by
        simpa [add_comm] using add_lt_add_left (NNReal.half_lt_self hs.ne') s
      calc
        (s + δ) / 2 < (s + s) / 2 := div_lt_div_of_pos_right (h1.trans_lt h2) zero_lt_two
        _ = s := by rw [← two_mul, mul_div_cancel_left₀ s two_ne_zero]
    exact absurd (hlim.symm.trans_le hle) (not_le_of_gt hstrict)
  · refine ⟨1, zero_lt_one, fun t ht ↦ truncatedHalfPhi_of_lt ht.1⟩
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have hle : rightLimsup truncatedHalfPhi s ≤ 1 / 2 :=
      rightLimsup_le_of_Ioo_le zero_lt_one fun u hu ↦
        (truncatedHalfPhi_of_lt (hgt.trans hu.1)).le
    exact absurd (hlim.symm.trans_le hle) (not_le_of_gt hgt)

/-- Pointwise binary `max` preserves membership in `Φ` (`MemPhi`). -/
theorem MemPhi.sup {φ₁ φ₂ : ℝ≥0 → ℝ≥0} (h₁ : MemPhi φ₁) (h₂ : MemPhi φ₂) :
    MemPhi (fun t ↦ max (φ₁ t) (φ₂ t)) := by
  have hcomp : IsComparisonFun (fun t ↦ max (φ₁ t) (φ₂ t)) := by
    refine ⟨by simp [h₁.isComparisonFun.map_zero, h₂.isComparisonFun.map_zero], fun r hr ↦ ?_⟩
    exact max_lt (h₁.isComparisonFun.lt_self hr) (h₂.isComparisonFun.lt_self hr)
  refine MemPhi.of_isComparisonFun hcomp (fun r hr ↦ ?_) (fun s hs hlim ↦ ?_)
  · rw [leftLimsup_max (h₁.isComparisonFun.isBoundedUnder_nhdsLT r)
      (h₂.isComparisonFun.isBoundedUnder_nhdsLT r)]
    exact max_lt (h₁.leftLimsup_lt hr) (h₂.leftLimsup_lt hr)
  · rw [rightLimsup_max (h₁.isComparisonFun.isBoundedUnder_nhdsGT s)
      (h₂.isComparisonFun.isBoundedUnder_nhdsGT s)] at hlim
    have hex₁ := h₁.exists_Ioo_le hs
    have hex₂ := h₂.exists_Ioo_le hs
    rcases max_choice (rightLimsup φ₁ s) (rightLimsup φ₂ s) with hm | hm
    · rw [hm] at hlim
      obtain ⟨ε₁, hε₁, hflat₁⟩ := h₁.exists_Ioo_eq_of_rightLimsup_eq hs hlim
      obtain ⟨δ₂, hδ₂, hle₂⟩ := hex₂
      refine ⟨min ε₁ δ₂, lt_min hε₁ hδ₂, fun t ht ↦ ?_⟩
      have ht₁ : t ∈ Ioo s (s + ε₁) :=
        ⟨ht.1, ht.2.trans_le (add_le_add_right (min_le_left _ _) s)⟩
      have ht₂ : t ∈ Ioo s (s + δ₂) :=
        ⟨ht.1, ht.2.trans_le (add_le_add_right (min_le_right _ _) s)⟩
      rw [hflat₁ t ht₁, max_eq_left (hle₂ t ht₂)]
    · rw [hm] at hlim
      obtain ⟨ε₂, hε₂, hflat₂⟩ := h₂.exists_Ioo_eq_of_rightLimsup_eq hs hlim
      obtain ⟨δ₁, hδ₁, hle₁⟩ := hex₁
      refine ⟨min δ₁ ε₂, lt_min hδ₁ hε₂, fun t ht ↦ ?_⟩
      have ht₁ : t ∈ Ioo s (s + δ₁) :=
        ⟨ht.1, ht.2.trans_le (add_le_add_right (min_le_left _ _) s)⟩
      have ht₂ : t ∈ Ioo s (s + ε₂) :=
        ⟨ht.1, ht.2.trans_le (add_le_add_right (min_le_right _ _) s)⟩
      rw [hflat₂ t ht₂, max_eq_right (hle₁ t ht₁)]

/-- Pointwise ternary `max` preserves membership in `Φ` (`MemPhi`). -/
theorem MemPhi.max_three {φ₁ φ₂ φ₃ : ℝ≥0 → ℝ≥0} (h₁ : MemPhi φ₁) (h₂ : MemPhi φ₂)
    (h₃ : MemPhi φ₃) :
    MemPhi (fun t ↦ max (φ₁ t) (max (φ₂ t) (φ₃ t))) :=
  h₁.sup (h₂.sup h₃)

/-- Pointwise supremum over any nonempty `Finset` preserves membership in `Φ` (`MemPhi`). -/
theorem MemPhi.finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {φ : ι → ℝ≥0 → ℝ≥0}
    (hφ : ∀ i ∈ s, MemPhi (φ i)) :
    MemPhi (fun t ↦ s.sup' hs (fun i ↦ φ i t)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hφ a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have ha : MemPhi (φ a) := hφ a (Finset.mem_cons_self a t)
    have ht : MemPhi (fun x ↦ t.sup' hne (fun i ↦ φ i x)) :=
      ih fun i hi ↦ hφ i (Finset.mem_cons_of_mem hi)
    have hfun : (fun x ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun i ↦ φ i x)) =
        fun x ↦ max (φ a x) (t.sup' hne (fun i ↦ φ i x)) := by
      funext x
      exact Finset.sup'_cons (H := hne) (f := fun i ↦ φ i x)
    rw [hfun]
    exact ha.sup ht

/-- Finite-family monotone envelope in `Φ`: for any finite nonempty family `φ : Fin n → ℝ≥0 → ℝ≥0`
(`0 < n`) of functions in `Φ`, there exists a monotone function `ψ` in `Φ` dominating every `φ k`
pointwise. -/
theorem exists_monotone_memPhi_le {n : ℕ} (hn : 0 < n) (φ : Fin n → ℝ≥0 → ℝ≥0)
    (hφ : ∀ k, MemPhi (φ k)) :
    ∃ ψ : ℝ≥0 → ℝ≥0, Monotone ψ ∧ MemPhi ψ ∧ ∀ (k : Fin n) (x : ℝ≥0), φ k x ≤ ψ x := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  let φMax : ℝ≥0 → ℝ≥0 := fun x ↦ Finset.univ.sup' hne (fun k ↦ φ k x)
  have hmax : MemPhi φMax := MemPhi.finset_sup' hne fun k _ ↦ hφ k
  refine ⟨supComparison φMax, monotone_supComparison hmax.isComparisonFun,
    memPhi_supComparison hmax, fun k x ↦ ?_⟩
  exact (Finset.le_sup' (fun i ↦ φ i x) (Finset.mem_univ k)).trans
    (le_supComparison hmax.isComparisonFun x)

/-- Three-function monotone envelope in `Φ`: for any `φ₁, φ₂, φ₃` in `Φ`, there exists a monotone
function `ψ` in `Φ` dominating `φ₁`, `φ₂`, and `φ₃` pointwise. -/
theorem exists_monotone_memPhi_le_three {φ₁ φ₂ φ₃ : ℝ≥0 → ℝ≥0} (h₁ : MemPhi φ₁)
    (h₂ : MemPhi φ₂) (h₃ : MemPhi φ₃) :
    ∃ ψ : ℝ≥0 → ℝ≥0, Monotone ψ ∧ MemPhi ψ ∧
      ∀ x : ℝ≥0, φ₁ x ≤ ψ x ∧ φ₂ x ≤ ψ x ∧ φ₃ x ≤ ψ x := by
  have hmax : MemPhi (fun x ↦ max (φ₁ x) (max (φ₂ x) (φ₃ x))) := h₁.max_three h₂ h₃
  refine ⟨supComparison (fun x ↦ max (φ₁ x) (max (φ₂ x) (φ₃ x))),
    monotone_supComparison hmax.isComparisonFun, memPhi_supComparison hmax, fun x ↦ ?_⟩
  have hle := le_supComparison hmax.isComparisonFun x
  exact ⟨(le_max_left _ _).trans hle,
    ((le_max_left _ _).trans (le_max_right _ _)).trans hle,
    ((le_max_right _ _).trans (le_max_right _ _)).trans hle⟩

end Papers.arxiv_2309_10429
