module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Liu, Zhihai Zhang, "Solving
   Data-Driven Newsvendor Pricing Problems with Decision-Dependent Effect", arXiv:2304.13924
   (v1), https://arxiv.org/abs/2304.13924. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import PaperLib.Statistics.Nonparametric.NearestNeighbors
public import PaperLib.Statistics.Nonparametric.Regression

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newsvendor Pricing Model, ML Weights, NMIP Equivalence, and Approximate Gradient

This module formalizes the single-product newsvendor pricing model, its price-adjustment cost
variant, the profit subdifferential characterization, the four machine-learning sample weight
schemes (kNN, Nadaraya--Watson kernel regression, CART, and random forest), the nonlinear
mixed-integer programming (NMIP) reformulation for kNN weights, the approximate gradient operator,
and the Approximate Gradient Descent (AGD) update rules.

## Main declarations

- `newsvendorProfit`: single-product newsvendor profit
  `π(p, q, d) = p * min d q - c * q + s * max (q - d) 0`.
- `priceAdjProfit`: profit with quadratic price-adjustment cost
  `π_a(p, q, d) = π(p, q, d) - γ * (p - pRef)^2`.
- `profitSubgradSet`, `mem_concaveSuperdiff_newsvendorProfit_q_iff`: exact subdifferential
  characterization in `(p, q)` using canonical `Optimization.hilbertSubdiff`.
- `knnWeight`, `knnWeight_eq_knnFixedWeight_of_no_ties`, `gaussianKernel`, `cartWeight`,
  `rfWeight`: ML weight schemes (reusing and bridging to canonical
  `ProbabilityTheory.knnFixedWeight`, `ProbabilityTheory.knnWeight`,
  `ProbabilityTheory.nadarayaWatsonWeight`, and `ProbabilityTheory.linearSmoother`).
- `nmipObjective`, `nmipFeasible`, `nmipFeasible_canonical`, `nmip_equiv_knnApproxObj`:
  equivalence of the kNN approximate objective with the NMIP reformulation under tie-free
  distances and sufficiently large `M`.
- `approxGrad`, `agdDescentStep`, `agdAscentStep`, `agdAscentStepNonneg`: approximate gradient and
  AGD iteration rules.

## Source correspondence

Formalizes Section 2.1 (`model.tex`, equations `eq::def-pi-noadj`, `eq::true-obj-expand`,
`eq::appr-obj`, `eq::weight-KNN`, `eq::weight-kernel`, `eq::weight-CART`, `eq::weight-RF`,
`eq::NMIP-model`), Section 2.2 (`eq::profit-grad`, `def::appr-grad`, `algo::approx-frand-wolfe`),
and Section 3.3 (`analysis.tex`, equations `eq::price-only`, `eq::price-adjustment`,
`eq::def-pi-adj`) of `arXiv:2304.13924v1`.

## Formalization notes

See `Papers/arxiv_2304_13924/README.md` (`## Formalization Notes`) for Lipschitz constant
discrepancies in the price-only and price-adjustment models (`|p - s|` vs. `1` in demand `d`, and
`2 * γ` vs. `2 * γ * (p - pRef)` for the price-adjustment gradient Lipschitz constant).
-/

public section

open MeasureTheory Set Finset BigOperators
open scoped InnerProductSpace

namespace Papers.arxiv_2304_13924

/-! ### 1. Profit Functions and Structural Properties -/

/-- Single-product newsvendor pricing profit
`π(p, q, d) = p * min d q - c * q + s * max (q - d) 0`, where `c` is purchase cost, `s` is
salvage value, `p` is selling price, `q` is order quantity, and `d` is realized demand. -/
def newsvendorProfit (c s p q d : ℝ) : ℝ :=
  p * min d q - c * q + s * max (q - d) 0

/-- Definitional unfolding of `newsvendorProfit`. -/
lemma newsvendorProfit_def (c s : ℝ) :
    newsvendorProfit c s = fun p q d ↦ p * min d q - c * q + s * max (q - d) 0 := by rfl

@[simp]
lemma newsvendorProfit_apply (c s p q d : ℝ) :
    newsvendorProfit c s p q d = p * min d q - c * q + s * max (q - d) 0 := by rfl

/-- Equivalent reformulation `π(p, q, d) = (p - c) * q - (p - s) * max (q - d) 0`. -/
theorem newsvendorProfit_eq_sub_posPart (c s p q d : ℝ) :
    newsvendorProfit c s p q d = (p - c) * q - (p - s) * max (q - d) 0 := by
  simp only [newsvendorProfit_apply]
  rcases le_total d q with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring

/-- Exact derivative of `p ↦ π(p, q, d)` is `min d q`. -/
theorem hasDerivAt_newsvendorProfit_p (c s p q d : ℝ) :
    HasDerivAt (fun p' ↦ newsvendorProfit c s p' q d) (min d q) p := by
  have h1 : HasDerivAt (fun p' : ℝ ↦ p' * min d q) (1 * min d q) p :=
    (hasDerivAt_id p).mul_const (min d q)
  have h2 := (h1.sub_const (c * q)).add_const (s * max (q - d) 0)
  simpa [newsvendorProfit_apply] using h2

/-- Negated newsvendor profit `-π(p, q, d)` is convex (affine) in price `p`. -/
theorem convexOn_neg_newsvendorProfit_p (c s q d : ℝ) :
    ConvexOn ℝ Set.univ (fun p ↦ -newsvendorProfit c s p q d) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  have h : -newsvendorProfit c s (a * x + b * y) q d =
      a * (-newsvendorProfit c s x q d) + b * (-newsvendorProfit c s y q d) := by
    simp only [newsvendorProfit_apply, hb']
    ring
  simpa [smul_eq_mul] using le_of_eq h

/-- Newsvendor profit `p ↦ π(p, q, d)` is concave in price `p`. -/
theorem concaveOn_newsvendorProfit_p (c s q d : ℝ) :
    ConcaveOn ℝ Set.univ (fun p ↦ newsvendorProfit c s p q d) := by
  convert (convexOn_neg_newsvendorProfit_p c s q d).neg using 1
  ext p
  simp

/-- For `s ≤ p`, negated newsvendor profit `q ↦ -π(p, q, d)` is convex in order quantity `q`. -/
theorem convexOn_neg_newsvendorProfit_q {c s p d : ℝ} (hsp : s ≤ p) :
    ConvexOn ℝ Set.univ (fun q ↦ -newsvendorProfit c s p q d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [newsvendorProfit_eq_sub_posPart, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  have hmax : max (a * x + b * y - d) 0 ≤ a * max (x - d) 0 + b * max (y - d) 0 := by
    have hsplit : a * x + b * y - d = a * (x - d) + b * (y - d) := by
      rw [hb']; ring
    rw [hsplit]
    refine max_le ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  have hps : 0 ≤ p - s := sub_nonneg.mpr hsp
  have hmul := mul_le_mul_of_nonneg_left hmax hps
  linarith

/-- For `s ≤ p`, newsvendor profit `q ↦ π(p, q, d)` is concave in order quantity `q`. -/
theorem concaveOn_newsvendorProfit_q {c s p d : ℝ} (hsp : s ≤ p) :
    ConcaveOn ℝ Set.univ (fun q ↦ newsvendorProfit c s p q d) := by
  convert (convexOn_neg_newsvendorProfit_q (c := c) (d := d) hsp).neg using 1
  ext q
  simp

/-- Exact Lipschitz bound of `d ↦ π(p, q, d)`: the Lipschitz constant is `|p - s|`. -/
theorem abs_newsvendorProfit_sub_le_demand (c s p q d₁ d₂ : ℝ) :
    |newsvendorProfit c s p q d₁ - newsvendorProfit c s p q d₂| ≤ |p - s| * |d₁ - d₂| := by
  rw [newsvendorProfit_eq_sub_posPart, newsvendorProfit_eq_sub_posPart]
  have hsub : ((p - c) * q - (p - s) * max (q - d₁) 0) -
      ((p - c) * q - (p - s) * max (q - d₂) 0) =
      (p - s) * (max (q - d₂) 0 - max (q - d₁) 0) := by ring
  rw [hsub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : max (q - d₂) 0 - max (q - d₁) 0 ≤ |d₁ - d₂| := by
    rcases le_total (q - d₂) 0 with h₂ | h₂
    · rw [max_eq_right h₂]
      linarith [le_max_right (q - d₁) 0, abs_nonneg (d₁ - d₂)]
    · rw [max_eq_left h₂]
      have := le_max_left (q - d₁) 0
      have := le_abs_self (d₁ - d₂)
      linarith
  have h2 : max (q - d₁) 0 - max (q - d₂) 0 ≤ |d₁ - d₂| := by
    rcases le_total (q - d₁) 0 with h₁ | h₁
    · rw [max_eq_right h₁]
      linarith [le_max_right (q - d₂) 0, abs_nonneg (d₁ - d₂)]
    · rw [max_eq_left h₁]
      have := le_max_left (q - d₂) 0
      have := neg_le_abs (d₁ - d₂)
      linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Tightness of the demand Lipschitz constant `p - s` for `s ≤ p` and `0 ≤ q`:
at `d₁ = q` and `d₂ = 0`, `|π(p, q, q) - π(p, q, 0)| = (p - s) * q`. -/
theorem abs_newsvendorProfit_sub_eq_demand {c s p q : ℝ} (hsp : s ≤ p) (hq : 0 ≤ q) :
    |newsvendorProfit c s p q q - newsvendorProfit c s p q 0| = (p - s) * q := by
  rw [newsvendorProfit_eq_sub_posPart, newsvendorProfit_eq_sub_posPart]
  simp only [sub_self, max_self, mul_zero, sub_zero, max_eq_left hq]
  have hval : (p - c) * q - ((p - c) * q - (p - s) * q) = (p - s) * q := by ring
  rw [hval, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hsp) hq)]

/-- Price-adjustment profit `π_a(p, q, d) = π(p, q, d) - γ * (p - pRef)^2`. -/
def priceAdjProfit (c s γ pRef p q d : ℝ) : ℝ :=
  newsvendorProfit c s p q d - γ * (p - pRef) ^ 2

/-- Definitional unfolding of `priceAdjProfit`. -/
lemma priceAdjProfit_def (c s γ pRef : ℝ) :
    priceAdjProfit c s γ pRef =
      fun p q d ↦ newsvendorProfit c s p q d - γ * (p - pRef) ^ 2 := by rfl

@[simp]
lemma priceAdjProfit_apply (c s γ pRef p q d : ℝ) :
    priceAdjProfit c s γ pRef p q d = newsvendorProfit c s p q d - γ * (p - pRef) ^ 2 := by rfl

/-- Exact derivative of negated price-adjustment profit `p ↦ -π_a(p, q, d)` is
`-(min d q) + 2 * γ * (p - pRef)`. -/
theorem hasDerivAt_neg_priceAdjProfit_p (c s γ pRef p q d : ℝ) :
    HasDerivAt (fun p' ↦ -priceAdjProfit c s γ pRef p' q d)
      (-(min d q) + 2 * γ * (p - pRef)) p := by
  have h1 := (hasDerivAt_newsvendorProfit_p c s p q d).neg
  have hsq : HasDerivAt (fun p' : ℝ ↦ γ * (p' - pRef) ^ 2) (2 * γ * (p - pRef)) p := by
    have hsub : HasDerivAt (fun p' : ℝ ↦ p' - pRef) 1 p := (hasDerivAt_id p).sub_const pRef
    have hpow := hsub.pow 2
    have hmul := hpow.const_mul γ
    convert hmul using 1
    ring
  have hadd := h1.add hsq
  convert hadd using 1
  ext p'
  simp [priceAdjProfit_apply]
  ring

/-- Negated price-adjustment profit `p ↦ -π_a(p, q, d)` is `(2 * γ)`-strongly convex in `p`. -/
theorem strongConvexOn_neg_priceAdjProfit_p (c s γ pRef q d : ℝ) :
    StrongConvexOn Set.univ (2 * γ) (fun p ↦ -priceAdjProfit c s γ pRef p q d) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  have h : -priceAdjProfit c s γ pRef (a * x + b * y) q d =
      a * (-priceAdjProfit c s γ pRef x q d) + b * (-priceAdjProfit c s γ pRef y q d) -
        (2 * γ) / 2 * a * b * (x - y) ^ 2 := by
    simp only [priceAdjProfit_apply, newsvendorProfit_apply, hb']
    ring
  have hnorm : ‖x - y‖ ^ 2 = (x - y) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  simp only [smul_eq_mul, hnorm]
  linarith [h]

/-- Negated price-adjustment profit is also `γ`-strongly convex in `p` when `0 ≤ γ`. -/
theorem strongConvexOn_neg_priceAdjProfit_p_gamma {c s γ pRef q d : ℝ} (hγ : 0 ≤ γ) :
    StrongConvexOn Set.univ γ (fun p ↦ -priceAdjProfit c s γ pRef p q d) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h2 := (strongConvexOn_neg_priceAdjProfit_p c s γ pRef q d).2 hx hy ha hb hab
  have hle : γ / 2 * a * b * ‖x - y‖ ^ 2 ≤ (2 * γ) / 2 * a * b * ‖x - y‖ ^ 2 := by
    have hnonneg : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
    nlinarith
  linarith

/-- Demand Lipschitz bound for `priceAdjProfit`: identical to `newsvendorProfit`, constant
`|p - s|`. -/
theorem abs_priceAdjProfit_sub_le_demand (c s γ pRef p q d₁ d₂ : ℝ) :
    |priceAdjProfit c s γ pRef p q d₁ - priceAdjProfit c s γ pRef p q d₂| ≤
      |p - s| * |d₁ - d₂| := by
  have h : priceAdjProfit c s γ pRef p q d₁ - priceAdjProfit c s γ pRef p q d₂ =
      newsvendorProfit c s p q d₁ - newsvendorProfit c s p q d₂ := by
    simp only [priceAdjProfit_apply]; ring
  rw [h]
  exact abs_newsvendorProfit_sub_le_demand c s p q d₁ d₂

/-- Price-gradient Lipschitz bound in `p` for `-priceAdjProfit`: exact constant `2 * |γ|`. -/
theorem abs_deriv_neg_priceAdjProfit_p_sub_p (γ pRef p₁ p₂ q d : ℝ) :
    |(-(min d q) + 2 * γ * (p₁ - pRef)) - (-(min d q) + 2 * γ * (p₂ - pRef))| =
      2 * |γ| * |p₁ - p₂| := by
  have h : (-(min d q) + 2 * γ * (p₁ - pRef)) - (-(min d q) + 2 * γ * (p₂ - pRef)) =
      2 * γ * (p₁ - p₂) := by ring
  rw [h, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Price-gradient Lipschitz bound in demand `d` for `-priceAdjProfit`: constant `1`. -/
theorem abs_deriv_neg_priceAdjProfit_p_sub_d (γ pRef p q d₁ d₂ : ℝ) :
    |(-(min d₁ q) + 2 * γ * (p - pRef)) - (-(min d₂ q) + 2 * γ * (p - pRef))| ≤
      |d₁ - d₂| := by
  have h : (-(min d₁ q) + 2 * γ * (p - pRef)) - (-(min d₂ q) + 2 * γ * (p - pRef)) =
      min d₂ q - min d₁ q := by ring
  rw [h]
  rcases le_total d₁ q with h₁ | h₁ <;> rcases le_total d₂ q with h₂ | h₂
  · rw [min_eq_left h₁, min_eq_left h₂, abs_sub_comm]
  · rw [min_eq_left h₁, min_eq_right h₂]
    exact abs_le.mpr ⟨by linarith [abs_nonneg (d₁ - d₂)], by linarith [neg_le_abs (d₁ - d₂)]⟩
  · rw [min_eq_right h₁, min_eq_left h₂]
    exact abs_le.mpr ⟨by linarith [le_abs_self (d₁ - d₂)], by linarith [abs_nonneg (d₁ - d₂)]⟩
  · rw [min_eq_right h₁, min_eq_right h₂, sub_self, abs_zero]
    exact abs_nonneg _

/-! ### 2. Profit Subdifferential Characterization (`eq::profit-grad`) -/

/-- Exact subgradient (concave supergradient) set `∂_{p, q} π(p, q, d)` in
`EuclideanSpace ℝ (Fin 2)` matching equation `eq::profit-grad`. -/
def profitSubgradSet (c s p q d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {g | ∃ e ∈ Set.Icc (if d < q then (1 : ℝ) else 0) (if d ≤ q then (1 : ℝ) else 0),
    g 0 = min d q ∧ g 1 = (p - c) - (p - s) * e}

/-- Definitional unfolding of `profitSubgradSet`. -/
lemma profitSubgradSet_def (c s p q d : ℝ) :
    profitSubgradSet c s p q d =
      {g | ∃ e ∈ Set.Icc (if d < q then (1 : ℝ) else 0) (if d ≤ q then (1 : ℝ) else 0),
        g 0 = min d q ∧ g 1 = (p - c) - (p - s) * e} := by rfl

@[simp]
lemma mem_profitSubgradSet_iff {c s p q d : ℝ} {g : EuclideanSpace ℝ (Fin 2)} :
    g ∈ profitSubgradSet c s p q d ↔
      ∃ e ∈ Set.Icc (if d < q then (1 : ℝ) else 0) (if d ≤ q then (1 : ℝ) else 0),
        g 0 = min d q ∧ g 1 = (p - c) - (p - s) * e := by exact Iff.rfl

/-- Canonical selector from `profitSubgradSet` choosing `e = 1` when `d ≤ q` and `0` otherwise. -/
noncomputable def profitSubgradSelector (c s p q d : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![min d q, (p - c) - (p - s) * (if d ≤ q then (1 : ℝ) else 0)]

/-- Definitional unfolding of `profitSubgradSelector`. -/
lemma profitSubgradSelector_def (c s p q d : ℝ) :
    profitSubgradSelector c s p q d =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![min d q, (p - c) - (p - s) * (if d ≤ q then (1 : ℝ) else 0)] := by rfl

@[simp]
lemma profitSubgradSelector_zero (c s p q d : ℝ) :
    profitSubgradSelector c s p q d 0 = min d q := by rfl

@[simp]
lemma profitSubgradSelector_one (c s p q d : ℝ) :
    profitSubgradSelector c s p q d 1 =
      (p - c) - (p - s) * (if d ≤ q then (1 : ℝ) else 0) := by rfl

/-- `profitSubgradSelector` belongs to `profitSubgradSet`. -/
theorem profitSubgradSelector_mem (c s p q d : ℝ) :
    profitSubgradSelector c s p q d ∈ profitSubgradSet c s p q d := by
  refine ⟨if d ≤ q then (1 : ℝ) else 0, ⟨?_, le_rfl⟩, rfl, rfl⟩
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (le_of_lt h1) h2
  · exact zero_le_one
  · exact le_rfl

/-- Characterization of the concave superdifferential of `q ↦ π(p, q, d)` via canonical
`Optimization.hilbertSubdiff`: `-g ∈ hilbertSubdiff (fun q' ↦ -π(p, q', d)) q` iff
`g = (p - c) - (p - s) * e` for some `e ∈ [𝟙{q > d}, 𝟙{q ≥ d}]`. -/
theorem mem_concaveSuperdiff_newsvendorProfit_q_iff {c s p q d g : ℝ} (hsp : s < p) :
    (-g : ℝ) ∈ Optimization.hilbertSubdiff (fun q' ↦ -newsvendorProfit c s p q' d) q ↔
      ∃ e ∈ Set.Icc (if d < q then (1 : ℝ) else 0) (if d ≤ q then (1 : ℝ) else 0),
        g = (p - c) - (p - s) * e := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  have hps_pos : 0 < p - s := sub_pos.mpr hsp
  constructor
  · intro hsub
    have hlow : s - c ≤ g := by
      have h := hsub (q + 1)
      simp only [newsvendorProfit_eq_sub_posPart, RCLike.inner_apply, conj_trivial] at h
      have hmax : max (q + 1 - d) 0 - max (q - d) 0 ≤ 1 := by
        rcases le_total (q + 1 - d) 0 with h1 | h1
        · rw [max_eq_right h1]; linarith [le_max_right (q - d) 0]
        · rw [max_eq_left h1]; linarith [le_max_left (q - d) 0]
      nlinarith
    have hhigh : g ≤ p - c := by
      have h := hsub (q - 1)
      simp only [newsvendorProfit_eq_sub_posPart, RCLike.inner_apply, conj_trivial] at h
      have hmax : max (q - d) 0 - max (q - 1 - d) 0 ≤ 1 := by
        rcases le_total (q - d) 0 with h1 | h1
        · rw [max_eq_right h1]; linarith [le_max_right (q - 1 - d) 0]
        · rw [max_eq_left h1]; linarith [le_max_left (q - 1 - d) 0]
      have hmax0 : max (q - 1 - d) 0 ≤ max (q - d) 0 := max_le_max_right 0 (by linarith)
      nlinarith
    refine ⟨((p - c) - g) / (p - s), ⟨?_, ?_⟩, ?_⟩
    · split_ifs with hlt
      · rw [le_div_iff₀ hps_pos, one_mul]
        have h := hsub d
        simp only [newsvendorProfit_eq_sub_posPart, sub_self, max_self, mul_zero, sub_zero,
          max_eq_left (sub_nonneg.mpr (le_of_lt hlt)), RCLike.inner_apply, conj_trivial] at h
        have hqd : 0 < q - d := sub_pos.mpr hlt
        nlinarith
      · exact div_nonneg (sub_nonneg.mpr hhigh) (le_of_lt hps_pos)
    · split_ifs with hle
      · rw [div_le_iff₀ hps_pos, one_mul]; linarith
      · push Not at hle
        rw [div_nonpos_iff]
        right
        refine ⟨?_, le_of_lt hps_pos⟩
        have h := hsub d
        simp only [newsvendorProfit_eq_sub_posPart, sub_self, max_self, mul_zero, sub_zero,
          max_eq_right (sub_nonpos.mpr (le_of_lt hle)), RCLike.inner_apply, conj_trivial] at h
        have hdq : 0 < d - q := sub_pos.mpr hle
        nlinarith
    · field_simp [ne_of_gt hps_pos]; ring
  · rintro ⟨e, ⟨he0, he1⟩, rfl⟩ y
    simp only [newsvendorProfit_eq_sub_posPart, RCLike.inner_apply, conj_trivial]
    have hkey : e * (y - q) ≤ max (y - d) 0 - max (q - d) 0 := by
      rcases lt_trichotomy d q with hlt | heq | hgt
      · simp only [hlt, ↓reduceIte, le_of_lt hlt] at he0 he1
        have he : e = 1 := le_antisymm he1 he0
        rw [he, one_mul, max_eq_left (sub_nonneg.mpr (le_of_lt hlt))]
        linarith [le_max_left (y - d) 0]
      · subst heq
        simp only [lt_irrefl, ↓reduceIte, le_refl] at he0 he1
        rw [sub_self, max_self, sub_zero]
        rcases le_total d y with hdy | hdy
        · rw [max_eq_left (sub_nonneg.mpr hdy)]
          nlinarith
        · rw [max_eq_right (sub_nonpos.mpr hdy)]
          nlinarith
      · simp only [not_lt.mpr (le_of_lt hgt), ↓reduceIte, not_le.mpr hgt] at he0 he1
        have he : e = 0 := le_antisymm he1 he0
        rw [he, zero_mul, max_eq_right (sub_nonpos.mpr (le_of_lt hgt)), sub_zero]
        exact le_max_right _ _
    nlinarith

/-- Away from the kink `q = d`, `profitSubgradSet` is the singleton of the classical partial
derivatives. -/
theorem profitSubgradSet_eq_singleton_of_ne {c s p q d : ℝ} (hne : q ≠ d) :
    profitSubgradSet c s p q d = {profitSubgradSelector c s p q d} := by
  ext g
  simp only [mem_profitSubgradSet_iff, mem_singleton_iff]
  constructor
  · rintro ⟨e, ⟨he0, he1⟩, hg0, hg1⟩
    have he : e = if d ≤ q then (1 : ℝ) else 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [not_lt.mpr (le_of_lt hlt), not_le.mpr hlt, ↓reduceIte] at he0 he1 ⊢
        exact le_antisymm he1 he0
      · simp only [hgt, le_of_lt hgt, ↓reduceIte] at he0 he1 ⊢
        exact le_antisymm he1 he0
    ext i
    fin_cases i
    · simpa using hg0
    · simpa [he] using hg1
  · rintro rfl
    exact profitSubgradSelector_mem c s p q d

/-! ### 3. Machine-Learning Sample Weight Functions (`eq::weight-KNN`, `KR`, `CART`, `RF`) -/

section MetricWeights

variable {α : Type*} [PseudoMetricSpace α]

/-- `k`-nearest-neighbor membership indicator matching `model.tex` line 48: sample `i` is a `kNN`
of `x` iff strictly fewer than `k` other samples are strictly closer to `x` than `xSample i`. -/
def isKNN {N : ℕ} (xSample : Fin N → α) (k : ℕ) (x : α) (i : Fin N) : Prop :=
  (Finset.univ.filter fun j : Fin N ↦ j ≠ i ∧ dist (xSample j) x < dist (xSample i) x).card < k

/-- Definitional unfolding of `isKNN`. -/
lemma isKNN_def {N : ℕ} (xSample : Fin N → α) (k : ℕ) (x : α) (i : Fin N) :
    isKNN xSample k x i =
      ((Finset.univ.filter fun j : Fin N ↦
        j ≠ i ∧ dist (xSample j) x < dist (xSample i) x).card < k) := by rfl

@[simp]
lemma isKNN_iff {N : ℕ} {xSample : Fin N → α} {k : ℕ} {x : α} {i : Fin N} :
    isKNN xSample k x i ↔
      (Finset.univ.filter fun j : Fin N ↦
        j ≠ i ∧ dist (xSample j) x < dist (xSample i) x).card < k := by exact Iff.rfl

/-- Finset of indices selected as `k`-nearest neighbors of `x`. -/
noncomputable def knnSet {N : ℕ} (xSample : Fin N → α) (k : ℕ) (x : α) : Finset (Fin N) :=
  by classical exact Finset.univ.filter fun i : Fin N ↦ isKNN xSample k x i

@[simp]
lemma mem_knnSet_iff {N : ℕ} {xSample : Fin N → α} {k : ℕ} {x : α} {i : Fin N} :
    i ∈ knnSet xSample k x ↔ isKNN xSample k x i := by
  classical
  simp [knnSet]

/-- `k`-nearest-neighbor weight function `w^{kNN, i}(x) = (1 / k) * 𝟙{i is a kNN of x}`
(`eq::weight-KNN`). -/
noncomputable def knnWeight {N : ℕ} (xSample : Fin N → α) (k : ℕ) (x : α) (i : Fin N) : ℝ :=
  if i ∈ knnSet xSample k x then (k : ℝ)⁻¹ else 0

/-- Definitional unfolding of `knnWeight`. -/
lemma knnWeight_def {N : ℕ} (xSample : Fin N → α) (k : ℕ) (x : α) :
    knnWeight xSample k x = fun i ↦ if i ∈ knnSet xSample k x then (k : ℝ)⁻¹ else 0 := by rfl

lemma knnWeight_apply {N : ℕ} (xSample : Fin N → α) (k : ℕ) (x : α) (i : Fin N) :
    knnWeight xSample k x i = if i ∈ knnSet xSample k x then (k : ℝ)⁻¹ else 0 := by rfl

/-- `knnWeight` is nonnegative. -/
theorem knnWeight_nonneg {N : ℕ} (xSample : Fin N → α) (k : ℕ) (x : α) (i : Fin N) :
    0 ≤ knnWeight xSample k x i := by
  rw [knnWeight_apply]
  split_ifs <;> positivity

/-- When `k > 0` and exactly `k` samples satisfy `isKNN`, the kNN weights sum to `1`. -/
theorem sum_knnWeight_eq_one {N : ℕ} {xSample : Fin N → α} {k : ℕ} {x : α}
    (hk : 0 < k) (hcard : (knnSet xSample k x).card = k) :
    ∑ i : Fin N, knnWeight xSample k x i = 1 := by
  have hsum : ∑ i : Fin N, knnWeight xSample k x i =
      ∑ _i ∈ knnSet xSample k x, (k : ℝ)⁻¹ := by
    have hfilt : knnSet xSample k x =
        Finset.univ.filter (fun i : Fin N ↦ i ∈ knnSet xSample k x) := by
      ext i; simp
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [knnWeight_apply]
  rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne')]

/-- Under tie-free distances from `x`, `knnWeight` coincides with canonical
`ProbabilityTheory.knnFixedWeight` from `PaperLib.Statistics.Nonparametric.NearestNeighbors`. -/
theorem knnWeight_eq_knnFixedWeight_of_no_ties {N : ℕ} {xSample : Fin N → α} {k : ℕ} {x : α}
    (htie : ∀ i j : Fin N, i ≠ j → dist (xSample j) x ≠ dist (xSample i) x) :
    knnWeight xSample k x = ProbabilityTheory.knnFixedWeight k xSample x := by
  classical
  ext i
  rw [knnWeight_apply, ProbabilityTheory.knnFixedWeight_apply]
  have hmem : i ∈ knnSet xSample k x ↔ i ∈ ProbabilityTheory.knnSet k xSample x := by
    rw [mem_knnSet_iff, isKNN_iff, ProbabilityTheory.mem_knnSet_iff,
      ProbabilityTheory.knnCloserOrEqualCount_def]
    set S₁ := Finset.univ.filter fun j : Fin N ↦ j ≠ i ∧ dist (xSample j) x < dist (xSample i) x
    set S₂ := @Finset.filter (Fin N) (fun j ↦ dist x (xSample j) ≤ dist x (xSample i))
      (Classical.decPred _) Finset.univ
    have hi_not : i ∉ S₁ := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
    have hS₂ : S₂ = insert i S₁ := by
      ext j
      simp only [S₂, S₁, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp only [dist_comm x (xSample j), dist_comm x (xSample i)]
        refine ⟨fun h ↦ Or.inr ⟨hji, lt_of_le_of_ne h (htie j i hji).symm⟩, fun h ↦ ?_⟩
        rcases h with rfl | ⟨_, hlt⟩
        · exact absurd rfl hji
        · exact hlt.le
    rw [hS₂, Finset.card_insert_of_notMem hi_not]
    omega
  by_cases hi : i ∈ knnSet xSample k x
  · simp only [hi, hmem.mp hi, ↓reduceIte]
  · simp only [hi, mt hmem.mpr hi, ↓reduceIte]

/-- Under tie-free distances and `k ≤ N`, `knnWeight` coincides with canonical self-normalized
`ProbabilityTheory.knnWeight`. -/
theorem knnWeight_eq_probabilityTheory_knnWeight_of_no_ties {N : ℕ} {xSample : Fin N → α}
    {k : ℕ} {x : α} (hkN : k ≤ N)
    (htie : ∀ i j : Fin N, i ≠ j → dist (xSample j) x ≠ dist (xSample i) x) :
    knnWeight xSample k x = ProbabilityTheory.knnWeight k xSample x := by
  rw [knnWeight_eq_knnFixedWeight_of_no_ties htie]
  ext i
  refine (ProbabilityTheory.knnWeight_eq_knnFixedWeight_of_card_eq ?_ i).symm
  refine ProbabilityTheory.card_knnSet_eq_of_injective_dist (by simpa using hkN) ?_
  intro i j hij
  by_contra hne
  exact htie i j hne (by simpa [dist_comm] using hij.symm)

/-- Standard one-dimensional Gaussian radial kernel `K(u) = (2π)^{-1/2} exp(-u² / 2)` from
`model.tex` equation (4), used with canonical `ProbabilityTheory.nadarayaWatsonWeight`. -/
noncomputable def gaussianKernel (u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2)

/-- Definitional unfolding of `gaussianKernel`. -/
lemma gaussianKernel_def :
    gaussianKernel = fun u ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2) := by rfl

@[simp]
lemma gaussianKernel_apply (u : ℝ) :
    gaussianKernel u = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2) := by rfl

/-- `gaussianKernel` is strictly positive everywhere. -/
theorem gaussianKernel_pos (u : ℝ) : 0 < gaussianKernel u := by
  rw [gaussianKernel_apply]
  have hpi : 0 < 2 * Real.pi := by positivity
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpi)) (Real.exp_pos _)

/-- `gaussianKernel` is nonnegative everywhere. -/
theorem gaussianKernel_nonneg (u : ℝ) : 0 ≤ gaussianKernel u :=
  le_of_lt (gaussianKernel_pos u)

/-- `gaussianKernel` is bounded above by `(2π)^{-1/2}`. -/
theorem gaussianKernel_le_inv_sqrt_two_pi (u : ℝ) :
    gaussianKernel u ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussianKernel_apply]
  have hle : Real.exp (-(u ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  have hpos : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  simpa using mul_le_mul_of_nonneg_left hle hpos

/-- For nonempty samples, the Gaussian Nadaraya--Watson denominator is strictly positive. -/
theorem nadarayaWatsonDenom_gaussianKernel_pos {κ : Type*} [Fintype κ] [Nonempty κ]
    (h : ℝ) (xSample : κ → α) (x : α) :
    0 < ProbabilityTheory.nadarayaWatsonDenom gaussianKernel h xSample x := by
  rw [ProbabilityTheory.nadarayaWatsonDenom_apply]
  exact Finset.sum_pos (fun i _ ↦ gaussianKernel_pos _) Finset.univ_nonempty

/-- For nonempty samples, the Gaussian Nadaraya--Watson weights sum to `1`. -/
theorem sum_nadarayaWatsonWeight_gaussianKernel {κ : Type*} [Fintype κ] [Nonempty κ]
    (h : ℝ) (xSample : κ → α) (x : α) :
    ∑ i : κ, ProbabilityTheory.nadarayaWatsonWeight gaussianKernel h xSample x i = 1 :=
  ProbabilityTheory.sum_nadarayaWatsonWeight_eq_one
    (ne_of_gt (nadarayaWatsonDenom_gaussianKernel_pos h xSample x))

end MetricWeights

section TreeWeights

variable {α : Type*}

/-- CART leaf-partition weight function `w^{CART, i}(x)` (`eq::weight-CART`), guarded to `0` when
the leaf `R x` contains no sample points. -/
noncomputable def cartWeight {N r : ℕ} (xSample : Fin N → α) (R : α → Fin r)
    (x : α) (i : Fin N) : ℝ :=
  if R (xSample i) = R x then
    ((Finset.univ.filter fun j : Fin N ↦ R (xSample j) = R x).card : ℝ)⁻¹
  else 0

/-- Definitional unfolding of `cartWeight`. -/
lemma cartWeight_def {N r : ℕ} (xSample : Fin N → α) (R : α → Fin r) (x : α) :
    cartWeight xSample R x = fun i ↦
      if R (xSample i) = R x then
        ((Finset.univ.filter fun j : Fin N ↦ R (xSample j) = R x).card : ℝ)⁻¹
      else 0 := by rfl

lemma cartWeight_apply {N r : ℕ} (xSample : Fin N → α) (R : α → Fin r) (x : α) (i : Fin N) :
    cartWeight xSample R x i =
      if R (xSample i) = R x then
        ((Finset.univ.filter fun j : Fin N ↦ R (xSample j) = R x).card : ℝ)⁻¹
      else 0 := by rfl

/-- `cartWeight` is nonnegative. -/
theorem cartWeight_nonneg {N r : ℕ} (xSample : Fin N → α) (R : α → Fin r) (x : α) (i : Fin N) :
    0 ≤ cartWeight xSample R x i := by
  rw [cartWeight_apply]
  split_ifs <;> positivity

/-- Whenever at least one sample falls in leaf `R x`, the CART weights sum to `1`. -/
theorem sum_cartWeight_eq_one {N r : ℕ} {xSample : Fin N → α} {R : α → Fin r} {x : α}
    (hne : ∃ i : Fin N, R (xSample i) = R x) :
    ∑ i : Fin N, cartWeight xSample R x i = 1 := by
  set S := Finset.univ.filter fun j : Fin N ↦ R (xSample j) = R x
  have hpos : 0 < S.card := by
    obtain ⟨i, hi⟩ := hne
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hsum : ∑ i : Fin N, cartWeight xSample R x i = ∑ _i ∈ S, (S.card : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cartWeight_apply]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')]

/-- Random forest weight function `w^{RF, i}(x) = (1 / N_E) ∑_e w^{CART, i, e}(x)`
(`eq::weight-RF`). -/
noncomputable def rfWeight {N r N_E : ℕ} (xSample : Fin N → α) (R : Fin N_E → α → Fin r)
    (x : α) (i : Fin N) : ℝ :=
  (N_E : ℝ)⁻¹ * ∑ e : Fin N_E, cartWeight xSample (R e) x i

/-- Definitional unfolding of `rfWeight`. -/
lemma rfWeight_def {N r N_E : ℕ} (xSample : Fin N → α) (R : Fin N_E → α → Fin r) (x : α) :
    rfWeight xSample R x = fun i ↦
      (N_E : ℝ)⁻¹ * ∑ e : Fin N_E, cartWeight xSample (R e) x i := by rfl

lemma rfWeight_apply {N r N_E : ℕ} (xSample : Fin N → α) (R : Fin N_E → α → Fin r)
    (x : α) (i : Fin N) :
    rfWeight xSample R x i = (N_E : ℝ)⁻¹ * ∑ e : Fin N_E, cartWeight xSample (R e) x i := by rfl

/-- `rfWeight` is nonnegative. -/
theorem rfWeight_nonneg {N r N_E : ℕ} (xSample : Fin N → α) (R : Fin N_E → α → Fin r)
    (x : α) (i : Fin N) : 0 ≤ rfWeight xSample R x i := by
  rw [rfWeight_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ cartWeight_nonneg _ _ _ _)

/-- Whenever `0 < N_E` and every tree has a sample in leaf `R e x`, random forest weights sum
to `1`. -/
theorem sum_rfWeight_eq_one {N r N_E : ℕ} {xSample : Fin N → α} {R : Fin N_E → α → Fin r}
    {x : α} (hNE : 0 < N_E) (hne : ∀ e : Fin N_E, ∃ i : Fin N, R e (xSample i) = R e x) :
    ∑ i : Fin N, rfWeight xSample R x i = 1 := by
  simp_rw [rfWeight_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_cartWeight_eq_one (hne _)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hNE.ne')]

end TreeWeights

/-! ### 4. True Objective, Approximate Model, and NMIP Reformulation (`eq::NMIP-model`) -/

/-- True expected newsvendor profit `f(p, q) = ∫ d, π(p, q, d) ∂(D p)`. -/
noncomputable def trueNewsvendorObj (c s : ℝ) (D : ℝ → Measure ℝ) (p q : ℝ) : ℝ :=
  ∫ d, newsvendorProfit c s p q d ∂(D p)

/-- Definitional unfolding of `trueNewsvendorObj`. -/
lemma trueNewsvendorObj_def (c s : ℝ) (D : ℝ → Measure ℝ) :
    trueNewsvendorObj c s D = fun p q ↦ ∫ d, newsvendorProfit c s p q d ∂(D p) := by rfl

@[simp]
lemma trueNewsvendorObj_apply (c s : ℝ) (D : ℝ → Measure ℝ) (p q : ℝ) :
    trueNewsvendorObj c s D p q = ∫ d, newsvendorProfit c s p q d ∂(D p) := by rfl

/-- True expected price-adjustment profit `f_a(p, q) = ∫ d, π_a(p, q, d) ∂(D p)`. -/
noncomputable def truePriceAdjObj (c s γ pRef : ℝ) (D : ℝ → Measure ℝ) (p q : ℝ) : ℝ :=
  ∫ d, priceAdjProfit c s γ pRef p q d ∂(D p)

/-- Definitional unfolding of `truePriceAdjObj`. -/
lemma truePriceAdjObj_def (c s γ pRef : ℝ) (D : ℝ → Measure ℝ) :
    truePriceAdjObj c s γ pRef D = fun p q ↦ ∫ d, priceAdjProfit c s γ pRef p q d ∂(D p) := by rfl

@[simp]
lemma truePriceAdjObj_apply (c s γ pRef : ℝ) (D : ℝ → Measure ℝ) (p q : ℝ) :
    truePriceAdjObj c s γ pRef D p q = ∫ d, priceAdjProfit c s γ pRef p q d ∂(D p) := by rfl

/-- Data-driven weighted sample approximation `f̂(p, q) = ∑_i w_i * π(p, q, d_i)` (`eq::appr-obj`),
expressed via canonical `ProbabilityTheory.linearSmoother`. -/
def apprNewsvendorObj {N : ℕ} (c s : ℝ) (w : Fin N → ℝ) (dSample : Fin N → ℝ) (p q : ℝ) : ℝ :=
  ProbabilityTheory.linearSmoother w (fun i ↦ newsvendorProfit c s p q (dSample i))

/-- Definitional unfolding of `apprNewsvendorObj`. -/
lemma apprNewsvendorObj_def {N : ℕ} (c s : ℝ) (w dSample : Fin N → ℝ) :
    apprNewsvendorObj c s w dSample =
      fun p q ↦ ProbabilityTheory.linearSmoother w
        (fun i ↦ newsvendorProfit c s p q (dSample i)) := by rfl

@[simp]
lemma apprNewsvendorObj_apply {N : ℕ} (c s : ℝ) (w dSample : Fin N → ℝ) (p q : ℝ) :
    apprNewsvendorObj c s w dSample p q = ∑ i : Fin N, w i * newsvendorProfit c s p q (dSample i) :=
  by rfl

/-- NMIP objective `∑_i x_i * ((p - c) * q - (p - s) * y_i)` from `eq::NMIP-model`. -/
def nmipObjective {N : ℕ} (c s p q : ℝ) (x y : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, x i * ((p - c) * q - (p - s) * y i)

/-- Definitional unfolding of `nmipObjective`. -/
lemma nmipObjective_def {N : ℕ} (c s p q : ℝ) :
    nmipObjective (N := N) c s p q =
      fun x y ↦ ∑ i : Fin N, x i * ((p - c) * q - (p - s) * y i) := by rfl

@[simp]
lemma nmipObjective_apply {N : ℕ} (c s p q : ℝ) (x y : Fin N → ℝ) :
    nmipObjective c s p q x y = ∑ i : Fin N, x i * ((p - c) * q - (p - s) * y i) := by rfl

/-- Feasibility predicate for the auxiliary variables `(x, y)` in the NMIP reformulation
`eq::NMIP-model` at fixed `(p, q, z)` with big-M parameter `M` and sample distances
`(p - p_i)^2 + ‖z - z_i‖^2`. -/
def nmipFeasible {N m : ℕ} (pSample : Fin N → ℝ) (zSample : Fin N → EuclideanSpace ℝ (Fin m))
    (dSample : Fin N → ℝ) (k : ℕ) (M p q : ℝ) (z : EuclideanSpace ℝ (Fin m))
    (x y : Fin N → ℝ) : Prop :=
  (∀ i, q - dSample i ≤ y i) ∧
  (∀ i, 0 ≤ y i) ∧
  (∀ i, x i = 0 ∨ x i = 1) ∧
  (∑ i, x i = (k : ℝ)) ∧
  (∀ i j, i ≠ j →
    (p - pSample i) ^ 2 - (p - pSample j) ^ 2 +
      (‖z - zSample i‖ ^ 2 - ‖z - zSample j‖ ^ 2) ≤ M * (x j - x i + 1))

/-- Definitional unfolding of `nmipFeasible`. -/
lemma nmipFeasible_def {N m : ℕ} (pSample : Fin N → ℝ)
    (zSample : Fin N → EuclideanSpace ℝ (Fin m)) (dSample : Fin N → ℝ)
    (k : ℕ) (M p q : ℝ) (z : EuclideanSpace ℝ (Fin m)) (x y : Fin N → ℝ) :
    nmipFeasible pSample zSample dSample k M p q z x y =
      ((∀ i, q - dSample i ≤ y i) ∧
      (∀ i, 0 ≤ y i) ∧
      (∀ i, x i = 0 ∨ x i = 1) ∧
      (∑ i, x i = (k : ℝ)) ∧
      (∀ i j, i ≠ j →
        (p - pSample i) ^ 2 - (p - pSample j) ^ 2 +
          (‖z - zSample i‖ ^ 2 - ‖z - zSample j‖ ^ 2) ≤ M * (x j - x i + 1))) := by rfl

/-- Canonical NMIP feasible point (`eq::NMIP-model`): setting `x_i = 1` on `knnSet` and
`y_i = max (q - dSample i) 0` satisfies `nmipFeasible`. -/
theorem nmipFeasible_canonical {N m : ℕ}
    (pSample : Fin N → ℝ) (zSample : Fin N → EuclideanSpace ℝ (Fin m))
    (dSample : Fin N → ℝ) {M p q : ℝ} {k : ℕ} (z : EuclideanSpace ℝ (Fin m))
    (hcard : (knnSet (fun j ↦ WithLp.toLp 2 (pSample j, zSample j)) k
      (WithLp.toLp 2 (p, z))).card = k)
    (hstrict : ∀ i j : Fin N,
      isKNN (fun l ↦ WithLp.toLp 2 (pSample l, zSample l)) k (WithLp.toLp 2 (p, z)) i →
      ¬ isKNN (fun l ↦ WithLp.toLp 2 (pSample l, zSample l)) k (WithLp.toLp 2 (p, z)) j →
      (p - pSample i) ^ 2 + ‖z - zSample i‖ ^ 2 < (p - pSample j) ^ 2 + ‖z - zSample j‖ ^ 2)
    (hM : ∀ i j : Fin N,
      (p - pSample i) ^ 2 - (p - pSample j) ^ 2 +
        (‖z - zSample i‖ ^ 2 - ‖z - zSample j‖ ^ 2) ≤ M) :
    nmipFeasible pSample zSample dSample k M p q z
      (fun i ↦ if i ∈ knnSet (fun j ↦ WithLp.toLp 2 (pSample j, zSample j)) k
        (WithLp.toLp 2 (p, z)) then (1 : ℝ) else 0)
      (fun i ↦ max (q - dSample i) 0) := by
  classical
  set xS : Fin N → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
    fun j ↦ WithLp.toLp 2 (pSample j, zSample j)
  set u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) := WithLp.toLp 2 (p, z)
  set S := knnSet xS k u
  refine ⟨fun i ↦ le_max_left _ _, fun i ↦ le_max_right _ _, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> simp
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : Finset.univ.filter (fun i : Fin N ↦ i ∈ S) = S := by
      ext i; simp
    rw [this, hcard]
  · intro i j _
    have hM_nonneg : 0 ≤ M := by
      have := hM i i
      linarith
    dsimp only
    split_ifs with hj hi hi
    · simpa using hM i j
    · have h2M : M ≤ M * (1 - 0 + 1) := by linarith
      exact (hM i j).trans h2M
    · have hlt := hstrict i j (mem_knnSet_iff.mp hi) (fun h ↦ hj (mem_knnSet_iff.mpr h))
      linarith
    · simpa using hM i j

/-- Equivalence between the kNN approximate objective and the NMIP reformulation `eq::NMIP-model`:
when `s ≤ p`, `0 < k`, there are no distance ties across the `k`-NN boundary (so strictly `k`
samples lie in `knnSet` and every selected sample is strictly closer than every non-selected one),
and `M` dominates all pairwise squared-distance differences, the maximum of `nmipObjective` over
`nmipFeasible` equals `k * apprNewsvendorObj c s (knnWeight ...) dSample p q`. -/
theorem nmip_equiv_knnApproxObj {N m : ℕ}
    (pSample : Fin N → ℝ) (zSample : Fin N → EuclideanSpace ℝ (Fin m))
    (dSample : Fin N → ℝ) {c s M p q : ℝ} {k : ℕ} (z : EuclideanSpace ℝ (Fin m))
    (hsp : s ≤ p) (hk : 0 < k)
    (hcard : (knnSet (fun j ↦ WithLp.toLp 2 (pSample j, zSample j)) k
      (WithLp.toLp 2 (p, z))).card = k)
    (hstrict : ∀ i j : Fin N,
      isKNN (fun l ↦ WithLp.toLp 2 (pSample l, zSample l)) k (WithLp.toLp 2 (p, z)) i →
      ¬ isKNN (fun l ↦ WithLp.toLp 2 (pSample l, zSample l)) k (WithLp.toLp 2 (p, z)) j →
      (p - pSample i) ^ 2 + ‖z - zSample i‖ ^ 2 < (p - pSample j) ^ 2 + ‖z - zSample j‖ ^ 2)
    (hM : ∀ i j : Fin N,
      (p - pSample i) ^ 2 - (p - pSample j) ^ 2 +
        (‖z - zSample i‖ ^ 2 - ‖z - zSample j‖ ^ 2) ≤ M) :
    let xS : Fin N → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
      fun j ↦ WithLp.toLp 2 (pSample j, zSample j)
    let u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) := WithLp.toLp 2 (p, z)
    (∀ x y, nmipFeasible pSample zSample dSample k M p q z x y →
      nmipObjective c s p q x y ≤
        (k : ℝ) * apprNewsvendorObj c s (knnWeight xS k u) dSample p q) ∧
    (∃ x y, nmipFeasible pSample zSample dSample k M p q z x y ∧
      nmipObjective c s p q x y =
        (k : ℝ) * apprNewsvendorObj c s (knnWeight xS k u) dSample p q) := by
  classical
  intro xS u
  set S := knnSet xS k u
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have htarget : (k : ℝ) * apprNewsvendorObj c s (knnWeight xS k u) dSample p q =
      ∑ i : Fin N, (if i ∈ S then (1 : ℝ) else 0) * newsvendorProfit c s p q (dSample i) := by
    rw [apprNewsvendorObj_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [knnWeight_apply]
    by_cases hi : i ∈ S
    · simp only [S, hi, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
    · simp only [S, hi, ↓reduceIte, zero_mul, mul_zero]
  constructor
  · intro x y ⟨hy1, hy0, hbin, hsum, hbigM⟩
    have hx_eq : ∀ i : Fin N, x i = if i ∈ S then (1 : ℝ) else 0 := by
      set T := Finset.univ.filter fun i : Fin N ↦ x i = 1
      have hTcard : (T.card : ℝ) = (k : ℝ) := by
        have : ∑ i : Fin N, x i = (T.card : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases hbin i with h0 | h1
          · simp [h0]
          · simp [h1]
        linarith
      have hTcard_nat : T.card = k := Nat.cast_injective hTcard
      have hTS : T = S := by
        by_contra hne
        have hnotSub : ¬ S ⊆ T := by
          intro hsub
          exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp hnotSub
        have hnotSub2 : ¬ T ⊆ S := by
          intro hsub
          exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
        obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp hnotSub2
        have hxi : x i = 0 := by
          rcases hbin i with h0 | h1
          · exact h0
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) hiT
        have hxj : x j = 1 := (Finset.mem_filter.mp hjT).2
        have hij : j ≠ i := fun h ↦ hiT (h ▸ hjT)
        have hbm := hbigM j i hij
        rw [hxi, hxj] at hbm
        have hlt := hstrict i j (mem_knnSet_iff.mp hiS) (fun h ↦ hjS (mem_knnSet_iff.mpr h))
        linarith
      intro i
      rcases hbin i with h0 | h1
      · have hiT : i ∉ T := by simp [T, h0]
        rw [hTS] at hiT
        simp [h0, hiT]
      · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
        rw [hTS] at hiT
        simp [h1, hiT]
    rw [htarget, nmipObjective_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hx_eq i, newsvendorProfit_eq_sub_posPart]
    split_ifs
    · have hmax : max (q - dSample i) 0 ≤ y i := max_le (hy1 i) (hy0 i)
      have hps : 0 ≤ p - s := sub_nonneg.mpr hsp
      nlinarith
    · simp
  · refine ⟨fun i ↦ if i ∈ S then (1 : ℝ) else 0, fun i ↦ max (q - dSample i) 0,
      nmipFeasible_canonical pSample zSample dSample z hcard hstrict hM, ?_⟩
    rw [htarget, nmipObjective_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [newsvendorProfit_eq_sub_posPart]

/-! ### 5. Approximate Gradient (`def::appr-grad`) and AGD Update Rules -/

/-- Weighted approximate gradient `G^N = ∑_i w_i • g_i` (`def::appr-grad`, `eq::appr-grad`). -/
def approxGrad {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (w : Fin N → ℝ) (g : Fin N → E) : E :=
  ∑ i : Fin N, w i • g i

/-- Definitional unfolding of `approxGrad`. -/
lemma approxGrad_def {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] (w : Fin N → ℝ) :
    approxGrad w = fun g : Fin N → E ↦ ∑ i : Fin N, w i • g i := by rfl

@[simp]
lemma approxGrad_apply {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (w : Fin N → ℝ) (g : Fin N → E) :
    approxGrad w g = ∑ i : Fin N, w i • g i := by rfl

/-- Unconstrained AGD descent step `x - η • g` (used in the minimization analysis of Section 3). -/
def agdDescentStep {E : Type*} [Sub E] [SMul ℝ E] (η : ℝ) (g x : E) : E :=
  x - η • g

/-- Definitional unfolding of `agdDescentStep`. -/
lemma agdDescentStep_def {E : Type*} [Sub E] [SMul ℝ E] (η : ℝ) (g : E) :
    agdDescentStep η g = fun x ↦ x - η • g := by rfl

@[simp]
lemma agdDescentStep_apply {E : Type*} [Sub E] [SMul ℝ E] (η : ℝ) (g x : E) :
    agdDescentStep η g x = x - η • g := by rfl

/-- Unconstrained AGD ascent step `x + η • g` (used in the maximization model of Section 2). -/
def agdAscentStep {E : Type*} [Add E] [SMul ℝ E] (η : ℝ) (g x : E) : E :=
  x + η • g

/-- Definitional unfolding of `agdAscentStep`. -/
lemma agdAscentStep_def {E : Type*} [Add E] [SMul ℝ E] (η : ℝ) (g : E) :
    agdAscentStep η g = fun x ↦ x + η • g := by rfl

@[simp]
lemma agdAscentStep_apply {E : Type*} [Add E] [SMul ℝ E] (η : ℝ) (g x : E) :
    agdAscentStep η g x = x + η • g := by rfl

/-- Coordinatewise nonnegative projection `((p, q) + η • g)^+` from Algorithm 1
(`algo::approx-frand-wolfe`). -/
noncomputable def agdAscentStepNonneg (η : ℝ) (g x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ max (x i + η * g i) 0)

/-- Definitional unfolding of `agdAscentStepNonneg`. -/
lemma agdAscentStepNonneg_def (η : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    agdAscentStepNonneg η g =
      fun x ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ max (x i + η * g i) 0) := by rfl

@[simp]
lemma agdAscentStepNonneg_apply (η : ℝ) (g x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    agdAscentStepNonneg η g x i = max (x i + η * g i) 0 := by rfl

/-- The nonnegative orthant projection is nonexpansive in Euclidean norm. -/
theorem norm_agdAscentStepNonneg_sub_le {η : ℝ} {g x y : EuclideanSpace ℝ (Fin 2)}
    (hy : ∀ i : Fin 2, 0 ≤ y i) :
    ‖agdAscentStepNonneg η g x - y‖ ≤ ‖(x + η • g) - y‖ := by
  have hsq : ‖agdAscentStepNonneg η g x - y‖ ^ 2 ≤ ‖(x + η • g) - y‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
      agdAscentStepNonneg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hyi := hy i
    rcases le_total (x i + η * g i) 0 with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]
  nlinarith [norm_nonneg (agdAscentStepNonneg η g x - y), norm_nonneg ((x + η • g) - y)]

end Papers.arxiv_2304_13924
