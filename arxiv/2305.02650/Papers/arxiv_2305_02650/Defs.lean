module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyi Chen, Shitong Wu, Wenhao Ye, Huihui
   Wu, Wenyi Zhang, Hao Wu, Bo Bai, "A Constrained BA Algorithm for Rate-Distortion and
   Distortion-Rate Functions", arXiv:2305.02650 (v1), https://arxiv.org/abs/2305.02650. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Core Definitions and Information-Theoretic Identities for the Constrained BA Algorithm

This module defines the finite-alphabet Rate-Distortion (RD) and Distortion-Rate (DR) optimization
models, Lagrangians, distortion thresholds, Gibbs-Boltzmann transition updates, and discrete
Kullback-Leibler convexity identities for the Constrained Blahut-Arimoto (CBA) algorithm of
Chen et al. (`arXiv:2305.02650v1`).

## Main declarations

- `Papers.arxiv_2305_02650.IsCondChannel`, `Papers.arxiv_2305_02650.toDiscreteChannel`:
  row-stochastic transition kernels on finite alphabets and their canonical bridge to
  `InformationTheory.DiscreteChannel`.
- `Papers.arxiv_2305_02650.expectedDistortion`, `Papers.arxiv_2305_02650.marginalOutput`,
  `Papers.arxiv_2305_02650.rdObjective`: expected distortion, output marginal, and RD objective
  functional $f_R(\mathbf{w}, \mathbf{r})$, together with its identity to base-$e$ mutual
  information $(\log 2)\,I(p, W)$ when $\mathbf{r} = \mathbf{p} \mathbf{w}$.
- `Papers.arxiv_2305_02650.minDistortion`, `Papers.arxiv_2305_02650.maxDistortion`,
  `Papers.arxiv_2305_02650.rateDistortionFn`, `Papers.arxiv_2305_02650.distortionRateFn`:
  distortion thresholds $D_{\min}$ and $D_{\max}$, the operational rate-distortion function $R(D)$,
  and the operational distortion-rate function $D(R)$.
- `Papers.arxiv_2305_02650.rdLagrangian`, `Papers.arxiv_2305_02650.drLagrangian`,
  `Papers.arxiv_2305_02650.gibbsChannel`: the RD and DR Lagrangians and the closed-form
  Gibbs-Boltzmann transition kernel update $\tilde{w}_{ij}(\mathbf{r}, \lambda)$.
- `Papers.arxiv_2305_02650.discreteKLDiv_sum_le`: convexity of discrete Kullback-Leibler
  divergence with respect to finite convex mixtures of probability distributions.

## Source correspondence

In `csiam_main.tex` (`arXiv:2305.02650v1`):
- Eq. `(1)` & Eq. `(3)`:
  `rdObjective`, `expectedDistortion`, `marginalOutput`, `rateDistortionFn`.
- Eq. `(4)`: `distortionRateFn`.
- Section 2 (`\label{Sec_2_CBA}`, distortion thresholds): `minDistortion`, `maxDistortion`,
  `minDistortion_le_expectedDistortion`, `minDistortion_le_maxDistortion`,
  `maxDistortion_le_expectedDistortion_const`.
- Eq. `(5)` & Eq. `(6)`: `rdLagrangian`,
  `drLagrangian`.
- Eq. `(8)` & Eq. `(15)`: `gibbsChannel`,
  `isCondChannel_gibbsChannel`.
- Section 3 (`\label{Sec_3_converge}`, KL convexity & uniform initialization bound):
  `discreteKLDiv_sum_le`, `discreteKLDiv_uniform_le_log_card`.

## Formalization notes

In Section 2 (line 245 of `csiam_main.tex`), the source defines $D_{\min} \triangleq \min_{i,j}
d_{ij}$, whereas the minimal expected distortion over conditional distributions (used in Section
2.1 line 468 and Section 3.1 line 1101) is $D_{\min} = \sum_{i=1}^M p_i \min_j d_{ij}$. Here
`minDistortion` uses $\sum_{x} p(x) \min_y d(x, y)$; see `## Formalization Notes` in
`Papers/arxiv_2305_02650/README.md` and `Papers/arxiv_2305_02650/CounterexamplesAndWitnesses.lean`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set Finset

namespace Papers.arxiv_2305_02650

section ChannelDefs

variable {X Y : Type*}

/-- A real-valued matrix `w : X → Y → ℝ` is a conditional probability distribution (row-stochastic
transition kernel) if every row `w x` belongs to the probability simplex `IsProbDist (w x)`. -/
def IsCondChannel [Fintype Y] (w : X → Y → ℝ) : Prop :=
  ∀ x : X, IsProbDist (w x)

/-- Definitional unfolding of `IsCondChannel`. -/
lemma isCondChannel_def [Fintype Y] (w : X → Y → ℝ) :
    IsCondChannel w = ∀ x : X, IsProbDist (w x) :=
  rfl

/-- Characterization of `IsCondChannel`. -/
@[simp, grind =]
lemma isCondChannel_iff [Fintype Y] {w : X → Y → ℝ} :
    IsCondChannel w ↔ ∀ x : X, IsProbDist (w x) :=
  Iff.rfl

/-- Canonical conversion from a real-valued conditional distribution `w : X → Y → ℝ` satisfying
`IsCondChannel w` to `InformationTheory.DiscreteChannel X Y`. -/
def toDiscreteChannel [Fintype Y] {w : X → Y → ℝ} (hw : IsCondChannel w) : DiscreteChannel X Y :=
  fun x ↦ (hw x).toPMF

/-- Definitional unfolding of `toDiscreteChannel`. -/
lemma toDiscreteChannel_def [Fintype Y] {w : X → Y → ℝ} (hw : IsCondChannel w) :
    toDiscreteChannel hw = fun x ↦ (hw x).toPMF :=
  rfl

/-- Pointwise evaluation of `toDiscreteChannel hw`. -/
@[simp, grind =]
lemma toDiscreteChannel_apply [Fintype Y] {w : X → Y → ℝ} (hw : IsCondChannel w) (x : X) :
    toDiscreteChannel hw x = (hw x).toPMF :=
  rfl

/-- Output marginal probability distribution $(\mathbf{p}\mathbf{w})_y = \sum_{x \in X} w(y \mid x)
p(x)$ induced by source distribution `p` and conditional channel `w`. -/
def marginalOutput [Fintype X] (p : X → ℝ) (w : X → Y → ℝ) (y : Y) : ℝ :=
  ∑ x : X, w x y * p x

/-- Definitional unfolding of `marginalOutput`. -/
lemma marginalOutput_def [Fintype X] (p : X → ℝ) (w : X → Y → ℝ) :
    marginalOutput p w = fun y ↦ ∑ x : X, w x y * p x :=
  rfl

/-- Pointwise evaluation of `marginalOutput`. -/
@[simp, grind =]
lemma marginalOutput_apply [Fintype X] (p : X → ℝ) (w : X → Y → ℝ) (y : Y) :
    marginalOutput p w y = ∑ x : X, w x y * p x :=
  rfl

/-- Positivity of `marginalOutput p w y` when `IsProbDist p` and `w` is entrywise positive. -/
lemma marginalOutput_pos_of_pos [Fintype X] {p : X → ℝ} {w : X → Y → ℝ}
    (hp : IsProbDist p) (hw_pos : ∀ x y, 0 < w x y) (y : Y) :
    0 < marginalOutput p w y := by
  obtain ⟨x₀, hx₀⟩ := hp.exists_pos
  rw [marginalOutput_apply]
  exact lt_of_lt_of_le (mul_pos (hw_pos x₀ y) hx₀)
    (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hw_pos x y).le (hp.nonneg x)) (mem_univ x₀))

/-- Closed-form Gibbs-Boltzmann channel update
$\tilde{w}_{ij}(\mathbf{r}, \lambda) = \frac{e^{-\lambda d_{ij}} r_j}
{\sum_{k=1}^N e^{-\lambda d_{ik}} r_k}$. -/
def gibbsChannel [Fintype Y] (r : Y → ℝ) (d : X → Y → ℝ) (lam : ℝ) (x : X) (y : Y) : ℝ :=
  Real.exp (-lam * d x y) * r y / ∑ k : Y, Real.exp (-lam * d x k) * r k

/-- Definitional unfolding of `gibbsChannel`. -/
lemma gibbsChannel_def [Fintype Y] (r : Y → ℝ) (d : X → Y → ℝ) (lam : ℝ) :
    gibbsChannel r d lam = fun x y ↦
      Real.exp (-lam * d x y) * r y / ∑ k : Y, Real.exp (-lam * d x k) * r k :=
  rfl

/-- Pointwise evaluation of `gibbsChannel`. -/
@[simp, grind =]
lemma gibbsChannel_apply [Fintype Y] (r : Y → ℝ) (d : X → Y → ℝ) (lam : ℝ) (x : X) (y : Y) :
    gibbsChannel r d lam x y =
      Real.exp (-lam * d x y) * r y / ∑ k : Y, Real.exp (-lam * d x k) * r k :=
  rfl

/-- Normalization denominator of `gibbsChannel` is strictly positive whenever `IsProbDist r`. -/
lemma gibbsDenom_pos [Fintype Y] {r : Y → ℝ} (hr : IsProbDist r) (d : X → Y → ℝ) (lam : ℝ)
    (x : X) : 0 < ∑ k : Y, Real.exp (-lam * d x k) * r k := by
  obtain ⟨y₀, hy₀⟩ := hr.exists_pos
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hy₀)
    (Finset.single_le_sum (fun k _ ↦ mul_nonneg (Real.exp_pos _).le (hr.nonneg k)) (mem_univ y₀))

/-- Positivity of `gibbsChannel r d lam x y` whenever `IsProbDist r` and `0 < r y`. -/
lemma gibbsChannel_pos [Fintype Y] {r : Y → ℝ} (hr : IsProbDist r) (d : X → Y → ℝ) (lam : ℝ)
    (x : X) {y : Y} (hy : 0 < r y) :
    0 < gibbsChannel r d lam x y :=
  div_pos (mul_pos (Real.exp_pos _) hy) (gibbsDenom_pos hr d lam x)

/-- For any probability distribution `r` on `Y`, `gibbsChannel r d lam` is a valid conditional
channel (`IsCondChannel`). -/
lemma isCondChannel_gibbsChannel [Fintype Y] {r : Y → ℝ} (hr : IsProbDist r) (d : X → Y → ℝ)
    (lam : ℝ) : IsCondChannel (gibbsChannel r d lam) := by
  intro x
  have hden : 0 < ∑ k : Y, Real.exp (-lam * d x k) * r k := gibbsDenom_pos hr d lam x
  rw [isProbDist_iff]
  refine ⟨fun y ↦ div_nonneg (mul_nonneg (Real.exp_pos _).le (hr.nonneg y)) hden.le, ?_⟩
  simp only [gibbsChannel_apply, ← Finset.sum_div]
  exact div_self hden.ne'

/-- KL divergence from any probability distribution `r` on a nonempty finite alphabet `Y` to the
uniform distribution `1 / |Y|` is bounded above by `Real.log (Fintype.card Y)`. -/
lemma discreteKLDiv_uniform_le_log_card [Fintype Y] [Nonempty Y] {r : Y → ℝ} (hr : IsProbDist r) :
    discreteKLDiv r (fun _ : Y ↦ (1 : ℝ) / Fintype.card Y) ≤ Real.log (Fintype.card Y) := by
  have hcard_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  rw [discreteKLDiv_eq_sum]
  have hterm : ∀ y : Y,
      r y * Real.log (r y / (1 / (Fintype.card Y : ℝ))) =
        -Real.negMulLog (r y) + r y * Real.log (Fintype.card Y) := fun y ↦ by
    rcases (hr.nonneg y).eq_or_lt with hr0 | hr_pos
    · simp [← hr0]
    · rw [one_div, div_inv_eq_mul, Real.log_mul hr_pos.ne' hcard_pos.ne', Real.negMulLog_def]
      ring
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_add_distrib, ← Finset.sum_mul,
    hr.sum_eq_one, one_mul]
  have hnonpos : (∑ y : Y, -Real.negMulLog (r y)) ≤ 0 :=
    Finset.sum_nonpos fun y _ ↦ neg_nonpos.mpr (Real.negMulLog_nonneg (hr.nonneg y) (hr.le_one y))
  linarith

end ChannelDefs

section JointDefinitions

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Expected distortion $\mathbb{E}_{P_{XY}}[d(X, Y)] = \sum_{x, y} p(x) w(y \mid x) d(x, y)$ of
a source distribution `p`, conditional channel `w`, and distortion measure `d`. -/
def expectedDistortion (p : X → ℝ) (w : X → Y → ℝ) (d : X → Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, p x * w x y * d x y

/-- Definitional unfolding of `expectedDistortion`. -/
lemma expectedDistortion_def (p : X → ℝ) (w : X → Y → ℝ) (d : X → Y → ℝ) :
    expectedDistortion p w d = ∑ x : X, ∑ y : Y, p x * w x y * d x y :=
  rfl

/-- Nonnegativity of `expectedDistortion` for nonnegative distributions and distortion. -/
lemma expectedDistortion_nonneg {p : X → ℝ} {w : X → Y → ℝ} {d : X → Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w) (hd : ∀ x y, 0 ≤ d x y) :
    0 ≤ expectedDistortion p w d :=
  Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (mul_nonneg (hp.nonneg x) ((hw x).nonneg y)) (hd x y)

/-- The output marginal `marginalOutput p w` of a probability distribution `p` through a
conditional channel `w` is a probability distribution on `Y`. -/
lemma isProbDist_marginalOutput {p : X → ℝ} {w : X → Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w) :
    IsProbDist (marginalOutput p w) := by
  rw [isProbDist_iff]
  refine ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg ((hw x).nonneg y) (hp.nonneg x), ?_⟩
  simp only [marginalOutput_apply]
  rw [Finset.sum_comm]
  have hrow : ∀ x : X, (∑ y : Y, w x y * p x) = p x := fun x ↦ by
    rw [← Finset.sum_mul, (hw x).sum_eq_one, one_mul]
  simp_rw [hrow, hp.sum_eq_one]

/-- Bridge between `marginalOutput p w` and `InformationTheory.channelOutputPMF`. -/
lemma toReal_channelOutputPMF_eq_marginalOutput {p : X → ℝ} {w : X → Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w) (y : Y) :
    (channelOutputPMF hp.toPMF (toDiscreteChannel hw) y).toReal = marginalOutput p w y := by
  rw [toReal_channelOutputPMF_apply, marginalOutput_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toDiscreteChannel_apply, hp.toReal_toPMF_apply, (hw x).toReal_toPMF_apply, mul_comm]

/-- Rate-Distortion objective functional
$f_R(\mathbf{w}, \mathbf{r}) = \sum_{x \in X} \sum_{y \in Y} w(y \mid x) p(x)
[\log w(y \mid x) - \log r(y)]$. -/
def rdObjective (p : X → ℝ) (w : X → Y → ℝ) (r : Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, w x y * p x * (Real.log (w x y) - Real.log (r y))

/-- Definitional unfolding of `rdObjective`. -/
lemma rdObjective_def (p : X → ℝ) (w : X → Y → ℝ) (r : Y → ℝ) :
    rdObjective p w r = ∑ x : X, ∑ y : Y, w x y * p x * (Real.log (w x y) - Real.log (r y)) :=
  rfl

/-- Conditional KL-divergence representation of `rdObjective` when `supp(w x) ⊆ supp(r)` for all
`x`. -/
lemma rdObjective_eq_sum_discreteKLDiv {p : X → ℝ} {w : X → Y → ℝ} {r : Y → ℝ}
    (hw : IsCondChannel w) (hr : IsProbDist r)
    (hsupp : ∀ x y, r y = 0 → w x y = 0) :
    rdObjective p w r = ∑ x : X, p x * discreteKLDiv (w x) r := by
  rw [rdObjective_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [discreteKLDiv_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rcases ((hw x).nonneg y).eq_or_lt with hw0 | hw_pos
  · simp [← hw0]
  · have hr_ne : r y ≠ 0 := fun hr0 ↦ hw_pos.ne' (hsupp x y hr0)
    have hr_pos : 0 < r y := lt_of_le_of_ne (hr.nonneg y) hr_ne.symm
    rw [Real.log_div hw_pos.ne' hr_pos.ne']
    ring

/-- Nonnegativity of `rdObjective p w r` when `p`, `w`, `r` are normalized and
`supp(marginalOutput p w) ⊆ supp(r)`. -/
lemma rdObjective_nonneg {p : X → ℝ} {w : X → Y → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w) (hr : IsProbDist r)
    (hsupp : ∀ y, r y = 0 → marginalOutput p w y = 0) :
    0 ≤ rdObjective p w r := by
  rw [rdObjective_def]
  have hrearr : (∑ x : X, ∑ y : Y, w x y * p x * (Real.log (w x y) - Real.log (r y))) =
      ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < p x), p x * discreteKLDiv (w x) r := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 < p x)]
    have hzero : (∑ x ∈ Finset.univ.filter (fun x ↦ ¬ 0 < p x),
        ∑ y : Y, w x y * p x * (Real.log (w x y) - Real.log (r y))) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      have hp0 : p x = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hp.nonneg x)
      simp [hp0]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
    rw [discreteKLDiv_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rcases ((hw x).nonneg y).eq_or_lt with hw0 | hw_pos
    · simp [← hw0]
    · have hr_ne : r y ≠ 0 := by
        intro hr0
        have hmarg0 : marginalOutput p w y = 0 := hsupp y hr0
        have hle : w x y * p x ≤ marginalOutput p w y := by
          rw [marginalOutput_apply]
          exact Finset.single_le_sum (fun x' _ ↦ mul_nonneg ((hw x').nonneg y) (hp.nonneg x'))
            (mem_univ x)
        linarith [mul_pos hw_pos hpx]
      have hr_pos : 0 < r y := lt_of_le_of_ne (hr.nonneg y) hr_ne.symm
      rw [Real.log_div hw_pos.ne' hr_pos.ne']
      ring
  rw [hrearr]
  refine Finset.sum_nonneg fun x hx ↦ ?_
  have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
  refine mul_nonneg hpx.le ?_
  refine discreteKLDiv_nonneg (hw x).nonneg hr.nonneg (hw x).sum_eq_one hr.sum_eq_one fun y hr0 ↦ ?_
  have hmarg0 : marginalOutput p w y = 0 := hsupp y hr0
  by_contra hw_ne
  have hw_pos : 0 < w x y := lt_of_le_of_ne ((hw x).nonneg y) (Ne.symm hw_ne)
  have hle : w x y * p x ≤ marginalOutput p w y := by
    rw [marginalOutput_apply]
    exact Finset.single_le_sum (fun x' _ ↦ mul_nonneg ((hw x').nonneg y) (hp.nonneg x'))
      (mem_univ x)
  linarith [mul_pos hw_pos hpx]

/-- When `r = marginalOutput p w`, `rdObjective p w (marginalOutput p w)` equals the base-$e$
mutual information $(\log 2) \cdot I(p, W)$ of `InformationTheory.channelMutualInfo`. -/
theorem rdObjective_eq_log_two_mul_channelMutualInfo {p : X → ℝ} {w : X → Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w) :
    rdObjective p w (marginalOutput p w) =
      Real.log 2 * channelMutualInfo hp.toPMF (toDiscreteChannel hw) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [rdObjective_def, channelMutualInfo_eq_sum_discreteKLDiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hp.toReal_toPMF_apply]
  rcases (hp.nonneg x).eq_or_lt with hp0 | hp_pos
  · simp [← hp0]
  · rw [discreteKLDiv_eq_sum, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rcases ((hw x).nonneg y).eq_or_lt with hw0 | hw_pos
    · simp [← hw0]
    · have hmarg_pos : 0 < marginalOutput p w y := by
        rw [marginalOutput_apply]
        exact lt_of_lt_of_le (mul_pos hw_pos hp_pos)
          (Finset.single_le_sum (fun x' _ ↦ mul_nonneg ((hw x').nonneg y) (hp.nonneg x'))
            (mem_univ x))
      rw [toDiscreteChannel_apply, (hw x).toReal_toPMF_apply,
        toReal_channelOutputPMF_eq_marginalOutput hp hw y,
        Real.log_div hw_pos.ne' hmarg_pos.ne']
      field_simp [hlog2]

/-- Cardinality upper bound `rdObjective p w (marginalOutput p w) ≤ Real.log (Fintype.card Y)`. -/
lemma rdObjective_le_log_card {p : X → ℝ} {w : X → Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w) :
    rdObjective p w (marginalOutput p w) ≤ Real.log (Fintype.card Y) := by
  rw [rdObjective_eq_log_two_mul_channelMutualInfo hp hw]
  have hle := channelMutualInfo_le_logb_card_right hp.toPMF (toDiscreteChannel hw)
  rw [Real.logb] at hle
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc Real.log 2 * channelMutualInfo hp.toPMF (toDiscreteChannel hw)
      ≤ Real.log 2 * (Real.log (Fintype.card Y) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hle hlog2.le
    _ = Real.log (Fintype.card Y) := mul_div_cancel₀ _ hlog2.ne'

/-- Minimal achievable expected distortion
$D_{\min} = \sum_{x \in X} p(x) \min_{y \in Y} d(x, y)$ over conditional channels. -/
def minDistortion [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) : ℝ :=
  ∑ x : X, p x * (Finset.univ.inf' Finset.univ_nonempty (d x))

/-- Definitional unfolding of `minDistortion`. -/
lemma minDistortion_def [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) :
    minDistortion p d = ∑ x : X, p x * (Finset.univ.inf' Finset.univ_nonempty (d x)) :=
  rfl

/-- Nonnegativity of `minDistortion` when `0 ≤ p` and `0 ≤ d`. -/
lemma minDistortion_nonneg [Nonempty Y] {p : X → ℝ} {d : X → Y → ℝ}
    (hp : IsProbDist p) (hd : ∀ x y, 0 ≤ d x y) :
    0 ≤ minDistortion p d := by
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) ?_
  rw [Finset.le_inf'_iff]
  exact fun y _ ↦ hd x y

/-- Every conditional channel `w` satisfies `minDistortion p d ≤ expectedDistortion p w d`. -/
lemma minDistortion_le_expectedDistortion [Nonempty Y] {p : X → ℝ} {w : X → Y → ℝ}
    {d : X → Y → ℝ} (hp : IsProbDist p) (hw : IsCondChannel w) :
    minDistortion p d ≤ expectedDistortion p w d := by
  rw [minDistortion_def, expectedDistortion_def]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hrow : Finset.univ.inf' Finset.univ_nonempty (d x) ≤ ∑ y : Y, w x y * d x y := by
    calc Finset.univ.inf' Finset.univ_nonempty (d x)
        = (∑ y : Y, w x y) * Finset.univ.inf' Finset.univ_nonempty (d x) := by
          rw [(hw x).sum_eq_one, one_mul]
      _ = ∑ y : Y, w x y * Finset.univ.inf' Finset.univ_nonempty (d x) := Finset.sum_mul ..
      _ ≤ ∑ y : Y, w x y * d x y := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le (d x) (mem_univ y)) ((hw x).nonneg y)
  calc p x * Finset.univ.inf' Finset.univ_nonempty (d x)
      ≤ p x * ∑ y : Y, w x y * d x y := mul_le_mul_of_nonneg_left hrow (hp.nonneg x)
    _ = ∑ y : Y, p x * w x y * d x y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Upper distortion threshold $D_{\max} = \min_{y \in Y} \sum_{x \in X} p(x) d(x, y)$ beyond
which zero mutual information achieves distortion at most $D$. -/
def maxDistortion [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun y : Y ↦ ∑ x : X, p x * d x y)

/-- Definitional unfolding of `maxDistortion`. -/
lemma maxDistortion_def [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) :
    maxDistortion p d =
      Finset.univ.inf' Finset.univ_nonempty (fun y : Y ↦ ∑ x : X, p x * d x y) :=
  rfl

/-- `minDistortion p d ≤ maxDistortion p d` for any probability distribution `p`. -/
lemma minDistortion_le_maxDistortion [Nonempty Y] {p : X → ℝ} {d : X → Y → ℝ}
    (hp : IsProbDist p) :
    minDistortion p d ≤ maxDistortion p d := by
  rw [maxDistortion_def, Finset.le_inf'_iff]
  intro y _
  rw [minDistortion_def]
  exact Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (Finset.inf'_le (d x) (mem_univ y)) (hp.nonneg x)

/-- Any memoryless reproduction distribution `w x y = r y` has expected distortion at least
`maxDistortion p d`. -/
lemma maxDistortion_le_expectedDistortion_const [Nonempty Y] {p : X → ℝ} {r : Y → ℝ}
    {d : X → Y → ℝ} (hr : IsProbDist r) :
    maxDistortion p d ≤ expectedDistortion p (fun _ ↦ r) d := by
  rw [expectedDistortion_def, Finset.sum_comm]
  calc maxDistortion p d
      = (∑ y : Y, r y) * maxDistortion p d := by rw [hr.sum_eq_one, one_mul]
    _ = ∑ y : Y, r y * maxDistortion p d := Finset.sum_mul ..
    _ ≤ ∑ y : Y, r y * (∑ x : X, p x * d x y) := Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ (mem_univ y)) (hr.nonneg y)
    _ = ∑ y : Y, ∑ x : X, p x * r y * d x y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Operational Rate-Distortion function
$R(D) = \inf \{ f_R(\mathbf{w}, \mathbf{p}\mathbf{w}) \mid \text{IsCondChannel }\mathbf{w},\;
\mathbb{E}[d(X,Y)] \le D \}$ (in nats). -/
def rateDistortionFn (p : X → ℝ) (d : X → Y → ℝ) (D : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ w : X → Y → ℝ, IsCondChannel w ∧ expectedDistortion p w d ≤ D ∧
    v = rdObjective p w (marginalOutput p w) }

/-- Definitional unfolding of `rateDistortionFn`. -/
lemma rateDistortionFn_def (p : X → ℝ) (d : X → Y → ℝ) (D : ℝ) :
    rateDistortionFn p d D =
      sInf { v : ℝ | ∃ w : X → Y → ℝ, IsCondChannel w ∧ expectedDistortion p w d ≤ D ∧
        v = rdObjective p w (marginalOutput p w) } :=
  rfl

/-- Any feasible conditional channel `w` gives an upper bound on `rateDistortionFn p d D`. -/
lemma rateDistortionFn_le_of_feasible {p : X → ℝ} {d : X → Y → ℝ} {D : ℝ}
    (hp : IsProbDist p) {w : X → Y → ℝ} (hw : IsCondChannel w)
    (hdist : expectedDistortion p w d ≤ D) :
    rateDistortionFn p d D ≤ rdObjective p w (marginalOutput p w) := by
  refine csInf_le ⟨0, ?_⟩ ⟨w, hw, hdist, rfl⟩
  rintro v ⟨w', hw', _, rfl⟩
  exact rdObjective_nonneg hp hw' (isProbDist_marginalOutput hp hw') fun _ hmarg ↦ hmarg

/-- Operational Distortion-Rate function
$D(R) = \inf \{ \mathbb{E}[d(X,Y)] \mid \text{IsCondChannel }\mathbf{w},\;
f_R(\mathbf{w}, \mathbf{p}\mathbf{w}) \le R \}$. -/
def distortionRateFn (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ w : X → Y → ℝ, IsCondChannel w ∧
    rdObjective p w (marginalOutput p w) ≤ R ∧ v = expectedDistortion p w d }

/-- Definitional unfolding of `distortionRateFn`. -/
lemma distortionRateFn_def (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ) :
    distortionRateFn p d R =
      sInf { v : ℝ | ∃ w : X → Y → ℝ, IsCondChannel w ∧
        rdObjective p w (marginalOutput p w) ≤ R ∧ v = expectedDistortion p w d } :=
  rfl

/-- Any feasible conditional channel `w` gives an upper bound on `distortionRateFn p d R`. -/
lemma distortionRateFn_le_of_feasible {p : X → ℝ} {d : X → Y → ℝ} {R : ℝ}
    (hp : IsProbDist p) (hd : ∀ x y, 0 ≤ d x y) {w : X → Y → ℝ} (hw : IsCondChannel w)
    (hrate : rdObjective p w (marginalOutput p w) ≤ R) :
    distortionRateFn p d R ≤ expectedDistortion p w d := by
  refine csInf_le ⟨0, ?_⟩ ⟨w, hw, hrate, rfl⟩
  rintro v ⟨w', hw', _, rfl⟩
  exact expectedDistortion_nonneg hp hw' hd

/-- Lagrangian $\mathcal{L}_R(\mathbf{w}, \mathbf{r}; \eta, \boldsymbol{\alpha}, \lambda)$
of the constrained RD optimization problem. -/
def rdLagrangian (p : X → ℝ) (d : X → Y → ℝ) (D : ℝ) (w : X → Y → ℝ) (r : Y → ℝ)
    (eta : ℝ) (alpha : X → ℝ) (lam : ℝ) : ℝ :=
  rdObjective p w r + eta * ((∑ y : Y, r y) - 1) +
    (∑ x : X, alpha x * ((∑ y : Y, w x y) - 1)) + lam * (expectedDistortion p w d - D)

/-- Definitional unfolding of `rdLagrangian`. -/
lemma rdLagrangian_def (p : X → ℝ) (d : X → Y → ℝ) (D : ℝ) (w : X → Y → ℝ) (r : Y → ℝ)
    (eta : ℝ) (alpha : X → ℝ) (lam : ℝ) :
    rdLagrangian p d D w r eta alpha lam =
      rdObjective p w r + eta * ((∑ y : Y, r y) - 1) +
        (∑ x : X, alpha x * ((∑ y : Y, w x y) - 1)) + lam * (expectedDistortion p w d - D) :=
  rfl

/-- Lagrangian $\mathcal{L}_D(\mathbf{w}, \mathbf{r}; \eta, \boldsymbol{\alpha}, \zeta)$
of the constrained DR optimization problem. -/
def drLagrangian (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ) (w : X → Y → ℝ) (r : Y → ℝ)
    (eta : ℝ) (alpha : X → ℝ) (zeta : ℝ) : ℝ :=
  zeta * (rdObjective p w r - R) + eta * ((∑ y : Y, r y) - 1) +
    (∑ x : X, alpha x * ((∑ y : Y, w x y) - 1)) + expectedDistortion p w d

/-- Definitional unfolding of `drLagrangian`. -/
lemma drLagrangian_def (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ) (w : X → Y → ℝ) (r : Y → ℝ)
    (eta : ℝ) (alpha : X → ℝ) (zeta : ℝ) :
    drLagrangian p d R w r eta alpha zeta =
      zeta * (rdObjective p w r - R) + eta * ((∑ y : Y, r y) - 1) +
        (∑ x : X, alpha x * ((∑ y : Y, w x y) - 1)) + expectedDistortion p w d :=
  rfl

/-- Convexity of discrete Kullback-Leibler divergence with respect to finite convex mixtures:
$D_{\mathrm{KL}}(\sum_x p(x) w(x, \cdot) \Vert \sum_x p(x) w'(x, \cdot)) \le
\sum_x p(x) D_{\mathrm{KL}}(w(x, \cdot) \Vert w'(x, \cdot))$ when `w'` has strictly positive
entries on `supp(p)`. -/
theorem discreteKLDiv_sum_le {p : X → ℝ} {w w' : X → Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w)
    (hw'_pos : ∀ x y, 0 < p x → 0 < w' x y) :
    discreteKLDiv (marginalOutput p w) (marginalOutput p w') ≤
      ∑ x : X, p x * discreteKLDiv (w x) (w' x) := by
  rw [discreteKLDiv_eq_sum]
  have hterm : ∀ y : Y,
      marginalOutput p w y * Real.log (marginalOutput p w y / marginalOutput p w' y) ≤
        ∑ x : X, p x * w x y * Real.log (w x y / w' x y) := by
    intro y
    let s : Finset X := Finset.univ.filter fun x ↦ 0 < p x
    have hs : s.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hp.exists_pos
      exact ⟨x₀, Finset.mem_filter.mpr ⟨mem_univ x₀, hx₀⟩⟩
    have ha : ∀ x ∈ s, 0 ≤ p x * w x y := fun x hx ↦
      mul_nonneg (Finset.mem_filter.mp hx).2.le ((hw x).nonneg y)
    have hb : ∀ x ∈ s, 0 < p x * w' x y := fun x hx ↦
      mul_pos (Finset.mem_filter.mp hx).2 (hw'_pos x y (Finset.mem_filter.mp hx).2)
    have hsum_a : (∑ x ∈ s, p x * w x y) = marginalOutput p w y := by
      rw [marginalOutput_apply,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 < p x)]
      have hzero : (∑ x ∈ Finset.univ.filter (fun x ↦ ¬ 0 < p x), w x y * p x) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hp0 : p x = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hp.nonneg x)
        simp [hp0]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    have hsum_b : (∑ x ∈ s, p x * w' x y) = marginalOutput p w' y := by
      rw [marginalOutput_apply,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 < p x)]
      have hzero : (∑ x ∈ Finset.univ.filter (fun x ↦ ¬ 0 < p x), w' x y * p x) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hp0 : p x = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hp.nonneg x)
        simp [hp0]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    have hlogsum := sum_mul_log_div_le hs ha hb
    rw [hsum_a, hsum_b] at hlogsum
    refine hlogsum.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 < p x)]
    have hzero : (∑ x ∈ Finset.univ.filter (fun x ↦ ¬ 0 < p x),
        p x * w x y * Real.log (w x y / w' x y)) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hp0 : p x = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hp.nonneg x)
      simp [hp0]
    rw [hzero, add_zero]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hpx : p x ≠ 0 := (Finset.mem_filter.mp hx).2.ne'
    have hdiv : p x * w x y / (p x * w' x y) = w x y / w' x y :=
      mul_div_mul_left _ _ hpx
    rw [hdiv]
  calc ∑ y : Y, marginalOutput p w y * Real.log (marginalOutput p w y / marginalOutput p w' y)
      ≤ ∑ y : Y, ∑ x : X, p x * w x y * Real.log (w x y / w' x y) :=
        Finset.sum_le_sum fun y _ ↦ hterm y
    _ = ∑ x : X, ∑ y : Y, p x * (w x y * Real.log (w x y / w' x y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ x : X, p x * discreteKLDiv (w x) (w' x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [discreteKLDiv_eq_sum, Finset.mul_sum]

end JointDefinitions

end Papers.arxiv_2305_02650

end
