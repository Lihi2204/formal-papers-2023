module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman proximal alternating linearized minimization algorithm for nonconvex and
   nonsmooth problems", arXiv:2306.07614 (v1), https://arxiv.org/abs/2306.07614v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Analysis.InnerProductSpace.WeightedProjection
public import PaperLib.Analysis.Matrix.WeightedNorm
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Optimization.FirstOrder.BregmanProximal
import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import TauCeti.Analysis.GradientFlow.MoreauYosida.Existence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Variational Analysis, KL Regularity, Bregman Distance, and Nonconvex Proximal Preliminaries

This module formalizes Section 2 (`\section{Preliminaries}`) of Chenzheng Guo and Jing Zhao,
*"Two-step inertial Bregman proximal alternating linearized minimization algorithm for nonconvex
and nonsmooth problems"*, `arXiv:2306.07614v1`, under standard Lean axioms on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Domain, epigraph, properness, LSC, and subdifferentials** (`Definition 2.1`;
   `Remark 2.1(a)–(d)`): `effectiveDom`, properness/epigraph characterizations,
   `liminf` characterization of `VariationalAnalysis.innerFrechetSubdiff`, sequential graph-closure
   of `VariationalAnalysis.innerLimitingSubdiff`, `criticalSet`, Eq. (2.1), and smooth sum rule.
2. **The Kurdyka–Łojasiewicz property** (`Definition 2.2`): `erealSlice`, `C^1`
   regularity of concave desingularizing profiles, `HasKLPropertyAt`, `IsKLFunction`, and exact
   equivalences with `VariationalAnalysis.HasLocalSubdiffKLAt` and `IsSubdiffKLFun`.
3. **Convexity and Bregman distance** (`Section 2.3`, `Definition 2.4`):
   `IsConvexEReal`, `IsStronglyConvexEReal`, gradient characterizations, Eq. (2.2), nonnegativity,
   segment monotonicity, metric-axiom counterexamples, `ContinuousLinearMap.weightedNorm`, and
   `Matrix.weightedNorm`.
4. **Nonconvex proximal operator** (`Definition 2.5`, Eqs. (2.3)–(2.4)):
   nonemptiness and compactness of `TauCeti.moreauYosidaResolvent` and forward-backward step.
-/

public section

noncomputable section

namespace TauCeti

/-- The ω-limit set (cluster points as `k → ∞`) of a sequence `xSeq : ℕ → X`. -/
@[expose] def omegaLimitSet {X : Type*} [TopologicalSpace X] (xSeq : ℕ → X) : Set X :=
  {x | MapClusterPt x Filter.atTop xSeq}

end TauCeti

namespace Papers.arxiv_2306_07614

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Section 2.1: Domain, epigraph, properness, and generalized subdifferentials
(`Definition 2.1`; `Remark 2.1(a)–(d)`) -/

/-- Effective domain `{x | f x < ⊤}` of an extended-real-valued functional `f : E → EReal`. -/
def effectiveDom {E : Type*} (f : E → EReal) : Set E := {x | f x < ⊤}
theorem effectiveDom_def {E : Type*} (f : E → EReal) : effectiveDom f = {x | f x < ⊤} := by rfl
@[simp, grind =] theorem mem_effectiveDom_iff {E : Type*} {f : E → EReal} {x : E} :
    x ∈ effectiveDom f ↔ f x < ⊤ := by rfl

/-- A point belongs to `effectiveDom f` if and only if `f x ≠ ⊤`. -/
theorem mem_effectiveDom_iff_ne_top {E : Type*} {f : E → EReal} {x : E} :
    x ∈ effectiveDom f ↔ f x ≠ ⊤ := by rw [mem_effectiveDom_iff, lt_top_iff_ne_top]

/-- Sequential characterization of `TauCeti.omegaLimitSet` in a first-countable space. -/
theorem mem_omegaLimitSet_iff_subseq {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {xSeq : ℕ → X} {x : X} :
    x ∈ TauCeti.omegaLimitSet xSeq ↔
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun j ↦ xSeq (σ j)) atTop (𝓝 x) := by
  constructor
  · intro hx
    obtain ⟨U, hU_basis⟩ := Filter.exists_antitone_basis (𝓝 x)
    have hfreq : ∀ n : ℕ, ∃ᶠ k in atTop, xSeq k ∈ U n := fun n ↦
      mapClusterPt_iff_frequently.1 hx _ (hU_basis.mem n)
    have hstep : ∀ n m : ℕ, ∃ k : ℕ, m < k ∧ xSeq k ∈ U n := fun n m ↦ by
      obtain ⟨k, hk, hmem⟩ := (Filter.frequently_atTop.1 (hfreq n)) (m + 1)
      exact ⟨k, Nat.lt_of_succ_le hk, hmem⟩
    choose next hnext_gt hnext_mem using hstep
    let σ : ℕ → ℕ := Nat.rec (next 0 0) (fun n prev ↦ next (n + 1) prev)
    have hσ_mono : StrictMono σ :=
      strictMono_nat_of_lt_succ fun n ↦ hnext_gt (n + 1) (σ n)
    have hσ_mem : ∀ n : ℕ, xSeq (σ n) ∈ U n := fun n ↦ by
      cases n with
      | zero => exact hnext_mem 0 0
      | succ n => exact hnext_mem (n + 1) (σ n)
    refine ⟨σ, hσ_mono, hU_basis.tendsto_right_iff.2 fun n _ ↦ ?_⟩
    filter_upwards [Filter.eventually_ge_atTop n] with j hj
    exact hU_basis.antitone hj (hσ_mem j)
  · rintro ⟨σ, hσ, hlim⟩
    change MapClusterPt x atTop xSeq
    rw [mapClusterPt_iff_frequently]
    intro s hs
    have hev : ∀ᶠ j in atTop, xSeq (σ j) ∈ s := hlim.eventually hs
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    rw [Filter.frequently_atTop]
    intro m
    exact ⟨σ (max N m), le_trans (le_max_right N m) (hσ.id_le _), hN _ (le_max_left N m)⟩

/-- Properness `IsProperPotential f` is equivalent to nonemptiness of `effectiveDom f` when
`∀ x, f x ≠ ⊥`. -/
theorem isProperPotential_iff_nonempty_effectiveDom {E : Type*} {f : E → EReal}
    (hbot : ∀ x, f x ≠ ⊥) :
    VariationalAnalysis.IsProperPotential f ↔ (effectiveDom f).Nonempty := by
  simp [VariationalAnalysis.isProperPotential_iff, hbot, Set.Nonempty, lt_top_iff_ne_top]

/-- Lower semicontinuity of `f` is equivalent to closedness of `VariationalAnalysis.epigraph f`
when `∀ x, f x ≠ ⊥`. -/
theorem lowerSemicontinuous_iff_isClosed_epigraph {E : Type*} [TopologicalSpace E]
    {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    LowerSemicontinuous f ↔ IsClosed (VariationalAnalysis.epigraph f) := by
  constructor
  · intro hf
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨x, α⟩ hx
    have hlt : (α : EReal) < f x :=
      not_le.1 (by simpa [VariationalAnalysis.mem_epigraph_iff] using hx)
    obtain ⟨β, hαβ, hβfx⟩ : ∃ β : ℝ, α < β ∧ (β : EReal) < f x := by
      cases hfx : f x with
      | bot => exact absurd hfx (hbot x)
      | top => exact ⟨α + 1, by linarith, EReal.coe_lt_top _⟩
      | coe r =>
        rw [hfx, EReal.coe_lt_coe_iff] at hlt
        exact ⟨(α + r) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    refine Filter.mem_of_superset
      (((hf.isOpen_preimage β).prod isOpen_Iio).mem_nhds ⟨hβfx, hαβ⟩) fun ⟨u, t⟩ ⟨hu, ht⟩ ↦ ?_
    simp only [mem_compl_iff, VariationalAnalysis.mem_epigraph_iff, not_le]
    exact (EReal.coe_lt_coe_iff.2 ht).trans hu
  · intro hclosed
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    cases y with
    | top => convert isClosed_univ; ext x; simp
    | bot => convert isClosed_empty; ext x; simp [hbot x]
    | coe α =>
      exact hclosed.preimage (continuous_id.prodMk continuous_const : Continuous fun x : E ↦ (x, α))

private lemma continuousAt_ereal_toReal {y : EReal} (hy_bot : y ≠ ⊥) (hy_top : y ≠ ⊤) :
    ContinuousAt EReal.toReal y :=
  EReal.continuousOn_toReal.continuousAt
    ((isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds (by simp [hy_bot, hy_top]))

/-- Equivalence of `EReal` convergence and `.toReal` convergence along eventually finite values. -/
theorem tendsto_ereal_iff_tendsto_toReal {α : Type*} {l : Filter α} {g : α → EReal}
    {y : EReal} (hy_bot : y ≠ ⊥) (hy_top : y ≠ ⊤) (hg : ∀ᶠ a in l, g a ≠ ⊥ ∧ g a ≠ ⊤) :
    Tendsto g l (𝓝 y) ↔ Tendsto (fun a ↦ (g a).toReal) l (𝓝 y.toReal) := by
  refine ⟨fun h ↦ (continuousAt_ereal_toReal hy_bot hy_top).tendsto.comp h, fun h ↦ ?_⟩
  have hcoe : Tendsto (fun a ↦ ((g a).toReal : EReal)) l (𝓝 (y.toReal : EReal)) :=
    EReal.tendsto_coe.2 h
  rw [EReal.coe_toReal hy_top hy_bot] at hcoe
  exact hcoe.congr' (by filter_upwards [hg] with a ⟨h1, h2⟩; exact EReal.coe_toReal h2 h1)

section SubdiffInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Outside `effectiveDom f`, the primal Fréchet subdifferential is empty. -/
theorem innerFrechetSubdiff_eq_empty_of_notMem_effectiveDom {f : E → EReal} {x : E}
    (hx : x ∉ effectiveDom f) : VariationalAnalysis.innerFrechetSubdiff f x = ∅ := by
  ext v
  simp [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.frechetSubdiff_of_eq_top (top_unique (not_lt.1 hx))]

/-- Difference-quotient `liminf` characterization of `VariationalAnalysis.innerFrechetSubdiff` at
`x ∈ effectiveDom f` for `f : E → EReal` with `∀ z, f z ≠ ⊥`. -/
theorem mem_innerFrechetSubdiff_iff_liminf {f : E → EReal} {x v : E}
    (hbot : ∀ z, f z ≠ ⊥) (hx : x ∈ effectiveDom f) :
    v ∈ VariationalAnalysis.innerFrechetSubdiff f x ↔
      (0 : EReal) ≤ Filter.liminf
        (fun y ↦ ((1 / ‖x - y‖ : ℝ) : EReal) * (f y - f x - (⟪v, y - x⟫_ℝ : EReal)))
        (𝓝[≠] x) := by
  have htop : f x ≠ ⊤ := mem_effectiveDom_iff_ne_top.1 hx
  have hfx_coe : f x = ((f x).toReal : EReal) := (EReal.coe_toReal htop (hbot x)).symm
  constructor
  · intro hv
    rcases VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 hv with ⟨_, _, hv⟩
    rw [Filter.le_liminf_iff]
    intro c hc
    obtain ⟨ε, hε, hcε⟩ : ∃ ε > (0 : ℝ), c < ((-ε : ℝ) : EReal) := by
      cases c with
      | bot => exact ⟨1, one_pos, EReal.bot_lt_coe _⟩
      | top => exact absurd hc (not_lt_of_ge le_top)
      | coe r =>
        have hr : r < 0 := by simpa using hc
        exact ⟨-r / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    obtain ⟨δ, hδ, hball⟩ := hv ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun y hy hne ↦ hcε.trans_le ?_⟩
    have hnorm : 0 < ‖x - y‖ := norm_sub_pos_iff.2 (Ne.symm hne)
    have hineq := hball y (by simpa [dist_eq_norm] using hy)
    cases hfy : f y with
    | bot => exact absurd hfy (hbot y)
    | top =>
      rw [hfx_coe, EReal.top_sub_coe, EReal.top_sub_coe,
        EReal.mul_top_of_pos (EReal.coe_pos.2 (div_pos one_pos hnorm))]
      exact le_top
    | coe ry =>
      rw [hfy, EReal.coe_le_coe_iff, norm_sub_rev y x] at hineq
      rw [hfx_coe, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff,
        one_div, le_inv_mul_iff₀ hnorm]
      linarith
  · intro hlim
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨hbot x, htop, fun ε hε ↦ ?_⟩
    rw [Filter.le_liminf_iff] at hlim
    have hev := hlim ((-(ε / 2) : ℝ) : EReal) (EReal.coe_lt_coe_iff.2 (by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    by_cases hne : y = x
    · subst hne; simp [← hfx_coe]
    · have hqy := hball (by simpa [dist_eq_norm] using hy) hne
      have hnorm : 0 < ‖x - y‖ := norm_sub_pos_iff.2 (Ne.symm hne)
      cases hfy : f y with
      | bot => exact absurd hfy (hbot y)
      | top => exact le_top
      | coe ry =>
        rw [hfy, hfx_coe, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul,
          EReal.coe_lt_coe_iff, one_div, lt_inv_mul_iff₀ hnorm] at hqy
        rw [EReal.coe_le_coe_iff, norm_sub_rev y x]
        nlinarith

/-- Inclusion `∂̂f(x) ⊆ ∂f(x)`, convexity and closedness of `∂̂f(x)`, and closedness of `∂f(x)`. -/
theorem innerSubdiff_inclusion_convex_isClosed (f : E → EReal) (x : E) :
    VariationalAnalysis.innerFrechetSubdiff f x ⊆ VariationalAnalysis.innerLimitingSubdiff f x ∧
      Convex ℝ (VariationalAnalysis.innerFrechetSubdiff f x) ∧
      IsClosed (VariationalAnalysis.innerFrechetSubdiff f x) ∧
      IsClosed (VariationalAnalysis.innerLimitingSubdiff f x) :=
  ⟨VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff f x,
    VariationalAnalysis.convex_innerFrechetSubdiff f x,
    VariationalAnalysis.isClosed_innerFrechetSubdiff f x,
    VariationalAnalysis.isClosed_innerLimitingSubdiff f x⟩

/-- Graph-closedness of `VariationalAnalysis.innerLimitingSubdiff` along sequences with converging
iterates, subgradients, and finite function values. -/
theorem mem_innerLimitingSubdiff_of_seq_tendsto {f : E → EReal} {x v : E} {xSeq vSeq : ℕ → E}
    (hbot : f x ≠ ⊥) (hx : x ∈ effectiveDom f)
    (hv : ∀ k, vSeq k ∈ VariationalAnalysis.innerLimitingSubdiff f (xSeq k))
    (hx_lim : Tendsto xSeq atTop (𝓝 x))
    (hf_lim : Tendsto (fun k ↦ (f (xSeq k)).toReal) atTop (𝓝 (f x).toReal))
    (hv_lim : Tendsto vSeq atTop (𝓝 v)) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff f x :=
  VariationalAnalysis.mem_limitingSubdiff_of_tendsto hbot (mem_effectiveDom_iff_ne_top.1 hx)
    hv hx_lim hf_lim (((innerSL ℝ).continuous.tendsto v).comp hv_lim)

/-- Graph-closedness of `VariationalAnalysis.innerLimitingSubdiff` under `EReal` convergence
`f (xSeq k) → f x`. -/
theorem mem_innerLimitingSubdiff_of_seq_tendsto_ereal {f : E → EReal} {x v : E}
    {xSeq vSeq : ℕ → E} (hbot : f x ≠ ⊥) (hx : x ∈ effectiveDom f)
    (hv : ∀ k, vSeq k ∈ VariationalAnalysis.innerLimitingSubdiff f (xSeq k))
    (hx_lim : Tendsto xSeq atTop (𝓝 x)) (hf_lim : Tendsto (fun k ↦ f (xSeq k)) atTop (𝓝 (f x)))
    (hv_lim : Tendsto vSeq atTop (𝓝 v)) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff f x :=
  mem_innerLimitingSubdiff_of_seq_tendsto hbot hx hv hx_lim
    ((continuousAt_ereal_toReal hbot (mem_effectiveDom_iff_ne_top.1 hx)).tendsto.comp hf_lim)
    hv_lim

/-- Set of limiting-critical points `{x | 0 ∈ innerLimitingSubdiff f x}` of `f : E → EReal`. -/
def criticalSet (f : E → EReal) : Set E :=
  {x | (0 : E) ∈ VariationalAnalysis.innerLimitingSubdiff f x}
theorem criticalSet_def (f : E → EReal) :
    criticalSet f = {x | (0 : E) ∈ VariationalAnalysis.innerLimitingSubdiff f x} := by rfl
@[simp, grind =] theorem mem_criticalSet_iff {f : E → EReal} {x : E} :
    x ∈ criticalSet f ↔ (0 : E) ∈ VariationalAnalysis.innerLimitingSubdiff f x := by rfl

/-- Every finite local minimizer of `f` belongs to `criticalSet f`. -/
theorem mem_criticalSet_of_isLocalMin {f : E → EReal} {x : E} (hbot : f x ≠ ⊥)
    (hx : x ∈ effectiveDom f) (hmin : IsLocalMin f x) : x ∈ criticalSet f := by
  rw [mem_criticalSet_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
  exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin hbot
    (mem_effectiveDom_iff_ne_top.1 hx) hmin

/-- Every global minimizer of a proper potential `f` belongs to `criticalSet f`. -/
theorem mem_criticalSet_of_isMinOn_univ {f : E → EReal} {x : E}
    (hprop : VariationalAnalysis.IsProperPotential f) (hmin : IsMinOn f Set.univ x) :
    x ∈ criticalSet f := by
  obtain ⟨z₀, hz₀⟩ := hprop.exists_ne_top
  exact mem_criticalSet_of_isLocalMin (hprop.ne_bot x)
    ((hmin (mem_univ z₀)).trans_lt (lt_top_iff_ne_top.2 hz₀)) (hmin.isLocalMin univ_mem)

end SubdiffInner

/-- Criticality is not sufficient for global optimality: `f t = -t^2` has `0 ∈ criticalSet f`
without attaining a global minimum at `0`. -/
theorem exists_mem_criticalSet_not_isMinOn_univ :
    ∃ f : ℝ → EReal, VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
      (0 : ℝ) ∈ criticalSet f ∧ ¬ IsMinOn f Set.univ 0 := by
  refine ⟨fun t : ℝ ↦ ((-(t ^ 2) : ℝ) : EReal),
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (EReal.continuous_coe_iff.2 (continuous_pow 2).neg).lowerSemicontinuous, ?_, ?_⟩
  · rw [mem_criticalSet_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
    have hd : ContDiffAt ℝ 1 (fun t : ℝ ↦ -(t ^ 2)) 0 := ((contDiff_id.pow 2).neg).contDiffAt
    rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hd, mem_singleton_iff]
    have hfd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * (0 : ℝ) ^ (2 - 1))) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).neg
    symm; ext; simp [hfd.hasFDerivAt.fderiv]
  · rw [isMinOn_univ_iff]; push Not; exact ⟨1, EReal.coe_lt_coe_iff.2 (by norm_num)⟩

section SubdiffHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Sequential characterization of `innerLimitingSubdiff` in a complete real inner product space
with `EReal`-valued function convergence. -/
theorem mem_innerLimitingSubdiff_iff_seq {f : E → EReal} {x v : E} (hbot : ∀ z, f z ≠ ⊥) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff f x ↔
      x ∈ effectiveDom f ∧ ∃ (xSeq vSeq : ℕ → E),
        (∀ k, vSeq k ∈ VariationalAnalysis.innerFrechetSubdiff f (xSeq k)) ∧
          Tendsto xSeq atTop (𝓝 x) ∧ Tendsto (fun k ↦ f (xSeq k)) atTop (𝓝 (f x)) ∧
          Tendsto vSeq atTop (𝓝 v) := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq, and_iff_right (hbot x),
    mem_effectiveDom_iff_ne_top]
  refine and_congr_right fun htop ↦ exists_congr fun xSeq ↦ exists_congr fun vSeq ↦ ?_
  refine and_congr_right fun hmem ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine (tendsto_ereal_iff_tendsto_toReal (hbot x) htop (Eventually.of_forall fun k ↦ ?_)).symm
  rcases VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 (hmem k) with ⟨hb, ht, _⟩
  exact ⟨hb, ht⟩

/-- Smooth additive perturbation rule for `innerLimitingSubdiff` at a `C^1` point `x`. -/
theorem mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt {f : E → EReal} {h : E → ℝ} {x w : E}
    (hh : ContDiffAt ℝ 1 h x) :
    w ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ f z + (h z : EReal)) x ↔
      w - gradient h x ∈ VariationalAnalysis.innerLimitingSubdiff f x := by
  have hgrad : fderiv ℝ h x = innerSL ℝ (gradient h x) :=
    (hh.differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt.fderiv
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hh, hgrad, ← map_sub,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff]

/-- Set-level smooth additive rule `∂(f + h)(x) = ∂f(x) + ∇h(x)` for `ContDiff ℝ 1 h`. -/
theorem innerLimitingSubdiff_add_coe_of_contDiff (f : E → EReal) {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) (x : E) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ f z + (h z : EReal)) x =
      (· + gradient h x) '' VariationalAnalysis.innerLimitingSubdiff f x := by
  ext w
  rw [mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt hh.contDiffAt]
  exact ⟨fun hw ↦ ⟨w - gradient h x, hw, sub_add_cancel w (gradient h x)⟩,
    by rintro ⟨u, hu, rfl⟩; rwa [add_sub_cancel_right]⟩

end SubdiffHilbert

/-! ### Section 2.2: The Kurdyka–Łojasiewicz property (`Definition 2.2`) -/

/-- Strict level slice `[η₁ < f < η₂] := {x | η₁ < f x ∧ f x < η₂}` of `f : E → EReal`. -/
def erealSlice {E : Type*} (f : E → EReal) (η₁ η₂ : EReal) : Set E := {x | η₁ < f x ∧ f x < η₂}
theorem erealSlice_def {E : Type*} (f : E → EReal) (η₁ η₂ : EReal) :
    erealSlice f η₁ η₂ = {x | η₁ < f x ∧ f x < η₂} := by rfl
@[simp, grind =] theorem mem_erealSlice_iff {E : Type*} {f : E → EReal} {η₁ η₂ : EReal} {x : E} :
    x ∈ erealSlice f η₁ η₂ ↔ η₁ < f x ∧ f x < η₂ := by rfl

/-- Every concave desingularizing profile `TauCeti.IsDesingularizingOn η ψ` is `C^1` on `(0, η)`. -/
theorem contDiffOn_of_isDesingularizingOn {η : ℝ} {ψ : ℝ → ℝ}
    (hψ : TauCeti.IsDesingularizingOn η ψ) : ContDiffOn ℝ 1 ψ (Set.Ioo 0 η) :=
  VariationalAnalysis.contDiffOn_one_of_isDesingularizingOn hψ

section KLDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise Kurdyka–Łojasiewicz property of `f : E → EReal` at `xStar ∈ effectiveDom f`. -/
def HasKLPropertyAt (f : E → EReal) (xStar : E) : Prop :=
  f xStar ≠ ⊥ ∧ xStar ∈ effectiveDom f ∧
    ∃ η : EReal, 0 < η ∧ ∃ U ∈ 𝓝 xStar, ∃ φ : ℝ → ℝ,
      φ 0 = 0 ∧ (∀ s : ℝ, 0 ≤ s → (s : EReal) < η → 0 ≤ φ s) ∧
      ContinuousOn φ {s : ℝ | 0 ≤ s ∧ (s : EReal) < η} ∧
      ConcaveOn ℝ {s : ℝ | 0 ≤ s ∧ (s : EReal) < η} φ ∧
      ContDiffOn ℝ 1 φ {s : ℝ | 0 < s ∧ (s : EReal) < η} ∧
      (∀ s : ℝ, 0 < s → (s : EReal) < η → 0 < deriv φ s) ∧
      ∀ x ∈ U ∩ erealSlice f (f xStar) (f xStar + η),
        (VariationalAnalysis.innerLimitingSubdiff f x).Nonempty →
          1 ≤ deriv φ ((f x).toReal - (f xStar).toReal) *
            Metric.infDist (0 : E) (VariationalAnalysis.innerLimitingSubdiff f x)

theorem hasKLPropertyAt_def (f : E → EReal) (xStar : E) :
    HasKLPropertyAt f xStar = (f xStar ≠ ⊥ ∧ xStar ∈ effectiveDom f ∧
      ∃ η : EReal, 0 < η ∧ ∃ U ∈ 𝓝 xStar, ∃ φ : ℝ → ℝ,
        φ 0 = 0 ∧ (∀ s : ℝ, 0 ≤ s → (s : EReal) < η → 0 ≤ φ s) ∧
        ContinuousOn φ {s : ℝ | 0 ≤ s ∧ (s : EReal) < η} ∧
        ConcaveOn ℝ {s : ℝ | 0 ≤ s ∧ (s : EReal) < η} φ ∧
        ContDiffOn ℝ 1 φ {s : ℝ | 0 < s ∧ (s : EReal) < η} ∧
        (∀ s : ℝ, 0 < s → (s : EReal) < η → 0 < deriv φ s) ∧
        ∀ x ∈ U ∩ erealSlice f (f xStar) (f xStar + η),
          (VariationalAnalysis.innerLimitingSubdiff f x).Nonempty →
            1 ≤ deriv φ ((f x).toReal - (f xStar).toReal) *
              Metric.infDist (0 : E) (VariationalAnalysis.innerLimitingSubdiff f x)) := by rfl

@[simp, grind =] theorem hasKLPropertyAt_iff {f : E → EReal} {xStar : E} :
    HasKLPropertyAt f xStar ↔ f xStar ≠ ⊥ ∧ xStar ∈ effectiveDom f ∧
      ∃ η : EReal, 0 < η ∧ ∃ U ∈ 𝓝 xStar, ∃ φ : ℝ → ℝ,
        φ 0 = 0 ∧ (∀ s : ℝ, 0 ≤ s → (s : EReal) < η → 0 ≤ φ s) ∧
        ContinuousOn φ {s : ℝ | 0 ≤ s ∧ (s : EReal) < η} ∧
        ConcaveOn ℝ {s : ℝ | 0 ≤ s ∧ (s : EReal) < η} φ ∧
        ContDiffOn ℝ 1 φ {s : ℝ | 0 < s ∧ (s : EReal) < η} ∧
        (∀ s : ℝ, 0 < s → (s : EReal) < η → 0 < deriv φ s) ∧
        ∀ x ∈ U ∩ erealSlice f (f xStar) (f xStar + η),
          (VariationalAnalysis.innerLimitingSubdiff f x).Nonempty →
            1 ≤ deriv φ ((f x).toReal - (f xStar).toReal) *
              Metric.infDist (0 : E) (VariationalAnalysis.innerLimitingSubdiff f x) := by rfl

/-- Equivalence between universal subgradient lower bounds and guarded `Metric.infDist` bounds. -/
theorem forall_norm_innerLimitingSubdiff_iff_infDist {f : E → EReal} {x : E} {c : ℝ} (hc : 0 < c) :
    (∀ v ∈ VariationalAnalysis.innerLimitingSubdiff f x, 1 ≤ c * ‖v‖) ↔
      ((VariationalAnalysis.innerLimitingSubdiff f x).Nonempty →
        1 ≤ c * Metric.infDist (0 : E) (VariationalAnalysis.innerLimitingSubdiff f x)) := by
  refine ⟨fun h hne ↦ (inv_le_iff_one_le_mul₀' hc).1 ((Metric.le_infDist hne).2 fun v hv ↦ by
      rw [dist_zero_left]; exact (inv_le_iff_one_le_mul₀' hc).2 (h v hv)),
    fun h v hv ↦ (h ⟨v, hv⟩).trans (mul_le_mul_of_nonneg_left ?_ hc.le)⟩
  simpa [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : E)) hv

/-- Proper lower semicontinuous functional satisfying `HasKLPropertyAt` on `effectiveDom f`. -/
def IsKLFunction (f : E → EReal) : Prop :=
  VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
    ∀ x ∈ effectiveDom f, HasKLPropertyAt f x
theorem isKLFunction_def (f : E → EReal) :
    IsKLFunction f = (VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
      ∀ x ∈ effectiveDom f, HasKLPropertyAt f x) := by rfl
@[simp, grind =] theorem isKLFunction_iff {f : E → EReal} :
    IsKLFunction f ↔ VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
      ∀ x ∈ effectiveDom f, HasKLPropertyAt f x := by rfl

end KLDefs

section KLHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a complete real inner product space, `HasKLPropertyAt` is equivalent to
`VariationalAnalysis.HasLocalSubdiffKLAt`. -/
theorem hasKLPropertyAt_iff_hasLocalSubdiffKLAt {f : E → EReal} {xStar : E} :
    HasKLPropertyAt f xStar ↔ VariationalAnalysis.HasLocalSubdiffKLAt f xStar := by
  rw [hasKLPropertyAt_iff, VariationalAnalysis.hasLocalSubdiffKLAt_iff, mem_effectiveDom_iff_ne_top]
  refine and_congr_right fun hbot ↦ and_congr_right fun htop ↦ ?_
  have hfx_coe : f xStar = ((f xStar).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  constructor
  · rintro ⟨η, hη_pos, U, hU, φ, hφ0, _, hcont, hconc, hc1, hderiv_pos, hkl⟩
    obtain ⟨η₀, hη₀_pos, hη₀_le⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ (η₀ : EReal) ≤ η := by
      cases η with
      | bot => exact absurd hη_pos (not_lt_of_ge bot_le)
      | top => exact ⟨1, one_pos, le_top⟩
      | coe r => exact ⟨r, by simpa using hη_pos, le_rfl⟩
    have hIco : Ico 0 η₀ ⊆ {s : ℝ | 0 ≤ s ∧ (s : EReal) < η} := fun s hs ↦
      ⟨hs.1, (EReal.coe_lt_coe_iff.2 hs.2).trans_le hη₀_le⟩
    have hIoo : Ioo 0 η₀ ⊆ {s : ℝ | 0 < s ∧ (s : EReal) < η} := fun s hs ↦
      ⟨hs.1, (EReal.coe_lt_coe_iff.2 hs.2).trans_le hη₀_le⟩
    have hdes : TauCeti.IsDesingularizingOn η₀ φ := by
      rw [TauCeti.isDesingularizingOn_iff]
      refine ⟨hη₀_pos, hφ0, hcont.mono hIco, hconc.subset hIco (convex_Ico 0 η₀), fun r hr ↦
        ⟨((hc1.mono hIoo).differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hr),
          hderiv_pos r hr.1 (hIoo hr).2⟩⟩
    refine ⟨U, hU, η₀, φ, VariationalAnalysis.satisfiesSubdiffKLOn_iff.2
      ⟨hdes, fun x hxU hx_bot hx_top hx_mem ξ hξ ↦ ?_⟩⟩
    have hfx : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
    have hslice : x ∈ erealSlice f (f xStar) (f xStar + η) := by
      rw [mem_erealSlice_iff, hfx, hfx_coe]
      refine ⟨EReal.coe_lt_coe_iff.2 hx_mem.1,
        (EReal.coe_lt_coe_iff.2 hx_mem.2).trans_le ?_⟩
      rw [EReal.coe_add]; exact add_le_add le_rfl hη₀_le
    let v : E := (InnerProductSpace.toDual ℝ E).symm ξ
    have hv_mem : v ∈ VariationalAnalysis.innerLimitingSubdiff f x := by
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
      change InnerProductSpace.toDual ℝ E v ∈ _
      rwa [(InnerProductSpace.toDual ℝ E).apply_symm_apply ξ]
    have hc_pos := hdes.deriv_pos ⟨sub_pos.2 hx_mem.1, by linarith [hx_mem.2]⟩
    have hall := (forall_norm_innerLimitingSubdiff_iff_infDist hc_pos).2
      (hkl x ⟨hxU, hslice⟩) v hv_mem
    rwa [(InnerProductSpace.toDual ℝ E).symm.norm_map ξ] at hall
  · rintro ⟨U, hU, η₀, ψ, hKL⟩
    rcases VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hKL with ⟨hdes, hsub⟩
    have hIco_eq : {s : ℝ | 0 ≤ s ∧ (s : EReal) < (η₀ : EReal)} = Ico 0 η₀ := by
      ext s; simp [EReal.coe_lt_coe_iff]
    have hIoo_eq : {s : ℝ | 0 < s ∧ (s : EReal) < (η₀ : EReal)} = Ioo 0 η₀ := by
      ext s; simp [EReal.coe_lt_coe_iff]
    refine ⟨(η₀ : EReal), EReal.coe_pos.2 hdes.eta_pos, U, hU, ψ, hdes.map_zero,
      fun s hs0 hsη ↦ hdes.nonneg ⟨hs0, EReal.coe_lt_coe_iff.1 hsη⟩,
      by rw [hIco_eq]; exact hdes.continuousOn, by rw [hIco_eq]; exact hdes.concaveOn,
      by rw [hIoo_eq]; exact contDiffOn_of_isDesingularizingOn hdes,
      fun s hs0 hsη ↦ hdes.deriv_pos ⟨hs0, EReal.coe_lt_coe_iff.1 hsη⟩, ?_⟩
    rintro x ⟨hxU, hx_gt, hx_lt⟩ hne
    have hx_bot : f x ≠ ⊥ := fun hb ↦ hbot (le_bot_iff.1 (hb ▸ hx_gt.le))
    have hx_top : f x ≠ ⊤ := lt_top_iff_ne_top.1 (hx_lt.trans (by
      rw [hfx_coe, ← EReal.coe_add]; exact EReal.coe_lt_top _))
    have hfx : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
    rw [hfx, hfx_coe, EReal.coe_lt_coe_iff] at hx_gt
    rw [hfx, hfx_coe, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hx_lt
    have hc_pos := hdes.deriv_pos ⟨sub_pos.2 hx_gt, by linarith⟩
    refine (forall_norm_innerLimitingSubdiff_iff_infDist hc_pos).1 (fun v hv ↦ ?_) hne
    have hξ := hsub x hxU hx_bot hx_top ⟨hx_gt, hx_lt⟩ (innerSL ℝ v) hv
    have hnorm : ‖innerSL ℝ v‖ = ‖v‖ := (InnerProductSpace.toDual ℝ E).norm_map v
    rwa [hnorm] at hξ

/-- For proper lower semicontinuous `f`, `IsKLFunction f` is equivalent to `IsSubdiffKLFun f`. -/
theorem isKLFunction_iff_isSubdiffKLFun {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f) :
    IsKLFunction f ↔ VariationalAnalysis.IsSubdiffKLFun f := by
  rw [isKLFunction_iff, VariationalAnalysis.isSubdiffKLFun_iff]
  refine ⟨fun ⟨_, _, hdom⟩ x ⟨ξ, hξ⟩ ↦ hasKLPropertyAt_iff_hasLocalSubdiffKLAt.1
      (hdom x (mem_effectiveDom_iff_ne_top.2
        (VariationalAnalysis.ne_top_of_mem_limitingSubdiff hξ))),
    fun hsub ↦ ⟨hprop, hlsc, fun x hx ↦ hasKLPropertyAt_iff_hasLocalSubdiffKLAt.2 ?_⟩⟩
  by_cases hne : (VariationalAnalysis.limitingSubdiff f x).Nonempty
  · exact hsub x hne
  · exact VariationalAnalysis.hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff
      (hprop.ne_bot x) (mem_effectiveDom_iff_ne_top.1 hx) (fun h0 ↦ hne ⟨0, h0⟩)

end KLHilbert

/-! ### Section 2.3: Convexity, strong convexity, and Bregman distance
(`Definition 2.4`, Eq. (2.2)) -/

/-- Extended-real convexity of `f : E → EReal` taking values in `(-∞, +∞]`. -/
def IsConvexEReal {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → EReal) : Prop :=
  (∀ z, f z ≠ ⊥) ∧ Convex ℝ (effectiveDom f) ∧
    ∀ x ∈ effectiveDom f, ∀ y ∈ effectiveDom f, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      f (α • x + (1 - α) • y) ≤ (α : EReal) * f x + ((1 - α : ℝ) : EReal) * f y
theorem isConvexEReal_def {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → EReal) :
    IsConvexEReal f = ((∀ z, f z ≠ ⊥) ∧ Convex ℝ (effectiveDom f) ∧
      ∀ x ∈ effectiveDom f, ∀ y ∈ effectiveDom f, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        f (α • x + (1 - α) • y) ≤ (α : EReal) * f x + ((1 - α : ℝ) : EReal) * f y) := by rfl
@[simp, grind =] theorem isConvexEReal_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → EReal} : IsConvexEReal f ↔ (∀ z, f z ≠ ⊥) ∧ Convex ℝ (effectiveDom f) ∧
      ∀ x ∈ effectiveDom f, ∀ y ∈ effectiveDom f, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        f (α • x + (1 - α) • y) ≤ (α : EReal) * f x + ((1 - α : ℝ) : EReal) * f y := by rfl

/-- Extended-real `θ`-strong convexity: `0 < θ` and `x ↦ f x - (θ / 2) * ‖x‖^2` is convex. -/
def IsStronglyConvexEReal {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : ℝ) (f : E → EReal) : Prop :=
  0 < θ ∧ IsConvexEReal (fun x ↦ f x - ((θ / 2 * ‖x‖ ^ 2 : ℝ) : EReal))
theorem isStronglyConvexEReal_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : ℝ) (f : E → EReal) : IsStronglyConvexEReal θ f =
      (0 < θ ∧ IsConvexEReal (fun x ↦ f x - ((θ / 2 * ‖x‖ ^ 2 : ℝ) : EReal))) := by rfl
@[simp, grind =] theorem isStronglyConvexEReal_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {θ : ℝ} {f : E → EReal} : IsStronglyConvexEReal θ f ↔
      0 < θ ∧ IsConvexEReal (fun x ↦ f x - ((θ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by rfl

/-- Segment characterization of `IsStronglyConvexEReal` on a real inner product space with the
exact quadratic term `- (1 / 2) * θ * α * (1 - α) * ‖x - y‖ ^ 2`. -/
theorem isStronglyConvexEReal_iff_segment {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {θ : ℝ} {f : E → EReal} :
    IsStronglyConvexEReal θ f ↔
      0 < θ ∧ (∀ z, f z ≠ ⊥) ∧ Convex ℝ (effectiveDom f) ∧
        ∀ x ∈ effectiveDom f, ∀ y ∈ effectiveDom f, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          f (α • x + (1 - α) • y) ≤ (α : EReal) * f x + ((1 - α : ℝ) : EReal) * f y -
            (((1 / 2) * θ * α * (1 - α) * ‖x - y‖ ^ 2 : ℝ) : EReal) := by
  rw [isStronglyConvexEReal_iff, isConvexEReal_iff]
  refine and_congr_right fun _ ↦ ?_
  let q : E → ℝ := fun z ↦ θ / 2 * ‖z‖ ^ 2
  change ((∀ z, f z - (q z : EReal) ≠ ⊥) ∧ Convex ℝ (effectiveDom fun z ↦ f z - (q z : EReal)) ∧
    ∀ x ∈ effectiveDom fun z ↦ f z - (q z : EReal),
    ∀ y ∈ effectiveDom fun z ↦ f z - (q z : EReal), ∀ α ∈ Icc (0 : ℝ) 1,
      f (α • x + (1 - α) • y) - (q (α • x + (1 - α) • y) : EReal) ≤
        (α : EReal) * (f x - (q x : EReal)) + ((1 - α : ℝ) : EReal) * (f y - (q y : EReal))) ↔ _
  have hbot_eq : (∀ z, f z - (q z : EReal) ≠ ⊥) ↔ ∀ z, f z ≠ ⊥ := forall_congr' fun z ↦ by
    cases f z with
    | bot => simp
    | top => rw [EReal.top_sub_coe]
    | coe r => rw [← EReal.coe_sub]; exact iff_of_true (EReal.coe_ne_bot _) (EReal.coe_ne_bot _)
  have hdom_eq : effectiveDom (fun z ↦ f z - (q z : EReal)) = effectiveDom f := by
    ext z; rw [mem_effectiveDom_iff, mem_effectiveDom_iff]
    cases f z with
    | bot => simp
    | top => rw [EReal.top_sub_coe]
    | coe r => rw [← EReal.coe_sub]; exact iff_of_true (EReal.coe_lt_top _) (EReal.coe_lt_top _)
  rw [hbot_eq, hdom_eq]
  refine and_congr_right fun hbot ↦ and_congr_right fun hconv ↦ ?_
  refine forall_congr' fun x ↦ imp_congr_right fun hx ↦
    forall_congr' fun y ↦ imp_congr_right fun hy ↦
    forall_congr' fun α ↦ imp_congr_right fun hα ↦ ?_
  have hz : α • x + (1 - α) • y ∈ effectiveDom f :=
    hconv hx hy hα.1 (sub_nonneg.2 hα.2) (by ring)
  rw [← EReal.coe_toReal (mem_effectiveDom_iff_ne_top.1 hx) (hbot x),
    ← EReal.coe_toReal (mem_effectiveDom_iff_ne_top.1 hy) (hbot y),
    ← EReal.coe_toReal (mem_effectiveDom_iff_ne_top.1 hz) (hbot _)]
  simp only [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, q]
  have hcombo : ‖α • x + (1 - α) • y‖ ^ 2 =
      α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  rw [hcombo]; constructor <;> intro h <;> linarith

section BregmanHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-order gradient characterization of `ConvexOn` on a convex set. -/
theorem convexOn_iff_gradient_tangent_le {s : Set E} (hs : Convex ℝ s) {f : E → ℝ}
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f y + ⟪gradient f y, x - y⟫_ℝ ≤ f x := by
  have hf' : ∀ z ∈ s, HasFDerivWithinAt f (innerSL ℝ (gradient f z)) s z :=
    fun z hz ↦ (hf z hz).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  simpa [innerSL_apply_apply] using convexOn_iff_tangent_le_of_hasFDerivWithinAt hs hf'

/-- First-order gradient characterization of `StrongConvexOn` on a convex set. -/
theorem strongConvexOn_iff_gradient_tangent_le {s : Set E} (hs : Convex ℝ s) {θ : ℝ} {f : E → ℝ}
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z) :
    StrongConvexOn s θ f ↔
      ∀ x ∈ s, ∀ y ∈ s, f y + ⟪gradient f y, x - y⟫_ℝ + θ / 2 * ‖x - y‖ ^ 2 ≤ f x := by
  have hf' : ∀ z ∈ s, HasFDerivWithinAt f (innerSL ℝ (gradient f z)) s z :=
    fun z hz ↦ (hf z hz).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  simpa [innerSL_apply_apply] using strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt hs hf'

/-- First-order gradient characterization of `IsConvexEReal` for a differentiable `f : E → ℝ`. -/
theorem isConvexEReal_coe_iff_gradient_le {f : E → ℝ} (hf : Differentiable ℝ f) :
    IsConvexEReal (fun x ↦ (f x : EReal)) ↔ ∀ x y : E, f y + ⟪gradient f y, x - y⟫_ℝ ≤ f x := by
  have hconv : IsConvexEReal (fun x ↦ (f x : EReal)) ↔ ConvexOn ℝ Set.univ f := by
    rw [isConvexEReal_iff]
    have hdom : effectiveDom (fun x : E ↦ (f x : EReal)) = Set.univ :=
      Set.ext fun x ↦ iff_of_true (EReal.coe_lt_top _) trivial
    rw [hdom]
    constructor
    · rintro ⟨_, _, hseg⟩
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      have h1 := hseg x trivial y trivial a ⟨ha, by linarith⟩
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      simpa only [smul_eq_mul] using h1
    · rintro ⟨_, hseg⟩
      refine ⟨fun _ ↦ EReal.coe_ne_bot _, convex_univ, fun x _ y _ α ⟨h0, h1⟩ ↦ ?_⟩
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simpa only [smul_eq_mul] using hseg trivial trivial h0 (sub_nonneg.2 h1) (by ring)
  rw [hconv, convexOn_iff_gradient_tangent_le convex_univ fun z _ ↦ hf z]
  exact ⟨fun h x y ↦ h x trivial y trivial, fun h x _ y _ ↦ h x y⟩

/-- First-order gradient characterization of `IsStronglyConvexEReal θ` for differentiable
`f : E → ℝ` and `0 < θ`. -/
theorem isStronglyConvexEReal_coe_iff_gradient_le {θ : ℝ} (hθ : 0 < θ) {f : E → ℝ}
    (hf : Differentiable ℝ f) :
    IsStronglyConvexEReal θ (fun x ↦ (f x : EReal)) ↔
      ∀ x y : E, f y + ⟪gradient f y, x - y⟫_ℝ + θ / 2 * ‖x - y‖ ^ 2 ≤ f x := by
  let g : E → ℝ := fun x ↦ f x - θ / 2 * ‖x‖ ^ 2
  have hnorm_grad : ∀ y : E, HasGradientAt (fun x : E ↦ θ / 2 * ‖x‖ ^ 2) (θ • y) y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasFDerivAt_half_norm_sq y).const_mul θ using 1
    · ext x; ring
    · ext v; simp [innerSL_apply_apply]
  have hg_grad : ∀ y : E, HasGradientAt g (gradient f y - θ • y) y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (hf y).hasGradientAt.hasFDerivAt.sub (hnorm_grad y).hasFDerivAt
  have hg_diff : Differentiable ℝ g := fun y ↦ (hg_grad y).differentiableAt
  have hcoe : (fun x ↦ (f x : EReal) - ((θ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) = fun x ↦ (g x : EReal) :=
    funext fun x ↦ (EReal.coe_sub _ _).symm
  rw [isStronglyConvexEReal_iff, and_iff_right hθ, hcoe, isConvexEReal_coe_iff_gradient_le hg_diff]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  rw [(hg_grad y).gradient, inner_sub_left, inner_smul_left, inner_sub_right y x y,
    real_inner_self_eq_norm_sq, real_inner_comm x y]
  simp only [g, starRingEnd_apply, star_trivial, norm_sub_sq_real]
  have hid : θ * (⟪x, y⟫_ℝ - ‖y‖ ^ 2) = θ * ⟪x, y⟫_ℝ - θ * ‖y‖ ^ 2 ∧
      θ / 2 * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) =
        θ / 2 * ‖x‖ ^ 2 - θ * ⟪x, y⟫_ℝ + θ / 2 * ‖y‖ ^ 2 := ⟨by ring, by ring⟩
  rw [hid.1, hid.2]; constructor <;> intro h <;> linarith

/-- Inner-product gradient formula for `bregmanDivergence φ x y` at a differentiability point. -/
theorem bregmanDivergence_eq_sub_inner_gradient {φ : E → ℝ} {y : E} (hφ : DifferentiableAt ℝ φ y)
    (x : E) : bregmanDivergence φ x y = φ x - φ y - ⟪gradient φ y, x - y⟫_ℝ := by
  simpa [innerSL_apply_apply] using hφ.hasGradientAt.hasFDerivAt.bregmanDivergence_eq x
end BregmanHilbert

/-- Quadratic lower bound `(θ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence φ x y` for `StrongConvexOn`. -/
theorem bregmanDivergence_ge_of_strongConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {φ : E → ℝ} {θ : ℝ} {x y : E}
    (hφ : StrongConvexOn s θ φ) (hx : x ∈ s) (hy : y ∈ s) (hdiff : DifferentiableAt ℝ φ y) :
    (θ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence φ x y :=
  Optimization.bregmanDivergence_ge_half_mul_norm_sq hφ hx hy hdiff

/-- Nonnegativity `0 ≤ bregmanDivergence φ x y` for a convex generator differentiable at `y`. -/
theorem bregmanDivergence_nonneg_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {φ : E → ℝ} {x y : E}
    (hφ : ConvexOn ℝ s φ) (hx : x ∈ s) (hy : y ∈ s) (hdiff : DifferentiableAt ℝ φ y) :
    0 ≤ bregmanDivergence φ x y := by
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - y)).const_add y
  have hφ0 : HasFDerivAt φ (fderiv ℝ φ y) (y + (0 : ℝ) • (x - y)) := by
    simpa using hdiff.hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ ↦ φ (y + t • (x - y))) (fderiv ℝ φ y (x - y)) 0 :=
    hφ0.comp_hasDerivAt (0 : ℝ) hline
  have hle : fderiv ℝ φ y (x - y) ≤ φ x - φ y := by
    refine le_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ⟨ht0, ht1⟩
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    have hcomb : y + t • (x - y) = (1 - t) • y + t • x := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hconv := hφ.2 hy hx (sub_nonneg.2 ht1.le) ht0.le (by ring)
    simp only [smul_eq_mul] at hconv
    rw [← hcomb] at hconv
    exact (inv_mul_le_iff₀ ht0).2 (by linarith)
  rw [bregmanDivergence_def]; linarith

/-- Segment monotonicity `z ∈ segment ℝ y x → bregmanDivergence φ z y ≤ bregmanDivergence φ x y`
for convex `φ` differentiable at `y`. -/
theorem bregmanDivergence_le_of_mem_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {φ : E → ℝ} {x y z : E}
    (hφ : ConvexOn ℝ s φ) (hx : x ∈ s) (hy : y ∈ s) (hdiff : DifferentiableAt ℝ φ y)
    (hz : z ∈ segment ℝ y x) : bregmanDivergence φ z y ≤ bregmanDivergence φ x y := by
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  have hsub : a • y + b • x - y = b • (x - y) := by
    calc a • y + b • x - y = a • y + b • x - (a + b) • y := by rw [hab, one_smul]
      _ = b • (x - y) := by rw [add_smul, smul_sub]; abel
  have hnn := bregmanDivergence_nonneg_of_convexOn hφ hx hy hdiff
  have ha_eq : a = 1 - b := by linarith
  have hconv := hφ.2 hy hx ha hb hab
  simp only [smul_eq_mul] at hconv
  rw [bregmanDivergence_def, hsub, map_smul, smul_eq_mul]
  calc φ (a • y + b • x) - φ y - b * (fderiv ℝ φ y) (x - y)
      ≤ a * φ y + b * φ x - φ y - b * (fderiv ℝ φ y) (x - y) := by linarith
    _ = b * bregmanDivergence φ x y := by rw [bregmanDivergence_def, ha_eq]; ring
    _ ≤ 1 * bregmanDivergence φ x y := mul_le_mul_of_nonneg_right (by linarith) hnn
    _ = bregmanDivergence φ x y := one_mul _

/-- A smooth convex generator `φ t = t ^ 4` on `ℝ` for which `bregmanDivergence φ` is neither
symmetric nor satisfies the triangle inequality. -/
theorem exists_bregmanDivergence_not_symm_and_not_triangle :
    ∃ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ ∧ ContDiff ℝ 1 φ ∧
      (∃ x y : ℝ, bregmanDivergence φ x y ≠ bregmanDivergence φ y x) ∧
      (∃ x y z : ℝ, ¬ (bregmanDivergence φ x z ≤
        bregmanDivergence φ x y + bregmanDivergence φ y z)) := by
  have hd : ∀ y x : ℝ,
      bregmanDivergence (fun t : ℝ ↦ t ^ 4) x y = x ^ 4 - y ^ 4 - 4 * y ^ 3 * (x - y) :=
    fun y x ↦ by
      simpa [mul_comm] using (hasDerivAt_pow 4 y).hasFDerivAt.bregmanDivergence_eq x
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 4) := by
    rw [convexOn_univ_iff_bregmanDivergence_nonneg
      ((contDiff_fun_id.pow 4).differentiable one_ne_zero)]
    intro x y; rw [hd y x]; nlinarith [sq_nonneg (x - y), sq_nonneg (x + y), sq_nonneg y]
  refine ⟨fun t : ℝ ↦ t ^ 4, hconv, contDiff_fun_id.pow 4,
    ⟨0, 1, by rw [hd 1 0, hd 0 1]; norm_num⟩, ⟨2, 1, 0, by rw [hd 0 2, hd 1 2, hd 0 1]; norm_num⟩⟩

section WeightedNorm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For symmetric positive-definite `M : E →L[ℝ] E`,
`bregmanDivergence (‖·‖_M^2) x y = ‖x - y‖_M^2` using `ContinuousLinearMap.weightedNorm`. -/
theorem bregmanDivergence_weightedNorm_sq {M : E →L[ℝ] E} (hsym : (M : E →ₗ[ℝ] E).IsSymmetric)
    (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪x, M x⟫_ℝ) (x y : E) :
    bregmanDivergence (fun z ↦ ContinuousLinearMap.weightedNorm M z ^ 2) x y =
      ContinuousLinearMap.weightedNorm M (x - y) ^ 2 := by
  classical
  have hnn : ∀ z : E, 0 ≤ ⟪z, M z⟫_ℝ := fun z ↦
    if hz : z = 0 then by subst hz; simp else (hpos z hz).le
  have hsq : (fun z ↦ ContinuousLinearMap.weightedNorm M z ^ 2) = fun z ↦ ⟪z, M z⟫_ℝ :=
    funext fun z ↦ ContinuousLinearMap.sq_weightedNorm
      (by simpa [ContinuousLinearMap.weightedNormSq_def] using hnn z)
  rw [hsq, ContinuousLinearMap.sq_weightedNorm
    (by simpa [ContinuousLinearMap.weightedNormSq_def] using hnn (x - y)),
    ContinuousLinearMap.weightedNormSq_def]
  have hsym' : ∀ u v : E, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ := fun u v ↦ hsym u v
  have hfderiv : HasFDerivAt (fun z : E ↦ ⟪z, M z⟫_ℝ) ((2 : ℝ) • innerSL ℝ (M y)) y := by
    refine ((ContinuousLinearMap.id ℝ E).hasFDerivAt.inner ℝ M.hasFDerivAt).congr_fderiv ?_
    ext v; simp [smul_apply]; linarith [hsym' y v, real_inner_comm (M y) v]
  rw [hfderiv.bregmanDivergence_eq]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, map_sub, inner_sub_left, inner_sub_right]
  linarith [hsym' y y, hsym' y x, real_inner_comm (M y) x, real_inner_comm x (M y)]

/-- Self-adjoint formulation of `bregmanDivergence_weightedNorm_sq` on a Hilbert space. -/
theorem bregmanDivergence_weightedNorm_sq_of_isSelfAdjoint [CompleteSpace E] {M : E →L[ℝ] E}
    (hsym : IsSelfAdjoint M) (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪x, M x⟫_ℝ) (x y : E) :
    bregmanDivergence (fun z ↦ ContinuousLinearMap.weightedNorm M z ^ 2) x y =
      ContinuousLinearMap.weightedNorm M (x - y) ^ 2 :=
  bregmanDivergence_weightedNorm_sq (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hsym)
    hpos x y

/-- For `M = id`, `ContinuousLinearMap.weightedNorm` reduces to the standard Hilbert norm. -/
theorem weightedNorm_id (x : E) :
    ContinuousLinearMap.weightedNorm (ContinuousLinearMap.id ℝ E) x = ‖x‖ := by
  rw [ContinuousLinearMap.weightedNorm_def, ContinuousLinearMap.weightedNormSq_def,
    ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]

/-- Matrix weighted-norm Bregman identity `D_{‖·‖_M^2}(x, y) = ‖x - y‖_M^2` on `Matrix.weightedNorm`
for any positive-definite real matrix `M` (Section 2.3, lines 301–302). -/
theorem bregmanDivergence_matrixWeightedNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (x y : EuclideanSpace ℝ ι) :
    bregmanDivergence (fun z ↦ Matrix.weightedNorm M z ^ 2) x y =
      Matrix.weightedNorm M (x - y) ^ 2 := by
  let W : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)) M
  have heq : ∀ z : EuclideanSpace ℝ ι, Matrix.weightedNorm M z =
      ContinuousLinearMap.weightedNorm W z := fun z ↦ by
    rw [Matrix.weightedNorm_def, ContinuousLinearMap.weightedNorm_def,
      ContinuousLinearMap.weightedNormSq_def]
    simp only [W, Matrix.toEuclideanCLM_apply]
  simp_rw [heq]
  refine bregmanDivergence_weightedNorm_sq ?_ ?_ x y
  · intro u v
    change ⟪Matrix.toEuclideanLin M u, v⟫_ℝ = ⟪u, Matrix.toEuclideanLin M v⟫_ℝ
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
    have hsym : M.transpose = M := by
      have hh := hM.1
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
  · intro z hz
    simp only [W, Matrix.toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, Matrix.toLpLin_apply]
    rw [dotProduct_comm]
    simpa [star_trivial] using
      (Matrix.posDef_iff_dotProduct_mulVec.1 hM).2 (fun h0 ↦ hz (WithLp.ofLp_injective 2 h0))

/-- The Bregman divergence of `x ↦ ‖x‖ ^ 2` equals `‖x - y‖ ^ 2`. -/
theorem bregmanDivergence_norm_sq (x y : E) :
    bregmanDivergence (fun z : E ↦ ‖z‖ ^ 2) x y = ‖x - y‖ ^ 2 := by
  have heq : (fun z : E ↦ ‖z‖ ^ 2) = fun z : E ↦ (2 : ℝ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    funext fun _ ↦ by ring
  rw [heq, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq]; ring

end WeightedNorm

/-! ### Section 2.4: Proximal operator for nonconvex functions
(`Definition 2.5`, Eqs. (2.3)–(2.4)) -/

private lemma ereal_add_coe_le_add_coe_iff {a b : EReal} (c : ℝ) :
    a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_left h (c : EReal)⟩
  have h2 := add_le_add_left h ((-c : ℝ) : EReal)
  have hcancel : ∀ w : EReal, w + (c : EReal) + ((-c : ℝ) : EReal) = w := fun w ↦ by
    cases w with
    | bot => rw [EReal.bot_add, EReal.bot_add]
    | top => rw [EReal.top_add_coe, EReal.top_add_coe]
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  rwa [hcancel a, hcancel b] at h2

/-- Variational `argmin` characterization of `TauCeti.moreauYosidaResolvent` for `t > 0`. -/
theorem mem_moreauYosidaResolvent_toNNReal_iff {E : Type*} [SeminormedAddCommGroup E]
    {σ : E → EReal} {t : ℝ} (ht : 0 < t) {u x : E} :
    u ∈ TauCeti.moreauYosidaResolvent σ (Real.toNNReal t) x ↔
      IsMinOn (fun z ↦ σ z + ((1 / (2 * t) * ‖z - x‖ ^ 2 : ℝ) : EReal)) Set.univ u := by
  have hτ : 0 < Real.toNNReal t := Real.toNNReal_pos.2 ht
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]
  suffices h : (fun z ↦ σ z + ((edist x z ^ 2 / (2 * ↑(Real.toNNReal t)) : ℝ≥0∞) : EReal)) =
      fun z ↦ σ z + ((1 / (2 * t) * ‖z - x‖ ^ 2 : ℝ) : EReal) by rw [h]
  funext z
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, Real.coe_toNNReal t ht.le,
    dist_eq_norm, norm_sub_rev]
  ring_nf

/-- On a finite-dimensional real normed space, if `σ` is proper, lower semicontinuous, and bounded
below, then `TauCeti.moreauYosidaResolvent σ (Real.toNNReal t) x` is nonempty and compact. -/
theorem nonempty_and_isCompact_moreauYosidaResolvent {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {σ : E → EReal} {t : ℝ} (ht : 0 < t)
    (hprop : VariationalAnalysis.IsProperPotential σ) (hlsc : LowerSemicontinuous σ)
    (hbdd : ∃ m : ℝ, ∀ z, (m : EReal) ≤ σ z) (x : E) :
    (TauCeti.moreauYosidaResolvent σ (Real.toNNReal t) x).Nonempty ∧
      IsCompact (TauCeti.moreauYosidaResolvent σ (Real.toNNReal t) x) := by
  set τ : ℝ≥0 := Real.toNNReal t
  have hτ : 0 < τ := Real.toNNReal_pos.2 ht
  have hτ_coe : (τ : ℝ) = t := Real.coe_toNNReal t ht.le
  have hne : (TauCeti.moreauYosidaResolvent σ τ x).Nonempty := by
    obtain ⟨m, hm⟩ := hbdd
    refine TauCeti.moreauYosidaResolvent_nonempty_of_lowerSemicontinuous
      (τ₀ := τ + 1) (x₀ := x) hlsc (lt_add_one τ) ?_
    have hle : (m : EReal) ≤ TauCeti.moreauYosida σ (τ + 1) x := by
      rw [TauCeti.le_moreauYosida_iff]
      intro z _
      exact (hm z).trans (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))
    intro hbot
    rw [hbot, le_bot_iff] at hle
    exact EReal.coe_ne_bot m hle
  refine ⟨hne, ?_⟩
  let q : E → ℝ := fun z ↦ dist x z ^ 2 / (2 * t)
  let Φ : E → EReal := fun z ↦ σ z + (q z : EReal)
  have hq_cont : Continuous q := ((continuous_const.dist continuous_id).pow 2).div_const (2 * t)
  have hset : TauCeti.moreauYosidaResolvent σ τ x = Φ ⁻¹' Iic (TauCeti.moreauYosida σ τ x) := by
    ext u
    have hconv : ∀ w : E, σ w + ((edist x w ^ 2 / (2 * τ) : ℝ≥0∞) : EReal) = Φ w := fun w ↦ by
      simp only [Φ, q, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, hτ_coe]
    rw [TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida, hconv u, mem_preimage, mem_Iic]
    refine ⟨fun h ↦ h.2.le, fun h ↦ ⟨edist_ne_top x u, le_antisymm h ?_⟩⟩
    simpa [hconv u] using TauCeti.moreauYosida_le σ τ (edist_ne_top x u)
  have hclosed : IsClosed (TauCeti.moreauYosidaResolvent σ τ x) := by
    rw [hset]
    cases hc : TauCeti.moreauYosida σ τ x with
    | top => convert isClosed_univ; ext u; simp
    | bot =>
      convert isClosed_empty; ext u; simp only [mem_preimage, mem_Iic, mem_empty_iff_false,
        iff_false, le_bot_iff, Φ]
      exact EReal.add_ne_bot_iff.2 ⟨hprop.ne_bot u, EReal.coe_ne_bot _⟩
    | coe r =>
      have heq : Φ ⁻¹' Iic (r : EReal) =
          (fun u : E ↦ (u, r - q u)) ⁻¹' VariationalAnalysis.epigraph σ := by
        ext u
        simp only [mem_preimage, mem_Iic, VariationalAnalysis.mem_epigraph_iff, Φ]
        have hr : (r : EReal) = ((r - q u : ℝ) : EReal) + (q u : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
        rw [hr, ereal_add_coe_le_add_coe_iff]
      rw [heq]
      exact ((lowerSemicontinuous_iff_isClosed_epigraph hprop.ne_bot).1 hlsc).preimage
        (continuous_id.prodMk (continuous_const.sub hq_cont))
  obtain ⟨z₀, hz₀⟩ := hprop.exists_ne_top
  rcases hbdd with ⟨m, hm⟩
  let c₀ : ℝ := (σ z₀).toReal + q z₀
  let R : ℝ := Real.sqrt (max 0 (2 * t * (c₀ - m)))
  refine IsCompact.of_isClosed_subset (isCompact_closedBall x R) hclosed fun u hu ↦ ?_
  have hle : Φ u ≤ (c₀ : EReal) := by
    have h1 := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hu z₀
    simpa only [Φ, q, hτ_coe, EReal.coe_add, EReal.coe_toReal hz₀ (hprop.ne_bot z₀), c₀] using h1
  have hge : ((m + q u : ℝ) : EReal) ≤ Φ u := by
    rw [EReal.coe_add]; exact add_le_add (hm u) le_rfl
  have hreal : m + q u ≤ c₀ := EReal.coe_le_coe_iff.1 (hge.trans hle)
  have h2t : 0 < 2 * t := mul_pos zero_lt_two ht
  have hdist_sq : dist x u ^ 2 ≤ max 0 (2 * t * (c₀ - m)) := by
    refine le_trans ?_ (le_max_right 0 _)
    have hq : dist x u ^ 2 / (2 * t) ≤ c₀ - m := by dsimp [q] at hreal; linarith
    have hmul := (div_le_iff₀ h2t).1 hq
    linarith
  rw [Metric.mem_closedBall, dist_comm, ← Real.sqrt_sq dist_nonneg]
  exact Real.sqrt_le_sqrt hdist_sq

/-- Reciprocal-stepsize corollary: `prox_{(1/t) σ}(x)` is nonempty and compact for every `t > 0`. -/
theorem nonempty_and_isCompact_moreauYosidaResolvent_inv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {σ : E → EReal} {t : ℝ} (ht : 0 < t)
    (hprop : VariationalAnalysis.IsProperPotential σ) (hlsc : LowerSemicontinuous σ)
    (hbdd : ∃ m : ℝ, ∀ z, (m : EReal) ≤ σ z) (x : E) :
    (TauCeti.moreauYosidaResolvent σ (Real.toNNReal (1 / t)) x).Nonempty ∧
      IsCompact (TauCeti.moreauYosidaResolvent σ (Real.toNNReal (1 / t)) x) :=
  nonempty_and_isCompact_moreauYosidaResolvent (one_div_pos.2 ht) hprop hlsc hbdd x

/-- Proximal forward-backward linearization equivalence for a general vector `v : E`. -/
theorem mem_moreauYosidaResolvent_sub_smul_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : E → EReal} {t : ℝ} (ht : 0 < t) (xk v xNext : E) :
    IsMinOn (fun x ↦ σ x + ((⟪x - xk, v⟫_ℝ + (t / 2) * ‖x - xk‖ ^ 2 : ℝ) : EReal))
        Set.univ xNext ↔
      xNext ∈ TauCeti.moreauYosidaResolvent σ (Real.toNNReal (1 / t)) (xk - (1 / t) • v) := by
  rw [mem_moreauYosidaResolvent_toNNReal_iff (one_div_pos.2 ht), isMinOn_univ_iff, isMinOn_univ_iff]
  let C : ℝ := 1 / (2 * t) * ‖v‖ ^ 2
  have hsq : ∀ x : E, 1 / (2 * (1 / t)) * ‖x - (xk - (1 / t) • v)‖ ^ 2 =
      (⟪x - xk, v⟫_ℝ + (t / 2) * ‖x - xk‖ ^ 2) + C := fun x ↦ by
    have h1 : x - (xk - (1 / t) • v) = (x - xk) + (1 / t) • v := by abel
    rw [h1, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    simp only [C]; field_simp [ht.ne']; ring
  refine forall_congr' fun x ↦ ?_
  rw [hsq xNext, hsq x, EReal.coe_add (⟪xNext - xk, v⟫_ℝ + (t / 2) * ‖xNext - xk‖ ^ 2) C,
    EReal.coe_add (⟪x - xk, v⟫_ℝ + (t / 2) * ‖x - xk‖ ^ 2) C, ← add_assoc, ← add_assoc]
  exact (ereal_add_coe_le_add_coe_iff C).symm

/-- Proximal forward-backward linearization equivalence with `gradient h xk`. -/
theorem forwardBackward_prox_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {σ : E → EReal} {h : E → ℝ} {t : ℝ} (ht : 0 < t) (xk xNext : E) :
    IsMinOn (fun x ↦ σ x + ((⟪x - xk, gradient h xk⟫_ℝ + (t / 2) * ‖x - xk‖ ^ 2 : ℝ) : EReal))
        Set.univ xNext ↔
      xNext ∈ TauCeti.moreauYosidaResolvent σ (Real.toNNReal (1 / t))
        (xk - (1 / t) • gradient h xk) :=
  mem_moreauYosidaResolvent_sub_smul_iff ht xk (gradient h xk) xNext

end Papers.arxiv_2306_07614
end
end
