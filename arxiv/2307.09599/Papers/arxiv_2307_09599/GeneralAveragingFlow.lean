module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago M. P. de Abreu, Ricardo Miranda
   Martins, "Sharp estimates for the number of limit cycles in discontinuous generalized
   Li\'enard equations", arXiv:2307.09599, https://arxiv.org/abs/2307.09599. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Thickening

/-!
# General Finite-Dimensional Discontinuous Averaging Flow and Uniform Bounds

This module defines the piecewise discontinuous switching vector field, remainder, first-order
averaged map, and Carathéodory-type periodic solution predicate for finite-dimensional
discontinuous systems
$$\dot{x}(t) = \varepsilon F(t, x) + \varepsilon^2 R(t, x, \varepsilon),$$
with switching hypersurface $\Sigma = h^{-1}(0)$, and proves compactness/Lebesgue-number
local-to-uniform Lipschitz extraction, piecewise Picard–Lindelöf forward flow construction with
positive crossing separation, and $T$-periodic gluing.

## Main declarations

* `Papers.«arxiv-2307.09599».piecewiseSwitchingFn`,
  `Papers.«arxiv-2307.09599».piecewiseSwitchingRem`,
  `Papers.«arxiv-2307.09599».discontinuousAvgFunc`,
  `Papers.«arxiv-2307.09599».IsDiscontinuousAveragingSol`: piecewise switching definitions and
  $T$-periodic solution predicate.
* `Papers.«arxiv-2307.09599».exists_uniform_averaging_bounds`,
  `Papers.«arxiv-2307.09599».intervalIntegrable_piecewiseSwitchingFn`,
  `Papers.«arxiv-2307.09599».intervalIntegrable_piecewiseSwitchingRem`: uniform bounds,
  Lipschitz constants on a compact thickening around $\overline{C}$, and interval integrability.
* `Papers.«arxiv-2307.09599».exists_discontinuous_forward_flow`,
  `Papers.«arxiv-2307.09599».hasDerivWithinAt_of_integral_zone_sign`,
  `Papers.«arxiv-2307.09599».periodicSol_of_flowEnd_eq`: piecewise Picard–Lindelöf flow on
  $[t_0, t_0 + T]$, constant-sign derivative recovery, and $T$-periodic extension.

## Source correspondence

* `main.tex` (`arXiv:2307.09599`):
  - Section 2 (`\eqref{ns-aver-syst}`, `\eqref{ns-averaged-func}`, `\label{aver-theo-2}`,
    `main.tex:140-178`): piecewise vector fields, averaged map $F_0$, and flow construction.

-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2307_09599

/-! ### 1. Piecewise Switching Vector Fields, Averaged Map, and Solution Predicate -/

/-- Piecewise discontinuous leading vector field
$\mathcal{X}_{S_1} F^1 + \mathcal{X}_{S_2} F^2$ where $S_1 = \{h > 0\}$ and $S_2 = \{h < 0\}$. -/
@[expose] def piecewiseSwitchingFn {E : Type*} [Zero E] (h : ℝ → E → ℝ) (F₁ F₂ : ℝ → E → E)
    (t : ℝ) (x : E) : E :=
  if 0 < h t x then F₁ t x else if h t x < 0 then F₂ t x else 0

theorem piecewiseSwitchingFn_def {E : Type*} [Zero E] (h : ℝ → E → ℝ) (F₁ F₂ : ℝ → E → E) :
    piecewiseSwitchingFn h F₁ F₂ = fun t x ↦
      if 0 < h t x then F₁ t x else if h t x < 0 then F₂ t x else 0 := rfl

@[simp]
theorem piecewiseSwitchingFn_apply {E : Type*} [Zero E] (h : ℝ → E → ℝ) (F₁ F₂ : ℝ → E → E)
    (t : ℝ) (x : E) :
    piecewiseSwitchingFn h F₁ F₂ t x =
      if 0 < h t x then F₁ t x else if h t x < 0 then F₂ t x else 0 := rfl

lemma piecewiseSwitchingFn_eq_of_pos {E : Type*} [Zero E] {h : ℝ → E → ℝ} {F₁ F₂ : ℝ → E → E}
    {t : ℝ} {x : E} (hp : 0 < h t x) : piecewiseSwitchingFn h F₁ F₂ t x = F₁ t x := by simp [hp]

lemma piecewiseSwitchingFn_eq_of_neg {E : Type*} [Zero E] {h : ℝ → E → ℝ} {F₁ F₂ : ℝ → E → E}
    {t : ℝ} {x : E} (hn : h t x < 0) :
    piecewiseSwitchingFn h F₁ F₂ t x = F₂ t x := by simp [not_lt.mpr hn.le, hn]

lemma piecewiseSwitchingFn_eq_zero {E : Type*} [Zero E] {h : ℝ → E → ℝ} {F₁ F₂ : ℝ → E → E}
    {t : ℝ} {x : E} (hz : h t x = 0) : piecewiseSwitchingFn h F₁ F₂ t x = 0 := by simp [hz]

/-- Piecewise discontinuous remainder term
$\mathcal{X}_{S_1} R^1 + \mathcal{X}_{S_2} R^2$ where $S_1 = \{h > 0\}$ and $S_2 = \{h < 0\}$. -/
@[expose] def piecewiseSwitchingRem {E : Type*} [Zero E] (h : ℝ → E → ℝ)
    (R₁ R₂ : ℝ → ℝ → E → E) (ε t : ℝ) (x : E) : E :=
  if 0 < h t x then R₁ ε t x else if h t x < 0 then R₂ ε t x else 0

theorem piecewiseSwitchingRem_def {E : Type*} [Zero E] (h : ℝ → E → ℝ)
    (R₁ R₂ : ℝ → ℝ → E → E) :
    piecewiseSwitchingRem h R₁ R₂ = fun ε t x ↦
      if 0 < h t x then R₁ ε t x else if h t x < 0 then R₂ ε t x else 0 := rfl

@[simp]
theorem piecewiseSwitchingRem_apply {E : Type*} [Zero E] (h : ℝ → E → ℝ)
    (R₁ R₂ : ℝ → ℝ → E → E) (ε t : ℝ) (x : E) :
    piecewiseSwitchingRem h R₁ R₂ ε t x =
      if 0 < h t x then R₁ ε t x else if h t x < 0 then R₂ ε t x else 0 := rfl

lemma piecewiseSwitchingRem_eq_of_pos {E : Type*} [Zero E] {h : ℝ → E → ℝ}
    {R₁ R₂ : ℝ → ℝ → E → E} {ε t : ℝ} {x : E} (hp : 0 < h t x) :
    piecewiseSwitchingRem h R₁ R₂ ε t x = R₁ ε t x := by simp [hp]

lemma piecewiseSwitchingRem_eq_of_neg {E : Type*} [Zero E] {h : ℝ → E → ℝ}
    {R₁ R₂ : ℝ → ℝ → E → E} {ε t : ℝ} {x : E} (hn : h t x < 0) :
    piecewiseSwitchingRem h R₁ R₂ ε t x = R₂ ε t x := by simp [not_lt.mpr hn.le, hn]

lemma piecewiseSwitchingRem_eq_zero {E : Type*} [Zero E] {h : ℝ → E → ℝ}
    {R₁ R₂ : ℝ → ℝ → E → E} {ε t : ℝ} {x : E} (hz : h t x = 0) :
    piecewiseSwitchingRem h R₁ R₂ ε t x = 0 := by simp [hz]

/-- First-order averaged vector field $F_0(z) = \frac{1}{T}\int_0^T F(t, z)\,dt$ for a
discontinuous $T$-periodic system with switching manifold $\{h = 0\}$. -/
@[expose] def discontinuousAvgFunc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E → ℝ) (F₁ F₂ : ℝ → E → E) (T : ℝ) (z : E) : E :=
  (1 / T) • ∫ t in (0 : ℝ)..T, piecewiseSwitchingFn h F₁ F₂ t z

theorem discontinuousAvgFunc_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E → ℝ) (F₁ F₂ : ℝ → E → E) (T : ℝ) :
    discontinuousAvgFunc h F₁ F₂ T = fun z ↦
      (1 / T) • ∫ t in (0 : ℝ)..T, piecewiseSwitchingFn h F₁ F₂ t z := rfl

@[simp]
theorem discontinuousAvgFunc_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E → ℝ) (F₁ F₂ : ℝ → E → E) (T : ℝ) (z : E) :
    discontinuousAvgFunc h F₁ F₂ T z =
      (1 / T) • ∫ t in (0 : ℝ)..T, piecewiseSwitchingFn h F₁ F₂ t z := rfl

/-- Carathéodory-type $T$-periodic solution of
$\dot{x} = \varepsilon F(t, x) + \varepsilon^2 R(t, x, \varepsilon)$ remaining in $D$: continuous,
$T$-periodic, satisfying the integral equation everywhere and the classical ODE whenever
$h(t, x(t)) \neq 0$. -/
@[expose] def IsDiscontinuousAveragingSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E → ℝ) (F₁ F₂ : ℝ → E → E) (R₁ R₂ : ℝ → ℝ → E → E) (D : Set E) (T ε : ℝ)
    (x : ℝ → E) : Prop :=
  Continuous x ∧ (∀ t : ℝ, x t ∈ D) ∧ (∀ t : ℝ, x (t + T) = x t) ∧
    (∀ t₁ t₂ : ℝ, x t₂ - x t₁ = ∫ t in t₁..t₂,
      (ε • piecewiseSwitchingFn h F₁ F₂ t (x t) +
        ε ^ 2 • piecewiseSwitchingRem h R₁ R₂ ε t (x t))) ∧
    (∀ t : ℝ, h t (x t) ≠ 0 → HasDerivAt x
      (ε • piecewiseSwitchingFn h F₁ F₂ t (x t) +
        ε ^ 2 • piecewiseSwitchingRem h R₁ R₂ ε t (x t)) t)

theorem isDiscontinuousAveragingSol_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E → ℝ) (F₁ F₂ : ℝ → E → E) (R₁ R₂ : ℝ → ℝ → E → E) (D : Set E) (T ε : ℝ)
    (x : ℝ → E) :
    IsDiscontinuousAveragingSol h F₁ F₂ R₁ R₂ D T ε x =
      (Continuous x ∧ (∀ t : ℝ, x t ∈ D) ∧ (∀ t : ℝ, x (t + T) = x t) ∧
        (∀ t₁ t₂ : ℝ, x t₂ - x t₁ = ∫ t in t₁..t₂,
          (ε • piecewiseSwitchingFn h F₁ F₂ t (x t) +
            ε ^ 2 • piecewiseSwitchingRem h R₁ R₂ ε t (x t))) ∧
        (∀ t : ℝ, h t (x t) ≠ 0 → HasDerivAt x
          (ε • piecewiseSwitchingFn h F₁ F₂ t (x t) +
            ε ^ 2 • piecewiseSwitchingRem h R₁ R₂ ε t (x t)) t)) := rfl

@[simp]
theorem isDiscontinuousAveragingSol_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E → ℝ} {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E} {D : Set E} {T ε : ℝ}
    {x : ℝ → E} :
    IsDiscontinuousAveragingSol h F₁ F₂ R₁ R₂ D T ε x ↔
      Continuous x ∧ (∀ t : ℝ, x t ∈ D) ∧ (∀ t : ℝ, x (t + T) = x t) ∧
        (∀ t₁ t₂ : ℝ, x t₂ - x t₁ = ∫ t in t₁..t₂,
          (ε • piecewiseSwitchingFn h F₁ F₂ t (x t) +
            ε ^ 2 • piecewiseSwitchingRem h R₁ R₂ ε t (x t))) ∧
        (∀ t : ℝ, h t (x t) ≠ 0 → HasDerivAt x
          (ε • piecewiseSwitchingFn h F₁ F₂ t (x t) +
            ε ^ 2 • piecewiseSwitchingRem h R₁ R₂ ε t (x t)) t) := Iff.rfl

/-! ### 2. Compactness and Local-to-Uniform Lipschitz Extraction -/

private lemma periodic_shift_mem_Ico {T : ℝ} (hT : 0 < T) (t : ℝ) :
    t - T * ↑⌊t / T⌋ ∈ Set.Ico 0 T :=
  ⟨by have := (le_div_iff₀ hT).mp (Int.floor_le (t / T)); linarith,
   by have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T)); linarith⟩

private lemma periodic_eval_eq_mod {α : Type*} {f : ℝ → α} {T : ℝ}
    (hf : ∀ t : ℝ, f (t + T) = f t) (t : ℝ) :
    f (t - T * ↑⌊t / T⌋) = f t := by
  have hp : Function.Periodic f T := hf
  simpa [sub_eq_add_neg, zsmul_eq_mul, mul_comm] using hp.int_mul (-⌊t / T⌋) t

private lemma dh_periodic_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {h : ℝ → E → ℝ} {dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ} {T : ℝ}
    (hh_per : ∀ t x, h (t + T) x = h t x)
    (hh_diff : ∀ p ∈ Set.univ ×ˢ D, HasFDerivAt (Function.uncurry h) (dh p) p)
    {t : ℝ} {x : E} (hx : x ∈ D) : dh (t + T, x) = dh (t, x) := by
  have h1 := hh_diff (t, x) ⟨Set.mem_univ t, hx⟩
  let τ : ℝ × E → ℝ × E := fun p ↦ (p.1 + T, p.2)
  have h2 : HasFDerivAt (Function.uncurry h) (dh (t + T, x)) (τ (t, x)) :=
    hh_diff (t + T, x) ⟨Set.mem_univ (t + T), hx⟩
  have hτ : HasFDerivAt τ (ContinuousLinearMap.id ℝ (ℝ × E)) (t, x) := by
    simpa [τ, Prod.add_def] using (hasFDerivAt_id (t, x)).add_const (T, (0 : E))
  have hcomp := h2.comp (t, x) hτ
  have heq : Function.uncurry h ∘ τ = Function.uncurry h := funext fun p ↦ hh_per p.1 p.2
  rw [heq, ContinuousLinearMap.comp_id] at hcomp; exact hcomp.unique h1

private lemma extract_lipschitz_R {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D C : Set E} {R : ℝ → ℝ → E → E} {T εdom : ℝ}
    (hT : 0 < T) (hεdom : 0 < εdom) (hC_sub : closure C ⊆ D)
    (hC_bdd : Bornology.IsBounded C) (hR_per : ∀ ε t x, R ε (t + T) x = R ε t x)
    (hR_lip : ∀ t₀ : ℝ, ∀ x₀ ∈ D, ∃ ε_loc > 0, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ ε ∈ Set.Ioo (-ε_loc) ε_loc, ∀ t ∈ Metric.ball t₀ r,
        LipschitzOnWith K (R ε t) (Metric.ball x₀ r)) :
    ∃ ε₁ > 0, ∃ r > 0, ∃ K : ℝ≥0, ∀ ε ∈ Set.Ioo (-ε₁) ε₁, ∀ z ∈ closure C, ∀ t : ℝ,
      LipschitzOnWith K (R ε t) (Metric.closedBall z r) := by
  classical
  let Kcomp : Set (ℝ × E) := Set.Icc 0 T ×ˢ closure C
  have hKcomp : IsCompact Kcomp := isCompact_Icc.prod hC_bdd.isCompact_closure
  choose εloc hεloc_pos rad hrad_pos Klip hKlip using
    fun p : Kcomp ↦ hR_lip p.1.1 p.1.2 (hC_sub p.2.2)
  obtain ⟨s, hs⟩ := hKcomp.elim_finite_subcover (fun p : Kcomp ↦ Metric.ball p.1 (rad p))
    (fun _ ↦ Metric.isOpen_ball)
    fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hrad_pos ⟨p, hp⟩)⟩
  have hs' : Kcomp ⊆ ⋃ i : s, Metric.ball i.1.1 (rad i.1) := fun p hp ↦ by
    obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.mp (hs hp); exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hpi⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hKcomp
    (fun _ ↦ Metric.isOpen_ball) hs'
  let ε₁ : ℝ := if hne : s.Nonempty then min (εdom / 2) (s.inf' hne εloc) else εdom / 2
  have hε₁_pos : 0 < ε₁ := by
    dsimp only [ε₁]; split_ifs with hne
    · exact lt_min (half_pos hεdom) ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ hεloc_pos i)
    · exact half_pos hεdom
  refine ⟨ε₁, hε₁_pos, δ / 2, half_pos hδ_pos, s.sup Klip, fun ε hε z hz t ↦ ?_⟩
  let t' : ℝ := t - T * ↑⌊t / T⌋
  have ht'_mem : t' ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self (periodic_shift_mem_Ico hT t)
  rw [show R ε t = R ε t' from funext fun x ↦ (periodic_eval_eq_mod (f := (R ε · x))
    (fun u ↦ hR_per ε u x) t).symm]
  obtain ⟨⟨i, hi⟩, hball⟩ := hleb (t', z) ⟨ht'_mem, hz⟩
  have hε_loc : ε ∈ Set.Ioo (-(εloc i)) (εloc i) := by
    have hle : ε₁ ≤ εloc i := by
      have hne : s.Nonempty := ⟨i, hi⟩
      simpa only [ε₁, hne, ↓reduceDIte] using (min_le_right _ _).trans (Finset.inf'_le εloc hi)
    exact ⟨by linarith [hε.1], lt_of_lt_of_le hε.2 hle⟩
  have ht'_ball : t' ∈ Metric.ball i.1.1 (rad i) := by
    have hmem : dist (t', z) i.1 < rad i := hball (Metric.mem_ball_self hδ_pos)
    rw [Prod.dist_eq, max_lt_iff] at hmem; exact hmem.1
  have hsub : Metric.closedBall z (δ / 2) ⊆ Metric.ball i.1.2 (rad i) := fun y hy ↦ by
    have hmem : dist (t', y) i.1 < rad i := hball (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact lt_of_le_of_lt hy (half_lt_self hδ_pos))
    rw [Prod.dist_eq, max_lt_iff] at hmem; exact hmem.2
  exact ((hKlip i ε hε_loc t' ht'_ball).mono hsub).weaken (Finset.le_sup hi)

private lemma extract_lipschitz_F {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D C : Set E} {F : ℝ → E → E} {T : ℝ}
    (hT : 0 < T) (hC_sub : closure C ⊆ D) (hC_bdd : Bornology.IsBounded C)
    (hF_per : ∀ t x, F (t + T) x = F t x)
    (hF_lip : ∀ t₀ : ℝ, ∀ x₀ ∈ D, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Metric.ball t₀ r, LipschitzOnWith K (F t) (Metric.ball x₀ r)) :
    ∃ r > 0, ∃ K : ℝ≥0, ∀ z ∈ closure C, ∀ t : ℝ,
      LipschitzOnWith K (F t) (Metric.closedBall z r) := by
  obtain ⟨ε₁, hε₁, r, hr, K, hlip⟩ := extract_lipschitz_R (R := fun _ ↦ F) hT one_pos hC_sub
    hC_bdd (fun _ ↦ hF_per) fun t₀ x₀ hx₀ ↦
      let ⟨r, hr, K, h⟩ := hF_lip t₀ x₀ hx₀; ⟨1, one_pos, r, hr, K, fun _ _ ↦ h⟩
  exact ⟨r, hr, K, fun z hz t ↦ hlip 0 ⟨neg_lt_zero.mpr hε₁, hε₁⟩ z hz t⟩

private lemma isOpen_inter_continuousOn_Ioi {α : Type*} [TopologicalSpace α] {s : Set α}
    {f : α → ℝ} (hs : IsOpen s) (hf : ContinuousOn f s) (a : ℝ) :
    IsOpen {p ∈ s | a < f p} := by
  rw [isOpen_iff_mem_nhds]
  exact fun p hp ↦ Filter.inter_mem (hs.mem_nhds hp.1)
    ((hf.continuousAt (hs.mem_nhds hp.1)).preimage_mem_nhds (Ioi_mem_nhds hp.2))

private lemma extract_transversality_constants {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {D C : Set E} {h : ℝ → E → ℝ}
    {dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ} {T : ℝ}
    (hD_open : IsOpen D) (hT : 0 < T) (hC_sub : closure C ⊆ D)
    (hC_bdd : Bornology.IsBounded C) (hh_per : ∀ t x, h (t + T) x = h t x)
    (hh_diff : ∀ p ∈ Set.univ ×ˢ D, HasFDerivAt (Function.uncurry h) (dh p) p)
    (hdh_cont : ContinuousOn dh (Set.univ ×ˢ D))
    (hH1 : ∀ z ∈ closure C, ∀ t : ℝ, h t z = 0 → dh (t, z) (1, 0) ≠ 0) :
    ∃ r > 0, ∃ δ₀ > 0, ∃ c > 0,
      Metric.cthickening r (closure C) ⊆ D ∧
      ∀ t : ℝ, ∀ x ∈ Metric.cthickening r (closure C),
        |h t x| ≤ 2 * δ₀ → c ≤ |dh (t, x) (1, 0)| := by
  classical
  have hUD : IsOpen ((Set.univ : Set ℝ) ×ˢ D) := isOpen_univ.prod hD_open
  have hh_cont : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ D) :=
    fun p hp ↦ (hh_diff p hp).continuousAt.continuousWithinAt
  let Kbase : Set (ℝ × E) := Set.Icc 0 T ×ˢ closure C
  have hKbase_comp : IsCompact Kbase := isCompact_Icc.prod hC_bdd.isCompact_closure
  have hKbase_sub : Kbase ⊆ Set.univ ×ˢ D := fun p hp ↦ ⟨Set.mem_univ p.1, hC_sub hp.2⟩
  let K₀ : Set (ℝ × E) := {p ∈ Kbase | h p.1 p.2 = 0}
  have hK₀_comp : IsCompact K₀ := hKbase_comp.of_isClosed_subset
    ((hh_cont.mono hKbase_sub).preimage_isClosed_of_isClosed hKbase_comp.isClosed
      isClosed_singleton) (fun _ hp ↦ hp.1)
  have hφ_cont : ContinuousOn (fun p : ℝ × E ↦ |dh p (1, 0)|) (Set.univ ×ˢ D) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).continuous.comp_continuousOn
      hdh_cont).abs
  have hc_ex : ∃ c > 0, ∀ p ∈ K₀, c < |dh p (1, 0)| := by
    by_cases hne : K₀.Nonempty
    · obtain ⟨p₀, hp₀_m, hp₀_min⟩ :=
        hK₀_comp.exists_isMinOn hne (hφ_cont.mono (fun _ hp ↦ hKbase_sub hp.1))
      have hpos : 0 < |dh p₀ (1, 0)| := abs_pos.mpr (hH1 p₀.2 hp₀_m.1.2 p₀.1 hp₀_m.2)
      exact ⟨|dh p₀ (1, 0)| / 2, half_pos hpos, fun p hp ↦
        lt_of_lt_of_le (half_lt_self hpos) (hp₀_min hp)⟩
    · exact ⟨1, zero_lt_one, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩
  obtain ⟨c, hc_pos, hc_min⟩ := hc_ex
  let Uc : Set (ℝ × E) := {p ∈ Set.univ ×ˢ D | c < |dh p (1, 0)|}
  have hUc_open : IsOpen Uc := isOpen_inter_continuousOn_Ioi hUD hφ_cont c
  let K₁ : Set (ℝ × E) := Kbase ∩ Ucᶜ
  have hK₁_comp : IsCompact K₁ := hKbase_comp.of_isClosed_subset
    (hKbase_comp.isClosed.inter hUc_open.isClosed_compl) Set.inter_subset_left
  have hψ_cont : ContinuousOn (fun p : ℝ × E ↦ |h p.1 p.2|) (Set.univ ×ˢ D) := hh_cont.abs
  have hδ₀_ex : ∃ δ₀ > 0, ∀ p ∈ K₁, 2 * δ₀ < |h p.1 p.2| := by
    by_cases hne : K₁.Nonempty
    · obtain ⟨p₁, hp₁_m, hp₁_min⟩ :=
        hK₁_comp.exists_isMinOn hne (hψ_cont.mono (fun _ hp ↦ hKbase_sub hp.1))
      have hpos : 0 < |h p₁.1 p₁.2| := abs_pos.mpr fun h0 ↦
        hp₁_m.2 ⟨hKbase_sub hp₁_m.1, hc_min p₁ ⟨hp₁_m.1, h0⟩⟩
      exact ⟨|h p₁.1 p₁.2| / 3, by positivity, fun p hp ↦ by
        have hle : |h p₁.1 p₁.2| ≤ |h p.1 p.2| := hp₁_min hp; linarith⟩
    · exact ⟨1, zero_lt_one, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_min⟩ := hδ₀_ex
  have hW_open : IsOpen (Uc ∪ {p ∈ Set.univ ×ˢ D | 2 * δ₀ < |h p.1 p.2|}) :=
    hUc_open.union (isOpen_inter_continuousOn_Ioi hUD hψ_cont (2 * δ₀))
  obtain ⟨ρW, hρW_pos, hρW_sub⟩ := hKbase_comp.exists_cthickening_subset_open hW_open
    fun p hp ↦ if hpUc : p ∈ Uc then Set.mem_union_left _ hpUc
      else Set.mem_union_right _ ⟨hKbase_sub hp, hδ₀_min p ⟨hp, hpUc⟩⟩
  obtain ⟨rD, hrD_pos, hrD_sub⟩ :=
    hC_bdd.isCompact_closure.exists_cthickening_subset_open hD_open hC_sub
  refine ⟨min rD (ρW / 2), lt_min hrD_pos (half_pos hρW_pos), δ₀, hδ₀_pos, c, hc_pos,
    (Metric.cthickening_mono (min_le_left _ _) (closure C)).trans hrD_sub, fun t x hx hle ↦ ?_⟩
  have hxD : x ∈ D := hrD_sub (Metric.cthickening_mono (min_le_left _ _) (closure C) hx)
  let t' : ℝ := t - T * ↑⌊t / T⌋
  obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.mp (Metric.cthickening_subset_thickening' hρW_pos
    (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρW_pos)) (closure C) hx)
  have hpt_mem : (t', x) ∈ Metric.cthickening ρW Kbase := Metric.thickening_subset_cthickening
    ρW Kbase (Metric.mem_thickening_iff.mpr ⟨(t', z),
      ⟨Set.Ico_subset_Icc_self (periodic_shift_mem_Ico hT t), hz⟩,
      by rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]⟩)
  rw [← periodic_eval_eq_mod (f := fun u ↦ dh (u, x))
    (fun u ↦ dh_periodic_t hh_per hh_diff hxD) t]
  rw [← periodic_eval_eq_mod (f := (h · x)) (fun u ↦ hh_per u x) t] at hle
  rcases hρW_sub hpt_mem with hUc_mem | hbig
  · exact hUc_mem.2.le
  · exact absurd hbig.2 (not_lt.mpr hle)

/-- **Uniform bounds and local-to-uniform Lipschitz constants** for Theorem 3
(`\label{aver-theo-2}`): given a bounded set $C$ with $\overline{C} \subseteq D$, transversality
`H1`, and regularity/periodicity/local-Lipschitz assumptions `H2`, extracts a compact neighborhood
$B \subseteq D$ containing closed balls of radius $r_0 > 0$ around every $z \in \overline{C}$,
uniform bounds `MF, MR, Mht, Mhx`, uniform Lipschitz constants `KF, KR` on every
`Metric.closedBall z r₀` ($z \in \overline{C}$), and transversality margin `c > 0` on
`{|h| ≤ 2 δ₀}`. -/
theorem exists_uniform_averaging_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D C : Set E} {h : ℝ → E → ℝ}
    {dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ} {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E}
    {T εdom : ℝ}
    (hD_open : IsOpen D) (hT : 0 < T) (hεdom : 0 < εdom)
    (hC_sub : closure C ⊆ D) (hC_bdd : Bornology.IsBounded C)
    (hh_per : ∀ t x, h (t + T) x = h t x)
    (hh_diff : ∀ p ∈ Set.univ ×ˢ D, HasFDerivAt (Function.uncurry h) (dh p) p)
    (hdh_cont : ContinuousOn dh (Set.univ ×ˢ D))
    (hH1 : ∀ z ∈ closure C, ∀ t : ℝ, h t z = 0 → dh (t, z) (1, 0) ≠ 0)
    (hF₁_per : ∀ t x, F₁ (t + T) x = F₁ t x) (hF₂_per : ∀ t x, F₂ (t + T) x = F₂ t x)
    (hF₁_cont : ContinuousOn (Function.uncurry F₁) (Set.univ ×ˢ D))
    (hF₂_cont : ContinuousOn (Function.uncurry F₂) (Set.univ ×ˢ D))
    (hF₁_lip : ∀ t₀ : ℝ, ∀ x₀ ∈ D, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Metric.ball t₀ r, LipschitzOnWith K (F₁ t) (Metric.ball x₀ r))
    (hF₂_lip : ∀ t₀ : ℝ, ∀ x₀ ∈ D, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Metric.ball t₀ r, LipschitzOnWith K (F₂ t) (Metric.ball x₀ r))
    (hR₁_per : ∀ ε t x, R₁ ε (t + T) x = R₁ ε t x) (hR₂_per : ∀ ε t x, R₂ ε (t + T) x = R₂ ε t x)
    (hR₁_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₁ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hR₂_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₂ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hR₁_lip : ∀ t₀ : ℝ, ∀ x₀ ∈ D, ∃ ε_loc > 0, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ ε ∈ Set.Ioo (-ε_loc) ε_loc, ∀ t ∈ Metric.ball t₀ r,
        LipschitzOnWith K (R₁ ε t) (Metric.ball x₀ r))
    (hR₂_lip : ∀ t₀ : ℝ, ∀ x₀ ∈ D, ∃ ε_loc > 0, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ ε ∈ Set.Ioo (-ε_loc) ε_loc, ∀ t ∈ Metric.ball t₀ r,
        LipschitzOnWith K (R₂ ε t) (Metric.ball x₀ r)) :
    ∃ (B : Set E) (r₀ ε₁ δ₀ c MF MR Mht Mhx : ℝ) (KF KR : ℝ≥0),
      0 < r₀ ∧ 0 < ε₁ ∧ ε₁ < εdom ∧ 0 < δ₀ ∧ 0 < c ∧
      0 ≤ MF ∧ 0 ≤ MR ∧ 0 ≤ Mht ∧ 0 ≤ Mhx ∧
      closure C ⊆ B ∧ B ⊆ D ∧ IsCompact B ∧
      (∀ z ∈ closure C, Metric.closedBall z r₀ ⊆ B) ∧
      (∀ t : ℝ, ∀ x ∈ B, ‖F₁ t x‖ ≤ MF ∧ ‖F₂ t x‖ ≤ MF) ∧
      (∀ ε ∈ Set.Ioo (-ε₁) ε₁, ∀ t : ℝ, ∀ x ∈ B, ‖R₁ ε t x‖ ≤ MR ∧ ‖R₂ ε t x‖ ≤ MR) ∧
      (∀ t : ℝ, ∀ x ∈ B, |dh (t, x) (1, 0)| ≤ Mht ∧
        ∀ v : E, |dh (t, x) (0, v)| ≤ Mhx * ‖v‖) ∧
      (∀ t : ℝ, ∀ x ∈ B, |h t x| ≤ 2 * δ₀ → c ≤ |dh (t, x) (1, 0)|) ∧
      (∀ z ∈ closure C, ∀ t : ℝ,
        LipschitzOnWith KF (F₁ t) (Metric.closedBall z r₀) ∧
        LipschitzOnWith KF (F₂ t) (Metric.closedBall z r₀)) ∧
      (∀ ε ∈ Set.Ioo (-ε₁) ε₁, ∀ z ∈ closure C, ∀ t : ℝ,
        LipschitzOnWith KR (R₁ ε t) (Metric.closedBall z r₀) ∧
        LipschitzOnWith KR (R₂ ε t) (Metric.closedBall z r₀)) := by
  obtain ⟨rF₁, hrF₁, KF₁, hKF₁⟩ := extract_lipschitz_F hT hC_sub hC_bdd hF₁_per hF₁_lip
  obtain ⟨rF₂, hrF₂, KF₂, hKF₂⟩ := extract_lipschitz_F hT hC_sub hC_bdd hF₂_per hF₂_lip
  obtain ⟨εR₁, hεR₁, rR₁, hrR₁, KR₁, hKR₁⟩ :=
    extract_lipschitz_R hT hεdom hC_sub hC_bdd hR₁_per hR₁_lip
  obtain ⟨εR₂, hεR₂, rR₂, hrR₂, KR₂, hKR₂⟩ :=
    extract_lipschitz_R hT hεdom hC_sub hC_bdd hR₂_per hR₂_lip
  obtain ⟨rh, hrh, δ₀, hδ₀_pos, c, hc_pos, hrh_sub, htrans⟩ :=
    extract_transversality_constants hD_open hT hC_sub hC_bdd hh_per hh_diff hdh_cont hH1
  let r₀ : ℝ := min rh (min (min rF₁ rF₂) (min rR₁ rR₂))
  let ε₁ : ℝ := min (εdom / 2) (min εR₁ εR₂)
  have hε₁_lt : ε₁ < εdom := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεdom)
  let B : Set E := Metric.cthickening r₀ (closure C)
  have hB_sub_rh : B ⊆ Metric.cthickening rh (closure C) :=
    Metric.cthickening_mono (min_le_left _ _) (closure C)
  have hB_sub_D : B ⊆ D := hB_sub_rh.trans hrh_sub
  have hTB_comp : IsCompact (Set.Icc 0 T ×ˢ B) := isCompact_Icc.prod
    (Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening hC_bdd.closure.cthickening)
  have hTB_sub : Set.Icc 0 T ×ˢ B ⊆ Set.univ ×ˢ D := fun p hp ↦ ⟨Set.mem_univ p.1, hB_sub_D hp.2⟩
  have hεTB_sub : Set.Icc (-ε₁) ε₁ ×ˢ Set.Icc 0 T ×ˢ B ⊆
      Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D := fun p hp ↦
    ⟨⟨by linarith [hp.1.1, hε₁_lt], lt_of_le_of_lt hp.1.2 hε₁_lt⟩,
      Set.mem_univ p.2.1, hB_sub_D hp.2.2⟩
  obtain ⟨MF₁, hMF₁⟩ := hTB_comp.exists_bound_of_continuousOn (hF₁_cont.mono hTB_sub)
  obtain ⟨MF₂, hMF₂⟩ := hTB_comp.exists_bound_of_continuousOn (hF₂_cont.mono hTB_sub)
  obtain ⟨MR₁, hMR₁⟩ := (isCompact_Icc.prod hTB_comp).exists_bound_of_continuousOn
    (hR₁_cont.mono hεTB_sub)
  obtain ⟨MR₂, hMR₂⟩ := (isCompact_Icc.prod hTB_comp).exists_bound_of_continuousOn
    (hR₂_cont.mono hεTB_sub)
  obtain ⟨Mdh, hMdh⟩ := hTB_comp.exists_bound_of_continuousOn (hdh_cont.mono hTB_sub)
  let MF : ℝ := max (max MF₁ MF₂) 0; let MR : ℝ := max (max MR₁ MR₂) 0; let M_dh : ℝ := max Mdh 0
  refine ⟨B, r₀, ε₁, δ₀, c, MF, MR, M_dh, M_dh, max KF₁ KF₂, max KR₁ KR₂,
    lt_min hrh (lt_min (lt_min hrF₁ hrF₂) (lt_min hrR₁ hrR₂)),
    lt_min (half_pos hεdom) (lt_min hεR₁ hεR₂), hε₁_lt, hδ₀_pos, hc_pos, le_max_right _ _,
    le_max_right _ _, le_max_right _ _, le_max_right _ _,
    Metric.self_subset_cthickening (closure C), hB_sub_D,
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening hC_bdd.closure.cthickening,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z hz y hy ↦ Metric.mem_cthickening_of_dist_le y z r₀ (closure C) hz hy
  · intro t x hx
    have ht' := Set.Ico_subset_Icc_self (periodic_shift_mem_Ico hT t)
    refine ⟨?_, ?_⟩
    · rw [← periodic_eval_eq_mod (f := (F₁ · x)) (fun u ↦ hF₁_per u x) t]
      exact (hMF₁ (_, x) ⟨ht', hx⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [← periodic_eval_eq_mod (f := (F₂ · x)) (fun u ↦ hF₂_per u x) t]
      exact (hMF₂ (_, x) ⟨ht', hx⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  · intro ε hε t x hx
    have hmem : (ε, t - T * ↑⌊t / T⌋, x) ∈ Set.Icc (-ε₁) ε₁ ×ˢ Set.Icc 0 T ×ˢ B :=
      ⟨⟨hε.1.le, hε.2.le⟩, Set.Ico_subset_Icc_self (periodic_shift_mem_Ico hT t), hx⟩
    refine ⟨?_, ?_⟩
    · rw [← periodic_eval_eq_mod (f := (R₁ ε · x)) (fun u ↦ hR₁_per ε u x) t]
      exact (hMR₁ _ hmem).trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [← periodic_eval_eq_mod (f := (R₂ ε · x)) (fun u ↦ hR₂_per ε u x) t]
      exact (hMR₂ _ hmem).trans ((le_max_right _ _).trans (le_max_left _ _))
  · intro t x hx
    have hbd : ‖dh (t, x)‖ ≤ M_dh := by
      rw [← periodic_eval_eq_mod (f := fun u ↦ dh (u, x))
        (fun u ↦ dh_periodic_t hh_per hh_diff (hB_sub_D hx)) t]
      exact (hMdh (_, x) ⟨Set.Ico_subset_Icc_self (periodic_shift_mem_Ico hT t), hx⟩).trans
        (le_max_left _ _)
    refine ⟨?_, fun v ↦ ?_⟩
    · calc |dh (t, x) (1, 0)| = ‖dh (t, x) ((1 : ℝ), (0 : E))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖dh (t, x)‖ * ‖((1 : ℝ), (0 : E))‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_dh := by simpa [Prod.norm_def] using hbd
    · calc |dh (t, x) (0, v)| = ‖dh (t, x) ((0 : ℝ), v)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖dh (t, x)‖ * ‖((0 : ℝ), v)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_dh * ‖v‖ := by
          simpa [Prod.norm_def] using mul_le_mul_of_nonneg_right hbd (norm_nonneg v)
  · exact fun t x hx hle ↦ htrans t x (hB_sub_rh hx) hle
  · intro z hz t
    exact ⟨((hKF₁ z hz t).mono (Metric.closedBall_subset_closedBall
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))).weaken
        (le_max_left _ _),
      ((hKF₂ z hz t).mono (Metric.closedBall_subset_closedBall
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))).weaken
        (le_max_right _ _)⟩
  · intro ε hε z hz t
    have h1 : ε₁ ≤ εR₁ := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ε₁ ≤ εR₂ := (min_le_right _ _).trans (min_le_right _ _)
    have hε1 : ε ∈ Set.Ioo (-εR₁) εR₁ := ⟨by linarith [hε.1], lt_of_lt_of_le hε.2 h1⟩
    have hε2 : ε ∈ Set.Ioo (-εR₂) εR₂ := ⟨by linarith [hε.1], lt_of_lt_of_le hε.2 h2⟩
    exact ⟨((hKR₁ ε hε1 z hz t).mono (Metric.closedBall_subset_closedBall
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))).weaken
        (le_max_left _ _),
      ((hKR₂ ε hε2 z hz t).mono (Metric.closedBall_subset_closedBall
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))).weaken
        (le_max_right _ _)⟩

/-! ### 3. Interval Integrability, Piecewise Picard–Lindelöf Flow, and Periodic Extension -/

/-- Interval integrability of `t ↦ piecewiseSwitchingFn h F₁ F₂ t (x t)` along any continuous
curve `x` in `D` on any interval `a..b`. -/
theorem intervalIntegrable_piecewiseSwitchingFn {E : Type*} [NormedAddCommGroup E]
    {D : Set E} {h : ℝ → E → ℝ} {F₁ F₂ : ℝ → E → E}
    (hh_cont : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ D))
    (hF₁_cont : ContinuousOn (Function.uncurry F₁) (Set.univ ×ˢ D))
    (hF₂_cont : ContinuousOn (Function.uncurry F₂) (Set.univ ×ˢ D))
    {x : ℝ → E} {a b : ℝ} (hx_cont : ContinuousOn x (Set.uIcc a b))
    (hx_mem : ∀ t ∈ Set.uIcc a b, x t ∈ D) :
    IntervalIntegrable (fun t ↦ piecewiseSwitchingFn h F₁ F₂ t (x t)) volume a b := by
  have h1 : IntegrableOn (fun t ↦ F₁ t (x t)) (Set.uIoc a b) volume :=
    ((hF₁_cont.comp (continuousOn_id.prodMk hx_cont) fun t ht ↦
      ⟨Set.mem_univ t, hx_mem t ht⟩).integrableOn_Icc).mono_set Set.uIoc_subset_uIcc
  have h2 : IntegrableOn (fun t ↦ F₂ t (x t)) (Set.uIoc a b) volume :=
    ((hF₂_cont.comp (continuousOn_id.prodMk hx_cont) fun t ht ↦
      ⟨Set.mem_univ t, hx_mem t ht⟩).integrableOn_Icc).mono_set Set.uIoc_subset_uIcc
  have hh_uIcc : ContinuousOn (fun t ↦ h t (x t)) (Set.uIcc a b) :=
    hh_cont.comp (continuousOn_id.prodMk hx_cont) fun t ht ↦ ⟨Set.mem_univ t, hx_mem t ht⟩
  let s₁ : Set ℝ := {t ∈ Set.uIcc a b | 0 < h t (x t)}
  let s₂ : Set ℝ := {t ∈ Set.uIcc a b | h t (x t) < 0}
  have hm₁ : MeasurableSet s₁ := by
    rw [show s₁ = Set.uIcc a b \ {t ∈ Set.uIcc a b | h t (x t) ≤ 0} by ext t; simp [s₁, not_le]]
    exact measurableSet_uIcc.diff
      (hh_uIcc.preimage_isClosed_of_isClosed isClosed_uIcc isClosed_Iic).measurableSet
  have hm₂ : MeasurableSet s₂ := by
    rw [show s₂ = Set.uIcc a b \ {t ∈ Set.uIcc a b | 0 ≤ h t (x t)} by ext t; simp [s₂, not_le]]
    exact measurableSet_uIcc.diff
      (hh_uIcc.preimage_isClosed_of_isClosed isClosed_uIcc isClosed_Ici).measurableSet
  rw [intervalIntegrable_iff]
  refine ((h1.indicator hm₁).add (h2.indicator hm₂)).congr_fun (fun t ht ↦ ?_) measurableSet_uIoc
  have htu : t ∈ Set.uIcc a b := Set.uIoc_subset_uIcc ht
  by_cases hp : 0 < h t (x t)
  · simp [s₁, s₂, Set.indicator, htu, hp, not_lt.mpr hp.le]
  · by_cases hn : h t (x t) < 0 <;> simp [s₁, s₂, Set.indicator, htu, hp, hn]

/-- Interval integrability of `t ↦ piecewiseSwitchingRem h R₁ R₂ ε t (x t)` along any
continuous curve `x` in `D` for `|ε| < εdom`. -/
theorem intervalIntegrable_piecewiseSwitchingRem {E : Type*} [NormedAddCommGroup E]
    {D : Set E} {h : ℝ → E → ℝ} {R₁ R₂ : ℝ → ℝ → E → E}
    {εdom : ℝ} (hh_cont : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ D))
    (hR₁_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₁ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hR₂_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₂ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    {ε : ℝ} (hε : |ε| < εdom) {x : ℝ → E} {a b : ℝ}
    (hx_cont : ContinuousOn x (Set.uIcc a b)) (hx_mem : ∀ t ∈ Set.uIcc a b, x t ∈ D) :
    IntervalIntegrable (fun t ↦ piecewiseSwitchingRem h R₁ R₂ ε t (x t)) volume a b := by
  have hε_mem : ε ∈ Set.Ioo (-εdom) εdom := abs_lt.mp hε
  have hR₁_c : ContinuousOn (Function.uncurry (R₁ ε)) (Set.univ ×ˢ D) :=
    hR₁_cont.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hε_mem, hp⟩
  have hR₂_c : ContinuousOn (Function.uncurry (R₂ ε)) (Set.univ ×ˢ D) :=
    hR₂_cont.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hε_mem, hp⟩
  simpa [piecewiseSwitchingRem_apply, piecewiseSwitchingFn_apply] using
    intervalIntegrable_piecewiseSwitchingFn hh_cont hR₁_c hR₂_c hx_cont hx_mem

private def effectiveRHS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E → ℝ) (F₁ F₂ : ℝ → E → E) (R₁ R₂ : ℝ → ℝ → E → E)
    (ε t : ℝ) (x : E) : E :=
  ε • piecewiseSwitchingFn h F₁ F₂ t x + ε ^ 2 • piecewiseSwitchingRem h R₁ R₂ ε t x

private def zoneRHS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F₁ F₂ : ℝ → E → E) (R₁ R₂ : ℝ → ℝ → E → E) (σ : Bool) (ε t : ℝ) (x : E) : E :=
  if σ then ε • F₁ t x + ε ^ 2 • R₁ ε t x else ε • F₂ t x + ε ^ 2 • R₂ ε t x

private def nextZone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E → ℝ) (dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ) (t : ℝ) (x : E) : Bool :=
  if 0 < h t x then true else if h t x < 0 then false
  else @decide (0 < dh (t, x) (1, 0)) (Classical.propDecidable _)

private lemma effectiveRHS_eq_zoneRHS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E → ℝ} {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E}
    {ε t : ℝ} {x : E} {σ : Bool} (hsgn : if σ then 0 < h t x else h t x < 0) :
    effectiveRHS h F₁ F₂ R₁ R₂ ε t x = zoneRHS F₁ F₂ R₁ R₂ σ ε t x := by
  unfold effectiveRHS zoneRHS; cases σ
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsgn ⊢
    rw [piecewiseSwitchingFn_eq_of_neg hsgn, piecewiseSwitchingRem_eq_of_neg hsgn]
  · simp only [↓reduceIte] at hsgn ⊢
    rw [piecewiseSwitchingFn_eq_of_pos hsgn, piecewiseSwitchingRem_eq_of_pos hsgn]

private lemma zoneRHS_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E} {B : Set E} {ε₁ MF MR : ℝ}
    (hF_bd : ∀ t : ℝ, ∀ x ∈ B, ‖F₁ t x‖ ≤ MF ∧ ‖F₂ t x‖ ≤ MF)
    (hR_bd : ∀ ε ∈ Set.Ioo (-ε₁) ε₁, ∀ t : ℝ, ∀ x ∈ B, ‖R₁ ε t x‖ ≤ MR ∧ ‖R₂ ε t x‖ ≤ MR)
    {ε : ℝ} (hε : |ε| < ε₁) {t : ℝ} {x : E} (hx : x ∈ B) (σ : Bool) :
    ‖zoneRHS F₁ F₂ R₁ R₂ σ ε t x‖ ≤ |ε| * (MF + ε₁ * MR) := by
  have hF : ‖if σ then F₁ t x else F₂ t x‖ ≤ MF := by
    cases σ <;> [exact (hF_bd t x hx).2; exact (hF_bd t x hx).1]
  have hR : ‖if σ then R₁ ε t x else R₂ ε t x‖ ≤ MR := by
    cases σ <;> [exact (hR_bd ε (abs_lt.mp hε) t x hx).2;
      exact (hR_bd ε (abs_lt.mp hε) t x hx).1]
  rw [show zoneRHS F₁ F₂ R₁ R₂ σ ε t x = ε • (if σ then F₁ t x else F₂ t x) +
    ε ^ 2 • (if σ then R₁ ε t x else R₂ ε t x) by cases σ <;> rfl]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq, mul_assoc]
  have h1 := mul_le_mul_of_nonneg_left hF (abs_nonneg ε)
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul hε.le hR (norm_nonneg _) ((abs_nonneg ε).trans hε.le)) (abs_nonneg ε)
  linarith

private lemma zoneRHS_lipschitzOnWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E} {C : Set E} {r₀ ε₁ : ℝ} {KF KR : ℝ≥0}
    (hF_lip : ∀ z ∈ closure C, ∀ t : ℝ,
      LipschitzOnWith KF (F₁ t) (Metric.closedBall z r₀) ∧
      LipschitzOnWith KF (F₂ t) (Metric.closedBall z r₀))
    (hR_lip : ∀ ε ∈ Set.Ioo (-ε₁) ε₁, ∀ z ∈ closure C, ∀ t : ℝ,
      LipschitzOnWith KR (R₁ ε t) (Metric.closedBall z r₀) ∧
      LipschitzOnWith KR (R₂ ε t) (Metric.closedBall z r₀))
    {ε : ℝ} (hε : |ε| < ε₁) {z : E} (hz : z ∈ closure C) (t : ℝ) (σ : Bool) :
    LipschitzOnWith (Real.toNNReal (|ε| * ((KF : ℝ) + ε₁ * (KR : ℝ))))
      (zoneRHS F₁ F₂ R₁ R₂ σ ε t) (Metric.closedBall z r₀) := by
  have hε₁_nn : 0 ≤ ε₁ := (abs_nonneg ε).trans hε.le
  have hKF : LipschitzOnWith KF (if σ then F₁ t else F₂ t) (Metric.closedBall z r₀) := by
    cases σ <;> [exact (hF_lip z hz t).2; exact (hF_lip z hz t).1]
  have hKR : LipschitzOnWith KR (if σ then R₁ ε t else R₂ ε t) (Metric.closedBall z r₀) := by
    cases σ <;> [exact (hR_lip ε (abs_lt.mp hε) z hz t).2;
      exact (hR_lip ε (abs_lt.mp hε) z hz t).1]
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  rw [Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) (by positivity)), dist_eq_norm, dist_eq_norm]
  have hd1 := hKF.dist_le_mul x₁ hx₁ x₂ hx₂; have hd2 := hKR.dist_le_mul x₁ hx₁ x₂ hx₂
  simp only [dist_eq_norm] at hd1 hd2
  rw [show zoneRHS F₁ F₂ R₁ R₂ σ ε t x₁ - zoneRHS F₁ F₂ R₁ R₂ σ ε t x₂ =
      ε • ((if σ then F₁ t else F₂ t) x₁ - (if σ then F₁ t else F₂ t) x₂) +
        ε ^ 2 • ((if σ then R₁ ε t else R₂ ε t) x₁ - (if σ then R₁ ε t else R₂ ε t) x₂) by
    cases σ <;> simp only [zoneRHS, ↓reduceIte, Bool.false_eq_true] <;> module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq, mul_assoc]
  have : |ε| * ‖(if σ then F₁ t else F₂ t) x₁ - (if σ then F₁ t else F₂ t) x₂‖ +
      |ε| * (|ε| * ‖(if σ then R₁ ε t else R₂ ε t) x₁ - (if σ then R₁ ε t else R₂ ε t) x₂‖) ≤
      |ε| * (KF * ‖x₁ - x₂‖) + |ε| * (ε₁ * (KR * ‖x₁ - x₂‖)) :=
    add_le_add (mul_le_mul_of_nonneg_left hd1 (abs_nonneg ε))
      (mul_le_mul_of_nonneg_left (mul_le_mul hε.le hd2 (norm_nonneg _) hε₁_nn) (abs_nonneg ε))
  linarith

private lemma zoneRHS_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E} {εdom ε : ℝ}
    (hF₁_cont : ContinuousOn (Function.uncurry F₁) (Set.univ ×ˢ D))
    (hF₂_cont : ContinuousOn (Function.uncurry F₂) (Set.univ ×ˢ D))
    (hR₁_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₁ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hR₂_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₂ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hε : |ε| < εdom) (σ : Bool) :
    ContinuousOn (Function.uncurry (zoneRHS F₁ F₂ R₁ R₂ σ ε)) (Set.univ ×ˢ D) := by
  have hε_mem : ε ∈ Set.Ioo (-εdom) εdom := abs_lt.mp hε
  cases σ
  · exact ((continuousOn_const (c := ε)).smul hF₂_cont).add ((continuousOn_const (c := ε ^ 2)).smul
      (hR₂_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hε_mem, hp⟩))
  · exact ((continuousOn_const (c := ε)).smul hF₁_cont).add ((continuousOn_const (c := ε ^ 2)).smul
      (hR₁_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hε_mem, hp⟩))

private lemma smooth_zone_sol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D C B : Set E} {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E}
    {r₀ ε₁ εdom MF MR : ℝ} {KF KR : ℝ≥0} (hε₁_lt : ε₁ < εdom)
    (hMF : 0 ≤ MF) (hMR : 0 ≤ MR) (hB_sub : B ⊆ D)
    (hBall_sub : ∀ z ∈ closure C, Metric.closedBall z r₀ ⊆ B)
    (hF₁_cont : ContinuousOn (Function.uncurry F₁) (Set.univ ×ˢ D))
    (hF₂_cont : ContinuousOn (Function.uncurry F₂) (Set.univ ×ˢ D))
    (hR₁_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₁ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hR₂_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₂ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hF_bd : ∀ t : ℝ, ∀ x ∈ B, ‖F₁ t x‖ ≤ MF ∧ ‖F₂ t x‖ ≤ MF)
    (hR_bd : ∀ ε ∈ Set.Ioo (-ε₁) ε₁, ∀ t : ℝ, ∀ x ∈ B, ‖R₁ ε t x‖ ≤ MR ∧ ‖R₂ ε t x‖ ≤ MR)
    (hF_lip : ∀ z ∈ closure C, ∀ t : ℝ,
      LipschitzOnWith KF (F₁ t) (Metric.closedBall z r₀) ∧
      LipschitzOnWith KF (F₂ t) (Metric.closedBall z r₀))
    (hR_lip : ∀ ε ∈ Set.Ioo (-ε₁) ε₁, ∀ z ∈ closure C, ∀ t : ℝ,
      LipschitzOnWith KR (R₁ ε t) (Metric.closedBall z r₀) ∧
      LipschitzOnWith KR (R₂ ε t) (Metric.closedBall z r₀))
    {t₀ T ε : ℝ} {z x_k : E} {t_k : ℝ}
    (hr₀ : 0 < r₀) (hz : z ∈ closure C) (hε : |ε| < ε₁)
    (ht_lo : t₀ ≤ t_k) (ht_hi : t_k ≤ t₀ + T)
    (hx_k : ‖x_k - z‖ ≤ |ε| * (MF + ε₁ * MR) * (t_k - t₀))
    (hstep : |ε| * (MF + ε₁ * MR) * T ≤ r₀) (σ : Bool) :
    ∃ y : ℝ → E, y t_k = x_k ∧ ContinuousOn y (Set.Icc t_k (t₀ + T)) ∧
      (∀ t ∈ Set.Icc t_k (t₀ + T), ‖y t - x_k‖ ≤ |ε| * (MF + ε₁ * MR) * (t - t_k)) ∧
      (∀ t ∈ Set.Icc t_k (t₀ + T), ‖y t - z‖ ≤ |ε| * (MF + ε₁ * MR) * (t - t₀)) ∧
      (∀ t ∈ Set.Icc t_k (t₀ + T),
        HasDerivWithinAt y (zoneRHS F₁ F₂ R₁ R₂ σ ε t (y t)) (Set.Icc t_k (t₀ + T)) t) ∧
      (∀ t₁ ∈ Set.Icc t_k (t₀ + T), ∀ t₂ ∈ Set.Icc t_k (t₀ + T),
        y t₂ - y t₁ = ∫ s in t₁..t₂, zoneRHS F₁ F₂ R₁ R₂ σ ε s (y s)) := by
  let CG : ℝ := MF + ε₁ * MR
  have hε₁_nn : 0 ≤ ε₁ := (abs_nonneg ε).trans hε.le
  have hCG_nn : 0 ≤ CG := by positivity
  let a_nn : ℝ≥0 := ⟨r₀, hr₀.le⟩
  let r_nn : ℝ≥0 := Real.toNNReal (|ε| * CG * (t_k - t₀))
  let L_nn : ℝ≥0 := Real.toNNReal (|ε| * CG)
  let K_nn : ℝ≥0 := Real.toNNReal (|ε| * ((KF : ℝ) + ε₁ * (KR : ℝ)))
  have hzone_cont : ContinuousOn (Function.uncurry (zoneRHS F₁ F₂ R₁ R₂ σ ε)) (Set.univ ×ˢ D) :=
    zoneRHS_continuousOn hF₁_cont hF₂_cont hR₁_cont hR₂_cont (lt_trans hε hε₁_lt) σ
  have hpl : IsPicardLindelof (zoneRHS F₁ F₂ R₁ R₂ σ ε) ⟨t_k, le_rfl, ht_hi⟩
      z a_nn r_nn L_nn K_nn := {
    lipschitzOnWith := fun t _ ↦ zoneRHS_lipschitzOnWith hF_lip hR_lip hε hz t σ
    continuousOn := fun x hx ↦
      hzone_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t _ ↦
        ⟨Set.mem_univ t, hB_sub (hBall_sub z hz hx)⟩
    norm_le := fun t _ x hx ↦ by
      rw [Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) hCG_nn)]
      exact zoneRHS_norm_le hF_bd hR_bd hε (hBall_sub z hz hx) σ
    mul_max_le := by
      have hmax : max (t₀ + T - t_k) (t_k - t_k) = t₀ + T - t_k := by
        rw [sub_self, max_eq_left (sub_nonneg.mpr ht_hi)]
      have hsub_nn : |ε| * CG * (t_k - t₀) ≤ r₀ :=
        (mul_le_mul_of_nonneg_left (by linarith : t_k - t₀ ≤ T)
          (mul_nonneg (abs_nonneg _) hCG_nn)).trans hstep
      rw [hmax]; dsimp only [L_nn, r_nn]
      rw [show (a_nn : ℝ) = r₀ from rfl,
        Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) hCG_nn),
        Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (abs_nonneg _) hCG_nn) (sub_nonneg.mpr ht_lo))]
      linarith [show |ε| * CG * (t₀ + T - t_k) + |ε| * CG * (t_k - t₀) = |ε| * CG * T by ring]
  }
  have hx_mem : x_k ∈ Metric.closedBall z (r_nn : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm,
      Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (abs_nonneg _) hCG_nn) (sub_nonneg.mpr ht_lo))]
    exact hx_k
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl hx_mem
  have hfix := (ODE.FunSpace.isFixedPt_next_iff hpl hx_mem).mp hα
  let y : ℝ → E := α.compProj
  have hy_k : y t_k = x_k := by
    simpa [y, ODE.FunSpace.compProj_val, ODE.picard_apply₀] using hfix ⟨t_k, le_rfl, ht_hi⟩
  have hy_pic : ∀ t ∈ Set.Icc t_k (t₀ + T),
      y t = ODE.picard (zoneRHS F₁ F₂ R₁ R₂ σ ε) t_k x_k y t := fun t ht ↦ by
    dsimp only [y, ODE.FunSpace.compProj]; rw [Set.projIcc_of_mem ht_hi ht]; exact hfix ⟨t, ht⟩
  have hy_bd_k : ∀ t ∈ Set.Icc t_k (t₀ + T), ‖y t - x_k‖ ≤ |ε| * CG * (t - t_k) := fun t ht ↦ by
    rw [hy_pic t ht, ODE.picard_apply, add_sub_cancel_left]
    calc ‖∫ s in t_k..t, zoneRHS F₁ F₂ R₁ R₂ σ ε s (y s)‖ ≤ (|ε| * CG) * |t - t_k| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
            zoneRHS_norm_le hF_bd hR_bd hε
              (hBall_sub z hz (α.compProj_mem_closedBall hpl.mul_max_le (t := s))) σ
      _ = |ε| * CG * (t - t_k) := by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  have hy_bd_z : ∀ t ∈ Set.Icc t_k (t₀ + T), ‖y t - z‖ ≤ |ε| * CG * (t - t₀) := fun t ht ↦ by
    calc ‖y t - z‖ ≤ ‖y t - x_k‖ + ‖x_k - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ |ε| * CG * (t - t_k) + |ε| * CG * (t_k - t₀) := add_le_add (hy_bd_k t ht) hx_k
      _ = |ε| * CG * (t - t₀) := by ring
  have hy_ball : ∀ t ∈ Set.Icc t_k (t₀ + T), y t ∈ Metric.closedBall z r₀ := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hy_bd_z t ht).trans ((mul_le_mul_of_nonneg_left (by linarith [ht.2])
      (mul_nonneg (abs_nonneg _) hCG_nn)).trans hstep)
  have hy_deriv : ∀ t ∈ Set.Icc t_k (t₀ + T),
      HasDerivWithinAt y (zoneRHS F₁ F₂ R₁ R₂ σ ε t (y t)) (Set.Icc t_k (t₀ + T)) t :=
    fun t ht ↦ (ODE.hasDerivWithinAt_picard_Icc ⟨le_rfl, ht_hi⟩ hpl.continuousOn_uncurry
      α.continuous_compProj.continuousOn hy_ball x_k ht).congr hy_pic (hy_pic t ht)
  have hy_int : ∀ t₁ ∈ Set.Icc t_k (t₀ + T), ∀ t₂ ∈ Set.Icc t_k (t₀ + T),
      y t₂ - y t₁ = ∫ s in t₁..t₂, zoneRHS F₁ F₂ R₁ R₂ σ ε s (y s) := fun t₁ ht₁ t₂ ht₂ ↦ by
    have hc : ContinuousOn (fun s ↦ zoneRHS F₁ F₂ R₁ R₂ σ ε s (y s)) (Set.Icc t_k (t₀ + T)) :=
      hzone_cont.comp (continuousOn_id.prodMk α.continuous_compProj.continuousOn) fun s hs ↦
        ⟨Set.mem_univ s, hB_sub (hBall_sub z hz (hy_ball s hs))⟩
    rw [hy_pic t₁ ht₁, hy_pic t₂ ht₂, ODE.picard_apply, ODE.picard_apply, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left
      ((hc.mono (Set.uIcc_subset_Icc ⟨le_rfl, ht_hi⟩ ht₂)).intervalIntegrable)
      ((hc.mono (Set.uIcc_subset_Icc ⟨le_rfl, ht_hi⟩ ht₁)).intervalIntegrable)
  exact ⟨y, hy_k, α.continuous_compProj.continuousOn, hy_bd_k, hy_bd_z, hy_deriv, hy_int⟩

private lemma h_along_curve_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {h : ℝ → E → ℝ} {dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ}
    (hh_diff : ∀ p ∈ Set.univ ×ˢ D, HasFDerivAt (Function.uncurry h) (dh p) p)
    {y : ℝ → E} {v : E} {t : ℝ} {s : Set ℝ}
    (hy_mem : y t ∈ D) (hy_d : HasDerivWithinAt y v s t) :
    HasDerivWithinAt (fun u ↦ h u (y u)) (dh (t, y t) (1, v)) s t := by
  have hp : HasDerivWithinAt (fun u : ℝ ↦ (u, y u)) ((1 : ℝ), v) s t :=
    (hasDerivWithinAt_id t s).prodMk hy_d
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using
    (hh_diff (t, y t) ⟨Set.mem_univ t, hy_mem⟩).comp_hasDerivWithinAt t hp

private lemma hasDerivWithinAt_Ico_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {a b t : ℝ} (ht : t ∈ Set.Ico a b)
    (hd : HasDerivWithinAt f v (Set.Icc a b) t) :
    HasDerivWithinAt f v (Set.Ici t) t :=
  hd.mono_of_mem_nhdsWithin <| mem_nhdsWithin.mpr
    ⟨Set.Iio b, isOpen_Iio, ht.2, fun _ hu ↦ ⟨ht.1.trans hu.2, hu.1.le⟩⟩

private lemma h_lipschitz_along_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {h : ℝ → E → ℝ} {dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ} {B : Set E}
    {Mht Mhx r₀ : ℝ} {z : E}
    (hMhx : 0 ≤ Mhx) (hB_sub : B ⊆ D) (hBall_sub : Metric.closedBall z r₀ ⊆ B)
    (hh_diff : ∀ p ∈ Set.univ ×ˢ D, HasFDerivAt (Function.uncurry h) (dh p) p)
    (h_dh_bd : ∀ t : ℝ, ∀ x ∈ B, |dh (t, x) (1, 0)| ≤ Mht ∧
      ∀ v : E, |dh (t, x) (0, v)| ≤ Mhx * ‖v‖)
    {t₁ t₂ : ℝ} {x₁ x₂ : E} (hx₁ : x₁ ∈ Metric.closedBall z r₀)
    (hx₂ : x₂ ∈ Metric.closedBall z r₀) :
    |h t₂ x₂ - h t₁ x₁| ≤ Mht * |t₂ - t₁| + Mhx * ‖x₂ - x₁‖ := by
  have h1 : |h t₂ x₂ - h t₂ x₁| ≤ Mhx * ‖x₂ - x₁‖ := by
    have hderiv : ∀ x ∈ Metric.closedBall z r₀, HasFDerivWithinAt (h t₂)
        ((dh (t₂, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) (Metric.closedBall z r₀) x :=
      fun x hx ↦ ((hh_diff (t₂, x) ⟨Set.mem_univ t₂, hB_sub (hBall_sub hx)⟩).comp x
        (hasFDerivAt_prodMk_right t₂ x)).hasFDerivWithinAt
    have hbd : ∀ x ∈ Metric.closedBall z r₀,
        ‖(dh (t₂, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖ ≤ Mhx := fun x hx ↦
      ContinuousLinearMap.opNorm_le_bound _ hMhx fun v ↦ by
        simpa [Real.norm_eq_abs] using (h_dh_bd t₂ x (hBall_sub hx)).2 v
    simpa only [Real.norm_eq_abs] using
      (convex_closedBall z r₀).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbd hx₁ hx₂
  have h2 : |h t₂ x₁ - h t₁ x₁| ≤ Mht * |t₂ - t₁| := by
    have hderiv : ∀ t ∈ Set.univ,
        HasDerivWithinAt (fun u ↦ h u x₁) (dh (t, x₁) (1, 0)) Set.univ t := fun t _ ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ (u, x₁)) ((1 : ℝ), (0 : E)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x₁)
      exact ((hh_diff (t, x₁) ⟨Set.mem_univ t, hB_sub (hBall_sub hx₁)⟩).comp_hasDerivAt
        t hp).hasDerivWithinAt
    have hbd : ∀ t ∈ Set.univ, ‖dh (t, x₁) (1, 0)‖ ≤ Mht := fun t _ ↦ by
      rw [Real.norm_eq_abs]; exact (h_dh_bd t x₁ (hBall_sub hx₁)).1
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbd (Set.mem_univ t₁) (Set.mem_univ t₂)
  simpa only [show (h t₂ x₂ - h t₂ x₁) + (h t₂ x₁ - h t₁ x₁) = h t₂ x₂ - h t₁ x₁ by ring,
    add_comm (Mhx * ‖x₂ - x₁‖)] using
    (abs_add_le (h t₂ x₂ - h t₂ x₁) (h t₂ x₁ - h t₁ x₁)).trans (add_le_add h1 h2)

private lemma step_crossing_analysis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D B : Set E} {h : ℝ → E → ℝ} {dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ}
    {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E}
    {r₀ ε₁ δ₀ c MF MR Mht Mhx t₀ T ε : ℝ} {z x_k : E} {t_k : ℝ} {y : ℝ → E}
    (hB_sub : B ⊆ D) (hBall_sub : Metric.closedBall z r₀ ⊆ B)
    (hh_diff : ∀ p ∈ Set.univ ×ˢ D, HasFDerivAt (Function.uncurry h) (dh p) p)
    (h_dh_bd : ∀ t : ℝ, ∀ x ∈ B, |dh (t, x) (1, 0)| ≤ Mht ∧
      ∀ v : E, |dh (t, x) (0, v)| ≤ Mhx * ‖v‖)
    (h_trans : ∀ t : ℝ, ∀ x ∈ B, |h t x| ≤ 2 * δ₀ → c ≤ |dh (t, x) (1, 0)|)
    (hdh_cont : ContinuousOn dh (Set.univ ×ˢ D))
    (hF_bd : ∀ t : ℝ, ∀ x ∈ B, ‖F₁ t x‖ ≤ MF ∧ ‖F₂ t x‖ ≤ MF)
    (hR_bd : ∀ ε ∈ Set.Ioo (-ε₁) ε₁, ∀ t : ℝ, ∀ x ∈ B, ‖R₁ ε t x‖ ≤ MR ∧ ‖R₂ ε t x‖ ≤ MR)
    (hδ₀ : 0 < δ₀) (hc : 0 < c) (hMF : 0 ≤ MF) (hMR : 0 ≤ MR) (hMht : 0 ≤ Mht) (hMhx : 0 ≤ Mhx)
    (hε : |ε| < ε₁) (hε_trans : Mhx * (MF + ε₁ * MR) * |ε| ≤ c / 2)
    (ht_lt : t_k < t₀ + T) (hy_k : y t_k = x_k)
    (hy_cont : ContinuousOn y (Set.Icc t_k (t₀ + T)))
    (hy_ball : ∀ t ∈ Set.Icc t_k (t₀ + T), y t ∈ Metric.closedBall z r₀)
    (hy_int : ∀ t₁ ∈ Set.Icc t_k (t₀ + T), ∀ t₂ ∈ Set.Icc t_k (t₀ + T),
      y t₂ - y t₁ = ∫ s in t₁..t₂, zoneRHS F₁ F₂ R₁ R₂ (nextZone h dh t_k x_k) ε s (y s))
    (hy_deriv : ∀ t ∈ Set.Icc t_k (t₀ + T),
      HasDerivWithinAt y (zoneRHS F₁ F₂ R₁ R₂ (nextZone h dh t_k x_k) ε t (y t))
        (Set.Icc t_k (t₀ + T)) t) :
    let σ := nextZone h dh t_k x_k
    let min_gap := (2 * δ₀) / (Mht + Mhx * ε₁ * (MF + ε₁ * MR) + 1)
    (h t_k x_k = 0 → ∀ t ∈ Set.Ioc t_k (min (t₀ + T) (t_k + min_gap)),
      if σ then 0 < h t (y t) else h t (y t) < 0) ∧
    ∃ τ ∈ Set.Ioc t_k (t₀ + T),
      (∀ t ∈ Set.Ioo t_k τ, if σ then 0 < h t (y t) else h t (y t) < 0) ∧
      (τ < t₀ + T → h τ (y τ) = 0) ∧
      (h t_k x_k = 0 → min (t₀ + T) (t_k + min_gap) ≤ τ) := by
  dsimp only
  let CG : ℝ := MF + ε₁ * MR
  let Mh : ℝ := Mht + Mhx * ε₁ * CG + 1
  let min_gap : ℝ := (2 * δ₀) / Mh
  let σ : Bool := nextZone h dh t_k x_k
  have hε₁_nn : 0 ≤ ε₁ := (abs_nonneg ε).trans hε.le
  have hCG_nn : 0 ≤ CG := by positivity
  have hMh_pos : 0 < Mh := by positivity
  have hgap_pos : 0 < min_gap := by positivity
  have hh_c : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ D) :=
    fun p hp ↦ (hh_diff p hp).continuousAt.continuousWithinAt
  have hh_cont_y : ContinuousOn (fun t ↦ h t (y t)) (Set.Icc t_k (t₀ + T)) :=
    hh_c.comp (continuousOn_id.prodMk hy_cont) fun t ht ↦
      ⟨Set.mem_univ t, hB_sub (hBall_sub (hy_ball t ht))⟩
  have hh_lip : ∀ t₁ ∈ Set.Icc t_k (t₀ + T), ∀ t₂ ∈ Set.Icc t_k (t₀ + T),
      |h t₂ (y t₂) - h t₁ (y t₁)| ≤ Mh * |t₂ - t₁| := fun t₁ ht₁ t₂ ht₂ ↦ by
    have h1 := h_lipschitz_along_ball (t₁ := t₁) (t₂ := t₂) hMhx hB_sub hBall_sub hh_diff h_dh_bd
      (hy_ball t₁ ht₁) (hy_ball t₂ ht₂)
    have h2 : ‖y t₂ - y t₁‖ ≤ |ε| * CG * |t₂ - t₁| := by
      rw [hy_int t₁ ht₁ t₂ ht₂]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ zoneRHS_norm_le
        hF_bd hR_bd hε (hBall_sub (hy_ball s (Set.uIcc_subset_Icc ht₁ ht₂
          (Set.uIoc_subset_uIcc hs)))) σ
    have h3 : Mhx * ‖y t₂ - y t₁‖ ≤ Mhx * (ε₁ * CG * |t₂ - t₁|) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hε.le hCG_nn) (abs_nonneg _))) hMhx
    linarith [show Mh * |t₂ - t₁| = (Mht + Mhx * ε₁ * CG + 1) * |t₂ - t₁| by rfl,
      show 0 ≤ |t₂ - t₁| from abs_nonneg _]
  have hzero_case : h t_k x_k = 0 → ∀ t ∈ Set.Ioc t_k (min (t₀ + T) (t_k + min_gap)),
      if σ then 0 < h t (y t) else h t (y t) < 0 := by
    intro hxk0
    let t_lim := min (t₀ + T) (t_k + min_gap)
    have ht_lim_le : t_lim ≤ t₀ + T := min_le_left _ _
    have ht_lim_gap : t_lim ≤ t_k + min_gap := min_le_right _ _
    have ht_k_le_lim : t_k ≤ t_lim := le_min ht_lt.le (by linarith)
    have hIcc_sub : Set.Icc t_k t_lim ⊆ Set.Icc t_k (t₀ + T) := Set.Icc_subset_Icc_right ht_lim_le
    have hc_bd : ∀ t ∈ Set.Icc t_k t_lim, c ≤ |dh (t, y t) (1, 0)| := fun t ht ↦ by
      refine h_trans t (y t) (hBall_sub (hy_ball t (hIcc_sub ht))) ?_
      have h1 := hh_lip t_k ⟨le_rfl, ht_lt.le⟩ t (hIcc_sub ht)
      rw [hy_k, hxk0, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht.1)] at h1
      calc |h t (y t)| ≤ Mh * (t - t_k) := h1
        _ ≤ Mh * min_gap := mul_le_mul_of_nonneg_left (by linarith [ht.2, ht_lim_gap]) hMh_pos.le
        _ = 2 * δ₀ := by dsimp [min_gap]; field_simp [hMh_pos.ne']
    have hdh_cont_lim : ContinuousOn (fun t ↦ dh (t, y t) (1, 0)) (Set.Icc t_k t_lim) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).continuous.comp_continuousOn
        (hdh_cont.comp (continuousOn_id.prodMk (hy_cont.mono hIcc_sub)) fun t ht ↦
          ⟨Set.mem_univ t, hB_sub (hBall_sub (hy_ball t (hIcc_sub ht)))⟩)
    let sgn : ℝ := if 0 < dh (t_k, x_k) (1, 0) then 1 else -1
    have hsgn_dh : ∀ t ∈ Set.Icc t_k t_lim, c ≤ sgn * dh (t, y t) (1, 0) := fun t ht ↦ by
      have hck := hc_bd t_k ⟨le_rfl, ht_k_le_lim⟩; rw [hy_k] at hck
      have hsgn_tk : c ≤ sgn * dh (t_k, y t_k) (1, 0) := by
        rw [hy_k]; dsimp only [sgn]; split_ifs with hp
        · simpa [abs_of_pos hp] using hck
        · rw [neg_one_mul]; simpa [abs_of_nonpos (not_lt.mp hp)] using hck
      by_contra hlt; push Not at hlt
      let φ : ℝ → ℝ := fun u ↦ sgn * dh (u, y u) (1, 0)
      have hbd_eq : ∀ u, |φ u| = |dh (u, y u) (1, 0)| := fun u ↦ by
        dsimp only [φ, sgn]; split_ifs <;> simp
      have hφ_t : φ t ≤ -c := by
        rcases abs_cases (φ t) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hc_bd t ht, hbd_eq t]
      have hφ_cont : ContinuousOn φ (Set.Icc t_k t) :=
        (continuousOn_const (c := sgn)).mul (hdh_cont_lim.mono (Set.Icc_subset_Icc_right ht.2))
      have hmem0 : (0 : ℝ) ∈ Set.Icc (φ t) (φ t_k) := ⟨by linarith, by linarith⟩
      obtain ⟨s, hs_m, hs0⟩ := intermediate_value_Icc' ht.1 hφ_cont hmem0
      have hcs := hc_bd s ⟨hs_m.1, hs_m.2.trans ht.2⟩
      rw [← hbd_eq s, hs0, abs_zero] at hcs; linarith
    have hmono : MonotoneOn (fun u ↦ sgn * h u (y u) - (c / 2) * (u - t_k))
        (Set.Icc t_k t_lim) := by
      let f' : ℝ → ℝ := fun t ↦ sgn * (dh (t, y t) (1, 0) +
        dh (t, y t) (0, zoneRHS F₁ F₂ R₁ R₂ σ ε t (y t))) - c / 2
      have hlin : ∀ t ∈ interior (Set.Icc t_k t_lim), HasDerivWithinAt
          (fun u ↦ sgn * h u (y u) - (c / 2) * (u - t_k)) (f' t)
          (interior (Set.Icc t_k t_lim)) t := fun t ht ↦ by
        have ht_cc := interior_subset ht
        have hd := h_along_curve_deriv hh_diff (hB_sub (hBall_sub (hy_ball t (hIcc_sub ht_cc))))
          ((hy_deriv t (hIcc_sub ht_cc)).mono (interior_subset.trans hIcc_sub))
        have hsp : ((1 : ℝ), zoneRHS F₁ F₂ R₁ R₂ σ ε t (y t)) =
            ((1 : ℝ), (0 : E)) + ((0 : ℝ), zoneRHS F₁ F₂ R₁ R₂ σ ε t (y t)) := by ext <;> simp
        rw [hsp, map_add] at hd
        have hd_t := ((hasDerivWithinAt_id t
          (interior (Set.Icc t_k t_lim))).sub_const t_k).const_mul (c / 2)
        rw [mul_one] at hd_t
        exact (hd.const_mul sgn).sub hd_t
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t_k t_lim)
        ((continuousOn_const.mul (hh_cont_y.mono hIcc_sub)).sub
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))) hlin fun t ht ↦ ?_
      have ht_cc := interior_subset ht
      have herr : |dh (t, y t) (0, zoneRHS F₁ F₂ R₁ R₂ σ ε t (y t))| ≤ c / 2 := by
        have h1 := (h_dh_bd t (y t) (hBall_sub (hy_ball t (hIcc_sub ht_cc)))).2
          (zoneRHS F₁ F₂ R₁ R₂ σ ε t (y t))
        have h2 := zoneRHS_norm_le hF_bd hR_bd hε (t := t)
          (hBall_sub (hy_ball t (hIcc_sub ht_cc))) σ
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 hMhx).trans (by linarith [hε_trans]))
      have hA := hsgn_dh t ht_cc; have hB := abs_le.mp herr
      dsimp only [f', sgn] at hA ⊢; split_ifs at hA ⊢ <;> linarith
    intro t ht
    have hm := hmono ⟨le_rfl, ht_k_le_lim⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
    dsimp only at hm; rw [hy_k, hxk0, mul_zero, sub_self, mul_zero, sub_zero] at hm
    have hct : 0 < c / 2 * (t - t_k) := mul_pos (half_pos hc) (sub_pos.mpr ht.1)
    have hpos_sgn : 0 < sgn * h t (y t) := by linarith
    rw [show σ = @decide (0 < dh (t_k, x_k) (1, 0)) (Classical.propDecidable _) by
      simp [σ, nextZone, hxk0]]
    by_cases hdp : 0 < dh (t_k, x_k) (1, 0)
    · rw [show sgn = 1 by simp [sgn, hdp], one_mul] at hpos_sgn; simpa [hdp] using hpos_sgn
    · rw [show sgn = -1 by simp [sgn, hdp]] at hpos_sgn
      simpa [hdp] using show h t (y t) < 0 by linarith
  refine ⟨hzero_case, ?_⟩
  let S_zero : Set ℝ := {t ∈ Set.Ioc t_k (t₀ + T) | h t (y t) = 0}
  have hS_step : ∃ α ∈ Set.Ioc 0 (t₀ + T - t_k),
      (∀ t ∈ Set.Ioc t_k (t_k + α), if σ then 0 < h t (y t) else h t (y t) < 0) ∧
      (h t_k x_k = 0 → α = min (t₀ + T - t_k) min_gap) := by
    by_cases hxk0 : h t_k x_k = 0
    · refine ⟨min (t₀ + T - t_k) min_gap, ⟨lt_min (sub_pos.mpr ht_lt) hgap_pos, min_le_left _ _⟩,
        fun t ht ↦ hzero_case hxk0 t ⟨ht.1, le_min
          (by linarith [ht.2, min_le_left (t₀ + T - t_k) min_gap])
          (by linarith [ht.2, min_le_right (t₀ + T - t_k) min_gap])⟩, fun _ ↦ rfl⟩
    · have hxk_sgn : if σ then 0 < h t_k (y t_k) else h t_k (y t_k) < 0 := by
        rw [hy_k]; rcases lt_or_gt_of_ne hxk0 with hn | hp
        · have hσf : σ = false := by simp [σ, nextZone, not_lt.mpr hn.le, hn]
          simpa [hσf] using hn
        · have hσt : σ = true := by simp [σ, nextZone, hp]
          simpa [hσt] using hp
      obtain ⟨δ_t, hδ_t, hball⟩ := (Metric.continuousWithinAt_iff.mp
        (hh_cont_y t_k ⟨le_rfl, ht_lt.le⟩)) (|h t_k (y t_k)| / 2)
        (half_pos (abs_pos.mpr (hy_k ▸ hxk0)))
      refine ⟨min (t₀ + T - t_k) (δ_t / 2),
        ⟨lt_min (sub_pos.mpr ht_lt) (half_pos hδ_t), min_le_left _ _⟩,
        fun t ht ↦ ?_, fun h0 ↦ absurd h0 hxk0⟩
      have hdiff := hball ⟨ht.1.le, by linarith [ht.2, min_le_left (t₀ + T - t_k) (δ_t / 2)]⟩
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
            exact lt_of_le_of_lt (by linarith [ht.2, min_le_right (t₀ + T - t_k) (δ_t / 2)])
              (half_lt_self hδ_t))
      rw [Real.dist_eq] at hdiff
      cases hσ_val : σ
      · simp only [hσ_val, Bool.false_eq_true, ↓reduceIte] at hxk_sgn ⊢
        rw [abs_of_neg hxk_sgn] at hdiff; linarith [(abs_lt.mp hdiff).2]
      · simp only [hσ_val, ↓reduceIte] at hxk_sgn ⊢
        rw [abs_of_pos hxk_sgn] at hdiff; linarith [(abs_lt.mp hdiff).1]
  obtain ⟨α, hα_mem, hα_sgn, hα_zero⟩ := hS_step
  have hsgn_pt : ∀ {u t : ℝ}, t_k < u → u ≤ t₀ + T → t ∈ Set.Ioc t_k u →
      (∀ s ∈ Set.Ioc t_k t, h s (y s) ≠ 0) → if σ then 0 < h t (y t) else h t (y t) < 0 := by
    intro u t hu1 hu2 ht hne
    let p : ℝ := min (t_k + α / 2) ((t_k + t) / 2)
    have hp_lo : t_k < p := lt_min (by linarith [hα_mem.1]) (by linarith [ht.1])
    have hp_le_t : p ≤ t := (min_le_right _ _).trans (by linarith [ht.1])
    have hp_sgn := hα_sgn p ⟨hp_lo, (min_le_left _ _).trans (by linarith [hα_mem.1])⟩
    have hIcc_pt : Set.Icc p t ⊆ Set.Icc t_k (t₀ + T) := fun s hs ↦
      ⟨hp_lo.le.trans hs.1, hs.2.trans (ht.2.trans hu2)⟩
    have hsub_oc : Set.Icc p t ⊆ Set.Ioc t_k t := fun s hs ↦ ⟨lt_of_lt_of_le hp_lo hs.1, hs.2⟩
    cases hσ_val : σ
    · simp only [hσ_val, Bool.false_eq_true, ↓reduceIte] at hp_sgn ⊢
      by_contra hge; push Not at hge
      obtain ⟨s, hs, hs0⟩ :=
        intermediate_value_Icc hp_le_t (hh_cont_y.mono hIcc_pt) ⟨hp_sgn.le, hge⟩
      exact hne s (hsub_oc hs) hs0
    · simp only [hσ_val, ↓reduceIte] at hp_sgn ⊢
      by_contra hle; push Not at hle
      obtain ⟨s, hs, hs0⟩ :=
        intermediate_value_Icc' hp_le_t (hh_cont_y.mono hIcc_pt) ⟨hle, hp_sgn.le⟩
      exact hne s (hsub_oc hs) hs0
  by_cases hS_empty : S_zero = ∅
  · refine ⟨t₀ + T, ⟨ht_lt, le_rfl⟩, fun t ht ↦ hsgn_pt ht_lt le_rfl ⟨ht.1, ht.2.le⟩
        fun s hs hs0 ↦ ?_, fun hlt ↦ (lt_irrefl _ hlt).elim, fun _ ↦ min_le_left _ _⟩
    have hs_S : s ∈ S_zero := ⟨⟨hs.1, hs.2.trans ht.2.le⟩, hs0⟩; rw [hS_empty] at hs_S; exact hs_S
  · replace hS_empty : S_zero.Nonempty := Set.nonempty_iff_ne_empty.mpr hS_empty
    have hS_sub : S_zero ⊆ Set.Icc (t_k + α) (t₀ + T) := fun t ht ↦ ⟨by
      by_contra hlt_α; push Not at hlt_α
      have hsgn := hα_sgn t ⟨ht.1.1, hlt_α.le⟩
      cases hσ_val : σ <;> simp only [hσ_val, Bool.false_eq_true, ↓reduceIte] at hsgn
      · exact hsgn.ne ht.2
      · exact hsgn.ne' ht.2, ht.1.2⟩
    have hS_closed : IsClosed S_zero := by
      have heq : S_zero = {t ∈ Set.Icc (t_k + α) (t₀ + T) | h t (y t) = 0} := by
        ext t; exact ⟨fun ht ↦ ⟨hS_sub ht, ht.2⟩,
          fun ht ↦ ⟨⟨lt_of_lt_of_le (by linarith [hα_mem.1]) ht.1.1, ht.1.2⟩, ht.2⟩⟩
      rw [heq]
      exact (hh_cont_y.mono (Set.Icc_subset_Icc_left
        (by linarith [hα_mem.1]))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    let τ := sInf S_zero; have hS_bdd : BddBelow S_zero := ⟨t_k + α, fun _ ht ↦ (hS_sub ht).1⟩
    have hτ_mem : τ ∈ S_zero := hS_closed.csInf_mem hS_empty hS_bdd
    refine ⟨τ, hτ_mem.1, fun t ht ↦ hsgn_pt hτ_mem.1.1 hτ_mem.1.2 ⟨ht.1, ht.2.le⟩
        fun s hs hs0 ↦ ?_, fun _ ↦ hτ_mem.2, fun hxk0 ↦ ?_⟩
    · exact (not_le_of_gt (lt_of_le_of_lt hs.2 ht.2))
        (csInf_le hS_bdd ⟨⟨hs.1, (hs.2.trans ht.2.le).trans hτ_mem.1.2⟩, hs0⟩)
    · have hle_τ := (hS_sub hτ_mem).1; rw [hα_zero hxk0] at hle_τ
      have hmin_le : min (t₀ + T) (t_k + min_gap) ≤ t_k + min (t₀ + T - t_k) min_gap := by
        rcases le_total (t₀ + T - t_k) min_gap with h1 | h1 <;>
          [rw [min_eq_left h1]; rw [min_eq_right h1]] <;>
          linarith [min_le_left (t₀ + T) (t_k + min_gap), min_le_right (t₀ + T) (t_k + min_gap)]
      exact hmin_le.trans hle_τ

private lemma integral_effective_eq_zone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E → ℝ} {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E}
    {ε a b t₁ t₂ : ℝ} {x : ℝ → E} {σ : Bool}
    (h12 : t₁ ∈ Set.Icc a b) (h22 : t₂ ∈ Set.Icc a b)
    (hsgn : ∀ s ∈ Set.Ioo a b, if σ then 0 < h s (x s) else h s (x s) < 0) :
    ∫ s in t₁..t₂, zoneRHS F₁ F₂ R₁ R₂ σ ε s (x s) =
      ∫ s in t₁..t₂, effectiveRHS h F₁ F₂ R₁ R₂ ε s (x s) := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [((Set.finite_singleton b).insert a).countable.ae_notMem volume] with s hnot hm
  have hs_cc : s ∈ Set.Icc a b := Set.uIcc_subset_Icc h12 h22 (Set.uIoc_subset_uIcc hm)
  exact (effectiveRHS_eq_zoneRHS (hsgn s ⟨lt_of_le_of_ne hs_cc.1 (fun he ↦ hnot (by simp [he])),
    lt_of_le_of_ne hs_cc.2 (fun he ↦ hnot (by simp [he]))⟩)).symm

/-- **Piecewise Picard–Lindelöf forward flow on $[t_0, t_0 + T]$**: for any initial point
$z \in \overline{C}$ and sufficiently small $|\varepsilon|$, constructs the piecewise crossing
trajectory $x$ on $[t_0, t_0 + T]$ starting at $x(t_0) = z$, staying within
$|\varepsilon| C_G (t - t_0)$ of $z$, satisfying the integral equation everywhere, the smooth ODE
off crossings, and positive uniform crossing-time separation $\ge \text{min\_gap} > 0$. -/
theorem exists_discontinuous_forward_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D C B : Set E} {h : ℝ → E → ℝ}
    {dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ} {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E}
    {r₀ ε₁ εdom δ₀ c MF MR Mht Mhx : ℝ} {KF KR : ℝ≥0}
    (hB_sub : B ⊆ D) (hBall_sub : ∀ z ∈ closure C, Metric.closedBall z r₀ ⊆ B)
    (hh_diff : ∀ p ∈ Set.univ ×ˢ D, HasFDerivAt (Function.uncurry h) (dh p) p)
    (hdh_cont : ContinuousOn dh (Set.univ ×ˢ D))
    (hF₁_cont : ContinuousOn (Function.uncurry F₁) (Set.univ ×ˢ D))
    (hF₂_cont : ContinuousOn (Function.uncurry F₂) (Set.univ ×ˢ D))
    (hR₁_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₁ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hR₂_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₂ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hF_bd : ∀ t : ℝ, ∀ x ∈ B, ‖F₁ t x‖ ≤ MF ∧ ‖F₂ t x‖ ≤ MF)
    (hR_bd : ∀ ε ∈ Set.Ioo (-ε₁) ε₁, ∀ t : ℝ, ∀ x ∈ B, ‖R₁ ε t x‖ ≤ MR ∧ ‖R₂ ε t x‖ ≤ MR)
    (h_dh_bd : ∀ t : ℝ, ∀ x ∈ B, |dh (t, x) (1, 0)| ≤ Mht ∧
      ∀ v : E, |dh (t, x) (0, v)| ≤ Mhx * ‖v‖)
    (h_trans : ∀ t : ℝ, ∀ x ∈ B, |h t x| ≤ 2 * δ₀ → c ≤ |dh (t, x) (1, 0)|)
    (hF_lip : ∀ z ∈ closure C, ∀ t : ℝ,
      LipschitzOnWith KF (F₁ t) (Metric.closedBall z r₀) ∧
      LipschitzOnWith KF (F₂ t) (Metric.closedBall z r₀))
    (hR_lip : ∀ ε ∈ Set.Ioo (-ε₁) ε₁, ∀ z ∈ closure C, ∀ t : ℝ,
      LipschitzOnWith KR (R₁ ε t) (Metric.closedBall z r₀) ∧
      LipschitzOnWith KR (R₂ ε t) (Metric.closedBall z r₀))
    (hr₀ : 0 < r₀) (hε₁_lt : ε₁ < εdom) (hδ₀ : 0 < δ₀) (hc : 0 < c)
    (hMF : 0 ≤ MF) (hMR : 0 ≤ MR) (hMht : 0 ≤ Mht) (hMhx : 0 ≤ Mhx)
    {t₀ T ε : ℝ} {z : E} (hT : 0 < T) (hz : z ∈ closure C)
    (hε : |ε| < ε₁) (hε_trans : Mhx * (MF + ε₁ * MR) * |ε| ≤ c / 2)
    (hε_ball : |ε| * (MF + ε₁ * MR) * T ≤ r₀) :
    let CG := MF + ε₁ * MR
    let min_gap := (2 * δ₀) / (Mht + Mhx * ε₁ * CG + 1)
    ∃ x : ℝ → E,
      x t₀ = z ∧ ContinuousOn x (Set.Icc t₀ (t₀ + T)) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + T), ‖x t - z‖ ≤ |ε| * CG * (t - t₀)) ∧
      (∀ t₁ ∈ Set.Icc t₀ (t₀ + T), ∀ t₂ ∈ Set.Icc t₀ (t₀ + T),
        x t₂ - x t₁ = ∫ s in t₁..t₂,
          (ε • piecewiseSwitchingFn h F₁ F₂ s (x s) +
            ε ^ 2 • piecewiseSwitchingRem h R₁ R₂ ε s (x s))) ∧
      (∀ t ∈ Set.Ico t₀ (t₀ + T), h t (x t) ≠ 0 →
        HasDerivWithinAt x (ε • piecewiseSwitchingFn h F₁ F₂ t (x t) +
          ε ^ 2 • piecewiseSwitchingRem h R₁ R₂ ε t (x t)) (Set.Ici t) t) ∧
      (∀ τ₁ ∈ Set.Icc t₀ (t₀ + T), ∀ τ₂ ∈ Set.Icc t₀ (t₀ + T),
        h τ₁ (x τ₁) = 0 → h τ₂ (x τ₂) = 0 → τ₁ < τ₂ → min_gap ≤ τ₂ - τ₁) := by
  dsimp only
  let CG : ℝ := MF + ε₁ * MR; let Mh : ℝ := Mht + Mhx * ε₁ * CG + 1
  let min_gap : ℝ := (2 * δ₀) / Mh
  have hε₁_nn : 0 ≤ ε₁ := (abs_nonneg ε).trans hε.le; have hCG_nn : 0 ≤ CG := by positivity
  have hMh_pos : 0 < Mh := by positivity
  have hgap_pos : 0 < min_gap := by positivity
  have hh_c : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ D) :=
    fun p hp ↦ (hh_diff p hp).continuousAt.continuousWithinAt
  have hseg : ∀ (n : ℕ) (t_k : ℝ) (x_k : E), t₀ ≤ t_k → t_k ≤ t₀ + T →
      ‖x_k - z‖ ≤ |ε| * CG * (t_k - t₀) →
      (h t_k x_k = 0 → t₀ + T - t_k < (n : ℝ) * min_gap) →
      (h t_k x_k ≠ 0 → t₀ + T - t_k < ((n - 1 : ℕ) : ℝ) * min_gap ∧ 1 ≤ n) →
      ∃ x : ℝ → E, x t_k = x_k ∧ ContinuousOn x (Set.Icc t_k (t₀ + T)) ∧
        (∀ t ∈ Set.Icc t_k (t₀ + T), ‖x t - z‖ ≤ |ε| * CG * (t - t₀)) ∧
        (∀ t₁ ∈ Set.Icc t_k (t₀ + T), ∀ t₂ ∈ Set.Icc t_k (t₀ + T),
          x t₂ - x t₁ = ∫ s in t₁..t₂, effectiveRHS h F₁ F₂ R₁ R₂ ε s (x s)) ∧
        (∀ t ∈ Set.Ico t_k (t₀ + T), h t (x t) ≠ 0 →
          HasDerivWithinAt x (effectiveRHS h F₁ F₂ R₁ R₂ ε t (x t)) (Set.Ici t) t) ∧
        (∀ τ₁ ∈ Set.Icc t_k (t₀ + T), ∀ τ₂ ∈ Set.Icc t_k (t₀ + T),
          h τ₁ (x τ₁) = 0 → h τ₂ (x τ₂) = 0 → τ₁ < τ₂ → min_gap ≤ τ₂ - τ₁) := by
    intro n; induction n with
    | zero =>
        intro t_k x_k _ _ _ hz0 hnz0
        by_cases h0 : h t_k x_k = 0
        · have hlt := hz0 h0; simp only [Nat.cast_zero, zero_mul] at hlt; linarith
        · exact absurd (hnz0 h0).2 (by omega)
    | succ n ih =>
        intro t_k x_k ht_lo ht_hi hx_k hfuel0 hfuelnz
        by_cases ht_eq : t_k = t₀ + T
        · subst ht_eq
          refine ⟨fun _ ↦ x_k, rfl, continuousOn_const,
            fun t ht ↦ by simpa [le_antisymm ht.2 ht.1] using hx_k,
            fun t₁ ht₁ t₂ ht₂ ↦ by simp [le_antisymm ht₁.2 ht₁.1, le_antisymm ht₂.2 ht₂.1],
            fun t ht ↦ (not_lt_of_ge ht.1 ht.2).elim,
            fun τ₁ hτ₁ τ₂ hτ₂ _ _ _ ↦ by linarith [hτ₁.1, hτ₁.2, hτ₂.1, hτ₂.2]⟩
        have ht_lt : t_k < t₀ + T := lt_of_le_of_ne ht_hi ht_eq
        let σ : Bool := nextZone h dh t_k x_k
        obtain ⟨y, hy_k, hy_cont, _, hy_bd_z, hy_deriv, hy_int⟩ := smooth_zone_sol hε₁_lt hMF hMR
          hB_sub hBall_sub hF₁_cont hF₂_cont hR₁_cont hR₂_cont hF_bd hR_bd hF_lip hR_lip
          hr₀ hz hε ht_lo ht_hi hx_k hε_ball σ
        have hy_ball : ∀ t ∈ Set.Icc t_k (t₀ + T), y t ∈ Metric.closedBall z r₀ := fun t ht ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact (hy_bd_z t ht).trans ((mul_le_mul_of_nonneg_left (by linarith [ht.2])
            (mul_nonneg (abs_nonneg _) hCG_nn)).trans hε_ball)
        obtain ⟨hzero_case, τ, hτ_mem, hτ_oo, hτ_zero, hτ_gap⟩ :=
          step_crossing_analysis hB_sub (hBall_sub z hz) hh_diff h_dh_bd h_trans hdh_cont
            hF_bd hR_bd hδ₀ hc hMF hMR hMht hMhx hε hε_trans ht_lt hy_k hy_cont hy_ball
            hy_int hy_deriv
        have hsgn_ne : ∀ t ∈ Set.Ioo t_k τ, h t (y t) ≠ 0 := fun t ht h0 ↦ by
          have hs := hτ_oo t ht
          by_cases hσ : nextZone h dh t_k x_k = true <;> simp [hσ] at hs <;> linarith
        have hzone_at_tk : ∀ hne : h t_k x_k ≠ 0,
            effectiveRHS h F₁ F₂ R₁ R₂ ε t_k x_k = zoneRHS F₁ F₂ R₁ R₂ σ ε t_k x_k := fun hne ↦ by
          rcases lt_or_gt_of_ne hne with hn | hp
          · have hσf : σ = false := by simp [σ, nextZone, not_lt.mpr hn.le, hn]
            exact effectiveRHS_eq_zoneRHS (by simpa [hσf] using hn)
          · have hσt : σ = true := by simp [σ, nextZone, hp]
            exact effectiveRHS_eq_zoneRHS (by simpa [hσt] using hp)
        by_cases hτ_eq : τ = t₀ + T
        · subst hτ_eq
          refine ⟨y, hy_k, hy_cont, hy_bd_z,
            fun t₁ ht₁ t₂ ht₂ ↦ (hy_int t₁ ht₁ t₂ ht₂).trans
              (integral_effective_eq_zone ht₁ ht₂ hτ_oo),
            fun t ht hne ↦ ?_, fun τ₁ hτ₁ τ₂ hτ₂ h01 h02 hlt12 ↦ ?_⟩
          · have hd := hasDerivWithinAt_Ico_of_Icc ht (hy_deriv t ⟨ht.1, ht.2.le⟩)
            by_cases htk : t = t_k
            · subst htk; rw [hy_k] at hne hd ⊢; rwa [hzone_at_tk hne]
            · rwa [effectiveRHS_eq_zoneRHS (σ := σ)
                (hτ_oo t ⟨lt_of_le_of_ne ht.1 (Ne.symm htk), ht.2⟩)]
          · have hτ₁_eq : τ₁ = t_k := by
              by_contra hne1
              exact hsgn_ne τ₁ ⟨lt_of_le_of_ne hτ₁.1 (Ne.symm hne1), lt_of_lt_of_le hlt12 hτ₂.2⟩ h01
            have hτ₂_eq : τ₂ = t₀ + T := by
              by_contra hne2
              exact hsgn_ne τ₂ ⟨lt_of_le_of_lt hτ₁.1 hlt12, lt_of_le_of_ne hτ₂.2 hne2⟩ h02
            rw [hτ₁_eq, hτ₂_eq]; by_contra hlt_gap; push Not at hlt_gap
            have hm := hzero_case (hy_k ▸ hτ₁_eq ▸ h01) (t₀ + T)
              ⟨ht_lt, le_min le_rfl (by linarith)⟩
            by_cases hσ : nextZone h dh t_k x_k = true <;>
              simp [hσ] at hm <;> exact absurd (hτ₂_eq ▸ h02) (by linarith)
        have hτ_lt : τ < t₀ + T := lt_of_le_of_ne hτ_mem.2 hτ_eq
        have hτ_0 : h τ (y τ) = 0 := hτ_zero hτ_lt
        have hfuel_τ0 : h τ (y τ) = 0 → t₀ + T - τ < (n : ℝ) * min_gap := fun _ ↦ by
          by_cases hxk0 : h t_k x_k = 0
          · have h1 := hfuel0 hxk0; have h2 := hτ_gap hxk0
            rcases min_cases (t₀ + T) (t_k + min_gap) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · linarith
            · rw [Nat.cast_succ] at h1; linarith
          · have h1 := (hfuelnz hxk0).1; simp only [Nat.add_sub_cancel] at h1; linarith [hτ_mem.1]
        obtain ⟨x_tail, hxt_τ, hxt_cont, hxt_bd, hxt_int, hxt_d, hxt_sep⟩ :=
          ih τ (y τ) (ht_lo.trans hτ_mem.1.le) hτ_mem.2 (hy_bd_z τ ⟨hτ_mem.1.le, hτ_mem.2⟩)
            hfuel_τ0 (fun hne ↦ absurd hτ_0 hne)
        let x : ℝ → E := fun t ↦ if t ≤ τ then y t else x_tail t
        have hx_eq_y : ∀ t ∈ Set.Icc t_k τ, x t = y t := fun t ht ↦ by simp [x, ht.2]
        have hx_eq_tail : ∀ t ∈ Set.Ici τ, x t = x_tail t := fun t ht ↦ by
          dsimp only [x]; split_ifs with hle <;> [rw [le_antisymm hle ht, hxt_τ]; rfl]
        have hx_cont : ContinuousOn x (Set.Icc t_k (t₀ + T)) := by
          rw [← Set.Icc_union_Icc_eq_Icc hτ_mem.1.le hτ_mem.2]
          exact ((hy_cont.mono (Set.Icc_subset_Icc_right hτ_mem.2)).congr hx_eq_y).union_of_isClosed
            (hxt_cont.congr fun t ht ↦ hx_eq_tail t ht.1) isClosed_Icc isClosed_Icc
        have hx_bd : ∀ t ∈ Set.Icc t_k (t₀ + T), ‖x t - z‖ ≤ |ε| * CG * (t - t₀) := fun t ht ↦ by
          dsimp only [x]; split_ifs with hle
          · exact hy_bd_z t ⟨ht.1, hle.trans hτ_mem.2⟩
          · exact hxt_bd t ⟨(not_le.mp hle).le, ht.2⟩
        have hx_mem_D : ∀ t ∈ Set.Icc t_k (t₀ + T), x t ∈ D := fun t ht ↦ hB_sub (hBall_sub z hz
          (by rw [Metric.mem_closedBall, dist_eq_norm]
              exact (hx_bd t ht).trans ((mul_le_mul_of_nonneg_left (by linarith [ht.2])
                (mul_nonneg (abs_nonneg _) hCG_nn)).trans hε_ball)))
        have hx_int_all : IntervalIntegrable (fun s ↦ effectiveRHS h F₁ F₂ R₁ R₂ ε s (x s))
            volume t_k (t₀ + T) :=
          ((intervalIntegrable_piecewiseSwitchingFn hh_c hF₁_cont hF₂_cont
            (by rwa [Set.uIcc_of_le ht_lt.le])
            fun s hs ↦ hx_mem_D s (Set.uIcc_of_le ht_lt.le ▸ hs)).smul ε).add
          ((intervalIntegrable_piecewiseSwitchingRem hh_c hR₁_cont hR₂_cont (lt_trans hε hε₁_lt)
            (by rwa [Set.uIcc_of_le ht_lt.le])
            fun s hs ↦ hx_mem_D s (Set.uIcc_of_le ht_lt.le ▸ hs)).smul (ε ^ 2))
        have hx_int_k : ∀ t ∈ Set.Icc t_k (t₀ + T),
            x t - x t_k = ∫ s in t_k..t, effectiveRHS h F₁ F₂ R₁ R₂ ε s (x s) := fun t ht ↦ by
          rw [hx_eq_y t_k ⟨le_rfl, hτ_mem.1.le⟩]
          have heq_y : ∀ {u} (hu : u ∈ Set.Icc t_k τ), y u - y t_k =
              ∫ s in t_k..u, effectiveRHS h F₁ F₂ R₁ R₂ ε s (x s) := fun {u} hu ↦ by
            rw [hy_int t_k ⟨le_rfl, ht_lt.le⟩ u ⟨hu.1, hu.2.trans hτ_mem.2⟩,
              integral_effective_eq_zone ⟨le_rfl, hτ_mem.1.le⟩ hu hτ_oo]
            exact intervalIntegral.integral_congr fun s hs ↦ congrArg
              (effectiveRHS h F₁ F₂ R₁ R₂ ε s) (hx_eq_y s (Set.uIcc_subset_Icc
                ⟨le_rfl, hτ_mem.1.le⟩ hu hs)).symm
          by_cases hle : t ≤ τ
          · rw [hx_eq_y t ⟨ht.1, hle⟩]; exact heq_y ⟨ht.1, hle⟩
          · have hτ_le_t : τ ≤ t := (not_le.mp hle).le
            rw [hx_eq_tail t hτ_le_t, show x_tail t - y t_k = (y τ - y t_k) + (x_tail t - y τ) by
              abel, heq_y ⟨hτ_mem.1.le, le_rfl⟩]
            have hp2 : x_tail t - y τ = ∫ s in τ..t, effectiveRHS h F₁ F₂ R₁ R₂ ε s (x s) := by
              rw [← hxt_τ, hxt_int τ ⟨le_rfl, hτ_mem.2⟩ t ⟨hτ_le_t, ht.2⟩]
              exact intervalIntegral.integral_congr fun s hs ↦ congrArg
                (effectiveRHS h F₁ F₂ R₁ R₂ ε s) (hx_eq_tail s (Set.uIcc_subset_Icc
                  ⟨le_rfl, hτ_mem.2⟩ ⟨hτ_le_t, ht.2⟩ hs).1).symm
            rw [hp2]
            exact intervalIntegral.integral_add_adjacent_intervals
              (hx_int_all.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc ⟨le_rfl, ht_lt.le⟩)
                (Set.Icc_subset_uIcc ⟨hτ_mem.1.le, hτ_mem.2⟩)))
              (hx_int_all.mono_set (Set.uIcc_subset_uIcc
                (Set.Icc_subset_uIcc ⟨hτ_mem.1.le, hτ_mem.2⟩) (Set.Icc_subset_uIcc ht)))
        refine ⟨x, by rw [hx_eq_y t_k ⟨le_rfl, hτ_mem.1.le⟩, hy_k], hx_cont, hx_bd, ?_, ?_, ?_⟩
        · intro t₁ ht₁ t₂ ht₂
          rw [show x t₂ - x t₁ = (x t₂ - x t_k) - (x t₁ - x t_k) by abel,
            hx_int_k t₂ ht₂, hx_int_k t₁ ht₁]
          exact intervalIntegral.integral_interval_sub_left
            (hx_int_all.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc ⟨le_rfl, ht_lt.le⟩)
              (Set.Icc_subset_uIcc ht₂)))
            (hx_int_all.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc ⟨le_rfl, ht_lt.le⟩)
              (Set.Icc_subset_uIcc ht₁)))
        · intro t ht hne
          rcases lt_trichotomy t τ with hlt | heq | hgt
          · have hev : x =ᶠ[𝓝[Set.Ici t] t] y := mem_nhdsWithin.mpr
              ⟨Set.Iio τ, isOpen_Iio, hlt, fun s hs ↦ hx_eq_y s ⟨ht.1.trans hs.2, hs.1.le⟩⟩
            have hxy : x t = y t := hx_eq_y t ⟨ht.1, hlt.le⟩; rw [hxy] at hne ⊢
            have hd := (hasDerivWithinAt_Ico_of_Icc ⟨ht.1, hlt.trans hτ_lt⟩
              (hy_deriv t ⟨ht.1, hlt.le.trans hτ_mem.2⟩)).congr_of_eventuallyEq hev hxy
            by_cases htk : t = t_k
            · subst htk; rw [hy_k] at hne hd ⊢; rwa [hzone_at_tk hne]
            · rwa [effectiveRHS_eq_zoneRHS (σ := σ)
                (hτ_oo t ⟨lt_of_le_of_ne ht.1 (Ne.symm htk), hlt⟩)]
          · exfalso; rw [heq, hx_eq_y τ ⟨hτ_mem.1.le, le_rfl⟩] at hne; exact hne hτ_0
          · have hev : x =ᶠ[𝓝[Set.Ici t] t] x_tail := Filter.eventually_of_mem
              self_mem_nhdsWithin fun s (hs : t ≤ s) ↦ hx_eq_tail s (hgt.le.trans hs)
            have hxt : x t = x_tail t := hx_eq_tail t hgt.le; rw [hxt] at hne ⊢
            exact (hxt_d t ⟨hgt.le, ht.2⟩ hne).congr_of_eventuallyEq hev hxt
        · intro τ₁ hτ₁ τ₂ hτ₂ h01 h02 hlt12
          by_cases hlt_τ : τ₁ < τ
          · have hτ₁_eq : τ₁ = t_k := by
              by_contra hne1
              exact hsgn_ne τ₁ ⟨lt_of_le_of_ne hτ₁.1 (Ne.symm hne1), hlt_τ⟩
                (hx_eq_y τ₁ ⟨hτ₁.1, hlt_τ.le⟩ ▸ h01)
            have hgap := hτ_gap (by rwa [← hy_k, ← hx_eq_y t_k ⟨le_rfl, hτ_mem.1.le⟩, ← hτ₁_eq])
            have hle_τ₂ : τ ≤ τ₂ := by
              by_contra hlt2; push Not at hlt2
              exact hsgn_ne τ₂ ⟨hτ₁_eq ▸ hlt12, hlt2⟩
                (hx_eq_y τ₂ ⟨hτ₁_eq ▸ hlt12.le, hlt2.le⟩ ▸ h02)
            rcases min_cases (t₀ + T) (t_k + min_gap) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · linarith [hτ₂.2]
            · dsimp only [min_gap] at hgap ⊢; linarith
          · have hle_τ₁ : τ ≤ τ₁ := not_lt.mp hlt_τ
            exact hxt_sep τ₁ ⟨hle_τ₁, hτ₁.2⟩ τ₂ ⟨hle_τ₁.trans hlt12.le, hτ₂.2⟩
              ((hx_eq_tail τ₁ hle_τ₁) ▸ h01)
              ((hx_eq_tail τ₂ (hle_τ₁.trans hlt12.le)) ▸ h02) hlt12
  obtain ⟨N, hN⟩ := exists_nat_gt (T / min_gap)
  have hN_lt : T < (N : ℝ) * min_gap := (div_lt_iff₀ hgap_pos).mp hN
  exact hseg (N + 1) t₀ z le_rfl (by linarith) (by simp)
    (fun _ ↦ by push_cast; linarith) (fun _ ↦ ⟨by simpa using hN_lt, by omega⟩)

/-- Recovers the right-hand zone ODE derivative on `[a, b)` whenever a curve satisfies the
discontinuous integral identity on `[a, b]` and `h t (x t)` maintains strict constant sign on
`(a, b)`. -/
theorem hasDerivWithinAt_of_integral_zone_sign {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {D : Set E} {h : ℝ → E → ℝ} {F₁ F₂ : ℝ → E → E}
    {R₁ R₂ : ℝ → ℝ → E → E} {εdom ε a b : ℝ} {x : ℝ → E} {σ : Bool}
    (hF₁_cont : ContinuousOn (Function.uncurry F₁) (Set.univ ×ˢ D))
    (hF₂_cont : ContinuousOn (Function.uncurry F₂) (Set.univ ×ˢ D))
    (hR₁_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₁ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hR₂_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₂ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hε : |ε| < εdom) (hab : a < b) (hx_cont : ContinuousOn x (Set.Icc a b))
    (hx_mem : ∀ t ∈ Set.Icc a b, x t ∈ D)
    (hx_int : ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b,
      x t₂ - x t₁ = ∫ s in t₁..t₂,
        (ε • piecewiseSwitchingFn h F₁ F₂ s (x s) +
          ε ^ 2 • piecewiseSwitchingRem h R₁ R₂ ε s (x s)))
    (hsgn : if σ then ∀ s ∈ Set.Ioo a b, 0 < h s (x s) else ∀ s ∈ Set.Ioo a b, h s (x s) < 0) :
    ∀ t ∈ Set.Ico a b,
      HasDerivWithinAt x
        (if σ then ε • F₁ t (x t) + ε ^ 2 • R₁ ε t (x t)
          else ε • F₂ t (x t) + ε ^ 2 • R₂ ε t (x t)) (Set.Ici t) t := by
  let g : ℝ → E := fun s ↦ zoneRHS F₁ F₂ R₁ R₂ σ ε s (x s)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (zoneRHS_continuousOn hF₁_cont hF₂_cont hR₁_cont hR₂_cont hε σ).comp
      (continuousOn_id.prodMk hx_cont) fun s hs ↦ ⟨Set.mem_univ s, hx_mem s hs⟩
  have hsgn' : ∀ s ∈ Set.Ioo a b, if σ then 0 < h s (x s) else h s (x s) < 0 := by
    cases σ <;> simpa using hsgn
  have hg_int : IntervalIntegrable g volume a b :=
    (hg_cont.mono (Set.uIcc_of_le hab.le).subset).intervalIntegrable
  have hx_eq : ∀ u ∈ Set.Icc a b, x u = x a + ∫ s in a..u, g s := fun u hu ↦ by
    have heq := integral_effective_eq_zone (h := h) (F₁ := F₁) (F₂ := F₂) (R₁ := R₁) (R₂ := R₂)
      (ε := ε) ⟨le_rfl, hab.le⟩ hu hsgn'
    simp only [effectiveRHS] at heq; rw [← hx_int a ⟨le_rfl, hab.le⟩ u hu] at heq
    calc x u = x a + (x u - x a) := by abel
      _ = x a + ∫ s in a..u, g s := by rw [heq]
  intro t ht
  have hint_at := hg_int.mono_set (Set.uIcc_subset_uIcc
    (Set.Icc_subset_uIcc ⟨le_rfl, hab.le⟩) (Set.Icc_subset_uIcc ⟨ht.1, ht.2.le⟩))
  have hmeas : StronglyMeasurableAtFilter g (𝓝[Set.Ioi t] t) :=
    ⟨Set.Ioo t b, Ioo_mem_nhdsGT ht.2, (hg_cont.mono
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_left ht.1))).aestronglyMeasurable
      measurableSet_Ioo⟩
  have hca : ContinuousWithinAt g (Set.Ioi t) t :=
    (hg_cont t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, ht.2, fun u hu ↦ ⟨ht.1.trans hu.2.le, hu.1.le⟩⟩)
  have hftc := (intervalIntegral.integral_hasDerivWithinAt_right
    hint_at (s := Set.Ici t) hmeas hca).const_add (x a)
  have hev : x =ᶠ[𝓝[Set.Ici t] t] fun u ↦ x a + ∫ s in a..u, g s := mem_nhdsWithin.mpr
    ⟨Set.Iio b, isOpen_Iio, ht.2, fun u hu ↦ hx_eq u ⟨ht.1.trans hu.2, hu.1.le⟩⟩
  have hd := hftc.congr_of_eventuallyEq hev (hx_eq t ⟨ht.1, ht.2.le⟩)
  dsimp only [g, zoneRHS] at hd; cases σ <;> exact hd

private def periodicExtendShift {E : Type*} (T t₀ : ℝ) (x : ℝ → E) (t : ℝ) : E :=
  x (t₀ + ((t - t₀) - T * ↑⌊(t - t₀) / T⌋))

private lemma periodicExtendShift_periodic {E : Type*} {T : ℝ} (hT : T ≠ 0) (t₀ : ℝ)
    (x : ℝ → E) (t : ℝ) :
    periodicExtendShift T t₀ x (t + T) = periodicExtendShift T t₀ x t := by
  unfold periodicExtendShift
  rw [show (t + T - t₀) / T = (t - t₀) / T + 1 by field_simp [hT]; ring,
    Int.floor_add_one, Int.cast_add, Int.cast_one]; congr 2; ring

private lemma periodicExtendShift_eq_of_Ico {E : Type*} {T : ℝ} (hT : 0 < T) (t₀ : ℝ)
    (x : ℝ → E) {t : ℝ} (ht : t ∈ Set.Ico t₀ (t₀ + T)) :
    periodicExtendShift T t₀ x t = x t := by
  unfold periodicExtendShift
  have hfl : ⌊(t - t₀) / T⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by simp [div_nonneg (sub_nonneg.mpr ht.1) hT.le],
     by rw [Int.cast_zero, zero_add]; exact (div_lt_one hT).mpr (by linarith [ht.2])⟩
  rw [hfl, Int.cast_zero, mul_zero, sub_zero, add_sub_cancel]

private lemma periodicExtendShift_continuous {E : Type*} [TopologicalSpace E] {T : ℝ}
    (hT : 0 < T) (t₀ : ℝ) {x : ℝ → E} (hcont : ContinuousOn x (Set.Icc t₀ (t₀ + T)))
    (hend : x (t₀ + T) = x t₀) :
    Continuous (periodicExtendShift T t₀ x) := by
  have hp : Function.Periodic (periodicExtendShift T t₀ x) T :=
    periodicExtendShift_periodic hT.ne' t₀ x
  have hIcc : ∀ m : ℤ,
      ContinuousOn (periodicExtendShift T t₀ x) (Set.Icc (t₀ + m * T) (t₀ + (m + 1) * T)) :=
    fun m ↦ (hcont.comp (continuousOn_id.sub (continuousOn_const (c := (m : ℝ) * T))) fun t ht ↦
      ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩).congr fun t ht ↦ by
      have hm : periodicExtendShift T t₀ x t = periodicExtendShift T t₀ x (t - m * T) := by
        simpa [sub_eq_add_neg, zsmul_eq_mul] using (hp.int_mul (-m) t).symm
      rw [hm]; rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hrew : t₀ + (m + 1) * T - m * T = t₀ + T := by ring
        dsimp only [Function.comp_def, Pi.sub_apply, id_eq]; rw [hrew, hend]
        simpa [hrew] using (periodicExtendShift_periodic hT.ne' t₀ x t₀).trans
          (periodicExtendShift_eq_of_Ico hT t₀ x ⟨le_rfl, by linarith⟩)
      · exact periodicExtendShift_eq_of_Ico hT t₀ x ⟨by linarith [ht.1], by linarith⟩
  rw [continuous_iff_continuousAt]; intro s₀
  let m : ℤ := ⌊(s₀ - t₀) / T⌋
  have hm_le : t₀ + m * T ≤ s₀ := by linarith [(le_div_iff₀ hT).mp (Int.floor_le ((s₀ - t₀) / T))]
  have hm_lt : s₀ < t₀ + (m + 1) * T := by
    linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one ((s₀ - t₀) / T))]
  have hsub_m : t₀ + ((m - 1 : ℤ) : ℝ) * T ≤ t₀ + (m : ℝ) * T :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by push_cast; linarith) hT.le) t₀
  have hcomb : ContinuousOn (periodicExtendShift T t₀ x)
      (Set.Icc (t₀ + ((m - 1 : ℤ) : ℝ) * T) (t₀ + ((m : ℝ) + 1) * T)) := by
    rw [← Set.Icc_union_Icc_eq_Icc hsub_m (by linarith)]
    exact ((show t₀ + ((m - 1 : ℤ) + 1 : ℝ) * T = t₀ + (m : ℝ) * T by push_cast; ring) ▸
      hIcc (m - 1)).union_of_isClosed (hIcc m) isClosed_Icc isClosed_Icc
  exact hcomb.continuousAt (Icc_mem_nhds (by push_cast; linarith) hm_lt)

/-- **$T$-periodic extension of a fixed-point trajectory on $[t_0, t_0 + T]$**: given a
continuous curve $x$ on $[t_0, t_0 + T]$ taking values in $D$, satisfying the integral equation
on $[t_0, t_0 + T]$, and closing up via $x(t_0 + T) = x(t_0)$, its $T$-periodic extension agrees
with $x$ on $[t_0, t_0 + T]$ and satisfies `IsDiscontinuousAveragingSol` on all of $\mathbb{R}$. -/
theorem periodicSol_of_flowEnd_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : Set E} {h : ℝ → E → ℝ} {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E}
    {T εdom t₀ ε : ℝ} (hD_open : IsOpen D) (hT : 0 < T) (hε : |ε| < εdom)
    (hh_per : ∀ t x, h (t + T) x = h t x)
    (hh_cont : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ D))
    (hF₁_per : ∀ t x, F₁ (t + T) x = F₁ t x) (hF₂_per : ∀ t x, F₂ (t + T) x = F₂ t x)
    (hF₁_cont : ContinuousOn (Function.uncurry F₁) (Set.univ ×ˢ D))
    (hF₂_cont : ContinuousOn (Function.uncurry F₂) (Set.univ ×ˢ D))
    (hR₁_per : ∀ ε t x, R₁ ε (t + T) x = R₁ ε t x) (hR₂_per : ∀ ε t x, R₂ ε (t + T) x = R₂ ε t x)
    (hR₁_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₁ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hR₂_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₂ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    {x : ℝ → E} (hx_cont : ContinuousOn x (Set.Icc t₀ (t₀ + T)))
    (hx_mem : ∀ t ∈ Set.Icc t₀ (t₀ + T), x t ∈ D)
    (hx_int : ∀ t₁ ∈ Set.Icc t₀ (t₀ + T), ∀ t₂ ∈ Set.Icc t₀ (t₀ + T),
      x t₂ - x t₁ = ∫ s in t₁..t₂,
        (ε • piecewiseSwitchingFn h F₁ F₂ s (x s) +
          ε ^ 2 • piecewiseSwitchingRem h R₁ R₂ ε s (x s)))
    (hfix : x (t₀ + T) = x t₀) :
    ∃ x_per : ℝ → E,
      IsDiscontinuousAveragingSol h F₁ F₂ R₁ R₂ D T ε x_per ∧
      ∀ t ∈ Set.Icc t₀ (t₀ + T), x_per t = x t := by
  let x_per : ℝ → E := periodicExtendShift T t₀ x
  have hcont : Continuous x_per := periodicExtendShift_continuous hT t₀ hx_cont hfix
  have hper : Function.Periodic x_per T := periodicExtendShift_periodic hT.ne' t₀ x
  have hagree : ∀ t ∈ Set.Icc t₀ (t₀ + T), x_per t = x t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact (hper t₀).trans
        ((periodicExtendShift_eq_of_Ico hT t₀ x ⟨le_rfl, by linarith⟩).trans hfix.symm)
    · exact periodicExtendShift_eq_of_Ico hT t₀ x ⟨ht.1, hlt⟩
  have hmem : ∀ t : ℝ, x_per t ∈ D := fun t ↦ by
    have hs := periodic_shift_mem_Ico hT (t - t₀)
    exact hx_mem _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let g : ℝ → E := fun t ↦ effectiveRHS h F₁ F₂ R₁ R₂ ε t (x_per t)
  have hg_per : Function.Periodic g T := fun t ↦ by
    dsimp only [g, effectiveRHS, piecewiseSwitchingFn_apply, piecewiseSwitchingRem_apply]
    rw [hh_per, hF₁_per, hF₂_per, hR₁_per, hR₂_per, hper]
  have hg_int_base : IntervalIntegrable g volume t₀ (t₀ + T) :=
    ((intervalIntegrable_piecewiseSwitchingFn hh_cont hF₁_cont hF₂_cont hcont.continuousOn
      fun s _ ↦ hmem s).smul ε).add ((intervalIntegrable_piecewiseSwitchingRem hh_cont
      hR₁_cont hR₂_cont hε hcont.continuousOn fun s _ ↦ hmem s).smul (ε ^ 2))
  have hg_int : ∀ t₁ t₂ : ℝ, IntervalIntegrable g volume t₁ t₂ :=
    hg_per.intervalIntegrable hT.ne' hg_int_base
  have hg_period_zero : ∫ s in t₀..(t₀ + T), g s = 0 := by
    have hcongr : ∫ s in t₀..(t₀ + T), g s =
        ∫ s in t₀..(t₀ + T), effectiveRHS h F₁ F₂ R₁ R₂ ε s (x s) :=
      intervalIntegral.integral_congr fun s hs ↦ congrArg (effectiveRHS h F₁ F₂ R₁ R₂ ε s)
        (hagree s (Set.uIcc_subset_Icc ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ hs))
    rw [hcongr]; simp only [effectiveRHS]
    rw [← hx_int t₀ ⟨le_rfl, by linarith⟩ (t₀ + T) ⟨by linarith, le_rfl⟩, hfix, sub_self]
  let F : ℝ → E := fun t ↦ x_per t₀ + ∫ s in t₀..t, g s
  have hF_per : Function.Periodic F T := fun t ↦ by
    have hsub : F (t + T) - F t = ∫ s in t..(t + T), g s := by
      dsimp only [F]; rw [add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_interval_sub_left (hg_int t₀ (t + T)) (hg_int t₀ t)]
    rw [hg_per.intervalIntegral_add_eq t t₀, hg_period_zero] at hsub; exact sub_eq_zero.mp hsub
  have hF_eq : ∀ t : ℝ, F t = x_per t := fun t ↦ by
    let u : ℝ := t - (⌊(t - t₀) / T⌋ : ℤ) * T
    have hs := periodic_shift_mem_Ico hT (t - t₀)
    have hu_Icc : u ∈ Set.Icc t₀ (t₀ + T) :=
      ⟨by dsimp [u]; linarith [hs.1], by dsimp [u]; linarith [hs.2]⟩
    have hFt : F t = F u := by simpa [u, sub_eq_add_neg, zsmul_eq_mul, mul_comm] using
      (hF_per.int_mul (-⌊(t - t₀) / T⌋) t).symm
    have hxt : x_per t = x_per u := by simpa [u, sub_eq_add_neg, zsmul_eq_mul, mul_comm] using
      (hper.int_mul (-⌊(t - t₀) / T⌋) t).symm
    have hFu : F u = x_per u := by
      dsimp only [F]
      have hcongr : ∫ s in t₀..u, g s = ∫ s in t₀..u, effectiveRHS h F₁ F₂ R₁ R₂ ε s (x s) :=
        intervalIntegral.integral_congr fun s hs ↦ congrArg (effectiveRHS h F₁ F₂ R₁ R₂ ε s)
          (hagree s (Set.uIcc_subset_Icc ⟨le_rfl, by linarith⟩ hu_Icc hs))
      rw [hcongr]; simp only [effectiveRHS]
      rw [← hx_int t₀ ⟨le_rfl, by linarith⟩ u hu_Icc,
        hagree t₀ ⟨le_rfl, by linarith⟩, hagree u hu_Icc]; abel
    rw [hFt, hFu, hxt]
  have hint_all : ∀ t₁ t₂ : ℝ, x_per t₂ - x_per t₁ = ∫ s in t₁..t₂, g s := fun t₁ t₂ ↦ by
    rw [← hF_eq t₂, ← hF_eq t₁]; dsimp only [F]
    rw [add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_interval_sub_left (hg_int t₀ t₂) (hg_int t₀ t₁)]
  have hderiv_all : ∀ t : ℝ, h t (x_per t) ≠ 0 → HasDerivAt x_per (g t) t := fun t hne ↦ by
    have hh_c : ContinuousAt (fun s ↦ h s (x_per s)) t :=
      (hh_cont.continuousAt ((isOpen_univ.prod hD_open).mem_nhds ⟨Set.mem_univ t, hmem t⟩)).comp
        (continuous_id.prodMk hcont).continuousAt
    have hzone_at : ∀ {σ : Bool}, (if σ then 0 < h t (x_per t) else h t (x_per t) < 0) →
        ContinuousAt g t ∧ StronglyMeasurableAtFilter g (𝓝 t) := fun {σ} hsgn ↦ by
      have hev : ∀ᶠ s in 𝓝 t, if σ then 0 < h s (x_per s) else h s (x_per s) < 0 := by
        cases σ <;> [exact hh_c.eventually (Iio_mem_nhds hsgn);
          exact hh_c.eventually (Ioi_mem_nhds hsgn)]
      have hz_on : ContinuousOn (fun p : ℝ × E ↦ zoneRHS F₁ F₂ R₁ R₂ σ ε p.1 p.2)
          (Set.univ ×ˢ D) := zoneRHS_continuousOn hF₁_cont hF₂_cont hR₁_cont hR₂_cont hε σ
      have hzone_c : ContinuousAt (fun s ↦ zoneRHS F₁ F₂ R₁ R₂ σ ε s (x_per s)) t :=
        (hz_on.continuousAt ((isOpen_univ.prod hD_open).mem_nhds
          ⟨Set.mem_univ t, hmem t⟩)).comp (continuous_id.prodMk hcont).continuousAt
      obtain ⟨U, hU_sub, hU_open, hUt⟩ := _root_.eventually_nhds_iff.mp hev
      refine ⟨hzone_c.congr (hev.mono fun s hs ↦ (effectiveRHS_eq_zoneRHS hs).symm),
        ((hz_on.comp (continuousOn_id.prodMk hcont.continuousOn) fun s _ ↦
          ⟨Set.mem_univ s, hmem s⟩).congr fun s hs ↦
            effectiveRHS_eq_zoneRHS (hU_sub s hs)).stronglyMeasurableAtFilter hU_open t hUt⟩
    have hg_at := lt_or_gt_of_ne hne |>.elim (hzone_at (σ := false)) (hzone_at (σ := true))
    exact ((intervalIntegral.integral_hasDerivAt_right (hg_int t₀ t) hg_at.2 hg_at.1).const_add
      (x_per t₀)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ (hF_eq u).symm)
  exact ⟨x_per, ⟨hcont, hmem, hper, hint_all, hderiv_all⟩, hagree⟩

end Papers.arxiv_2307_09599
